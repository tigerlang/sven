#include <dirent.h>
#include <unistd.h>

#include "platform.h"
#include "ast.h"
#include "driver.h"

typedef struct {
    char *name, *source, *base;
    bool remote;
} Request;

static char *backup_path, *backup_text;

static void restore_manifest(void) {
    if (backup_text) write_text(backup_path, backup_text);
}

Package *find_package(const Vec *packages, const char *name) {
    for (int i = 0; i < packages->len; i++) {
        Package *package = packages->items[i];
        if (!strcmp(package->name, name)) return package;
    }
    return NULL;
}

Project *project_open(bool required) {
    char *cwd = resolve_path(".");
    if (!cwd) fatal("cannot read the current directory");
    for (char *dir = str_format("%s", cwd); *dir;) {
        if (file_exists(path_join(dir, "sven.toml"))) {
            Project *project = xalloc(sizeof *project);
            project->root = dir;
            project->manifest = manifest_load(dir);
            return project;
        }
        char *slash = strrchr(dir, '/');
        if (!slash) break;
        *slash = 0;
    }
    if (required) fatal("sven.toml not found in this directory or any parent");
    return NULL;
}

static void enqueue(Vec *queue, const Manifest *manifest, char *base, bool remote) {
    for (int i = 0; i < manifest->deps.len; i++) {
        Dependency *dep = manifest->deps.items[i];
        Request *request = xalloc(sizeof *request);
        request->name = dep->name;
        request->source = dep->source;
        request->base = base;
        request->remote = remote;
        vec_push(queue, request);
    }
}

static char *install_dir(const Project *project, const char *name) {
    return str_format("%s/.sven/deps/%s", project->root, name);
}

static void prune(const Project *project) {
    char *path = path_join(project->root, ".sven/deps");
    DIR *dir = opendir(path);
    struct dirent *item;
    while (dir && (item = readdir(dir)))
        if (item->d_name[0] != '.' && !find_package(&project->packages, item->d_name))
            remove_tree(path_join(path, item->d_name));
    if (dir) closedir(dir);
}

void project_resolve(Project *project, Resolve *options) {
    Vec locked_list = lock_read(project->root), queue = {0};
    project->packages = (Vec){0};
    enqueue(&queue, project->manifest, project->root, false);
    for (int i = 0; i < queue.len; i++) {
        Request *request = queue.items[i];
        Remote remote;
        bool is_remote = parse_remote(request->source, &remote);
        char *source = is_remote ? remote_url(&remote) : request->source;
        Package *existing = find_package(&project->packages, request->name);
        if (existing) {
            if (strcmp(existing->source, source))
                fatal("conflicting sources for '%s': %s and %s", request->name, existing->source, source);
            continue;
        }
        Package *locked = find_package(&locked_list, request->name);
        bool same = locked && !strcmp(locked->source, source);
        bool updating = options->update_all || (options->update && !strcmp(options->update, request->name));
        Package *package = xalloc(sizeof *package);
        package->name = request->name;
        package->source = source;
        package->commit = package->signer = "";
        if (is_remote) {
            if (strcmp(library_name(remote.repo), package->name))
                fatal("dependency '%s' must be named '%s' after its repository", package->name,
                      library_name(remote.repo));
            package->dir = install_dir(project, package->name);
            bool installed = file_exists(package->dir);
            if (installed && same && !updating && !strcmp(tree_hash(package->dir), locked->checksum)) {
                package->commit = locked->commit;
                package->checksum = locked->checksum;
                package->signer = locked->signer;
            } else {
                if (!options->online) {
                    if (installed && same)
                        fatal("installed copy of '%s' does not match sven.lock; run 'sven install' to restore it",
                              package->name);
                    fatal("'%s' is not installed; run 'sven install'", package->name);
                }
                if (installed && same && !updating)
                    printf("warning: installed copy of '%s' was modified; restoring it\n", package->name);
                fetch_package(project->root, package, &remote, same && !updating ? locked : NULL, locked,
                              options->accept_new_signer);
                if (updating && same && strcmp(locked->commit, package->commit))
                    printf("warning: tag '%s' of '%s' now points to a different commit\n", remote.tag, package->name);
                vec_push(&options->fetched, package);
            }
        } else {
            if (request->remote) fatal("downloaded library cannot depend on the local path '%s'", source);
            package->dir = resolve_path(path_join(request->base, source));
            if (!package->dir) fatal("dependency '%s': directory '%s' not found", package->name, source);
            package->checksum = tree_hash(package->dir);
            if (same && !updating && strcmp(locked->checksum, package->checksum))
                fatal("'%s' changed since it was locked; review it and run 'sven update %s'", package->name,
                      package->name);
        }
        Manifest *manifest = manifest_load(package->dir);
        if (strcmp(manifest->name, package->name)) {
            if (is_remote) remove_tree(package->dir);
            fatal("package in '%s' is named '%s', expected '%s'", source, manifest->name, package->name);
        }
        package->version = manifest->version;
        enqueue(&queue, manifest, package->dir, is_remote);
        for (int j = 0; j < manifest->deps.len; j++)
            vec_push(&package->deps, ((Dependency *)manifest->deps.items[j])->name);
        vec_push(&project->packages, package);
    }
    if (options->update && !find_package(&project->packages, options->update))
        fatal("'%s' is not a dependency", options->update);
    prune(project);
}

static void check_fetched(Project *project, Resolve *options) {
    for (int i = 0; i < options->fetched.len; i++) {
        Package *package = options->fetched.items[i];
        printf("  building %s %s\n", package->name, package->version);
        fflush(stdout);
        if (driver_check_package(project, package, false)) continue;
        for (int j = 0; j < options->fetched.len; j++) remove_tree(((Package *)options->fetched.items[j])->dir);
        fatal("'%s' failed to verify or build and was not installed", package->name);
    }
    lock_write(project->root, &project->packages);
}

static bool newest_remote(Remote *remote) {
    char *release = latest_release(remote);
    if (release) {
        remote->tag = release;
        remote->release = has_release_asset(remote);
        return true;
    }
    char *tag = latest_tag(remote);
    if (!tag) return false;
    remote->tag = tag;
    remote->release = has_release_asset(remote);
    return true;
}

static void add_dependency(Project *project, const char *spec, const char *allow) {
    char *toml = path_join(project->root, "sven.toml"), *name, *source;
    if (spec[0] == '.' || path_is_absolute(spec)) {
        char *dir = resolve_path(spec);
        if (!dir) fatal("directory '%s' not found", spec);
        name = manifest_load(dir)->name;
        size_t len = strlen(project->root);
        source = !strncmp(dir, project->root, len) && dir[len] == '/' ? dir + len + 1 : dir;
    } else {
        Remote remote = {0};
        if (!parse_remote(spec, &remote)) {
            const char *slash = strchr(spec, '/'), *at = strchr(spec, '@');
            if (!slash || strchr(slash + 1, '/')) fatal("expected user/repository[@tag], got '%s'", spec);
            char *repo = at ? str_format("%.*s", (int)(at - slash - 1), slash + 1) : str_format("%s", slash + 1);
            char *probe = str_format("https://github.com/%.*s/%s/tree/%s", (int)(slash - spec), spec, repo,
                                     at ? at + 1 : "x");
            parse_remote(probe, &remote);
            if (at) remote.release = has_release_asset(&remote);
            else if (!newest_remote(&remote)) fatal("'%s' has no releases or version tags to pin", spec);
        }
        name = library_name(remote.repo);
        source = remote_url(&remote);
    }
    if (!valid_identifier(name) || !strcmp(name, "std")) fatal("'%s' is not a usable library name", name);
    for (int i = 0; i < project->manifest->deps.len; i++) {
        Dependency *dep = project->manifest->deps.items[i];
        if (!strcmp(dep->name, name) && strcmp(dep->source, source))
            fatal("'%s' is already a dependency; use 'sven update' or 'sven remove'", name);
    }
    backup_path = toml;
    backup_text = read_text(toml);
    atexit(restore_manifest);
    toml_set(toml, "dependencies", name, str_format("\"%s\"", source));
    if (allow) {
        char *list = "[", *copy = str_format("%s", allow);
        for (char *item = strtok(copy, ","); item; item = strtok(NULL, ",")) {
            if (!valid_identifier(item)) fatal("invalid function name '%s' in --allow", item);
            list = str_format("%s%s\"%s\"", list, list[1] ? ", " : "", item);
        }
        toml_set(toml, "allow", name, str_format("%s]", list));
    }
    printf("adding %s = \"%s\"\n", name, source);
    project->manifest = manifest_load(project->root);
}

void command_install(const char *spec, const char *allow) {
    Project *project = project_open(true);
    if (spec) add_dependency(project, spec, allow);
    Resolve options = {.online = true};
    project_resolve(project, &options);
    check_fetched(project, &options);
    backup_text = NULL;
    printf("%d %s ready\n", project->packages.len, project->packages.len == 1 ? "library" : "libraries");
}

void command_update(const char *name, bool accept_new_signer) {
    Project *project = project_open(true);
    char *toml = path_join(project->root, "sven.toml");
    backup_path = toml;
    backup_text = read_text(toml);
    atexit(restore_manifest);
    for (int i = 0; i < project->manifest->deps.len; i++) {
        Dependency *dep = project->manifest->deps.items[i];
        Remote current;
        if ((name && strcmp(dep->name, name)) || !parse_remote(dep->source, &current)) continue;
        Remote newest = current;
        if (!newest_remote(&newest) || version_compare(newest.tag, current.tag) <= 0) continue;
        if (current.release && !newest.release) {
            printf("%s: %s has no release package, staying on %s\n", dep->name, newest.tag, current.tag);
            continue;
        }
        printf("%s %s -> %s\n", dep->name, current.tag, newest.tag);
        toml_set(toml, "dependencies", dep->name, str_format("\"%s\"", remote_url(&newest)));
    }
    project->manifest = manifest_load(project->root);
    Resolve options = {.online = true, .update = name, .update_all = !name, .accept_new_signer = accept_new_signer};
    project_resolve(project, &options);
    check_fetched(project, &options);
    backup_text = NULL;
    printf("dependencies are up to date\n");
}

void command_remove(const char *name) {
    Project *project = project_open(true);
    bool found = false;
    for (int i = 0; i < project->manifest->deps.len; i++)
        found |= !strcmp(((Dependency *)project->manifest->deps.items[i])->name, name);
    if (!found) fatal("'%s' is not a dependency in sven.toml", name);
    char *toml = path_join(project->root, "sven.toml");
    toml_set(toml, "dependencies", name, NULL);
    toml_set(toml, "allow", name, NULL);
    project->manifest = manifest_load(project->root);
    Resolve options = {0};
    project_resolve(project, &options);
    lock_write(project->root, &project->packages);
    printf("removed %s\n", name);
}

static char *origin(const Package *package) {
    Remote remote;
    if (!parse_remote(package->source, &remote)) return str_format("path %s", package->source);
    return str_format("github %s/%s@%s, %s, %s", remote.owner, remote.repo, remote.tag,
                      remote.release ? "release" : "source", *package->signer ? "signed" : "unsigned");
}

static void print_tree(const Vec *lock, const Vec *names, const char *indent, Vec *path) {
    for (int i = 0; i < names->len; i++) {
        const char *name = names->items[i];
        bool last = i == names->len - 1, cycle = false;
        for (int j = 0; j < path->len; j++) cycle |= !strcmp(path->items[j], name);
        Package *package = find_package(lock, name);
        printf("%s%s %s", indent, last ? "└──" : "├──", name);
        if (!package) {
            printf(" (not installed)\n");
            continue;
        }
        printf(" %s (%s)%s\n", package->version, origin(package), cycle ? " (cycle)" : "");
        if (cycle) continue;
        vec_push(path, (void *)name);
        print_tree(lock, &package->deps, str_format("%s%s   ", indent, last ? " " : "│"), path);
        path->len--;
    }
}

void command_tree(void) {
    Project *project = project_open(true);
    Vec lock = lock_read(project->root), names = {0}, path = {0};
    for (int i = 0; i < project->manifest->deps.len; i++)
        vec_push(&names, ((Dependency *)project->manifest->deps.items[i])->name);
    printf("%s %s\n", project->manifest->name, project->manifest->version);
    print_tree(&lock, &names, "", &path);
}

static int audit_externs(const Project *project, const Package *package) {
    Vec files = {0};
    list_package_files(package->dir, &files);
    Vec *grants = manifest_grants(project->manifest, package->name);
    int externs = 0, problems = 0;
    for (int i = 0; i < files.len; i++) {
        char *path = path_join(package->dir, files.items[i]);
        size_t len = strlen(path);
        if (len < 5 || strcmp(path + len - 5, ".sven")) continue;
        Module *module = xalloc(sizeof *module);
        module->source = (Source){path, read_text(path)};
        parse_module(module);
        for (int j = 0; j < module->decls.len; j++) {
            Decl *decl = module->decls.items[j];
            if (decl->kind != DECL_FUNC || !((Func *)decl->node)->is_extern) continue;
            bool granted = false;
            for (int k = 0; k < grants->len; k++) granted |= !strcmp(grants->items[k], decl->name);
            printf("    calls C function '%s': %s\n", decl->name, granted ? "allowed in sven.toml" : "NOT ALLOWED");
            problems += !granted;
            externs++;
        }
    }
    if (!externs) printf("    no access to C functions\n");
    return problems;
}

int command_audit(bool offline) {
    Project *project = project_open(true);
    Vec lock = lock_read(project->root), queue = {0};
    enqueue(&queue, project->manifest, project->root, false);
    int problems = 0, warnings = 0, checked = 0;
    Vec seen = {0};
    for (int i = 0; i < queue.len; i++) {
        Request *request = queue.items[i];
        if (find_package(&seen, request->name)) continue;
        Package *package = find_package(&lock, request->name);
        if (!package) {
            printf("%s: NOT LOCKED, run 'sven install'\n", request->name);
            problems++;
            continue;
        }
        vec_push(&seen, package);
        checked++;
        Remote remote;
        bool is_remote = parse_remote(package->source, &remote);
        package->dir = is_remote ? install_dir(project, package->name) : path_join(request->base, package->source);
        printf("%s %s (%s)\n", package->name, package->version, origin(package));
        if (!file_exists(path_join(package->dir, "sven.toml"))) {
            printf("    integrity: NOT INSTALLED\n");
            problems++;
            continue;
        }
        bool intact = !strcmp(tree_hash(package->dir), package->checksum);
        printf("    integrity: %s\n", intact ? "matches sven.lock" : "MODIFIED since it was locked");
        problems += !intact;
        if (is_remote && !offline) {
            char *commit = remote_commit(&remote);
            bool pinned = commit && !strcmp(commit, package->commit);
            printf("    tag: %s\n", pinned ? "unchanged" : commit ? "MOVED to another commit" : "DELETED upstream");
            problems += !pinned;
        }
        if (is_remote) {
            if (*package->signer) printf("    signature: %s\n", package->signer);
            else printf("    signature: none (warning)\n"), warnings++;
        }
        problems += audit_externs(project, package);
        enqueue(&queue, manifest_load(package->dir), package->dir, is_remote);
    }
    printf("audit: %d libraries, %d problems, %d warnings\n", checked, problems, warnings);
    return problems ? 1 : 0;
}

static void copy_package_file(const char *from, const char *to) {
    FILE *in = fopen(from, "rb");
    if (!in) fatal("cannot read %s", from);
    make_dirs(path_dir(to));
    FILE *out = fopen(to, "wb");
    if (!out) {
        fclose(in);
        fatal("cannot write %s", to);
    }
    char buffer[8192];
    size_t got;
    bool failed = false;
    while ((got = fread(buffer, 1, sizeof buffer, in)) > 0)
        if (fwrite(buffer, 1, got, out) != got) {
            failed = true;
            break;
        }
    if (ferror(in) || fclose(in) || fclose(out)) failed = true;
    if (failed) fatal("cannot copy %s", from);
}

void command_package(const char *key) {
    Project *project = project_open(true);
    Resolve options = {0};
    project_resolve(project, &options);
    Package *own = xalloc(sizeof *own);
    own->name = project->manifest->name;
    own->dir = project->root;
    own->version = project->manifest->version;
    for (int i = 0; i < project->manifest->deps.len; i++)
        vec_push(&own->deps, ((Dependency *)project->manifest->deps.items[i])->name);
    if (!driver_check_package(project, own, true)) fatal("the library must verify before it can be packaged");

    Vec files = {0};
    list_package_files(project->root, &files);
    char *work = path_join(project->root, ".sven/tmp/package");
    remove_tree(work);
    char *stage = path_join(work, own->name);
    for (int i = 0; i < files.len; i++)
        copy_package_file(path_join(project->root, files.items[i]), path_join(stage, files.items[i]));
    char *dist = path_join(project->root, "dist"), *archive = path_join(dist, ASSET_NAME);
    make_dirs(dist);
    unlink(archive);
    char *argv[8];
    int argc = 0;
    argv[argc++] = "tar";
    argv[argc++] = "-czf";
    argv[argc++] = archive;
#ifdef _WIN32
    char *version, *probe[] = {"tar", "--version", NULL};
    if (run_tool(probe, NULL, &version, true)) fatal("tar is not available");
    if (!strstr(version, "bsdtar")) argv[argc++] = "--force-local";
#endif
    argv[argc++] = "-C";
    argv[argc++] = work;
    argv[argc++] = own->name;
    argv[argc] = NULL;
    if (run_tool(argv, NULL, NULL, false)) fatal("tar failed");
    remove_tree(work);
    char *checksum = str_format("%s  " ASSET_NAME "\n", file_sha256(archive));
    if (!write_text(str_format("%s.sha256", archive), checksum)) fatal("cannot write the checksum");
    unlink(str_format("%s.sig", archive));
    if (key) {
        char *sign[] = {"ssh-keygen", "-Y", "sign", "-q", "-f", (char *)key, "-n", "sven", archive, NULL};
        if (run_tool(sign, NULL, NULL, false)) fatal("signing failed");
    }
    printf("created dist/" ASSET_NAME "%s\nattach these files to a GitHub release tagged v%s\n",
           key ? ", .sha256 and .sig" : " and .sha256 (use --sign <key> to sign it)", own->version);
}
