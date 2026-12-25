#include <ctype.h>
#include <dirent.h>
#include <errno.h>
#include <fcntl.h>
#include <sys/stat.h>
#include <unistd.h>
#include <zlib.h>

#include "package.h"
#include "platform.h"

enum { MAX_FILE = 2 << 20, MAX_TOTAL = 16 << 20, MAX_ENTRIES = 2000 };

static bool has_suffix(const char *text, const char *suffix) {
    size_t len = strlen(text), n = strlen(suffix);
    return len >= n && !strcmp(text + len - n, suffix);
}

bool is_package_file(const char *relative) {
    if (relative[0] == '.' || strstr(relative, "/.") || !strncmp(relative, "build/", 6) ||
        !strncmp(relative, "dist/", 5))
        return false;
    const char *base = strrchr(relative, '/');
    base = base ? base + 1 : relative;
    return has_suffix(base, ".sven") || !strcmp(base, "sven.toml") || !strncmp(base, "README", 6) ||
           !strncmp(base, "LICENSE", 7);
}

char *library_root(const char *dir) {
    char *src = path_join(dir, "src");
    return file_exists(src) ? src : str_format("%s", dir);
}

static void walk(const char *dir, const char *prefix, Vec *files) {
    DIR *handle = opendir(*prefix ? path_join(dir, prefix) : dir);
    if (!handle) return;
    struct dirent *item;
    while ((item = readdir(handle))) {
        if (item->d_name[0] == '.') continue;
        char *relative = *prefix ? path_join(prefix, item->d_name) : str_format("%s", item->d_name);
        struct stat info;
        if (lstat(path_join(dir, relative), &info)) continue;
        if (S_ISDIR(info.st_mode)) {
            if (strcmp(relative, "build") && strcmp(relative, "dist")) walk(dir, relative, files);
        } else if (is_package_file(relative)) {
            if (!S_ISREG(info.st_mode)) fatal("%s/%s: links are not allowed in packages", dir, relative);
            vec_push(files, relative);
        }
    }
    closedir(handle);
}

static int by_text(const void *a, const void *b) { return strcmp(*(char *const *)a, *(char *const *)b); }

void list_package_files(const char *dir, Vec *files) {
    walk(dir, "", files);
    if (files->len) qsort(files->items, files->len, sizeof(void *), by_text);
}

char *tree_hash(const char *dir) {
    Vec files = {0};
    list_package_files(dir, &files);
    Sha256 ctx;
    sha256_init(&ctx);
    for (int i = 0; i < files.len; i++) {
        char *path = path_join(dir, files.items[i]);
        char *content = read_text(path);
        struct stat info;
        if (!content || stat(path, &info)) fatal("cannot read %s", path);
        char *header = str_format("%s %lld\n", (char *)files.items[i], (long long)info.st_size);
        sha256_update(&ctx, header, strlen(header));
        sha256_update(&ctx, content, info.st_size);
    }
    char hex[65];
    sha256_hex(&ctx, hex);
    return str_format("sha256:%s", hex);
}

void make_dirs(const char *path) {
    char *copy = str_format("%s", path);
    for (char *p = copy + 1; *p; p++) {
        if (*p != '/') continue;
        *p = 0;
        make_dir(copy);
        *p = '/';
    }
    if (make_dir(copy) && errno != EEXIST) fatal("cannot create directory %s", path);
}

void remove_tree(const char *path) {
    struct stat info;
    if (lstat(path, &info)) return;
    if (!S_ISDIR(info.st_mode)) {
        unlink(path);
        return;
    }
    DIR *handle = opendir(path);
    struct dirent *item;
    while (handle && (item = readdir(handle)))
        if (strcmp(item->d_name, ".") && strcmp(item->d_name, "..")) remove_tree(path_join(path, item->d_name));
    if (handle) closedir(handle);
    rmdir(path);
}

static const char *mirror(void) {
    static bool announced;
    const char *value = getenv("SVEN_GITHUB_MIRROR");
    if (!value || !*value) return NULL;
    if (!announced) fprintf(stderr, "note: using GitHub mirror %s\n", value);
    announced = true;
    return value;
}

static char *repo_url(const Remote *remote) {
    const char *base = mirror();
    return str_format("%s/%s/%s", base ? base : "https://github.com", remote->owner, remote->repo);
}

static bool download(const char *url, const char *path) {
    char *protocols = mirror() ? "=https,file" : "=https", *ignored;
    char *argv[] = {"curl", "-sS", "--fail", "--location", "--tlsv1.2", "--proto", protocols, "--proto-redir",
                    protocols, "--max-filesize", "20000000", "--max-time", "120", "-o", (char *)path, "--",
                    (char *)url, NULL};
    unlink(path);
    return run_tool(argv, NULL, &ignored, true) == 0 && file_exists(path);
}

static char *ls_remote(const Remote *remote, char *first, char *second) {
    set_env("GIT_ALLOW_PROTOCOL", mirror() ? "https:file" : "https");
    set_env("GIT_TERMINAL_PROMPT", "0");
    char *output;
    char *url = repo_url(remote);
    char *argv[] = {"git", "ls-remote", "--tags", "--", url, first, second, NULL};
    if (run_tool(argv, NULL, &output, false)) fatal("cannot reach repository %s", url);
    return output;
}

char *remote_commit(const Remote *remote) {
    char *ref = str_format("refs/tags/%s", remote->tag);
    char *output = ls_remote(remote, ref, str_format("%s^{}", ref)), *commit = NULL;
    for (char *line = output, *next; line && *line; line = next) {
        next = strchr(line, '\n');
        if (next) *next++ = 0;
        char *name = strchr(line, '\t');
        if (!name) continue;
        bool peeled = has_suffix(name, "^{}");
        if (!commit || peeled) commit = str_format("%.*s", (int)(name - line), line);
    }
    return commit;
}

int version_compare(const char *a, const char *b) {
    a += *a == 'v';
    b += *b == 'v';
    while (isdigit((unsigned char)*a) || isdigit((unsigned char)*b)) {
        char *end_a, *end_b;
        long x = strtol(a, &end_a, 10), y = strtol(b, &end_b, 10);
        if (x != y) return x < y ? -1 : 1;
        a = end_a + (*end_a == '.');
        b = end_b + (*end_b == '.');
    }
    if (!*a || !*b) return !*a ? (*b ? 1 : 0) : -1;
    return strcmp(a, b);
}

char *latest_tag(const Remote *remote) {
    char *output = ls_remote(remote, NULL, NULL), *best = NULL;
    for (char *line = output, *next; line && *line; line = next) {
        next = strchr(line, '\n');
        if (next) *next++ = 0;
        char *name = strstr(line, "refs/tags/");
        if (!name || has_suffix(name, "^{}")) continue;
        name += strlen("refs/tags/");
        if (!isdigit((unsigned char)name[*name == 'v'])) continue;
        if (!best || version_compare(name, best) > 0) best = str_format("%s", name);
    }
    return best;
}

char *latest_release(const Remote *remote) {
    if (mirror()) return NULL;
    char *output, *url = str_format("%s/releases/latest", repo_url(remote));
    char *argv[] = {"curl", "-sS", "--proto", "=https", "--max-time", "60", "-o", NULL_DEVICE, "-w",
                    "%{redirect_url}", "--", url, NULL};
    if (run_tool(argv, NULL, &output, false)) return NULL;
    char *tag = strstr(output, "/releases/tag/");
    return tag ? str_format("%s", tag + strlen("/releases/tag/")) : NULL;
}

static char *asset_url(const Remote *remote, const char *suffix) {
    return str_format("%s/releases/download/%s/" ASSET_NAME "%s", repo_url(remote), remote->tag, suffix);
}

bool has_release_asset(const Remote *remote) {
    char *path = temp_path(str_format("sven-probe-%d", (int)getpid()));
    bool found = download(asset_url(remote, ".sha256"), path);
    unlink(path);
    return found;
}

static bool unsafe_path(const char *path) {
    if (path[0] == '/' || strchr(path, '\\') || strchr(path, ':')) return true;
    for (const char *p = path; p; p = strchr(p, '/'), p = p ? p + 1 : NULL)
        if (!strncmp(p, "..", 2) && (p[2] == '/' || !p[2])) return true;
    return false;
}

static void parse_pax(char *data, char **path, char **comment) {
    while (*data) {
        char *space = strchr(data, ' ');
        long len = strtol(data, NULL, 10);
        if (!space || len <= 0 || len > (long)strlen(data)) break;
        char *record = str_format("%.*s", (int)(data + len - space - 2), space + 1);
        if (!strncmp(record, "path=", 5) && path) *path = record + 5;
        if (!strncmp(record, "comment=", 8) && comment) *comment = record + 8;
        data += len;
    }
}

static void extract(const char *archive, const char *dest, char **commit) {
    gzFile gz = gzopen(archive, "rb");
    if (!gz) fatal("cannot open %s", archive);
    unsigned char header[512];
    long long total = 0;
    int entries = 0;
    char *long_path = NULL;
    for (;;) {
        if (gzread(gz, header, 512) != 512) fatal("archive is truncated or corrupted");
        unsigned sum = 0, any = 0;
        for (int i = 0; i < 512; i++) {
            any |= header[i];
            sum += i >= 148 && i < 156 ? ' ' : header[i];
        }
        if (!any) break;
        if (sum != strtoul((char *)header + 148, NULL, 8) || (header[124] & 0x80)) fatal("archive is corrupted");
        long long size = strtoll(str_format("%.12s", header + 124), NULL, 8);
        total += size;
        if (size < 0 || size > MAX_FILE || total > MAX_TOTAL || ++entries > MAX_ENTRIES)
            fatal("archive is too large");
        unsigned padded = (unsigned)((size + 511) / 512 * 512);
        char *data = xalloc(padded + 1);
        if (padded && gzread(gz, data, padded) != (int)padded) fatal("archive is truncated");
        data[size] = 0;
        char type = header[156];
        if (type == 'g') {
            parse_pax(data, NULL, commit);
            continue;
        }
        if (type == 'x') {
            parse_pax(data, &long_path, NULL);
            continue;
        }
        char *name = long_path ? long_path
                     : header[345] ? str_format("%.155s/%.100s", header + 345, header)
                                   : str_format("%.100s", header);
        long_path = NULL;
        if (type == '5') continue;
        if (type != '0' && type != 0) fatal("archive contains a link or special file: %s", name);
        if (unsafe_path(name)) fatal("archive contains an unsafe path: %s", name);
        char *relative = strchr(name, '/');
        if (!relative || !is_package_file(++relative)) continue;
        char *target = path_join(dest, relative);
        make_dirs(path_dir(target));
        FILE *out = fopen(target, "wbx");
        if (!out || fwrite(data, 1, size, out) != (size_t)size || fclose(out)) fatal("cannot write %s", target);
    }
    gzclose(gz);
}

char *file_sha256(const char *path) {
    FILE *file = fopen(path, "rb");
    if (!file) fatal("cannot read %s", path);
    Sha256 ctx;
    sha256_init(&ctx);
    char buffer[4096], hex[65];
    size_t got;
    while ((got = fread(buffer, 1, sizeof buffer, file))) sha256_update(&ctx, buffer, got);
    fclose(file);
    sha256_hex(&ctx, hex);
    return str_format("%s", hex);
}

static char *verify_signature(const char *archive, const char *signature) {
    char *output;
    char *argv[] = {"ssh-keygen", "-Y", "check-novalidate", "-n", "sven", "-s", (char *)signature, NULL};
    if (run_tool(argv, archive, &output, true)) fatal("invalid package signature: the archive was modified");
    char *key = strstr(output, "SHA256:");
    if (!key) fatal("cannot read the signing key fingerprint");
    return str_format("%.*s", (int)strcspn(key, " \r\n"), key);
}

void fetch_package(const char *root, Package *package, const Remote *remote, const Package *pinned,
                   const Package *previous, bool accept_new_signer) {
    char *commit = remote_commit(remote);
    if (!commit) fatal("tag '%s' does not exist in %s/%s", remote->tag, remote->owner, remote->repo);
    if (pinned && strcmp(pinned->commit, commit))
        fatal("tag '%s' of '%s' was moved (locked %.12s, now %.12s); refusing to install.\n"
              "Run 'sven update %s' only if you trust the change",
              remote->tag, package->name, pinned->commit, commit, package->name);

    char *work = path_join(root, ".sven/tmp");
    remove_tree(work);
    make_dirs(work);
    char *archive = path_join(work, "package.tar.gz"), *staging = path_join(work, "tree");
    printf("  fetching %s from %s\n", package->name, remote_url(remote));
    char *signer = "";
    if (remote->release) {
        char *checksum = path_join(work, "package.sha256"), *signature = path_join(work, "package.sig");
        if (!download(asset_url(remote, ""), archive) || !download(asset_url(remote, ".sha256"), checksum))
            fatal("release '%s' has no " ASSET_NAME " with .sha256; publish it with 'sven package'", remote->tag);
        char *expected = read_text(checksum);
        if (!expected || strncmp(expected, file_sha256(archive), 64))
            fatal("checksum mismatch for '%s': the download was modified", package->name);
        if (download(asset_url(remote, ".sig"), signature)) signer = verify_signature(archive, signature);
    } else {
        char *url = str_format("%s/archive/refs/tags/%s.tar.gz", repo_url(remote), remote->tag);
        if (!download(url, archive)) fatal("cannot download %s", url);
    }
    if (previous && *previous->signer && strcmp(previous->signer, signer) && !accept_new_signer)
        fatal("signer of '%s' changed (was %s, now %s); refusing to install.\n"
              "Run 'sven update %s --accept-new-signer' only if the author confirmed the new key",
              package->name, previous->signer, *signer ? signer : "unsigned", package->name);

    char *embedded = NULL;
    make_dirs(staging);
    extract(archive, staging, &embedded);
    if (!remote->release && embedded && strcmp(embedded, commit))
        fatal("archive of '%s' does not match the tag commit", package->name);
    package->commit = commit;
    package->signer = signer;
    package->checksum = tree_hash(staging);
    if (pinned && strcmp(pinned->checksum, package->checksum))
        fatal("contents of '%s' do not match sven.lock; refusing to install", package->name);
    make_dirs(path_dir(package->dir));
    remove_tree(package->dir);
    if (rename(staging, package->dir)) fatal("cannot install into %s", package->dir);
    remove_tree(work);
}
