#include <ctype.h>

#include "package.h"

static char *skip_space(char *p) {
    while (*p == ' ' || *p == '\t' || *p == '\r') p++;
    return p;
}

static char *parse_string(char **cursor) {
    char *p = *cursor;
    if (*p++ != '"') return NULL;
    char *out = xalloc(strlen(p) + 1);
    int len = 0;
    while (*p && *p != '"') {
        if (*p == '\\' && p[1]) p++;
        out[len++] = *p++;
    }
    if (*p != '"') return NULL;
    *cursor = skip_space(p + 1);
    return out;
}

Vec toml_read(const char *path) {
    Vec entries = {0};
    char *text = read_text(path);
    if (!text) return entries;
    char *section = "";
    int table = 0, number = 0;
    for (char *line = text, *next; line; line = next) {
        next = strchr(line, '\n');
        if (next) *next++ = 0;
        number++;
        char *p = skip_space(line);
        if (!*p || *p == '#') continue;
        if (*p == '[') {
            bool array = p[1] == '[';
            p += array ? 2 : 1;
            section = str_format("%.*s", (int)strcspn(p, "]"), p);
            table += array;
            continue;
        }
        TomlEntry *entry = xalloc(sizeof *entry);
        entry->section = section;
        entry->table = table;
        if (*p == '"') {
            entry->key = parse_string(&p);
        } else {
            size_t len = strcspn(p, " \t=");
            entry->key = str_format("%.*s", (int)len, p);
            p = skip_space(p + len);
        }
        if (!entry->key || *p++ != '=') fatal("%s:%d: expected 'key = value'", path, number);
        p = skip_space(p);
        char *value;
        if (*p == '[') {
            p = skip_space(p + 1);
            while (*p != ']') {
                if (!(value = parse_string(&p))) fatal("%s:%d: expected a string array", path, number);
                vec_push(&entry->values, value);
                if (*p == ',') p = skip_space(p + 1);
                else if (*p != ']') fatal("%s:%d: expected ',' or ']'", path, number);
            }
        } else if (*p == '"') {
            if (!(value = parse_string(&p))) fatal("%s:%d: unterminated string", path, number);
            vec_push(&entry->values, value);
        } else {
            value = str_format("%.*s", (int)strcspn(p, " \t\r#"), p);
            vec_push(&entry->values, value);
        }
        vec_push(&entries, entry);
    }
    return entries;
}

static void append(char **out, const char *text) { *out = str_format("%s%s", *out, text); }

void toml_set(const char *path, const char *section, const char *key, const char *value) {
    char *text = read_text(path);
    if (!text) fatal("cannot read %s", path);
    char *out = "", *current = "";
    char *entry = value ? str_format("%s = %s\n", key, value) : "";
    bool done = false, seen = false;
    for (char *line = text, *next; line && *line; line = next) {
        next = strchr(line, '\n');
        if (next) *next++ = 0;
        char *p = skip_space(line);
        if (*p == '[') {
            if (!done && !strcmp(current, section)) {
                append(&out, entry);
                done = true;
            }
            current = str_format("%.*s", (int)strcspn(p + 1, "]"), p + 1);
            seen |= !strcmp(current, section);
        } else if (!strcmp(current, section)) {
            size_t len = strcspn(p, " \t=");
            if (len == strlen(key) && !strncmp(p, key, len)) {
                if (!done) append(&out, entry);
                done = true;
                continue;
            }
        }
        append(&out, line);
        append(&out, "\n");
    }
    if (!done && value) {
        if (!seen) append(&out, str_format("\n[%s]\n", section));
        append(&out, entry);
    }
    if (!write_text(path, out)) fatal("cannot write %s", path);
}

bool valid_identifier(const char *name) {
    if (!isalpha((unsigned char)*name) && *name != '_') return false;
    while (*++name)
        if (!isalnum((unsigned char)*name) && *name != '_') return false;
    return true;
}

Manifest *manifest_load(const char *dir) {
    char *path = path_join(dir, "sven.toml");
    if (!file_exists(path)) fatal("%s not found", path);
    Manifest *manifest = xalloc(sizeof *manifest);
    manifest->version = "0.0.0";
    manifest->entry = "src/main.sven";
    Vec entries = toml_read(path);
    for (int i = 0; i < entries.len; i++) {
        TomlEntry *entry = entries.items[i];
        char *value = entry->values.len ? entry->values.items[0] : "";
        if (!strcmp(entry->section, "package")) {
            if (!strcmp(entry->key, "name")) manifest->name = value;
            else if (!strcmp(entry->key, "version")) manifest->version = value;
            else if (!strcmp(entry->key, "entry")) manifest->entry = value;
        } else if (!strcmp(entry->section, "dependencies")) {
            if (!valid_identifier(entry->key) || !strcmp(entry->key, "std"))
                fatal("%s: invalid library name '%s'", path, entry->key);
            Dependency *dep = xalloc(sizeof *dep);
            dep->name = entry->key;
            dep->source = value;
            vec_push(&manifest->deps, dep);
        } else if (!strcmp(entry->section, "allow")) {
            vec_push(&manifest->allow, entry);
        }
    }
    if (!manifest->name || !valid_identifier(manifest->name)) fatal("%s: [package] needs a valid 'name'", path);
    return manifest;
}

Vec *manifest_grants(const Manifest *manifest, const char *library) {
    static Vec none;
    for (int i = 0; i < manifest->allow.len; i++) {
        TomlEntry *entry = manifest->allow.items[i];
        if (!strcmp(entry->key, library)) return &entry->values;
    }
    return &none;
}

Vec lock_read(const char *root) {
    Vec entries = toml_read(path_join(root, "sven.lock")), packages = {0};
    Package *package = NULL;
    int table = 0;
    for (int i = 0; i < entries.len; i++) {
        TomlEntry *entry = entries.items[i];
        if (strcmp(entry->section, "package")) continue;
        if (entry->table != table) {
            table = entry->table;
            package = xalloc(sizeof *package);
            package->name = package->source = package->commit = package->checksum = package->signer = "";
            package->version = "";
            vec_push(&packages, package);
        }
        char *value = entry->values.len ? entry->values.items[0] : "";
        if (!strcmp(entry->key, "name")) package->name = value;
        else if (!strcmp(entry->key, "source")) package->source = value;
        else if (!strcmp(entry->key, "version")) package->version = value;
        else if (!strcmp(entry->key, "commit")) package->commit = value;
        else if (!strcmp(entry->key, "checksum")) package->checksum = value;
        else if (!strcmp(entry->key, "signer")) package->signer = value;
        else if (!strcmp(entry->key, "dependencies")) package->deps = entry->values;
    }
    return packages;
}

static int by_name(const void *a, const void *b) {
    return strcmp((*(Package *const *)a)->name, (*(Package *const *)b)->name);
}

void lock_write(const char *root, Vec *packages) {
    char *path = path_join(root, "sven.lock");
    if (packages->len) qsort(packages->items, packages->len, sizeof(void *), by_name);
    char *out = "# Generated by sven. Do not edit.\nversion = 1\n";
    for (int i = 0; i < packages->len; i++) {
        Package *p = packages->items[i];
        out = str_format("%s\n[[package]]\nname = \"%s\"\nsource = \"%s\"\nversion = \"%s\"\n", out, p->name,
                         p->source, p->version);
        if (*p->commit) out = str_format("%scommit = \"%s\"\n", out, p->commit);
        out = str_format("%schecksum = \"%s\"\n", out, p->checksum);
        if (*p->signer) out = str_format("%ssigner = \"%s\"\n", out, p->signer);
        out = str_format("%sdependencies = [", out);
        for (int j = 0; j < p->deps.len; j++)
            out = str_format("%s%s\"%s\"", out, j ? ", " : "", (char *)p->deps.items[j]);
        out = str_format("%s]\n", out);
    }
    char *old = read_text(path);
    if (old && !strcmp(old, out)) return;
    if (!write_text(path, out)) fatal("cannot write %s", path);
}

static bool valid_segment(const char *text) {
    if (!*text || *text == '-' || *text == '.' || strstr(text, "..")) return false;
    for (; *text; text++)
        if (!isalnum((unsigned char)*text) && !strchr("._+-", *text)) return false;
    return true;
}

bool parse_remote(const char *source, Remote *remote) {
    static const char prefix[] = "https://github.com/";
    if (!strstr(source, "://")) return false;
    if (strncmp(source, prefix, strlen(prefix))) fatal("unsupported source '%s': only https://github.com/", source);
    const char *p = source + strlen(prefix);
    size_t len = strcspn(p, "/");
    remote->owner = str_format("%.*s", (int)len, p);
    p += len + (p[len] == '/');
    len = strcspn(p, "/");
    remote->repo = str_format("%.*s", (int)len, p);
    p += len;
    remote->release = !strncmp(p, "/releases/tag/", 14);
    if (remote->release) remote->tag = str_format("%s", p + 14);
    else if (!strncmp(p, "/tree/", 6)) remote->tag = str_format("%s", p + 6);
    else fatal("'%s' must point to a release (/releases/tag/TAG) or a tag (/tree/TAG)", source);
    if (!valid_segment(remote->owner) || !valid_segment(remote->repo) || !valid_segment(remote->tag))
        fatal("invalid characters in '%s'", source);
    return true;
}

char *remote_url(const Remote *remote) {
    return str_format("https://github.com/%s/%s/%s/%s", remote->owner, remote->repo,
                      remote->release ? "releases/tag" : "tree", remote->tag);
}

char *library_name(const char *repo) {
    char *name = str_format("%s", repo);
    for (char *p = name; *p; p++)
        if (*p == '-' || *p == '.') *p = '_';
    return name;
}
