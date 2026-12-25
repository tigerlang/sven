#ifndef SVEN_PACKAGE_H
#define SVEN_PACKAGE_H

#include "common.h"

#define ASSET_NAME "sven-package.tar.gz"

typedef struct {
    char *section, *key;
    Vec values;
    int table;
} TomlEntry;

typedef struct {
    char *name, *source;
} Dependency;

typedef struct {
    char *name, *version, *entry;
    Vec deps;
    Vec allow;
} Manifest;

typedef struct {
    char *name, *source, *dir, *commit, *checksum, *signer, *version;
    Vec deps;
} Package;

typedef struct {
    char *root;
    Manifest *manifest;
    Vec packages;
} Project;

typedef struct {
    bool online, update_all, accept_new_signer;
    const char *update;
    Vec fetched;
} Resolve;

typedef struct {
    char *owner, *repo, *tag;
    bool release;
} Remote;

Vec toml_read(const char *path);
void toml_set(const char *path, const char *section, const char *key, const char *value);
Manifest *manifest_load(const char *dir);
Vec *manifest_grants(const Manifest *manifest, const char *library);
Vec lock_read(const char *root);
void lock_write(const char *root, Vec *packages);
bool valid_identifier(const char *name);
bool parse_remote(const char *source, Remote *remote);
char *remote_url(const Remote *remote);
char *library_name(const char *repo);

bool is_package_file(const char *relative);
char *library_root(const char *dir);
void list_package_files(const char *dir, Vec *files);
char *tree_hash(const char *dir);
char *file_sha256(const char *path);
void make_dirs(const char *path);
void remove_tree(const char *path);

char *remote_commit(const Remote *remote);
char *latest_release(const Remote *remote);
char *latest_tag(const Remote *remote);
int version_compare(const char *a, const char *b);
bool has_release_asset(const Remote *remote);
void fetch_package(const char *root, Package *package, const Remote *remote, const Package *pinned,
                   const Package *previous, bool accept_new_signer);

Project *project_open(bool required);
void project_resolve(Project *project, Resolve *options);
Package *find_package(const Vec *packages, const char *name);

void command_install(const char *spec, const char *allow);
void command_update(const char *name, bool accept_new_signer);
void command_remove(const char *name);
void command_tree(void);
int command_audit(bool offline);
void command_package(const char *key);

#endif
