#pragma once
#include <stdbool.h>

#ifdef _WIN32
#define EXE_SUFFIX ".exe"
#define DEFAULT_LINKER "gcc"
#define NULL_DEVICE "NUL"
#define lstat stat
#else
#define EXE_SUFFIX ""
#define DEFAULT_LINKER "cc"
#define NULL_DEVICE "/dev/null"
#endif

int run_tool(char *const argv[], const char *input, char **output, bool merge_errors);
_Noreturn void replace_process(const char *path, char *const argv[]);
char *executable_path(void);
char *resolve_path(const char *path);
char *portable_path(const char *path);
char *temp_path(const char *name);
bool path_is_absolute(const char *path);
int make_dir(const char *path);
void set_env(const char *name, const char *value);
