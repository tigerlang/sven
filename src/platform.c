#include <errno.h>
#include <fcntl.h>
#include <sys/stat.h>
#include <unistd.h>
#ifdef _WIN32
#include <direct.h>
#include <windows.h>
#else
#include <sys/wait.h>
#endif
#ifdef __APPLE__
#include <mach-o/dyld.h>
#endif

#include "common.h"
#include "platform.h"

char *portable_path(const char *path) {
    char *copy = str_format("%s", path);
#ifdef _WIN32
    for (char *c = copy; *c; c++)
        if (*c == '\\') *c = '/';
#endif
    return copy;
}

bool path_is_absolute(const char *path) {
#ifdef _WIN32
    if (path[0] && path[1] == ':') return true;
    if (path[0] == '\\') return true;
#endif
    return path[0] == '/';
}

char *temp_path(const char *name) {
    const char *dir = getenv("TMPDIR");
#ifdef _WIN32
    if (!dir) dir = getenv("TEMP");
    if (!dir) dir = ".";
#else
    if (!dir) dir = "/tmp";
#endif
    return str_format("%s/%s", portable_path(dir), name);
}

int make_dir(const char *path) {
#ifdef _WIN32
    return _mkdir(path);
#else
    return mkdir(path, 0755);
#endif
}

void set_env(const char *name, const char *value) {
#ifdef _WIN32
    _putenv_s(name, value);
#else
    setenv(name, value, 1);
#endif
}

char *resolve_path(const char *path) {
#ifdef _WIN32
    char full[4096];
    DWORD len = GetFullPathNameA(path, sizeof full, full, NULL);
    if (!len || len >= sizeof full || GetFileAttributesA(full) == INVALID_FILE_ATTRIBUTES) return NULL;
    return portable_path(full);
#else
    return realpath(path, NULL);
#endif
}

char *executable_path(void) {
    char path[4096];
#if defined(_WIN32)
    DWORD len = GetModuleFileNameA(NULL, path, sizeof path);
    return len && len < sizeof path ? portable_path(path) : NULL;
#elif defined(__APPLE__)
    uint32_t size = sizeof path;
    return _NSGetExecutablePath(path, &size) ? NULL : realpath(path, NULL);
#else
    ssize_t len = readlink("/proc/self/exe", path, sizeof path - 1);
    if (len < 0) return NULL;
    path[len] = 0;
    return str_format("%s", path);
#endif
}

#ifdef _WIN32
static char *command_line(char *const argv[]) {
    size_t size = 1;
    for (int i = 0; argv[i]; i++) size += strlen(argv[i]) * 2 + 3;
    char *line = xalloc(size), *out = line;
    for (int i = 0; argv[i]; i++) {
        if (i) *out++ = ' ';
        *out++ = '"';
        int slashes = 0;
        for (const char *c = argv[i]; *c; c++) {
            if (*c == '"')
                for (int n = 0; n <= slashes; n++) *out++ = '\\';
            slashes = *c == '\\' ? slashes + 1 : 0;
            *out++ = *c;
        }
        for (int n = 0; n < slashes; n++) *out++ = '\\';
        *out++ = '"';
    }
    *out = 0;
    return line;
}

int run_tool(char *const argv[], const char *input, char **output, bool merge_errors) {
    SECURITY_ATTRIBUTES inherit = {sizeof inherit, NULL, TRUE};
    HANDLE read_end = NULL, write_end = NULL, source = GetStdHandle(STD_INPUT_HANDLE);
    if (input) {
        source = CreateFileA(input, GENERIC_READ, FILE_SHARE_READ, &inherit, OPEN_EXISTING, 0, NULL);
        if (source == INVALID_HANDLE_VALUE) fatal("cannot read %s", input);
    }
    if (output) {
        if (!CreatePipe(&read_end, &write_end, &inherit, 0)) fatal("cannot create a pipe");
        SetHandleInformation(read_end, HANDLE_FLAG_INHERIT, 0);
    }
    STARTUPINFOA startup = {.cb = sizeof startup, .dwFlags = STARTF_USESTDHANDLES};
    startup.hStdInput = source;
    startup.hStdOutput = output ? write_end : GetStdHandle(STD_OUTPUT_HANDLE);
    startup.hStdError = output && merge_errors ? write_end : GetStdHandle(STD_ERROR_HANDLE);
    PROCESS_INFORMATION process;
    fflush(NULL);
    BOOL started = CreateProcessA(NULL, command_line(argv), NULL, NULL, TRUE, 0, NULL, NULL, &startup, &process);
    if (input) CloseHandle(source);
    if (output) CloseHandle(write_end);
    if (!started) {
        fprintf(stderr, "sven: error: '%s' is not installed\n", argv[0]);
        if (output) CloseHandle(read_end), *output = xalloc(1);
        return 127;
    }
    if (output) {
        size_t len = 0, cap = 4096;
        char *data = xalloc(cap);
        DWORD got;
        while (ReadFile(read_end, data + len, (DWORD)(cap - len - 1), &got, NULL) && got) {
            len += got;
            if (len + 1 == cap) data = xgrow(data, (int)(cap *= 2), 1);
        }
        data[len] = 0;
        CloseHandle(read_end);
        *output = data;
    }
    DWORD status = 1;
    WaitForSingleObject(process.hProcess, INFINITE);
    GetExitCodeProcess(process.hProcess, &status);
    CloseHandle(process.hThread);
    CloseHandle(process.hProcess);
    return (int)status;
}

_Noreturn void replace_process(const char *path, char *const argv[]) {
    (void)path;
    exit(run_tool(argv, NULL, NULL, false));
}
#else
int run_tool(char *const argv[], const char *input, char **output, bool merge_errors) {
    int pipes[2];
    if (output && pipe(pipes)) fatal("cannot create a pipe");
    fflush(NULL);
    pid_t pid = fork();
    if (pid < 0) fatal("cannot start %s", argv[0]);
    if (!pid) {
        if (input) {
            int fd = open(input, O_RDONLY);
            if (fd < 0 || dup2(fd, 0) < 0) _exit(126);
        }
        if (output) {
            dup2(pipes[1], 1);
            if (merge_errors) dup2(pipes[1], 2);
            close(pipes[0]);
            close(pipes[1]);
        }
        execvp(argv[0], argv);
        fprintf(stderr, "sven: error: '%s' is not installed\n", argv[0]);
        _exit(127);
    }
    if (output) {
        close(pipes[1]);
        size_t len = 0, cap = 4096;
        char *data = xalloc(cap);
        ssize_t got;
        while ((got = read(pipes[0], data + len, cap - len - 1)) > 0) {
            len += got;
            if (len + 1 == cap) data = realloc(data, cap *= 2);
        }
        data[len] = 0;
        close(pipes[0]);
        *output = data;
    }
    int status = 0;
    while (waitpid(pid, &status, 0) < 0 && errno == EINTR) {}
    return WIFEXITED(status) ? WEXITSTATUS(status) : -1;
}

_Noreturn void replace_process(const char *path, char *const argv[]) {
    fflush(NULL);
    execv(path, argv);
    fatal("cannot run %s", path);
}
#endif
