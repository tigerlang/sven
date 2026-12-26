#include <unistd.h>

#include "driver.h"
#include "platform.h"

static const char usage[] =
    "usage: sven <command> [options]\n"
    "\n"
    "  new <name> [--lib]                 create a package\n"
    "  build [--release] [--emit-llvm]    verify and compile the package\n"
    "  run [--release] [-- args]          build and run\n"
    "  verify [file.sven]                 check all proofs without compiling\n"
    "  compile <file.sven> [-o out] [--release] [--emit-llvm]\n"
    "  clean                              remove build outputs\n"
    "\n"
    "proofs:\n"
    "  --explain                          print the goal tree at asserts and branches\n"
    "  --emit-smt <file>                  write each goal as an SMT-LIB2 query\n"
    "\n"
    "dependencies:\n"
    "  install [user/repo[@tag]] [--allow fn,fn]\n"
    "  update [name] [--accept-new-signer]\n"
    "  remove <name>\n"
    "  tree                               show the dependency tree\n"
    "  audit [--offline]                  check integrity, tags, signatures and C access\n"
    "  package [--sign <ssh-key>]         create release files for a library\n"
    "\n"
    "  version, help\n";

typedef struct {
    const char *positional, *output, *allow, *sign, *smt;
    bool release, emit_llvm, explain, lib, offline, accept_new_signer;
    char **rest;
} Args;

static Args parse_args(int argc, char **argv) {
    Args args = {.rest = argv + argc};
    for (int i = 2; i < argc; i++) {
        const char *arg = argv[i];
        const char **value = !strcmp(arg, "-o")          ? &args.output
                             : !strcmp(arg, "--allow")   ? &args.allow
                             : !strcmp(arg, "--sign")    ? &args.sign
                             : !strcmp(arg, "--emit-smt") ? &args.smt
                                                          : NULL;
        if (value) {
            if (++i == argc) fatal("'%s' needs a value", arg);
            *value = argv[i];
        } else if (!strcmp(arg, "--")) {
            args.rest = argv + i + 1;
            break;
        } else if (!strcmp(arg, "--release")) args.release = true;
        else if (!strcmp(arg, "--emit-llvm")) args.emit_llvm = true;
        else if (!strcmp(arg, "--explain")) args.explain = true;
        else if (!strcmp(arg, "--lib")) args.lib = true;
        else if (!strcmp(arg, "--offline")) args.offline = true;
        else if (!strcmp(arg, "--accept-new-signer")) args.accept_new_signer = true;
        else if (arg[0] == '-' || args.positional) fatal("unexpected argument '%s'", arg);
        else args.positional = arg;
    }
    return args;
}

static void create_file_in(const char *dir, const char *name, const char *content) {
    if (!write_text(path_join(dir, name), content)) fatal("cannot write %s/%s", dir, name);
}

static void command_new(const char *name, bool lib) {
    if (!name || !valid_identifier(name) || !strcmp(name, "std"))
        fatal("a package name must be an identifier other than 'std'");
    if (file_exists(name)) fatal("'%s' already exists", name);
    char *src = path_join(name, "src");
    make_dirs(src);
    create_file_in(name, "sven.toml",
                   str_format("[package]\nname = \"%s\"\nversion = \"0.1.0\"\n\n[dependencies]\n", name));
    create_file_in(name, ".gitignore", "build/\ndist/\n.sven/\n");
    if (lib)
        create_file_in(src, "lib.sven",
                       str_format("namespace %s {\n    i64 twice(i64 value)\n"
                                  "        requires(value >= 0 && value <= 1000000)\n"
                                  "        ensures(result == value * 2)\n"
                                  "    {\n        return value * 2;\n    }\n}\n",
                                  name));
    else
        create_file_in(src, "main.sven", "void main() {\n    println(\"Hello from Sven\");\n}\n");
    printf("created %s\n", name);
}

static void command_clean(void) {
    Project *project = project_open(true);
    const char *outputs[] = {"build", ".sven/build", ".sven/tmp", "dist"};
    for (int i = 0; i < 4; i++) remove_tree(path_join(project->root, outputs[i]));
}

int main(int argc, char **argv) {
    if (argc < 2) {
        fputs(usage, stderr);
        return 2;
    }
    const char *command = argv[1];
    Args args = parse_args(argc, argv);
    BuildOptions options = {.release = args.release, .emit_llvm = args.emit_llvm, .explain = args.explain,
                            .smt = args.smt};
    if (!strcmp(command, "new")) command_new(args.positional, args.lib);
    else if (!strcmp(command, "build")) driver_build(options);
    else if (!strcmp(command, "run")) {
        char *binary = driver_build(options);
        if (!binary) fatal("a library cannot be run");
        int extra = 0;
        while (args.rest[extra]) extra++;
        char **child = xalloc(sizeof *child * (extra + 2));
        child[0] = binary;
        memcpy(child + 1, args.rest, sizeof *child * extra);
        replace_process(binary, child);
    } else if (!strcmp(command, "verify")) driver_verify(args.positional, options);
    else if (!strcmp(command, "compile")) {
        if (!args.positional) fatal("usage: sven compile <file.sven> [-o out]");
        driver_compile(args.positional, args.output, options);
    } else if (!strcmp(command, "clean")) command_clean();
    else if (!strcmp(command, "install")) command_install(args.positional, args.allow);
    else if (!strcmp(command, "update")) command_update(args.positional, args.accept_new_signer);
    else if (!strcmp(command, "remove")) {
        if (!args.positional) fatal("usage: sven remove <name>");
        command_remove(args.positional);
    } else if (!strcmp(command, "tree")) command_tree();
    else if (!strcmp(command, "audit")) return command_audit(args.offline);
    else if (!strcmp(command, "package")) command_package(args.sign);
    else if (!strcmp(command, "version") || !strcmp(command, "--version")) printf("sven %s\n", SVEN_VERSION);
    else if (!strcmp(command, "help") || !strcmp(command, "--help")) fputs(usage, stdout);
    else fatal("unknown command '%s'; see 'sven help'", command);
    return 0;
}
