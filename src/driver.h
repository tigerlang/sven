#ifndef SVEN_DRIVER_H
#define SVEN_DRIVER_H

#include "package.h"

typedef struct {
    bool release, emit_llvm, explain;
    const char *smt;
} BuildOptions;

bool driver_check_package(Project *project, Package *package, bool own);
char *driver_build(BuildOptions options);
void driver_verify(const char *file, BuildOptions options);
void driver_compile(const char *file, const char *output, BuildOptions options);

#endif
