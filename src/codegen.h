#ifndef SVEN_CODEGEN_H
#define SVEN_CODEGEN_H

#include "ast.h"

void codegen(Program *program, const char *object_path, const char *llvm_path, bool release);

#endif
