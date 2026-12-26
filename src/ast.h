#ifndef SVEN_AST_H
#define SVEN_AST_H

#include "lexer.h"

typedef struct Type Type;
typedef struct Expr Expr;
typedef struct Stmt Stmt;
typedef struct Var Var;
typedef struct Func Func;
typedef struct StructDecl StructDecl;
typedef struct EnumDecl EnumDecl;
typedef struct Variant Variant;
typedef struct Module Module;
typedef struct Decl Decl;

typedef enum {
    TY_VOID, TY_BOOL, TY_INT, TY_F64, TY_STR, TY_NULL, TY_STRUCT, TY_ENUM,
    TY_ARRAY, TY_SLICE, TY_PTR, TY_OWNSLICE, TY_REF, TY_RAW
} TypeKind;

typedef struct Refine {
    const char *name;
    Var *self;
    Expr *pred;
    struct Refine *next;
} Refine;

struct Type {
    TypeKind kind;
    Type *elem;
    uint64_t len;
    int bits;
    bool is_signed, nullable, is_const;
    StructDecl *sd;
    EnumDecl *ed;
    Refine *refine;
};

typedef struct {
    Loc loc;
    char *name;
    bool is_const, is_own, star, star_null, amp, amp_null;
    int ndims;
    Expr *dims[4];
    Vec args;
} TypeExpr;

struct Var {
    char *name;
    Type *type;
    TypeExpr *texpr;
    Expr *where;
    Loc loc;
    int id;
    bool by_ref, is_const;
    void *value;
    Expr *borrow;
    int lent_mut, lent_shared;
};

typedef enum {
    OP_ADD, OP_SUB, OP_MUL, OP_DIV, OP_REM, OP_WADD, OP_WSUB, OP_WMUL, OP_SHL, OP_SHR, OP_AND, OP_OR, OP_XOR,
    OP_EQ, OP_NE, OP_LT, OP_LE, OP_GT, OP_GE, OP_LAND, OP_LOR, OP_IMPLIES, OP_NEG, OP_NOT, OP_BNOT, OP_NONE
} Op;

typedef enum {
    EX_INT, EX_FLOAT, EX_BOOL, EX_STR, EX_NULL, EX_NAME, EX_VAR, EX_FIELD, EX_INDEX, EX_SLICE, EX_CALL,
    EX_METHOD, EX_BINARY, EX_UNARY, EX_DEREF, EX_ADDR, EX_CAST, EX_STRUCT_LIT, EX_ENUM_LIT, EX_ARRAY_LIT,
    EX_ARRAY_REPEAT, EX_NEW, EX_NEW_SLICE, EX_TERNARY, EX_IS, EX_OLD, EX_LEN, EX_TAKE, EX_PRINT,
    EX_FORALL, EX_EXISTS, EX_ACC, EX_PRED
} ExprKind;

struct Expr {
    ExprKind kind;
    Loc loc;
    Type *type;
    Op op;
    Expr *lhs, *rhs, *third;
    Vec args;
    Vec names;
    Vec targs;
    char *name;
    uint64_t int_value;
    double float_value;
    int str_len;
    Var *var;
    Func *func;
    Variant *variant;
    TypeExpr *texpr;
    int index;
    bool is_move, newline, is_char, checked;
};

typedef enum {
    ST_BLOCK, ST_DECL, ST_ASSIGN, ST_IF, ST_WHILE, ST_FOR, ST_MATCH, ST_RETURN, ST_BREAK, ST_CONTINUE,
    ST_DELETE, ST_ASSERT, ST_EXPR, ST_FOLD, ST_UNFOLD
} StmtKind;

typedef struct {
    Loc loc;
    Expr *pattern;
    Variant *variant;
    int64_t value;
    bool wildcard;
    Vec binds;
    Stmt *body;
} Arm;

struct Stmt {
    StmtKind kind;
    Loc loc;
    Expr *target, *expr, *upper;
    Op op;
    Vec body;
    Stmt *then_branch, *else_branch;
    Var *var;
    Vec invariants;
    Expr *decreases;
    Vec arms;
};

typedef struct {
    char *name;
    Loc loc;
    TypeExpr *texpr;
    Expr *where;
    Type *type;
} Field;

struct StructDecl {
    char *name;
    Loc loc;
    Vec fields;
    Vec invariants;
    Vec methods;
    Var *self;
    Type *type;
    int state;
    void *llvm;
    Decl *decl;
    const char *note;
};

struct Variant {
    char *name;
    Loc loc;
    Vec texprs;
    Vec types;
    Expr *value_expr;
    int64_t value;
    int index;
    EnumDecl *owner;
    void *llvm_payload;
};

struct EnumDecl {
    char *name;
    Loc loc;
    Vec variants;
    Type *type;
    int state;
    void *llvm;
    Decl *decl;
};

struct Func {
    char *name;
    char *full_name;
    Loc loc;
    Vec params;
    TypeExpr *ret_texpr;
    Type *ret;
    Vec preconds, postconds;
    Vec olds;
    Stmt *body;
    bool is_extern, is_static, const_method;
    StructDecl *owner;
    Var *result;
    int nvars;
    void *llvm;
    bool is_predicate, diverges;
    Expr *assertion, *decreases;
    Vec calls;
    int component;
    const char *note;
};

typedef enum { DECL_FUNC, DECL_STRUCT, DECL_ENUM, DECL_ALIAS, DECL_CONST } DeclKind;

struct Decl {
    DeclKind kind;
    char *name;
    char *full_name;
    char *ns;
    Loc loc;
    Module *module;
    bool is_private;
    void *node;
    TypeExpr *texpr;
    Expr *value;
    Expr *where;
    Type *type;
    int64_t const_value;
    int state;
    Vec generics, instances;
    Decl *origin;
    Type **type_args;
    int start, phase, depth;
    const char *note;
};

typedef struct {
    char *path;
    bool is_string, is_pub;
    Loc loc;
    Module *target;
} Import;

struct Module {
    Source source;
    char *lib;
    Vec imports;
    Vec usings;
    Vec decls;
    Vec granted;
    Token *tokens;
};

typedef struct {
    Vec modules;
    Vec decls;
    Vec funcs;
    Vec structs;
    Vec enums;
    int phase;
} Program;

void parse_module(Module *module);
Decl *parse_again(const Decl *decl);
bool check_program(Program *program);
bool type_is_linear(Type *type);
bool type_is_aggregate(Type *type);
bool type_is_scalar(Type *type);
char *type_name(Type *type);

#endif
