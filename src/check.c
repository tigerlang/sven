#include "ast.h"

#include <ctype.h>

typedef struct {
    Program *program;
    Module *module;
    const char *ns;
    Func *func;
    StructDecl *self_struct;
    Var *self_var;
    Vec scope;
    int next_id, loop_depth;
    bool spec, ensures, invariant;
    int quantified;
    Vec *raw_uses;
    Decl *inst;
} Ctx;

static Type *resolve_decl_type(Ctx *ctx, Decl *decl);
static Type *check_expr(Ctx *ctx, Expr *e, Type *expected);
static Type *check_int(Expr *e, Type *expected);
static void resolve_struct(Ctx *ctx, StructDecl *sd);
static Type *value_type(Ctx *ctx, TypeExpr *te, const char *where);
static Decl *instantiate(Ctx *ctx, Decl *generic, Type **args, Loc loc);

#define PRIM(name, ...) static Type name = {__VA_ARGS__}
PRIM(t_void, .kind = TY_VOID);
PRIM(t_bool, .kind = TY_BOOL);
PRIM(t_str, .kind = TY_STR);
PRIM(t_f64, .kind = TY_F64);
PRIM(t_null, .kind = TY_NULL);
PRIM(t_i8, .kind = TY_INT, .bits = 8, .is_signed = true);
PRIM(t_i16, .kind = TY_INT, .bits = 16, .is_signed = true);
PRIM(t_i32, .kind = TY_INT, .bits = 32, .is_signed = true);
PRIM(t_i64, .kind = TY_INT, .bits = 64, .is_signed = true);
PRIM(t_u8, .kind = TY_INT, .bits = 8);
PRIM(t_u16, .kind = TY_INT, .bits = 16);
PRIM(t_u32, .kind = TY_INT, .bits = 32);
PRIM(t_u64, .kind = TY_INT, .bits = 64);

static Type *new_type(TypeKind kind, Type *elem) {
    Type *type = xalloc(sizeof *type);
    type->kind = kind;
    type->elem = elem;
    return type;
}

static Type *unrefined(Type *type) {
    if (!type->refine) return type;
    Type *copy = xcopy(type, sizeof *type);
    copy->refine = NULL;
    return copy;
}

bool type_is_linear(Type *type) {
    if (type->kind == TY_PTR || type->kind == TY_OWNSLICE) return true;
    if (type->kind == TY_ARRAY) return type_is_linear(type->elem);
    if (type->kind != TY_STRUCT) return false;
    for (int i = 0; i < type->sd->fields.len; i++) {
        Field *field = type->sd->fields.items[i];
        if (field->type && type_is_linear(field->type)) return true;
    }
    return false;
}

bool type_is_aggregate(Type *type) {
    return type->kind == TY_STRUCT || type->kind == TY_ENUM || type->kind == TY_ARRAY;
}

bool type_is_scalar(Type *type) {
    return type->kind == TY_INT || type->kind == TY_BOOL || type->kind == TY_F64;
}

char *type_name(Type *type) {
    if (type->refine && type->refine->name) return str_format("%s", type->refine->name);
    switch (type->kind) {
    case TY_VOID: return "void";
    case TY_BOOL: return "bool";
    case TY_STR: return "str";
    case TY_F64: return "f64";
    case TY_NULL: return "null";
    case TY_INT: return str_format("%c%d", type->is_signed ? 'i' : 'u', type->bits);
    case TY_STRUCT: return type->sd->name;
    case TY_ENUM: return type->ed->name;
    case TY_ARRAY: return str_format("%s[%llu]", type_name(type->elem), (unsigned long long)type->len);
    case TY_SLICE: return str_format("%s%s[]", type->is_const ? "const " : "", type_name(type->elem));
    case TY_PTR: return str_format("own %s*%s", type_name(type->elem), type->nullable ? "?" : "");
    case TY_OWNSLICE: return str_format("own %s[]", type_name(type->elem));
    case TY_RAW: return str_format("%s*", type_name(type->elem));
    case TY_REF: return str_format("%s%s&?", type->is_const ? "const " : "", type_name(type->elem));
    }
    return "?";
}

static bool same_exact(Type *a, Type *b);

static bool same_type(Type *a, Type *b) {
    if (a->kind != b->kind) return false;
    switch (a->kind) {
    case TY_INT: return a->bits == b->bits && a->is_signed == b->is_signed;
    case TY_STRUCT: return a->sd == b->sd;
    case TY_ENUM: return a->ed == b->ed;
    case TY_ARRAY: return a->len == b->len && same_exact(a->elem, b->elem);
    case TY_PTR:
    case TY_OWNSLICE:
    case TY_SLICE:
    case TY_REF:
    case TY_RAW: return same_exact(a->elem, b->elem);
    default: return true;
    }
}

static bool same_exact(Type *a, Type *b) {
    return same_type(a, b) && a->refine == b->refine && (a->kind != TY_PTR || a->nullable == b->nullable);
}

static bool module_reaches(Module *from, Module *target, Vec *seen) {
    for (int i = 0; i < from->imports.len; i++) {
        Import *import = from->imports.items[i];
        if (!import->target) continue;
        if (import->target == target) return true;
        bool visited = false;
        for (int j = 0; j < seen->len; j++) visited |= seen->items[j] == import->target;
        if (visited) continue;
        vec_push(seen, import->target);
        Module view = *import->target;
        view.imports = (Vec){0};
        for (int j = 0; j < import->target->imports.len; j++) {
            Import *inner = import->target->imports.items[j];
            if (inner->is_pub) vec_push(&view.imports, inner);
        }
        if (module_reaches(&view, target, seen)) return true;
    }
    return false;
}

static bool visible(Ctx *ctx, Decl *decl) {
    if (decl->module == ctx->module) return true;
    Vec seen = {0};
    return !decl->is_private && module_reaches(ctx->module, decl->module, &seen);
}

static Decl *find_full(Ctx *ctx, const char *full, Decl **hidden) {
    for (int i = 0; i < ctx->program->decls.len; i++) {
        Decl *decl = ctx->program->decls.items[i];
        if (strcmp(decl->full_name, full)) continue;
        if (visible(ctx, decl)) return decl;
        *hidden = decl;
    }
    return NULL;
}

static Decl *lookup(Ctx *ctx, const char *name, Decl **hidden) {
    char *prefix = str_format("%s", ctx->ns);
    for (;;) {
        Decl *decl = find_full(ctx, prefix[0] ? str_format("%s::%s", prefix, name) : name, hidden);
        if (decl) return decl;
        if (!prefix[0]) break;
        char *cut = prefix, *next;
        while ((next = strstr(cut + 1, "::"))) cut = next;
        *cut = 0;
    }
    for (int i = 0; i < ctx->module->usings.len; i++) {
        Decl *decl = find_full(ctx, str_format("%s::%s", (char *)ctx->module->usings.items[i], name), hidden);
        if (decl) return decl;
    }
    return NULL;
}

static void unknown(Loc loc, const char *what, const char *name, Decl *hidden) {
    if (!hidden) diag_error(loc, "name", "unknown %s '%s'", what, name);
    else if (hidden->is_private) diag_error(loc, "name", "'%s' is private to %s", name, hidden->module->source.path);
    else diag_error(loc, "name", "'%s' is not imported; add an import for %s", name, hidden->module->source.path);
}

static bool split_path(const char *name, char **head, char **tail) {
    const char *cut = NULL;
    for (const char *p = name; (p = strstr(p, "::")); p += 2) cut = p;
    if (!cut) return false;
    *head = str_format("%.*s", (int)(cut - name), name);
    *tail = str_format("%s", cut + 2);
    return true;
}

static Variant *find_variant(EnumDecl *ed, const char *name) {
    for (int i = 0; i < ed->variants.len; i++) {
        Variant *variant = ed->variants.items[i];
        if (!strcmp(variant->name, name)) return variant;
    }
    return NULL;
}

static Func *find_method(StructDecl *sd, const char *name) {
    for (int i = 0; i < sd->methods.len; i++) {
        Func *method = sd->methods.items[i];
        if (!strcmp(method->name, name)) return method;
    }
    return NULL;
}

static int find_field(StructDecl *sd, const char *name) {
    for (int i = 0; i < sd->fields.len; i++)
        if (!strcmp(((Field *)sd->fields.items[i])->name, name)) return i;
    return -1;
}

static Variant *variant_by_path(Ctx *ctx, const char *name) {
    char *head, *tail;
    if (!split_path(name, &head, &tail)) return NULL;
    Decl *hidden = NULL, *decl = lookup(ctx, head, &hidden);
    if (!decl) return NULL;
    Type *type = resolve_decl_type(ctx, decl);
    return type && type->kind == TY_ENUM ? find_variant(type->ed, tail) : NULL;
}

static __int128 literal_value(Expr *e) {
    if (e->type && e->type->kind == TY_INT && e->type->is_signed) return (int64_t)e->int_value;
    return e->int_value;
}

static bool const_eval(Expr *e, __int128 *out) {
    __int128 a, b;
    if (e->kind == EX_INT) { *out = literal_value(e); return true; }
    if (e->kind == EX_BOOL) { *out = e->int_value; return true; }
    if (e->kind == EX_UNARY && const_eval(e->lhs, &a)) {
        *out = e->op == OP_NEG ? -a : e->op == OP_NOT ? !a : ~a;
        return true;
    }
    if (e->kind != EX_BINARY || !const_eval(e->lhs, &a) || !const_eval(e->rhs, &b)) return false;
    switch (e->op) {
    case OP_ADD: *out = a + b; return true;
    case OP_SUB: *out = a - b; return true;
    case OP_MUL: *out = a * b; return true;
    case OP_DIV: if (!b) return false; *out = a / b; return true;
    case OP_REM: if (!b) return false; *out = a % b; return true;
    case OP_SHL: if (b < 0 || b > 63) return false; *out = a << b; return true;
    case OP_SHR: if (b < 0 || b > 63) return false; *out = a >> b; return true;
    case OP_AND: *out = a & b; return true;
    case OP_OR: *out = a | b; return true;
    case OP_XOR: *out = a ^ b; return true;
    default: return false;
    }
}

static bool fits(__int128 value, Type *type) {
    __int128 one = 1;
    __int128 max = (one << (type->bits - type->is_signed)) - 1;
    __int128 min = type->is_signed ? -(one << (type->bits - 1)) : 0;
    return value >= min && value <= max;
}

static uint64_t array_length(Ctx *ctx, Expr *e) {
    __int128 value = 0;
    check_expr(ctx, e, &t_i64);
    if (!const_eval(e, &value) || value <= 0 || value > 1 << 24) {
        diag_error(e->loc, "type", "array length must be a constant between 1 and 16777216");
        return 1;
    }
    return (uint64_t)value;
}

static Type *primitive(const char *name) {
    static const struct {
        const char *name;
        Type *type;
    } table[] = {{"void", &t_void}, {"bool", &t_bool}, {"str", &t_str}, {"f64", &t_f64}, {"i8", &t_i8},
                 {"i16", &t_i16}, {"i32", &t_i32}, {"i64", &t_i64}, {"u8", &t_u8}, {"u16", &t_u16},
                 {"u32", &t_u32}, {"u64", &t_u64}};
    for (size_t i = 0; i < sizeof table / sizeof *table; i++)
        if (!strcmp(table[i].name, name)) return table[i].type;
    return NULL;
}

static Type *raw_pointer(Type *elem) {
    Type *type = new_type(TY_RAW, elem);
    type->nullable = true;
    return type;
}

static Type *bound_type(Ctx *ctx, const char *name) {
    for (int i = 0; ctx->inst && i < ctx->inst->generics.len; i++)
        if (!strcmp(ctx->inst->generics.items[i], name)) return ctx->inst->type_args[i];
    return NULL;
}

static Decl *explicit_instance(Ctx *ctx, Decl *generic, const Vec *targs, Loc loc) {
    if (targs->len != generic->generics.len) {
        diag_error(loc, "type", "'%s' takes %d type arguments, got %d", generic->name, generic->generics.len,
                   targs->len);
        return NULL;
    }
    Type **args = xalloc(sizeof *args * targs->len);
    for (int i = 0; i < targs->len; i++) args[i] = value_type(ctx, targs->items[i], "a type argument");
    return instantiate(ctx, generic, args, loc);
}

static Type *resolve_type(Ctx *ctx, TypeExpr *te) {
    Type *type = NULL;
    if (!te->args.len) {
        type = primitive(te->name);
        if (!type) type = bound_type(ctx, te->name);
    }
    if (!type) {
        Decl *hidden = NULL, *decl = lookup(ctx, te->name, &hidden);
        if (decl && decl->generics.len && (decl->kind == DECL_STRUCT || decl->kind == DECL_ENUM)) {
            bool current = !te->args.len && ctx->inst && ctx->inst->origin == decl;
            decl = current ? ctx->inst : explicit_instance(ctx, decl, &te->args, te->loc);
            if (!decl) return &t_i32;
        } else if (decl && te->args.len) {
            diag_error(te->loc, "type", "'%s' is not generic", te->name);
        }
        if (decl) type = resolve_decl_type(ctx, decl);
        if (!type) {
            unknown(te->loc, "type", te->name, hidden);
            return &t_i32;
        }
    }
    for (int i = te->ndims - 1; i >= 0; i--) {
        if (type_is_linear(type) || type->kind == TY_SLICE || type == &t_void) {
            diag_error(te->loc, "type", "arrays cannot hold '%s'", type_name(type));
            return &t_i32;
        }
        if (!te->dims[i]) {
            if (te->ndims != 1) diag_error(te->loc, "type", "slices of arrays are not allowed");
            type = new_type(TY_SLICE, type);
            type->is_const = te->is_const;
        } else {
            uint64_t len = array_length(ctx, te->dims[i]);
            type = new_type(TY_ARRAY, type);
            type->len = len;
        }
    }
    if (te->is_own) {
        if (te->star && type != &t_void) {
            type = new_type(TY_PTR, type);
            type->nullable = te->star_null;
        } else if (type->kind == TY_SLICE) {
            type = new_type(TY_OWNSLICE, type->elem);
        } else {
            diag_error(te->loc, "type", "'own' requires 'T*' or 'T[]'");
        }
    } else if (te->star) {
        if (type->kind != TY_STRUCT) {
            diag_error(te->loc, "type", "only structs can be used through '%s*'", te->name);
        } else {
            type = raw_pointer(type);
            TypeExpr *use = xcopy(te, sizeof *te);
            vec_push(ctx->raw_uses, use);
            vec_push(ctx->raw_uses, type);
        }
    }
    if (te->amp) {
        if (type->kind == TY_PTR || type->kind == TY_OWNSLICE || type->kind == TY_SLICE || type == &t_void)
            diag_error(te->loc, "type", "cannot take a reference to '%s'", type_name(type));
        else if (te->amp_null && type->kind == TY_RAW)
            diag_error(te->loc, "type", "'%s' is already nullable", type_name(type));
        else if (te->amp_null) {
            type = new_type(TY_REF, type);
            type->is_const = te->is_const;
            type->nullable = true;
        }
    }
    return type;
}

static Type *value_type(Ctx *ctx, TypeExpr *te, const char *where) {
    Type *type = resolve_type(ctx, te);
    if (te->amp || type->kind == TY_SLICE || type->kind == TY_REF)
        diag_error(te->loc, "type", "references and slices are only allowed as parameters, not as %s", where);
    if (type == &t_void) {
        diag_error(te->loc, "type", "'void' is not allowed as %s", where);
        return &t_i32;
    }
    return type;
}

static Var *make_var(const char *name, Type *type, Loc loc, int id) {
    Var *var = xalloc(sizeof *var);
    var->name = (char *)name;
    var->type = type;
    var->loc = loc;
    var->id = id;
    return var;
}

static void check_condition(Ctx *ctx, Expr *e) {
    Type *type = check_expr(ctx, e, &t_bool);
    if (type && type->kind != TY_BOOL) diag_error(e->loc, "type", "expected 'bool', found '%s'", type_name(type));
}

static void check_spec(Ctx *ctx, Expr *e) {
    bool saved = ctx->spec;
    ctx->spec = true;
    check_condition(ctx, e);
    ctx->spec = saved;
}

static Type *refined(Ctx *ctx, Type *base, const char *name, Expr *pred) {
    if (base->kind != TY_INT && base->kind != TY_BOOL && base->kind != TY_STR && base->kind != TY_STRUCT &&
        base->kind != TY_ENUM) {
        diag_error(pred->loc, "type", "'%s' cannot be refined", type_name(base));
        return base;
    }
    Refine *refine = xalloc(sizeof *refine);
    refine->name = name;
    refine->pred = pred;
    refine->self = make_var("self", base, pred->loc, 0);
    refine->next = base->refine;
    Ctx inner = {.program = ctx->program, .module = ctx->module, .ns = ctx->ns, .raw_uses = ctx->raw_uses,
                 .inst = ctx->inst};
    vec_push(&inner.scope, refine->self);
    check_spec(&inner, pred);
    Type *type = xcopy(base, sizeof *base);
    type->refine = refine;
    return type;
}

static Ctx decl_ctx(Ctx *ctx, Decl *decl) {
    return (Ctx){.program = ctx->program, .module = decl->module, .ns = decl->ns, .raw_uses = ctx->raw_uses,
                 .inst = decl->origin ? decl : NULL};
}

static Type *resolve_decl_type(Ctx *ctx, Decl *decl) {
    if (decl->kind == DECL_STRUCT) return ((StructDecl *)decl->node)->type;
    if (decl->kind == DECL_ENUM) return ((EnumDecl *)decl->node)->type;
    if (decl->kind != DECL_ALIAS) return NULL;
    if (decl->state == 2) return decl->type;
    if (decl->state == 1) {
        diag_error(decl->loc, "type", "type alias '%s' is recursive", decl->name);
        return &t_i32;
    }
    decl->state = 1;
    Ctx inner = decl_ctx(ctx, decl);
    Type *type = value_type(&inner, decl->texpr, "a type alias");
    if (decl->where) type = refined(&inner, type, decl->name, decl->where);
    decl->type = type;
    decl->state = 2;
    return type;
}

static void resolve_const(Ctx *ctx, Decl *decl) {
    if (decl->state == 2) return;
    if (decl->state == 1) {
        diag_error(decl->loc, "type", "constant '%s' is recursive", decl->name);
        decl->type = &t_i32;
        return;
    }
    decl->state = 1;
    Ctx inner = decl_ctx(ctx, decl);
    Type *type = value_type(&inner, decl->texpr, "a constant");
    __int128 value = 0;
    check_expr(&inner, decl->value, type);
    if (type->kind != TY_INT && type->kind != TY_BOOL)
        diag_error(decl->loc, "type", "constants must be integers or booleans");
    else if (!const_eval(decl->value, &value))
        diag_error(decl->loc, "type", "'%s' is not a constant expression", decl->name);
    else if (type->kind == TY_INT && !fits(value, type))
        diag_error(decl->loc, "type", "constant '%s' does not fit in %s", decl->name, type_name(type));
    else if (type->refine)
        diag_error(decl->loc, "type", "constants cannot have refined types");
    decl->const_value = (int64_t)value;
    decl->type = type;
    decl->state = 2;
}

static bool is_place(Expr *e) {
    switch (e->kind) {
    case EX_VAR: return true;
    case EX_FIELD:
    case EX_INDEX:
    case EX_DEREF: return is_place(e->lhs);
    default: return false;
    }
}

static bool is_mutable(Expr *e) {
    switch (e->kind) {
    case EX_VAR: return !e->var->is_const;
    case EX_FIELD: return is_mutable(e->lhs);
    case EX_INDEX:
        if (e->lhs->type->kind == TY_SLICE) return !e->lhs->type->is_const;
        return e->lhs->type->kind != TY_STR && is_mutable(e->lhs);
    case EX_DEREF:
        if (e->lhs->type->kind == TY_REF) return !e->lhs->type->is_const;
        return is_mutable(e->lhs);
    default: return false;
    }
}

static Var *place_root(Expr *e) {
    while (e->kind == EX_FIELD || e->kind == EX_INDEX || e->kind == EX_DEREF || e->kind == EX_SLICE ||
           e->kind == EX_ADDR) {
        if (e->kind == EX_DEREF && e->lhs->type && e->lhs->type->kind == TY_RAW) return NULL;
        e = e->lhs;
    }
    return e->kind == EX_VAR ? e->var : NULL;
}

static bool through_raw(const Expr *e) {
    for (; e->kind == EX_FIELD || e->kind == EX_INDEX || e->kind == EX_DEREF || e->kind == EX_SLICE; e = e->lhs)
        if (e->kind == EX_DEREF && e->lhs->type && e->lhs->type->kind == TY_RAW) return true;
    return false;
}

static void require_unborrowed(Expr *e) {
    Var *root = place_root(e);
    if (root && (root->lent_mut || root->lent_shared))
        diag_error(e->loc, "ownership", "'%s' cannot be changed while it is borrowed", root->name);
}

static void require_referable(Expr *e) {
    if (through_raw(e)) diag_error(e->loc, "ownership", "cannot take a reference into a '*' cell; copy the value");
}

static void mark_move(Ctx *ctx, Expr *e) {
    if (ctx->spec || !e->type || !type_is_linear(e->type)) return;
    if (e->kind == EX_TERNARY)
        diag_error(e->loc, "ownership", "cannot move an owned value through '?:'; use 'if'");
    if (!is_place(e)) return;
    if (e->kind == EX_DEREF)
        diag_error(e->loc, "ownership", "cannot move out through a pointer; move individual fields");
    else if (!is_mutable(e))
        diag_error(e->loc, "ownership", "cannot move out of a const value");
    require_unborrowed(e);
    e->is_move = true;
}

static void wrap(Expr *e, ExprKind kind, Type *type) {
    Expr *inner = xcopy(e, sizeof *e);
    *e = (Expr){.kind = kind, .loc = inner->loc, .op = OP_NONE, .lhs = inner, .type = type};
}

static void auto_deref(Expr *e) {
    if (!e->type || (e->type->kind != TY_PTR && e->type->kind != TY_REF && e->type->kind != TY_RAW)) return;
    if (!is_place(e)) diag_error(e->loc, "ownership", "cannot access a temporary pointer; store it first");
    wrap(e, EX_DEREF, e->type->elem);
}

static void coerce(Ctx *ctx, Expr *e, Type *target) {
    Type *type = check_expr(ctx, e, target);
    if (!type || !target) return;
    if (e->kind == EX_NULL) {
        if (!target->nullable) diag_error(e->loc, "type", "'null' is not a value of '%s'", type_name(target));
        return;
    }
    if (target->kind == TY_PTR && type->kind == TY_PTR && same_exact(target->elem, type->elem)) return;
    if (!same_type(target, type))
        diag_error(e->loc, "type", "expected '%s', found '%s'", type_name(target), type_name(type));
}

static bool is_untyped(Expr *e) {
    if (e->kind == EX_INT) return !e->is_char && !e->type;
    if (e->kind == EX_UNARY) return e->op != OP_NOT && is_untyped(e->lhs);
    if (e->kind == EX_BINARY && (e->op <= OP_XOR)) return is_untyped(e->lhs) && is_untyped(e->rhs);
    return false;
}

static void check_slice_base(Ctx *ctx, Expr *e, Expr **base_out) {
    Expr *base = e->lhs;
    if (check_expr(ctx, base, NULL)) auto_deref(base);
    if (e->rhs) check_expr(ctx, e->rhs, &t_i64);
    if (e->third) check_expr(ctx, e->third, &t_i64);
    Expr *bounds[] = {e->rhs, e->third};
    for (int i = 0; i < 2; i++)
        if (bounds[i] && bounds[i]->type && bounds[i]->type->kind != TY_INT)
            diag_error(bounds[i]->loc, "type", "slice bounds must be integers");
    *base_out = base;
}

static void check_argument(Ctx *ctx, Expr *arg, Var *param) {
    Type *want = param->type;
    bool writable = !param->is_const;
    if (param->by_ref) {
        if (!check_expr(ctx, arg, want)) return;
        if (arg->type->kind == TY_PTR || arg->type->kind == TY_REF) auto_deref(arg);
        if (writable ? !same_exact(unrefined(want), unrefined(arg->type)) || want->refine != arg->type->refine
                     : !same_type(want, arg->type))
            diag_error(arg->loc, "type", "expected '%s&', found '%s'", type_name(want), type_name(arg->type));
        else if (writable && (!is_place(arg) || !is_mutable(arg)))
            diag_error(arg->loc, "type", "'%s' is a mutable reference and needs a mutable variable", param->name);
        if (writable) require_unborrowed(arg);
        require_referable(arg);
    } else if (want->kind == TY_REF) {
        if (arg->kind == EX_NULL) {
            arg->type = want;
            return;
        }
        if (!check_expr(ctx, arg, NULL)) return;
        bool pointer = arg->type->kind == TY_PTR || arg->type->kind == TY_REF;
        Type *elem = pointer ? arg->type->elem : arg->type;
        bool weakens = !want->elem->refine || want->elem->refine == elem->refine;
        if (writable ? !same_exact(want->elem, elem) : !same_type(want->elem, elem) || !weakens) {
            diag_error(arg->loc, "type", "expected '%s', found '%s'", type_name(want), type_name(arg->type));
            return;
        }
        if (!is_place(arg)) diag_error(arg->loc, "type", "a reference needs a variable");
        if (writable) {
            bool ok = pointer && arg->type->kind == TY_REF ? !arg->type->is_const : is_mutable(arg);
            if (!ok) diag_error(arg->loc, "type", "cannot pass a const value as a mutable reference");
        }
        require_referable(arg);
        if (writable) require_unborrowed(arg);
        if (!pointer) wrap(arg, EX_ADDR, want);
    } else if (want->kind == TY_SLICE) {
        Expr *base;
        if (arg->kind == EX_SLICE) {
            check_slice_base(ctx, arg, &base);
        } else {
            if (!check_expr(ctx, arg, NULL)) return;
            auto_deref(arg);
            wrap(arg, EX_SLICE, NULL);
            base = arg->lhs;
        }
        Type *from = base->type;
        if (!from) return;
        require_referable(base);
        if (writable) require_unborrowed(base);
        bool text = from->kind == TY_STR && want->elem->kind == TY_INT && want->elem->bits == 8 &&
                    !want->elem->is_signed;
        bool sequence = from->kind == TY_ARRAY || from->kind == TY_SLICE || from->kind == TY_OWNSLICE;
        bool match = (text && !want->elem->refine) || (sequence && (writable ? same_exact(want->elem, from->elem)
                                                    : same_type(want->elem, from->elem) &&
                                                          (!want->elem->refine || want->elem->refine == from->elem->refine)));
        arg->type = want;
        if (!match) {
            diag_error(arg->loc, "type", "expected '%s', found '%s'", type_name(want), type_name(from));
        } else if (writable) {
            bool ok = from->kind == TY_SLICE ? !from->is_const : from->kind != TY_STR && is_mutable(base);
            if (!ok) diag_error(arg->loc, "type", "cannot pass a const value as a mutable slice");
        }
    } else {
        coerce(ctx, arg, want);
        mark_move(ctx, arg);
    }
}

static Type *finish_call(Ctx *ctx, Expr *e, Func *func) {
    e->kind = EX_CALL;
    e->func = func;
    if (ctx->spec) diag_error(e->loc, "type", "function calls are not allowed in specifications");
    if (func->is_predicate) {
        diag_error(e->loc, "type", "predicate '%s' can only be used in contracts, invariants and 'fold'", func->name);
        return &t_bool;
    }
    if (ctx->func) vec_push(&ctx->func->calls, func);
    if (e->args.len != func->params.len) {
        int hidden = func->owner && !func->is_static;
        diag_error(e->loc, "type", "'%s' expects %d arguments, got %d", func->name, func->params.len - hidden,
                   e->args.len - hidden);
        return func->ret;
    }
    for (int i = 0; i < e->args.len; i++) check_argument(ctx, e->args.items[i], func->params.items[i]);
    return func->ret;
}

static Expr *var_ref(Var *var, Loc loc) {
    Expr *e = xalloc(sizeof *e);
    e->kind = EX_VAR;
    e->op = OP_NONE;
    e->loc = loc;
    e->var = var;
    e->type = var->type;
    return e;
}

static Type *enum_literal(Ctx *ctx, Expr *e, Variant *variant) {
    e->kind = EX_ENUM_LIT;
    e->variant = variant;
    if (e->args.len != variant->types.len) {
        diag_error(e->loc, "type", "variant '%s' takes %d values, got %d", variant->name, variant->types.len,
                   e->args.len);
    } else {
        for (int i = 0; i < e->args.len; i++) coerce(ctx, e->args.items[i], variant->types.items[i]);
    }
    return variant->owner->type;
}

static Type *check_builtin(Ctx *ctx, Expr *e) {
    if (ctx->spec) diag_error(e->loc, "type", "'%s' is not allowed in specifications", e->name);
    if (!strcmp(e->name, "take")) {
        e->kind = EX_TAKE;
        if (e->args.len != 1) {
            diag_error(e->loc, "type", "'take' expects one argument");
            return NULL;
        }
        Expr *place = e->args.items[0];
        Type *type = check_expr(ctx, place, NULL);
        if (!type) return NULL;
        if (type->kind != TY_PTR || !type->nullable || !is_place(place) || !is_mutable(place))
            diag_error(e->loc, "ownership", "'take' needs a mutable 'own T*?' variable or field");
        require_unborrowed(place);
        return type;
    }
    e->newline = !strcmp(e->name, "println");
    e->kind = EX_PRINT;
    for (int i = 0; i < e->args.len; i++) {
        Type *type = check_expr(ctx, e->args.items[i], NULL);
        if (type && !type_is_scalar(type) && type->kind != TY_STR)
            diag_error(((Expr *)e->args.items[i])->loc, "type", "cannot print '%s'", type_name(type));
    }
    return &t_void;
}

static bool is_generic_param(const Decl *generic, const char *name, int *index) {
    for (int i = 0; i < generic->generics.len; i++) {
        if (strcmp(generic->generics.items[i], name)) continue;
        *index = i;
        return true;
    }
    return false;
}

static bool mentions_generic(const Decl *generic, const TypeExpr *te) {
    int index;
    if (!te->args.len && is_generic_param(generic, te->name, &index)) return true;
    for (int i = 0; i < te->args.len; i++)
        if (mentions_generic(generic, te->args.items[i])) return true;
    return false;
}

static const char *last_segment(const char *name) {
    char *head, *tail;
    return split_path(name, &head, &tail) ? tail : name;
}

static Decl *instance_of(const Type *type) {
    if (!type) return NULL;
    if (type->kind == TY_STRUCT) return type->sd->decl;
    return type->kind == TY_ENUM ? type->ed->decl : NULL;
}

static void unify(const Decl *generic, const TypeExpr *te, Type *type, Type **bound, bool keep) {
    if (!type) return;
    if ((type->kind == TY_PTR || type->kind == TY_REF) && !te->star && (te->amp || (te->ndims && !te->is_own)))
        type = type->elem;
    for (int i = 0; i < te->ndims; i++) {
        if (type->kind == TY_STR) type = &t_u8;
        else if (type->kind == TY_ARRAY || type->kind == TY_SLICE || type->kind == TY_OWNSLICE) type = type->elem;
        else return;
    }
    if (te->star) {
        if (type->kind != TY_PTR && type->kind != TY_RAW && type->kind != TY_REF) return;
        type = type->elem;
    }
    int index;
    if (!te->args.len && is_generic_param(generic, te->name, &index)) {
        Type *old = bound[index];
        if (!old || (!keep && type->kind == TY_PTR && type->nullable)) bound[index] = type;
        else if (!keep && !same_exact(old, type) && same_type(old, type)) bound[index] = unrefined(old);
        return;
    }
    Decl *decl = instance_of(type);
    if (!decl || !decl->origin || strcmp(decl->origin->name, last_segment(te->name))) return;
    for (int i = 0; i < te->args.len && i < decl->origin->generics.len; i++)
        unify(generic, te->args.items[i], decl->type_args[i], bound, keep);
}

static Decl *specialize(Ctx *ctx, Decl *generic, const Vec *targs, Type *expected, const TypeExpr *result,
                        TypeExpr **patterns, Expr **args, int count, Loc loc) {
    if (targs->len) return explicit_instance(ctx, generic, targs, loc);
    Decl *wanted = instance_of(expected);
    if (wanted && wanted->origin == generic && (!result || !strcmp(last_segment(result->name), generic->name)))
        return wanted;
    Type **bound = xalloc(sizeof *bound * generic->generics.len);
    for (int i = 0; i < count; i++) {
        if (!mentions_generic(generic, patterns[i]) || is_untyped(args[i]) || args[i]->kind == EX_NULL) continue;
        Type *type;
        if (args[i]->kind == EX_SLICE) {
            Expr *base;
            check_slice_base(ctx, args[i], &base);
            if (!base->type) return NULL;
            Type *from = base->type;
            if (from->kind == TY_STR) from = &t_u8;
            else if (from->kind == TY_ARRAY || from->kind == TY_SLICE || from->kind == TY_OWNSLICE) from = from->elem;
            else continue;
            type = new_type(TY_SLICE, from);
        } else {
            type = check_expr(ctx, args[i], NULL);
            args[i]->checked = true;
        }
        if (!type) return NULL;
        unify(generic, patterns[i], type, bound, false);
    }
    if (result && expected) unify(generic, result, expected, bound, true);
    for (int i = 0; i < count; i++)
        if (is_untyped(args[i]))
            unify(generic, patterns[i], args[i]->kind == EX_INT ? check_int(args[i], NULL) : &t_i32, bound, true);
    for (int i = 0; i < generic->generics.len; i++) {
        if (bound[i]) continue;
        diag_error(loc, "type", "cannot infer type argument '%s' of '%s'; write it as '%s<...>'",
                   (char *)generic->generics.items[i], generic->name, generic->name);
        return NULL;
    }
    return instantiate(ctx, generic, bound, loc);
}

static Decl *specialize_call(Ctx *ctx, Decl *generic, Func *pattern, Expr *e, Type *expected) {
    int count = pattern->params.len;
    if (!e->targs.len && e->args.len != count) {
        diag_error(e->loc, "type", "'%s' expects %d arguments, got %d", pattern->name, count, e->args.len);
        return NULL;
    }
    if (e->args.len < count) count = e->args.len;
    TypeExpr **patterns = xalloc(sizeof *patterns * (count + 1));
    for (int i = 0; i < count; i++) patterns[i] = ((Var *)pattern->params.items[i])->texpr;
    return specialize(ctx, generic, &e->targs, expected, pattern->ret_texpr, patterns, (Expr **)e->args.items, count,
                      e->loc);
}

static bool variant_literal(Ctx *ctx, Expr *e, Type *expected, Type **out) {
    char *head, *tail;
    if (!split_path(e->name, &head, &tail)) return false;
    Decl *hidden = NULL, *decl = lookup(ctx, head, &hidden);
    if (!decl || decl->kind == DECL_STRUCT || decl->kind == DECL_FUNC || decl->kind == DECL_CONST) return false;
    *out = NULL;
    if (decl->kind == DECL_ENUM && decl->generics.len) {
        Variant *pattern = find_variant(decl->node, tail);
        if (!pattern) return false;
        if (!e->targs.len && e->args.len != pattern->texprs.len) {
            diag_error(e->loc, "type", "variant '%s' takes %d values, got %d", pattern->name, pattern->texprs.len,
                       e->args.len);
            return true;
        }
        int count = e->args.len < pattern->texprs.len ? e->args.len : pattern->texprs.len;
        decl = specialize(ctx, decl, &e->targs, expected, NULL, (TypeExpr **)pattern->texprs.items,
                          (Expr **)e->args.items, count, e->loc);
        if (!decl) return true;
    } else if (e->targs.len) {
        diag_error(e->loc, "type", "'%s' is not generic", head);
    }
    Type *type = resolve_decl_type(ctx, decl);
    Variant *variant = type && type->kind == TY_ENUM ? find_variant(type->ed, tail) : NULL;
    if (!variant) return false;
    *out = enum_literal(ctx, e, variant);
    return true;
}

static Type *check_call(Ctx *ctx, Expr *e, Type *expected) {
    if (!strcmp(e->name, "print") || !strcmp(e->name, "println") || !strcmp(e->name, "take"))
        return check_builtin(ctx, e);
    Type *literal;
    if (variant_literal(ctx, e, expected, &literal)) return literal;
    char *head, *tail;
    if (split_path(e->name, &head, &tail)) {
        Decl *hidden = NULL, *decl = lookup(ctx, head, &hidden);
        if (decl && decl->kind == DECL_ALIAS) {
            Type *type = resolve_decl_type(ctx, decl);
            if (type && type->kind == TY_STRUCT) decl = type->sd->decl;
        }
        if (decl && decl->kind == DECL_STRUCT) {
            Func *method = find_method(decl->node, tail);
            if (method && method->is_static) {
                if (decl->generics.len && !decl->origin) {
                    decl = specialize_call(ctx, decl, method, e, expected);
                    if (!decl) return NULL;
                    method = find_method(decl->node, tail);
                } else if (e->targs.len) {
                    diag_error(e->loc, "type", "'%s' is not generic", head);
                }
                return finish_call(ctx, e, method);
            }
        }
    } else if (ctx->func && ctx->func->owner) {
        Func *method = find_method(ctx->func->owner, e->name);
        if (method) {
            if (!method->is_static) {
                if (ctx->func->is_static) diag_error(e->loc, "type", "'%s' needs an object", e->name);
                else {
                    Vec args = {0};
                    vec_push(&args, var_ref(ctx->func->params.items[0], e->loc));
                    for (int i = 0; i < e->args.len; i++) vec_push(&args, e->args.items[i]);
                    e->args = args;
                }
            }
            return finish_call(ctx, e, method);
        }
    }
    Decl *hidden = NULL, *decl = lookup(ctx, e->name, &hidden);
    if (!decl || decl->kind != DECL_FUNC) {
        unknown(e->loc, "function", e->name, hidden);
        return NULL;
    }
    if (decl->generics.len) {
        decl = specialize_call(ctx, decl, decl->node, e, expected);
        if (!decl) return NULL;
    } else if (e->targs.len) {
        diag_error(e->loc, "type", "'%s' is not generic", e->name);
    }
    return finish_call(ctx, e, decl->node);
}

static Type *check_field(Ctx *ctx, Expr *e) {
    Type *base = check_expr(ctx, e->lhs, NULL);
    if (!base) return NULL;
    auto_deref(e->lhs);
    base = e->lhs->type;
    if (!strcmp(e->name, "len") &&
        (base->kind == TY_ARRAY || base->kind == TY_SLICE || base->kind == TY_OWNSLICE || base->kind == TY_STR)) {
        e->kind = EX_LEN;
        return &t_i64;
    }
    if (base->kind == TY_STRUCT) {
        e->index = find_field(base->sd, e->name);
        if (e->index >= 0) return ((Field *)base->sd->fields.items[e->index])->type;
    }
    diag_error(e->loc, "type", "'%s' has no field '%s'", type_name(base), e->name);
    return NULL;
}

static Type *self_field(Ctx *ctx, Expr *e, int index) {
    e->kind = EX_FIELD;
    e->lhs = var_ref(ctx->self_var, e->loc);
    e->index = index;
    return ((Field *)ctx->self_struct->fields.items[index])->type;
}

static Type *check_name(Ctx *ctx, Expr *e, Type *expected) {
    for (int i = ctx->scope.len - 1; i >= 0; i--) {
        Var *var = ctx->scope.items[i];
        if (strcmp(var->name, e->name)) continue;
        e->kind = EX_VAR;
        e->var = var;
        return var->type;
    }
    if (ctx->ensures && !strcmp(e->name, "result") && ctx->func->result) {
        e->kind = EX_VAR;
        e->var = ctx->func->result;
        return e->var->type;
    }
    if (ctx->self_struct) {
        int index = find_field(ctx->self_struct, e->name);
        if (index >= 0) return self_field(ctx, e, index);
    }
    Type *literal;
    if (variant_literal(ctx, e, expected, &literal)) return literal;
    Decl *hidden = NULL, *decl = lookup(ctx, e->name, &hidden);
    if (decl && decl->kind == DECL_CONST) {
        resolve_const(ctx, decl);
        e->kind = decl->type->kind == TY_BOOL ? EX_BOOL : EX_INT;
        e->int_value = (uint64_t)decl->const_value;
        return decl->type;
    }
    unknown(e->loc, "identifier", e->name, hidden);
    return NULL;
}

static Type *check_int(Expr *e, Type *expected) {
    if (e->is_char) return &t_u8;
    if (e->type) return e->type;
    if (expected && expected->kind == TY_INT) {
        if (!fits((__int128)e->int_value, expected))
            diag_error(e->loc, "type", "literal does not fit in %s", type_name(expected));
        return unrefined(expected);
    }
    return e->int_value <= INT32_MAX ? &t_i32 : e->int_value <= INT64_MAX ? &t_i64 : &t_u64;
}

static Type *check_binary(Ctx *ctx, Expr *e, Type *expected) {
    Expr *lhs = e->lhs, *rhs = e->rhs;
    if (e->op == OP_LAND || e->op == OP_LOR || e->op == OP_IMPLIES) {
        if (e->op == OP_IMPLIES && !ctx->spec)
            diag_error(e->loc, "type", "'==>' is only allowed in specifications");
        check_condition(ctx, lhs);
        check_condition(ctx, rhs);
        return &t_bool;
    }
    bool comparison = e->op >= OP_EQ && e->op <= OP_GE;
    bool shift = e->op == OP_SHL || e->op == OP_SHR;
    Type *hint = comparison ? NULL : expected;
    if (lhs->kind == EX_NULL || rhs->kind == EX_NULL) {
        Expr *other = lhs->kind == EX_NULL ? rhs : lhs, *null = other == lhs ? rhs : lhs;
        Type *type = check_expr(ctx, other, NULL);
        null->type = &t_null;
        if (e->op != OP_EQ && e->op != OP_NE) diag_error(e->loc, "type", "'null' supports only '==' and '!='");
        else if (type && type->kind != TY_PTR && type->kind != TY_REF && type->kind != TY_RAW && type != &t_null)
            diag_error(e->loc, "type", "'%s' cannot be null", type_name(type));
        return &t_bool;
    }
    Type *left, *right;
    if (!shift && is_untyped(lhs) && !is_untyped(rhs)) {
        right = check_expr(ctx, rhs, hint);
        left = check_expr(ctx, lhs, right);
    } else {
        left = check_expr(ctx, lhs, hint);
        right = check_expr(ctx, rhs, shift ? NULL : left);
    }
    if (!left || !right) return NULL;
    bool ok;
    if (shift) ok = left->kind == TY_INT && right->kind == TY_INT;
    else if (!same_type(left, right)) ok = false;
    else if (e->op == OP_EQ || e->op == OP_NE) {
        ok = type_is_scalar(left) || left->kind == TY_RAW;
        if (left->kind == TY_ENUM) {
            ok = true;
            for (int i = 0; i < left->ed->variants.len; i++)
                ok &= ((Variant *)left->ed->variants.items[i])->types.len == 0;
        }
    } else if (e->op >= OP_LT && e->op <= OP_GE) ok = left->kind == TY_INT || left->kind == TY_F64;
    else if (e->op == OP_ADD || e->op == OP_SUB || e->op == OP_MUL || e->op == OP_DIV)
        ok = left->kind == TY_INT || left->kind == TY_F64;
    else ok = left->kind == TY_INT;
    if (!ok) {
        diag_error(e->loc, "type", "invalid operands '%s' and '%s'", type_name(left), type_name(right));
        return comparison ? &t_bool : NULL;
    }
    return comparison ? &t_bool : unrefined(left);
}

static Type *check_struct_literal(Ctx *ctx, Expr *e, Type *expected) {
    Type *type = e->targs.len ? NULL : bound_type(ctx, e->name);
    Decl *hidden = NULL, *decl = type ? NULL : lookup(ctx, e->name, &hidden);
    bool generic = decl && decl->kind == DECL_STRUCT && decl->generics.len;
    if (decl && !generic) type = resolve_decl_type(ctx, decl);
    if (!generic && (!type || type->kind != TY_STRUCT)) {
        unknown(e->loc, "struct", e->name, hidden);
        return NULL;
    }
    StructDecl *sd = generic ? decl->node : type->sd;
    Expr **ordered = xalloc(sizeof *ordered * (sd->fields.len + 1));
    for (int i = 0; i < e->args.len; i++) {
        char *name = e->names.items[i];
        int index = name ? find_field(sd, name) : i;
        if (index < 0 || index >= sd->fields.len || ordered[index]) {
            diag_error(((Expr *)e->args.items[i])->loc, "type", "invalid initializer for '%s'", sd->name);
            return type;
        }
        ordered[index] = e->args.items[i];
    }
    for (int i = 0; i < sd->fields.len; i++) {
        if (ordered[i]) continue;
        diag_error(e->loc, "type", "missing field '%s' in '%s'", ((Field *)sd->fields.items[i])->name, sd->name);
        return type;
    }
    if (generic) {
        TypeExpr **patterns = xalloc(sizeof *patterns * (sd->fields.len + 1));
        for (int i = 0; i < sd->fields.len; i++) patterns[i] = ((Field *)sd->fields.items[i])->texpr;
        decl = specialize(ctx, decl, &e->targs, expected, NULL, patterns, ordered, sd->fields.len, e->loc);
        if (!decl) return NULL;
        sd = decl->node;
        type = sd->type;
    } else if (e->targs.len) {
        diag_error(e->loc, "type", "'%s' is not generic", e->name);
    }
    Vec args = {0};
    for (int i = 0; i < sd->fields.len; i++) {
        coerce(ctx, ordered[i], ((Field *)sd->fields.items[i])->type);
        mark_move(ctx, ordered[i]);
        vec_push(&args, ordered[i]);
    }
    e->args = args;
    e->targs = (Vec){0};
    return type;
}

static Type *check_array(Ctx *ctx, Expr *e, Type *expected) {
    Type *elem = expected && expected->kind == TY_ARRAY ? expected->elem : NULL;
    uint64_t len = e->args.len;
    if (e->kind == EX_ARRAY_REPEAT) {
        if (!elem) elem = check_expr(ctx, e->lhs, NULL);
        else coerce(ctx, e->lhs, elem);
        len = array_length(ctx, e->rhs);
    } else {
        for (int i = 0; i < e->args.len; i++) {
            if (!elem) elem = check_expr(ctx, e->args.items[i], NULL);
            else coerce(ctx, e->args.items[i], elem);
        }
    }
    if (!elem || !len || type_is_linear(elem)) {
        diag_error(e->loc, "type", "invalid array literal");
        return NULL;
    }
    Type *type = new_type(TY_ARRAY, elem);
    type->len = len;
    if (expected && expected->kind == TY_ARRAY && expected->len != len)
        diag_error(e->loc, "type", "expected %llu elements, got %llu", (unsigned long long)expected->len,
                   (unsigned long long)len);
    return type;
}

static Var *declare(Ctx *ctx, Var *var);

static Type *infer(Ctx *ctx, Expr *e, Type *expected) {
    switch (e->kind) {
    case EX_INT: return check_int(e, expected);
    case EX_FLOAT: return &t_f64;
    case EX_BOOL: return e->type ? e->type : &t_bool;
    case EX_STR: return &t_str;
    case EX_NULL:
        if (expected && expected->nullable) return expected;
        diag_error(e->loc, "type", "'null' needs a nullable pointer type");
        return NULL;
    case EX_NAME: return check_name(ctx, e, expected);
    case EX_VAR: return e->var->type;
    case EX_CALL: return check_call(ctx, e, expected);
    case EX_METHOD: {
        if (!check_expr(ctx, e->lhs, NULL)) return NULL;
        auto_deref(e->lhs);
        Type *base = e->lhs->type;
        Func *method = base->kind == TY_STRUCT ? find_method(base->sd, e->name) : NULL;
        if (!method || method->is_static) {
            diag_error(e->loc, "type", "'%s' has no method '%s'", type_name(base), e->name);
            return NULL;
        }
        Vec args = {0};
        vec_push(&args, e->lhs);
        for (int i = 0; i < e->args.len; i++) vec_push(&args, e->args.items[i]);
        e->args = args;
        return finish_call(ctx, e, method);
    }
    case EX_FIELD:
        if (e->lhs->kind == EX_VAR && e->type) return e->type;
        return check_field(ctx, e);
    case EX_INDEX: {
        Type *base = check_expr(ctx, e->lhs, NULL);
        Type *index = check_expr(ctx, e->rhs, &t_i64);
        if (!base || !index) return NULL;
        auto_deref(e->lhs);
        base = e->lhs->type;
        if (index->kind != TY_INT) diag_error(e->rhs->loc, "type", "index must be an integer");
        if (base->kind == TY_ARRAY || base->kind == TY_SLICE || base->kind == TY_OWNSLICE) return base->elem;
        if (base->kind == TY_STR) return &t_u8;
        diag_error(e->loc, "type", "'%s' cannot be indexed", type_name(base));
        return NULL;
    }
    case EX_SLICE: {
        Expr *base;
        check_slice_base(ctx, e, &base);
        if (base->type && base->type->kind == TY_STR) return &t_str;
        diag_error(e->loc, "type", "a slice can only be passed to a slice parameter");
        return NULL;
    }
    case EX_DEREF: {
        Type *type = check_expr(ctx, e->lhs, NULL);
        if (!type) return NULL;
        if (type->kind != TY_PTR && type->kind != TY_REF && type->kind != TY_RAW) {
            diag_error(e->loc, "type", "cannot dereference '%s'", type_name(type));
            return NULL;
        }
        if (!is_place(e->lhs)) diag_error(e->loc, "ownership", "cannot access a temporary pointer");
        if (ctx->invariant) diag_error(e->loc, "type", "invariants cannot follow pointers");
        return type->elem;
    }
    case EX_UNARY: {
        if (e->op == OP_NOT) {
            check_condition(ctx, e->lhs);
            return &t_bool;
        }
        if (e->op == OP_NEG && e->lhs->kind == EX_INT && is_untyped(e->lhs)) {
            Type *type = expected && expected->kind == TY_INT ? unrefined(expected)
                         : e->lhs->int_value <= (uint64_t)INT32_MAX + 1 ? &t_i32
                                                                        : &t_i64;
            __int128 value = -(__int128)e->lhs->int_value;
            if (!fits(value, type)) diag_error(e->loc, "type", "literal does not fit in %s", type_name(type));
            e->kind = EX_INT;
            e->int_value = (uint64_t)value;
            return type;
        }
        Type *type = check_expr(ctx, e->lhs, expected);
        if (!type) return NULL;
        bool ok = e->op == OP_NEG ? (type->kind == TY_INT && type->is_signed) || type->kind == TY_F64
                                  : type->kind == TY_INT;
        if (!ok) diag_error(e->loc, "type", "invalid operand '%s'", type_name(type));
        return unrefined(type);
    }
    case EX_BINARY: return check_binary(ctx, e, expected);
    case EX_IS: {
        Type *type = check_expr(ctx, e->lhs, NULL);
        if (!type) return NULL;
        if (type->kind == TY_PTR || type->kind == TY_REF) auto_deref(e->lhs), type = e->lhs->type;
        char *head, *tail;
        const char *name = split_path(e->name, &head, &tail) ? tail : e->name;
        e->variant = type->kind == TY_ENUM ? find_variant(type->ed, name) : NULL;
        if (!e->variant) diag_error(e->loc, "type", "'%s' is not a variant of '%s'", e->name, type_name(type));
        return &t_bool;
    }
    case EX_TERNARY: {
        check_condition(ctx, e->lhs);
        Type *first = check_expr(ctx, e->rhs, expected);
        if (!first) return NULL;
        coerce(ctx, e->third, first);
        if (type_is_linear(first)) diag_error(e->loc, "ownership", "'?:' cannot produce owned values");
        return unrefined(first);
    }
    case EX_CAST: {
        Type *to = value_type(ctx, e->texpr, "a cast target");
        Type *from = check_expr(ctx, e->lhs, NULL);
        if (!from) return to;
        bool source = type_is_scalar(from) || from->kind == TY_ENUM;
        if (!source || (to->kind != TY_INT && to->kind != TY_F64) || (from->kind == TY_ENUM && to->kind == TY_F64))
            diag_error(e->loc, "type", "cannot cast '%s' to '%s'", type_name(from), type_name(to));
        return to;
    }
    case EX_STRUCT_LIT: return check_struct_literal(ctx, e, expected);
    case EX_ENUM_LIT: return e->variant->owner->type;
    case EX_ARRAY_LIT:
    case EX_ARRAY_REPEAT: return check_array(ctx, e, expected);
    case EX_NEW: {
        if (ctx->spec) diag_error(e->loc, "type", "'new' is not allowed in specifications");
        Type *elem;
        if (e->lhs->kind == EX_STRUCT_LIT) {
            bool pointer = expected && (expected->kind == TY_PTR || expected->kind == TY_RAW);
            elem = check_expr(ctx, e->lhs, pointer ? expected->elem : NULL);
        } else {
            elem = value_type(ctx, e->texpr, "an allocation");
            coerce(ctx, e->lhs, elem);
            mark_move(ctx, e->lhs);
        }
        if (!elem) return NULL;
        return expected && expected->kind == TY_RAW ? raw_pointer(elem) : new_type(TY_PTR, elem);
    }
    case EX_NEW_SLICE: {
        if (ctx->spec) diag_error(e->loc, "type", "'new' is not allowed in specifications");
        Type *elem = value_type(ctx, e->texpr, "an element");
        if (type_is_linear(elem)) diag_error(e->loc, "type", "arrays cannot hold owned values");
        check_expr(ctx, e->rhs, &t_i64);
        if (e->rhs->type && e->rhs->type->kind != TY_INT) diag_error(e->rhs->loc, "type", "length must be an integer");
        coerce(ctx, e->lhs, elem);
        return new_type(TY_OWNSLICE, elem);
    }
    case EX_OLD: {
        if (!ctx->ensures) {
            diag_error(e->loc, "type", "'old' is only allowed in 'ensures'");
            return NULL;
        }
        ctx->ensures = false;
        Type *type = check_expr(ctx, e->lhs, expected);
        ctx->ensures = true;
        if (!ctx->quantified) vec_push(&ctx->func->olds, e);
        return type;
    }
    case EX_LEN: return &t_i64;
    case EX_FORALL:
    case EX_EXISTS: {
        if (!ctx->spec) diag_error(e->loc, "type", "quantifiers are only allowed in specifications");
        coerce(ctx, e->lhs, &t_i64);
        coerce(ctx, e->rhs, &t_i64);
        bool saved = ctx->spec;
        int mark = ctx->scope.len;
        e->var->type = &t_i64;
        e->var->is_const = true;
        declare(ctx, e->var);
        ctx->spec = true;
        ctx->quantified++;
        check_condition(ctx, e->third);
        ctx->quantified--;
        ctx->spec = saved;
        ctx->scope.len = mark;
        return &t_bool;
    }
    default: return e->type;
    }
}

static Type *check_expr(Ctx *ctx, Expr *e, Type *expected) {
    if (e->checked || (e->kind == EX_FIELD && e->type)) return e->type;
    Type *type = infer(ctx, e, expected);
    e->type = type;
    return type;
}

static Var *declare(Ctx *ctx, Var *var) {
    for (int i = 0; i < ctx->scope.len; i++)
        if (!strcmp(((Var *)ctx->scope.items[i])->name, var->name))
            diag_error(var->loc, "name", "'%s' is already declared", var->name);
    var->id = ctx->next_id++;
    vec_push(&ctx->scope, var);
    return var;
}

static void check_stmt(Ctx *ctx, Stmt *s);

static void pop_scope(Ctx *ctx, int mark) {
    while (ctx->scope.len > mark) {
        Var *var = ctx->scope.items[--ctx->scope.len];
        if (!var->borrow) continue;
        Var *root = place_root(var->borrow);
        if (root && var->is_const) root->lent_shared--;
        else if (root) root->lent_mut--;
    }
}

static void check_scoped(Ctx *ctx, Stmt *s) {
    int mark = ctx->scope.len;
    check_stmt(ctx, s);
    pop_scope(ctx, mark);
}

static void declare_borrow(Ctx *ctx, Stmt *s) {
    Var *var = s->var;
    Type *want = resolve_type(ctx, var->texpr);
    Expr *init = s->expr;
    var->type = want;
    var->is_const = var->texpr->is_const;
    if (check_expr(ctx, init, NULL)) {
        if (init->type->kind == TY_PTR || init->type->kind == TY_REF || (init->type->kind == TY_RAW && want->kind != TY_RAW))
            auto_deref(init);
        Type *from = init->type;
        if (!same_type(want, from) || (want->refine && want->refine != from->refine)) {
            diag_error(init->loc, "type", "expected '%s&', found '%s'", type_name(want), type_name(from));
        } else if (!is_place(init)) {
            diag_error(init->loc, "ownership", "a reference needs a variable");
        } else {
            var->type = from;
            require_referable(init);
            Var *root = place_root(init);
            if (!var->is_const && !is_mutable(init))
                diag_error(init->loc, "ownership", "cannot borrow a const value as mutable");
            if (root && (root->lent_mut || (!var->is_const && root->lent_shared)))
                diag_error(init->loc, "ownership", "'%s' is already borrowed", root->name);
            var->borrow = init;
            var->by_ref = true;
            if (root && var->is_const) root->lent_shared++;
            else if (root) root->lent_mut++;
        }
    }
    declare(ctx, var);
}

static void check_measure(Ctx *ctx, Expr *e) {
    ctx->spec = true;
    Type *type = check_expr(ctx, e, &t_i64);
    ctx->spec = false;
    if (type && type->kind != TY_INT && type->kind != TY_PTR && type->kind != TY_REF)
        diag_error(e->loc, "type", "'decreases' needs an integer or an owned structure");
}

static void check_predicate_use(Ctx *ctx, Expr *e, Func *pred) {
    e->kind = EX_PRED;
    e->func = pred;
    e->type = &t_bool;
    if (e->args.len != pred->params.len) {
        diag_error(e->loc, "type", "'%s' expects %d arguments, got %d", pred->name, pred->params.len, e->args.len);
        return;
    }
    bool saved = ctx->spec;
    ctx->spec = true;
    for (int i = 0; i < e->args.len; i++) coerce(ctx, e->args.items[i], ((Var *)pred->params.items[i])->type);
    ctx->spec = saved;
}

static bool predicate_use(Ctx *ctx, Expr *e) {
    Decl *hidden = NULL, *decl = lookup(ctx, e->name, &hidden);
    if (!decl || decl->kind != DECL_FUNC || !((Func *)decl->node)->is_predicate) return false;
    if (decl->generics.len) {
        bool saved = ctx->spec;
        ctx->spec = true;
        decl = specialize_call(ctx, decl, decl->node, e, NULL);
        ctx->spec = saved;
    } else if (e->targs.len) {
        diag_error(e->loc, "type", "'%s' is not generic", e->name);
    }
    if (decl) check_predicate_use(ctx, e, decl->node);
    return true;
}

static void check_assertion(Ctx *ctx, Expr *e) {
    if (e->kind == EX_BINARY && (e->op == OP_LAND || e->op == OP_IMPLIES)) {
        if (e->op == OP_IMPLIES) check_spec(ctx, e->lhs);
        else check_assertion(ctx, e->lhs);
        check_assertion(ctx, e->rhs);
        e->type = &t_bool;
    } else if (e->kind == EX_TERNARY) {
        check_spec(ctx, e->lhs);
        check_assertion(ctx, e->rhs);
        check_assertion(ctx, e->third);
        e->type = &t_bool;
    } else if (e->kind == EX_CALL && !strcmp(e->name, "acc")) {
        e->kind = EX_ACC;
        e->type = &t_bool;
        if (e->args.len != 1) {
            diag_error(e->loc, "type", "'acc' expects one pointer");
            return;
        }
        e->lhs = e->args.items[0];
        bool saved = ctx->spec;
        ctx->spec = true;
        Type *type = check_expr(ctx, e->lhs, NULL);
        ctx->spec = saved;
        if (type && type->kind != TY_RAW) diag_error(e->loc, "type", "'acc' needs a '*' pointer");
    } else if (e->kind != EX_CALL || !predicate_use(ctx, e)) {
        check_spec(ctx, e);
    }
}

static void check_loop_body(Ctx *ctx, Stmt *s) {
    for (int i = 0; i < s->invariants.len; i++) check_assertion(ctx, s->invariants.items[i]);
    if (s->decreases) check_measure(ctx, s->decreases);
    else if (s->kind == ST_WHILE && !ctx->func->diverges)
        diag_error(s->loc, "termination", "loop needs 'decreases', or mark '%s' as 'diverges'", ctx->func->name);
    ctx->loop_depth++;
    check_scoped(ctx, s->then_branch);
    ctx->loop_depth--;
}

static void check_match(Ctx *ctx, Stmt *s) {
    Type *type = check_expr(ctx, s->expr, NULL);
    if (!type) return;
    if (type->kind == TY_PTR || type->kind == TY_REF) auto_deref(s->expr), type = s->expr->type;
    if (type->kind != TY_ENUM && type->kind != TY_INT && type->kind != TY_BOOL) {
        diag_error(s->loc, "type", "cannot match on '%s'", type_name(type));
        return;
    }
    bool wildcard = false;
    for (int i = 0; i < s->arms.len; i++) {
        Arm *arm = s->arms.items[i];
        int mark = ctx->scope.len;
        if (arm->wildcard) {
            if (wildcard || i != s->arms.len - 1) diag_error(arm->loc, "type", "'_' must be the last arm");
            wildcard = true;
        } else if (type->kind == TY_ENUM) {
            char *head, *tail;
            char *name = arm->pattern->kind == EX_NAME ? arm->pattern->name : "";
            if (split_path(name, &head, &tail)) {
                Decl *hidden = NULL, *decl = lookup(ctx, head, &hidden);
                if (decl && decl->generics.len) {
                    Vec *targs = &arm->pattern->targs;
                    bool same = type->ed->decl->origin == decl &&
                                (!targs->len || explicit_instance(ctx, decl, targs, arm->loc) == type->ed->decl);
                    arm->variant = same ? find_variant(type->ed, tail) : NULL;
                } else {
                    Variant *full = variant_by_path(ctx, name);
                    arm->variant = full && full->owner == type->ed ? full : NULL;
                }
            } else {
                arm->variant = find_variant(type->ed, name);
            }
            if (!arm->variant) {
                diag_error(arm->loc, "type", "unknown variant of '%s'", type->ed->name);
                continue;
            }
            arm->value = arm->variant->value;
            if (arm->binds.len != arm->variant->types.len)
                diag_error(arm->loc, "type", "'%s' binds %d values", arm->variant->name, arm->variant->types.len);
            for (int j = 0; j < arm->binds.len && j < arm->variant->types.len; j++) {
                Var *bind = arm->binds.items[j];
                bind->type = arm->variant->types.items[j];
                declare(ctx, bind);
            }
        } else {
            __int128 value = 0;
            coerce(ctx, arm->pattern, unrefined(type));
            if (!const_eval(arm->pattern, &value)) diag_error(arm->loc, "type", "pattern must be a constant");
            arm->value = (int64_t)value;
        }
        for (int j = 0; j < i && !arm->wildcard; j++) {
            Arm *other = s->arms.items[j];
            if (!other->wildcard && other->value == arm->value) diag_error(arm->loc, "type", "duplicate match arm");
        }
        check_scoped(ctx, arm->body);
        pop_scope(ctx, mark);
    }
    if (wildcard) return;
    if (type->kind == TY_ENUM) {
        for (int i = 0; i < type->ed->variants.len; i++) {
            Variant *variant = type->ed->variants.items[i];
            bool covered = false;
            for (int j = 0; j < s->arms.len; j++) covered |= ((Arm *)s->arms.items[j])->variant == variant;
            if (!covered) diag_error(s->loc, "type", "match does not cover '%s::%s'", type->ed->name, variant->name);
        }
    } else if (type->kind != TY_BOOL || s->arms.len != 2) {
        diag_error(s->loc, "type", "match needs a '_' arm");
    }
}

static void check_stmt(Ctx *ctx, Stmt *s) {
    switch (s->kind) {
    case ST_BLOCK: {
        int mark = ctx->scope.len;
        for (int i = 0; i < s->body.len; i++) check_stmt(ctx, s->body.items[i]);
        pop_scope(ctx, mark);
        break;
    }
    case ST_DECL: {
        Var *var = s->var;
        if (var->texpr && var->texpr->amp && !var->texpr->amp_null) {
            declare_borrow(ctx, s);
            break;
        }
        if (var->texpr) {
            var->type = value_type(ctx, var->texpr, "a local variable");
            var->is_const = var->texpr->is_const;
            coerce(ctx, s->expr, var->type);
        } else {
            var->type = check_expr(ctx, s->expr, NULL);
            if (!var->type || var->type == &t_void || var->type == &t_null || var->type->kind == TY_REF ||
                var->type->kind == TY_SLICE) {
                diag_error(s->loc, "type", "cannot infer the type of '%s'", var->name);
                var->type = &t_i32;
            }
        }
        mark_move(ctx, s->expr);
        declare(ctx, var);
        break;
    }
    case ST_ASSIGN: {
        Type *type = check_expr(ctx, s->target, NULL);
        if (!type) break;
        if (type->kind == TY_REF || type->kind == TY_SLICE) {
            diag_error(s->loc, "ownership", "references and slices cannot be reassigned");
            break;
        }
        if (!is_place(s->target) || !is_mutable(s->target)) {
            diag_error(s->loc, "type", "left side of the assignment is not mutable");
            break;
        }
        require_unborrowed(s->target);
        if (s->op == OP_NONE) {
            coerce(ctx, s->expr, type);
            mark_move(ctx, s->expr);
            break;
        }
        bool shift = s->op == OP_SHL || s->op == OP_SHR;
        Type *rhs = check_expr(ctx, s->expr, shift ? NULL : type);
        bool arithmetic = s->op == OP_ADD || s->op == OP_SUB || s->op == OP_MUL || s->op == OP_DIV;
        if (rhs && !(type->kind == TY_INT && (shift ? rhs->kind == TY_INT : same_type(type, rhs))) &&
            !(arithmetic && type->kind == TY_F64 && rhs->kind == TY_F64))
            diag_error(s->loc, "type", "invalid operands '%s' and '%s'", type_name(type), type_name(rhs));
        break;
    }
    case ST_IF:
        check_condition(ctx, s->expr);
        check_scoped(ctx, s->then_branch);
        if (s->else_branch) check_scoped(ctx, s->else_branch);
        break;
    case ST_WHILE:
        check_condition(ctx, s->expr);
        check_loop_body(ctx, s);
        break;
    case ST_FOR: {
        int mark = ctx->scope.len;
        Var *var = s->var;
        var->type = value_type(ctx, var->texpr, "a loop counter");
        if (var->type->kind != TY_INT || var->type->refine)
            diag_error(var->loc, "type", "loop counter must be a plain integer");
        var->is_const = true;
        coerce(ctx, s->expr, var->type);
        coerce(ctx, s->upper, var->type);
        declare(ctx, var);
        ctx->next_id++;
        check_loop_body(ctx, s);
        pop_scope(ctx, mark);
        break;
    }
    case ST_MATCH: check_match(ctx, s); break;
    case ST_RETURN:
        if (ctx->func->ret == &t_void) {
            if (s->expr) diag_error(s->loc, "type", "a void function cannot return a value");
        } else if (!s->expr) {
            diag_error(s->loc, "type", "missing return value");
        } else {
            coerce(ctx, s->expr, ctx->func->ret);
            mark_move(ctx, s->expr);
        }
        break;
    case ST_BREAK:
    case ST_CONTINUE:
        if (!ctx->loop_depth) diag_error(s->loc, "syntax", "'break' and 'continue' need a loop");
        break;
    case ST_DELETE: {
        Type *type = check_expr(ctx, s->expr, NULL);
        if (type && type->kind == TY_RAW) break;
        if (type && (type->kind != TY_PTR && type->kind != TY_OWNSLICE))
            diag_error(s->loc, "ownership", "'delete' needs a pointer, found '%s'", type_name(type));
        else if (type && (!is_place(s->expr) || !is_mutable(s->expr)))
            diag_error(s->loc, "ownership", "'delete' needs a mutable variable or field");
        else if (type)
            require_unborrowed(s->expr);
        break;
    }
    case ST_ASSERT: check_spec(ctx, s->expr); break;
    case ST_FOLD:
    case ST_UNFOLD:
        if (s->expr->kind != EX_CALL || !predicate_use(ctx, s->expr))
            diag_error(s->loc, "type", "'fold' and 'unfold' need a predicate");
        break;
    case ST_EXPR: {
        check_expr(ctx, s->expr, NULL);
        ExprKind kind = s->expr->kind;
        if (kind != EX_CALL && kind != EX_PRINT && kind != EX_TAKE)
            diag_error(s->loc, "type", "expression has no effect");
        break;
    }
    }
}

static void complete_struct(Ctx *ctx, Type *type) {
    while (type->kind == TY_ARRAY) type = type->elem;
    if (type->kind != TY_STRUCT || type->sd->state == 2) return;
    Ctx other = decl_ctx(ctx, type->sd->decl);
    resolve_struct(&other, type->sd);
}

static void resolve_struct(Ctx *ctx, StructDecl *sd) {
    if (sd->state == 2) return;
    if (sd->state == 1) {
        diag_error(sd->loc, "type", "struct '%s' contains itself by value", sd->name);
        return;
    }
    sd->state = 1;
    for (int i = 0; i < sd->fields.len; i++) {
        Field *field = sd->fields.items[i];
        for (int j = 0; j < i; j++)
            if (!strcmp(((Field *)sd->fields.items[j])->name, field->name))
                diag_error(field->loc, "name", "duplicate field '%s'", field->name);
        Type *type = value_type(ctx, field->texpr, "a field");
        complete_struct(ctx, type);
        if (field->where) type = refined(ctx, type, NULL, field->where);
        field->type = type;
    }
    sd->state = 2;
}

static void resolve_enum(Ctx *ctx, EnumDecl *ed) {
    __int128 next = 0;
    if (ed->state) return;
    ed->state = 1;
    if (!ed->variants.len) diag_error(ed->loc, "type", "enum '%s' has no variants", ed->name);
    for (int i = 0; i < ed->variants.len; i++) {
        Variant *variant = ed->variants.items[i];
        if (variant->value_expr) {
            check_expr(ctx, variant->value_expr, &t_i32);
            if (!const_eval(variant->value_expr, &next))
                diag_error(variant->loc, "type", "enum value must be a constant");
        }
        if (next < INT32_MIN || next > INT32_MAX) diag_error(variant->loc, "type", "enum value out of range");
        variant->value = (int64_t)next++;
        for (int j = 0; j < i; j++) {
            Variant *other = ed->variants.items[j];
            if (!strcmp(other->name, variant->name) || other->value == variant->value)
                diag_error(variant->loc, "name", "duplicate variant '%s'", variant->name);
        }
        for (int j = 0; j < variant->texprs.len; j++) {
            Type *type = value_type(ctx, variant->texprs.items[j], "a payload");
            complete_struct(ctx, type);
            if (type_is_linear(type)) diag_error(variant->loc, "type", "enum payloads cannot own memory");
            if (type->kind == TY_ENUM && type->ed == ed)
                diag_error(variant->loc, "type", "enum '%s' contains itself", ed->name);
            vec_push(&variant->types, type);
        }
    }
}

static void resolve_signature(Ctx *ctx, Func *func) {
    if (func->owner && !func->is_static) {
        Var *self = make_var("this", func->owner->type, func->loc, 0);
        self->by_ref = true;
        self->is_const = func->const_method;
        Vec params = {0};
        vec_push(&params, self);
        for (int i = 0; i < func->params.len; i++) vec_push(&params, func->params.items[i]);
        func->params = params;
    }
    for (int i = 0; i < func->params.len; i++) {
        Var *param = func->params.items[i];
        param->id = i;
        if (param->type) continue;
        param->type = resolve_type(ctx, param->texpr);
        param->by_ref = param->texpr->amp && !param->texpr->amp_null;
        param->is_const = param->texpr->is_const;
        if (param->type->kind == TY_VOID) {
            diag_error(param->loc, "type", "parameter cannot be void");
            param->type = &t_i32;
        }
        if (param->by_ref && type_is_scalar(param->type) && param->is_const) param->by_ref = false;
    }
    TypeExpr *ret = func->ret_texpr;
    if (func->is_predicate) {
        func->ret = &t_void;
        for (int i = 0; i < func->params.len; i++) {
            Var *param = func->params.items[i];
            if (param->by_ref || (param->type->kind != TY_RAW && param->type->kind != TY_INT && param->type->kind != TY_BOOL))
                diag_error(param->loc, "type", "predicate parameters are integers, booleans or '*' pointers");
        }
        func->nvars = func->params.len;
        return;
    }
    func->ret = !strcmp(ret->name, "void") && !ret->star && !ret->ndims && !ret->amp
                    ? &t_void
                    : value_type(ctx, ret, "a return type");
    if (func->ret != &t_void) func->result = make_var("result", func->ret, func->loc, func->params.len);
    func->nvars = func->params.len + 1;
}

static void check_extern(Ctx *ctx, Func *func) {
    static const char *const reserved[] = {"main", "printf", "calloc", "free", "abort", "memmove", "memcpy"};
    for (size_t i = 0; i < sizeof reserved / sizeof *reserved; i++)
        if (!strcmp(func->name, reserved[i]))
            diag_error(func->loc, "security", "'%s' is reserved by the runtime", func->name);
    for (int i = 0; i < func->params.len; i++) {
        Var *param = func->params.items[i];
        if (param->by_ref || (!type_is_scalar(param->type) && param->type->kind != TY_STR))
            diag_error(param->loc, "type", "extern parameters must be scalars or 'str'");
    }
    if (func->ret != &t_void && !type_is_scalar(func->ret))
        diag_error(func->loc, "type", "extern functions return scalars or void");
    char *lib = ctx->module->lib;
    if (lib && strcmp(lib, "std")) {
        bool granted = false;
        for (int i = 0; i < ctx->module->granted.len; i++)
            granted |= !strcmp(ctx->module->granted.items[i], func->name) || !strcmp(ctx->module->granted.items[i], "*");
        if (!granted)
            diag_error(func->loc, "security",
                       "library '%s' declares extern '%s' without permission; add it to [allow] in sven.toml", lib,
                       func->name);
        if (func->postconds.len || func->ret->refine)
            diag_error(func->loc, "security",
                       "library '%s' cannot attach unproven guarantees to extern '%s'", lib, func->name);
    }
    for (int i = 0; i < ctx->program->funcs.len; i++) {
        Func *other = ctx->program->funcs.items[i];
        if (other == func || !other->is_extern || strcmp(other->name, func->name) || !other->ret) continue;
        bool same = same_type(other->ret, func->ret) && other->params.len == func->params.len;
        for (int j = 0; same && j < func->params.len; j++)
            same = same_type(((Var *)other->params.items[j])->type, ((Var *)func->params.items[j])->type);
        if (!same) diag_error(func->loc, "type", "conflicting declarations of extern '%s'", func->name);
    }
}

static void check_function(Ctx *ctx, Func *func) {
    ctx->func = func;
    ctx->self_struct = func->owner && !func->is_static ? func->owner : NULL;
    ctx->self_var = ctx->self_struct ? func->params.items[0] : NULL;
    ctx->scope = (Vec){0};
    ctx->loop_depth = 0;
    for (int i = 0; i < func->params.len; i++) {
        Var *param = func->params.items[i];
        for (int j = 0; j < i; j++)
            if (!strcmp(((Var *)func->params.items[j])->name, param->name))
                diag_error(param->loc, "name", "duplicate parameter '%s'", param->name);
        vec_push(&ctx->scope, param);
    }
    ctx->next_id = func->nvars;
    for (int i = 0; i < func->params.len; i++) {
        Var *param = func->params.items[i];
        if (param->where) vec_push(&func->preconds, param->where);
    }
    void (*contract)(Ctx *, Expr *) = func->is_extern ? check_spec : check_assertion;
    for (int i = 0; i < func->preconds.len; i++) contract(ctx, func->preconds.items[i]);
    if (func->decreases) check_measure(ctx, func->decreases);
    ctx->ensures = true;
    for (int i = 0; i < func->postconds.len; i++) contract(ctx, func->postconds.items[i]);
    ctx->ensures = false;
    if (func->is_predicate) check_assertion(ctx, func->assertion);
    if (func->body) check_stmt(ctx, func->body);
    func->nvars = ctx->next_id;
}

static void check_invariants(Ctx *ctx, StructDecl *sd) {
    ctx->self_struct = sd;
    ctx->self_var = sd->self;
    ctx->scope = (Vec){0};
    vec_push(&ctx->scope, sd->self);
    ctx->invariant = true;
    for (int i = 0; i < sd->invariants.len; i++) check_spec(ctx, sd->invariants.items[i]);
}

static bool reaches(Func *from, Func *to, Vec *seen) {
    for (int i = 0; i < from->calls.len; i++) {
        Func *next = from->calls.items[i];
        if (next == to) return true;
        bool visited = false;
        for (int j = 0; j < seen->len; j++) visited |= seen->items[j] == next;
        if (visited) continue;
        vec_push(seen, next);
        if (reaches(next, to, seen)) return true;
    }
    return false;
}

static bool calls_into(Func *from, Func *to) {
    Vec seen = {0};
    return reaches(from, to, &seen);
}

static void check_termination(Program *program) {
    for (int i = 0; i < program->funcs.len; i++) {
        Func *func = program->funcs.items[i];
        if (!func->component && calls_into(func, func))
            for (int j = i; j < program->funcs.len; j++) {
                Func *other = program->funcs.items[j];
                if (other == func || (calls_into(func, other) && calls_into(other, func))) other->component = i + 1;
            }
        if (func->diverges) continue;
        if (func->component && !func->decreases)
            diag_error(func->loc, "termination", "recursive function '%s' needs 'decreases' or 'diverges'",
                       func->name);
        for (int j = 0; j < func->calls.len; j++) {
            Func *callee = func->calls.items[j];
            if (!callee->diverges) continue;
            diag_error(func->loc, "termination", "'%s' calls diverging '%s' and must be marked 'diverges'",
                       func->name, callee->name);
            break;
        }
    }
}

static void check_raw_types(Vec *uses) {
    for (int i = 0; i < uses->len; i += 2) {
        TypeExpr *te = uses->items[i];
        Type *type = uses->items[i + 1];
        if (type_is_linear(type->elem))
            diag_error(te->loc, "type", "'%s*' cannot point to a struct with 'own' fields", type->elem->sd->name);
    }
}

static void register_decl(Program *program, Decl *decl) {
    vec_push(&program->decls, decl);
    if (decl->generics.len && !decl->origin) return;
    if (decl->kind == DECL_STRUCT) {
        StructDecl *sd = decl->node;
        sd->type = new_type(TY_STRUCT, NULL);
        sd->type->sd = sd;
        sd->self = make_var("self", sd->type, sd->loc, 0);
        sd->decl = decl;
        vec_push(&program->structs, sd);
    } else if (decl->kind == DECL_ENUM) {
        EnumDecl *ed = decl->node;
        ed->type = new_type(TY_ENUM, NULL);
        ed->type->ed = ed;
        ed->decl = decl;
        vec_push(&program->enums, ed);
    }
}

static void run_phase(Ctx *root, Decl *decl) {
    int phase = decl->phase++;
    if (decl->generics.len && !decl->origin) return;
    const char *note = diag_note;
    diag_note = decl->note;
    Program *program = root->program;
    Ctx ctx = decl_ctx(root, decl);
    if (phase == 0 && decl->kind == DECL_STRUCT) resolve_struct(&ctx, decl->node);
    if (phase == 1 && decl->kind == DECL_ENUM) resolve_enum(&ctx, decl->node);
    if (phase == 1 && decl->kind == DECL_CONST) resolve_const(&ctx, decl);
    if (phase == 1 && decl->kind == DECL_ALIAS) resolve_decl_type(&ctx, decl);
    if (phase == 3 && decl->kind == DECL_STRUCT) check_invariants(&ctx, decl->node);
    Vec funcs = {0};
    if (decl->kind == DECL_FUNC) vec_push(&funcs, decl->node);
    else if (decl->kind == DECL_STRUCT) funcs = ((StructDecl *)decl->node)->methods;
    for (int i = 0; i < funcs.len; i++) {
        Func *func = funcs.items[i];
        Ctx inner = decl_ctx(root, decl);
        if (phase == 2) {
            func->full_name = func->owner ? str_format("%s::%s", decl->full_name, func->name) : decl->full_name;
            func->note = decl->note;
            resolve_signature(&inner, func);
            vec_push(&program->funcs, func);
            if (func->is_extern) check_extern(&inner, func);
        }
        if (phase == 4) check_function(&inner, func);
    }
    diag_note = note;
}

static Decl *instantiate(Ctx *ctx, Decl *generic, Type **args, Loc loc) {
    int count = generic->generics.len;
    for (int i = 0; i < generic->instances.len; i++) {
        Decl *decl = generic->instances.items[i];
        int same = 0;
        while (same < count && same_exact(decl->type_args[same], args[same])) same++;
        if (same == count) return decl;
    }
    int depth = ctx->inst ? ctx->inst->depth + 1 : 1;
    if (depth > 32) {
        diag_error(loc, "type", "instantiation of '%s' nests too deeply", generic->name);
        return NULL;
    }
    char *list = type_name(args[0]);
    for (int i = 1; i < count; i++) list = str_format("%s, %s", list, type_name(args[i]));
    Decl *decl = parse_again(generic);
    decl->origin = generic;
    decl->type_args = args;
    decl->depth = depth;
    decl->full_name = str_format("%s<%s>", generic->full_name, list);
    char *display = str_format("%s<%s>", generic->name, list);
    decl->note = str_format("in instantiation of '%s' required at %s:%d:%d", display, loc.source->path, loc.line,
                            loc.col);
    vec_push(&generic->instances, decl);
    Program *program = ctx->program;
    register_decl(program, decl);
    if (decl->kind == DECL_STRUCT) {
        ((StructDecl *)decl->node)->name = display;
        ((StructDecl *)decl->node)->note = decl->note;
    } else if (decl->kind == DECL_ENUM) {
        ((EnumDecl *)decl->node)->name = display;
    } else {
        ((Func *)decl->node)->name = display;
    }
    int ready = program->phase < 4 ? program->phase : 4;
    int required = decl->kind == DECL_STRUCT ? 1 : decl->kind == DECL_ENUM ? 2 : 0;
    Ctx root = {.program = program, .raw_uses = ctx->raw_uses};
    while (decl->phase < (ready > required ? ready : required)) run_phase(&root, decl);
    return decl;
}

bool check_program(Program *program) {
    for (int i = 0; i < program->modules.len; i++) {
        Module *module = program->modules.items[i];
        for (int j = 0; j < module->decls.len; j++) {
            Decl *decl = module->decls.items[j];
            size_t len = module->lib ? strlen(module->lib) : 0;
            if (module->lib && (strncmp(decl->ns, module->lib, len) || (decl->ns[len] && decl->ns[len] != ':')))
                diag_error(decl->loc, "name", "library '%s' must declare '%s' inside 'namespace %s'", module->lib,
                           decl->name, module->lib);
            for (int k = 0; k < program->decls.len; k++) {
                Decl *other = program->decls.items[k];
                if (!strcmp(other->full_name, decl->full_name))
                    diag_error(decl->loc, "name", "'%s' is already defined in %s", decl->full_name,
                               other->module->source.path);
            }
            if (decl->generics.len && decl->kind == DECL_FUNC) {
                if (((Func *)decl->node)->is_extern)
                    diag_error(decl->loc, "type", "extern functions cannot be generic");
                if (!strcmp(decl->full_name, "main")) diag_error(decl->loc, "type", "'main' cannot be generic");
            }
            register_decl(program, decl);
        }
    }
    if (diag_errors) return false;
    Vec raw_uses = {0};
    Ctx root = {.program = program, .raw_uses = &raw_uses};
    for (program->phase = 0; program->phase < 5; program->phase++) {
        for (int i = 0; i < program->decls.len; i++) {
            Decl *decl = program->decls.items[i];
            if (decl->phase == program->phase) run_phase(&root, decl);
        }
        if (diag_errors) return false;
    }
    check_raw_types(&raw_uses);
    check_termination(program);
    for (int i = 0; i < program->funcs.len; i++) {
        Func *func = program->funcs.items[i];
        if (strcmp(func->full_name, "main")) continue;
        bool int_result = func->ret->kind == TY_INT && func->ret->bits == 32 && func->ret->is_signed;
        if (func->params.len || (func->ret != &t_void && !int_result))
            diag_error(func->loc, "type", "'main' must be 'i32 main()' or 'void main()'");
    }
    return !diag_errors;
}
