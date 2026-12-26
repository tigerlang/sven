#include "ast.h"

#include <setjmp.h>

typedef struct {
    Token *tokens;
    int pos, start;
    bool half;
    Vec generics;
    Module *module;
    jmp_buf recover;
} Parser;

static Expr *parse_expr(Parser *p);
static Stmt *parse_stmt(Parser *p);

static Token *peek(Parser *p) { return &p->tokens[p->pos]; }

static Token *advance(Parser *p) {
    Token *tok = peek(p);
    if (tok->kind != TOK_EOF) p->pos++;
    return tok;
}

static bool is_at(Parser *p, int offset, const char *text) {
    Token *tok = &p->tokens[p->pos + offset];
    return (tok->kind == TOK_PUNCT || tok->kind == TOK_KEYWORD) && !strcmp(tok->text, text);
}

static bool is(Parser *p, const char *text) { return is_at(p, 0, text); }

static bool accept(Parser *p, const char *text) {
    if (!is(p, text)) return false;
    advance(p);
    return true;
}

_Noreturn static void syntax_error(Parser *p, const char *expected) {
    diag_error(peek(p)->loc, "syntax", "expected %s, found '%s'", expected, peek(p)->text);
    longjmp(p->recover, 1);
}

static void expect(Parser *p, const char *text) {
    if (!accept(p, text)) syntax_error(p, str_format("'%s'", text));
}

static char *ident(Parser *p) {
    if (peek(p)->kind != TOK_IDENT) syntax_error(p, "identifier");
    return advance(p)->text;
}

static char *path(Parser *p, const char *separator) {
    char *out = ident(p);
    while (accept(p, separator)) out = str_format("%s%s%s", out, separator, ident(p));
    return out;
}

static bool is_primitive(const Token *tok) {
    static const char *const names[] = {"void", "bool", "str", "f64", "i8", "i16", "i32", "i64",
                                        "u8", "u16", "u32", "u64"};
    for (size_t i = 0; i < sizeof names / sizeof *names; i++)
        if (tok->kind == TOK_KEYWORD && !strcmp(tok->text, names[i])) return true;
    return false;
}

static int skip_angles(const Token *t, int i) {
    static const char *const allowed[] = {"own", "const", "::", ",", "[", "]", "*", "?"};
    int depth = 0;
    for (;; i++) {
        const char *text = t[i].kind == TOK_PUNCT || t[i].kind == TOK_KEYWORD ? t[i].text : "";
        if (!strcmp(text, "<")) depth++;
        else if (!strcmp(text, ">")) depth--;
        else if (!strcmp(text, ">>")) depth -= 2;
        else {
            bool ok = t[i].kind == TOK_IDENT || t[i].kind == TOK_INT || is_primitive(&t[i]);
            for (size_t j = 0; j < sizeof allowed / sizeof *allowed; j++) ok |= !strcmp(text, allowed[j]);
            if (!ok) return -1;
        }
        if (depth <= 0) return depth ? -1 : i + 1;
    }
}

static TypeExpr *parse_type(Parser *p);

static void close_angle(Parser *p) {
    if (!is(p, ">>")) {
        expect(p, ">");
    } else if (p->half) {
        p->half = false;
        advance(p);
    } else {
        p->half = true;
    }
}

static void parse_type_args(Parser *p, Vec *out) {
    if (!accept(p, "<")) return;
    do vec_push(out, parse_type(p));
    while (accept(p, ","));
    close_angle(p);
}

static char *qualified(Parser *p, Vec *targs) {
    char *name = path(p, "::");
    if (!is(p, "<")) return name;
    int end = skip_angles(p->tokens, p->pos);
    if (end < 0 || (strcmp(p->tokens[end].text, "(") && strcmp(p->tokens[end].text, "{") &&
                    strcmp(p->tokens[end].text, "::")))
        return name;
    parse_type_args(p, targs);
    if (accept(p, "::")) name = str_format("%s::%s", name, ident(p));
    return name;
}

static void parse_generics(Parser *p) {
    if (!accept(p, "<")) return;
    do {
        Loc loc = peek(p)->loc;
        char *name = ident(p);
        for (int i = 0; i < p->generics.len; i++)
            if (!strcmp(p->generics.items[i], name)) diag_error(loc, "name", "duplicate type parameter '%s'", name);
        vec_push(&p->generics, name);
    } while (accept(p, ","));
    close_angle(p);
}

static char *base_type_name(Parser *p) {
    if (is_primitive(peek(p))) return advance(p)->text;
    return path(p, "::");
}

static TypeExpr *parse_type(Parser *p) {
    TypeExpr *type = xalloc(sizeof *type);
    type->loc = peek(p)->loc;
    type->is_const = accept(p, "const");
    type->is_own = accept(p, "own");
    type->name = base_type_name(p);
    parse_type_args(p, &type->args);
    while (accept(p, "[")) {
        if (type->ndims == 4) syntax_error(p, "at most 4 array dimensions");
        type->dims[type->ndims++] = is(p, "]") ? NULL : parse_expr(p);
        expect(p, "]");
    }
    if (accept(p, "*")) {
        type->star = true;
        type->star_null = accept(p, "?");
    }
    if (accept(p, "&")) {
        type->amp = true;
        type->amp_null = accept(p, "?");
    }
    return type;
}

static bool looks_like_decl(Parser *p) {
    if (is(p, "const") || is(p, "own") || is(p, "auto") || is_primitive(peek(p))) return true;
    Token *t = p->tokens;
    int i = p->pos;
    if (t[i].kind != TOK_IDENT) return false;
    for (i++; !strcmp(t[i].text, "::") && t[i + 1].kind == TOK_IDENT; i += 2) {}
    if (!strcmp(t[i].text, "<") && (i = skip_angles(t, i)) < 0) return false;
    while (!strcmp(t[i].text, "[")) {
        int depth = 0;
        do {
            if (!strcmp(t[i].text, "[")) depth++;
            else if (!strcmp(t[i].text, "]")) depth--;
            i++;
        } while (depth && t[i].kind != TOK_EOF);
    }
    if (!strcmp(t[i].text, "*")) i++;
    if (!strcmp(t[i].text, "?")) i++;
    if (!strcmp(t[i].text, "&")) i++;
    if (!strcmp(t[i].text, "?")) i++;
    return t[i].kind == TOK_IDENT && (!strcmp(t[i + 1].text, "=") || !strcmp(t[i + 1].text, ";"));
}

static Expr *new_expr(ExprKind kind, Loc loc) {
    Expr *e = xalloc(sizeof *e);
    e->kind = kind;
    e->loc = loc;
    e->op = OP_NONE;
    return e;
}

static void parse_list(Parser *p, Vec *out, const char *close) {
    while (!accept(p, close)) {
        vec_push(out, parse_expr(p));
        if (!accept(p, ",")) {
            expect(p, close);
            break;
        }
    }
}

static Var *new_var(char *name, TypeExpr *texpr, Loc loc);

static Expr *parse_struct_body(Parser *p, char *name, Loc loc) {
    Expr *e = new_expr(EX_STRUCT_LIT, loc);
    e->name = name;
    expect(p, "{");
    while (!accept(p, "}")) {
        char *field = NULL;
        if (accept(p, ".")) {
            field = ident(p);
            expect(p, "=");
        }
        vec_push(&e->names, field);
        vec_push(&e->args, parse_expr(p));
        if (!accept(p, ",")) {
            expect(p, "}");
            break;
        }
    }
    return e;
}

static Expr *parse_new(Parser *p, Loc loc) {
    Expr *e = new_expr(EX_NEW, loc);
    TypeExpr *type = xalloc(sizeof *type);
    type->loc = peek(p)->loc;
    type->name = base_type_name(p);
    parse_type_args(p, &type->args);
    e->texpr = type;
    if (is(p, "{")) {
        e->lhs = parse_struct_body(p, type->name, type->loc);
        e->lhs->targs = type->args;
        return e;
    }
    while (accept(p, "[")) {
        Expr *dim = parse_expr(p);
        expect(p, "]");
        if (is(p, "(")) {
            e->kind = EX_NEW_SLICE;
            e->rhs = dim;
            break;
        }
        if (type->ndims == 4) syntax_error(p, "'('");
        type->dims[type->ndims++] = dim;
    }
    expect(p, "(");
    e->lhs = parse_expr(p);
    expect(p, ")");
    return e;
}

static Expr *parse_primary(Parser *p) {
    Token *tok = peek(p);
    Loc loc = tok->loc;
    Expr *e;
    switch (tok->kind) {
    case TOK_INT:
    case TOK_CHAR:
        advance(p);
        e = new_expr(EX_INT, loc);
        e->int_value = tok->int_value;
        e->is_char = tok->kind == TOK_CHAR;
        return e;
    case TOK_FLOAT:
        advance(p);
        e = new_expr(EX_FLOAT, loc);
        e->float_value = tok->float_value;
        return e;
    case TOK_STRING:
        advance(p);
        e = new_expr(EX_STR, loc);
        e->name = tok->text;
        e->str_len = tok->length;
        return e;
    default:
        break;
    }
    if (accept(p, "true") || accept(p, "false")) {
        e = new_expr(EX_BOOL, loc);
        e->int_value = tok->text[0] == 't';
        return e;
    }
    if (accept(p, "null")) return new_expr(EX_NULL, loc);
    if (accept(p, "(")) {
        e = parse_expr(p);
        expect(p, ")");
        return e;
    }
    if (accept(p, "new")) return parse_new(p, loc);
    if (accept(p, "forall") || accept(p, "exists")) {
        e = new_expr(tok->text[0] == 'f' ? EX_FORALL : EX_EXISTS, loc);
        expect(p, "(");
        Loc name_loc = peek(p)->loc;
        e->var = new_var(ident(p), NULL, name_loc);
        expect(p, "in");
        e->lhs = parse_expr(p);
        expect(p, "..");
        e->rhs = parse_expr(p);
        expect(p, ":");
        e->third = parse_expr(p);
        expect(p, ")");
        return e;
    }
    if (accept(p, "old")) {
        e = new_expr(EX_OLD, loc);
        expect(p, "(");
        e->lhs = parse_expr(p);
        expect(p, ")");
        return e;
    }
    if (accept(p, "[")) {
        e = new_expr(EX_ARRAY_LIT, loc);
        if (accept(p, "]")) return e;
        Expr *first = parse_expr(p);
        if (accept(p, ";")) {
            e->kind = EX_ARRAY_REPEAT;
            e->lhs = first;
            e->rhs = parse_expr(p);
            expect(p, "]");
            return e;
        }
        vec_push(&e->args, first);
        if (accept(p, ",")) parse_list(p, &e->args, "]");
        else expect(p, "]");
        return e;
    }
    if (tok->kind != TOK_IDENT) syntax_error(p, "expression");
    Vec targs = {0};
    char *name = qualified(p, &targs);
    if (is(p, "{")) {
        e = parse_struct_body(p, name, loc);
        e->targs = targs;
        return e;
    }
    e = new_expr(EX_NAME, loc);
    e->name = name;
    e->targs = targs;
    if (accept(p, "(")) {
        e->kind = EX_CALL;
        parse_list(p, &e->args, ")");
    }
    return e;
}

static Expr *parse_postfix(Parser *p) {
    Expr *e = parse_primary(p);
    for (;;) {
        Loc loc = peek(p)->loc;
        if (accept(p, ".")) {
            Expr *member = new_expr(EX_FIELD, loc);
            member->lhs = e;
            member->name = ident(p);
            if (accept(p, "(")) {
                member->kind = EX_METHOD;
                parse_list(p, &member->args, ")");
            }
            e = member;
        } else if (accept(p, "[")) {
            Expr *index = new_expr(EX_INDEX, loc);
            index->lhs = e;
            index->rhs = is(p, "..") ? NULL : parse_expr(p);
            if (accept(p, "..")) {
                index->kind = EX_SLICE;
                index->third = is(p, "]") ? NULL : parse_expr(p);
            }
            expect(p, "]");
            e = index;
        } else {
            return e;
        }
    }
}

static Expr *parse_unary(Parser *p) {
    Loc loc = peek(p)->loc;
    Op op = is(p, "-") ? OP_NEG : is(p, "!") ? OP_NOT : is(p, "~") ? OP_BNOT : OP_NONE;
    if (op != OP_NONE) {
        advance(p);
        Expr *e = new_expr(EX_UNARY, loc);
        e->op = op;
        e->lhs = parse_unary(p);
        return e;
    }
    if (accept(p, "*")) {
        Expr *e = new_expr(EX_DEREF, loc);
        e->lhs = parse_unary(p);
        return e;
    }
    return parse_postfix(p);
}

static Expr *parse_cast(Parser *p) {
    Expr *e = parse_unary(p);
    while (is(p, "as")) {
        Expr *cast = new_expr(EX_CAST, advance(p)->loc);
        cast->lhs = e;
        cast->texpr = xalloc(sizeof *cast->texpr);
        cast->texpr->loc = peek(p)->loc;
        cast->texpr->name = base_type_name(p);
        e = cast;
    }
    return e;
}

static const struct {
    const char *text;
    Op op;
    int level;
} binary_ops[] = {
    {"==>", OP_IMPLIES, 1}, {"||", OP_LOR, 2}, {"&&", OP_LAND, 3}, {"|", OP_OR, 4}, {"^", OP_XOR, 5},
    {"&", OP_AND, 6}, {"==", OP_EQ, 7}, {"!=", OP_NE, 7}, {"<", OP_LT, 8}, {"<=", OP_LE, 8},
    {">", OP_GT, 8}, {">=", OP_GE, 8}, {"<<", OP_SHL, 9}, {">>", OP_SHR, 9}, {"+", OP_ADD, 10},
    {"-", OP_SUB, 10}, {"+%", OP_WADD, 10}, {"-%", OP_WSUB, 10}, {"*", OP_MUL, 11}, {"/", OP_DIV, 11},
    {"%", OP_REM, 11}, {"*%", OP_WMUL, 11}};

static Expr *parse_binary(Parser *p, int min_level) {
    Expr *lhs = parse_cast(p);
    for (;;) {
        if (is(p, "is") && min_level <= 8) {
            Expr *e = new_expr(EX_IS, advance(p)->loc);
            e->lhs = lhs;
            e->name = path(p, "::");
            lhs = e;
            continue;
        }
        size_t i, count = sizeof binary_ops / sizeof *binary_ops;
        for (i = 0; i < count && !is(p, binary_ops[i].text); i++) {}
        if (i == count || binary_ops[i].level < min_level) return lhs;
        Expr *e = new_expr(EX_BINARY, advance(p)->loc);
        e->op = binary_ops[i].op;
        e->lhs = lhs;
        e->rhs = parse_binary(p, binary_ops[i].level + (e->op == OP_IMPLIES ? 0 : 1));
        lhs = e;
    }
}

static Expr *parse_expr(Parser *p) {
    Expr *e = parse_binary(p, 1);
    if (!is(p, "?")) return e;
    Expr *ternary = new_expr(EX_TERNARY, advance(p)->loc);
    ternary->lhs = e;
    ternary->rhs = parse_expr(p);
    expect(p, ":");
    ternary->third = parse_expr(p);
    return ternary;
}

static Expr *paren_expr(Parser *p) {
    expect(p, "(");
    Expr *e = parse_expr(p);
    expect(p, ")");
    return e;
}

static Stmt *new_stmt(StmtKind kind, Loc loc) {
    Stmt *s = xalloc(sizeof *s);
    s->kind = kind;
    s->loc = loc;
    s->op = OP_NONE;
    return s;
}

static Var *new_var(char *name, TypeExpr *texpr, Loc loc) {
    Var *var = xalloc(sizeof *var);
    var->name = name;
    var->texpr = texpr;
    var->loc = loc;
    return var;
}

static Stmt *parse_block(Parser *p) {
    Stmt *block = new_stmt(ST_BLOCK, peek(p)->loc);
    expect(p, "{");
    while (!accept(p, "}")) {
        if (peek(p)->kind == TOK_EOF) syntax_error(p, "'}'");
        vec_push(&block->body, parse_stmt(p));
    }
    return block;
}

static void parse_loop_spec(Parser *p, Stmt *loop) {
    for (;;) {
        if (accept(p, "invariant")) vec_push(&loop->invariants, paren_expr(p));
        else if (accept(p, "decreases")) loop->decreases = paren_expr(p);
        else return;
    }
}

static Stmt *parse_match(Parser *p, Loc loc) {
    Stmt *s = new_stmt(ST_MATCH, loc);
    s->expr = paren_expr(p);
    expect(p, "{");
    while (!accept(p, "}")) {
        Arm *arm = xalloc(sizeof *arm);
        arm->loc = peek(p)->loc;
        if (peek(p)->kind == TOK_IDENT && !strcmp(peek(p)->text, "_")) {
            advance(p);
            arm->wildcard = true;
        } else if (peek(p)->kind == TOK_IDENT) {
            arm->pattern = new_expr(EX_NAME, arm->loc);
            char *name = qualified(p, &arm->pattern->targs);
            arm->pattern->name = name;
            if (accept(p, "(")) {
                while (!accept(p, ")")) {
                    Loc bind_loc = peek(p)->loc;
                    vec_push(&arm->binds, new_var(ident(p), NULL, bind_loc));
                    if (!accept(p, ",")) {
                        expect(p, ")");
                        break;
                    }
                }
            }
        } else {
            arm->pattern = parse_unary(p);
        }
        expect(p, "=>");
        arm->body = parse_stmt(p);
        accept(p, ",");
        vec_push(&s->arms, arm);
    }
    return s;
}

static Stmt *parse_simple(Parser *p, Loc loc) {
    static const struct {
        const char *text;
        Op op;
    } assigns[] = {{"=", OP_NONE}, {"+=", OP_ADD}, {"-=", OP_SUB}, {"*=", OP_MUL}, {"/=", OP_DIV},
                   {"%=", OP_REM}, {"&=", OP_AND}, {"|=", OP_OR}, {"^=", OP_XOR}, {"<<=", OP_SHL},
                   {">>=", OP_SHR}, {"+%=", OP_WADD}, {"-%=", OP_WSUB}, {"*%=", OP_WMUL}};
    Expr *e = parse_expr(p);
    for (size_t i = 0; i < sizeof assigns / sizeof *assigns; i++) {
        if (!accept(p, assigns[i].text)) continue;
        Stmt *s = new_stmt(ST_ASSIGN, loc);
        s->target = e;
        s->op = assigns[i].op;
        s->expr = parse_expr(p);
        expect(p, ";");
        return s;
    }
    if (is(p, "++") || is(p, "--")) {
        Stmt *s = new_stmt(ST_ASSIGN, loc);
        s->target = e;
        s->op = advance(p)->text[0] == '+' ? OP_ADD : OP_SUB;
        s->expr = new_expr(EX_INT, loc);
        s->expr->int_value = 1;
        expect(p, ";");
        return s;
    }
    Stmt *s = new_stmt(ST_EXPR, loc);
    s->expr = e;
    expect(p, ";");
    return s;
}

static Stmt *parse_stmt(Parser *p) {
    Loc loc = peek(p)->loc;
    Stmt *s;
    if (is(p, "{")) return parse_block(p);
    if (accept(p, "if")) {
        s = new_stmt(ST_IF, loc);
        s->expr = paren_expr(p);
        s->then_branch = parse_block(p);
        if (accept(p, "else")) s->else_branch = is(p, "if") ? parse_stmt(p) : parse_block(p);
        return s;
    }
    if (accept(p, "while")) {
        s = new_stmt(ST_WHILE, loc);
        s->expr = paren_expr(p);
        parse_loop_spec(p, s);
        s->then_branch = parse_block(p);
        return s;
    }
    if (accept(p, "for")) {
        s = new_stmt(ST_FOR, loc);
        expect(p, "(");
        TypeExpr *type = parse_type(p);
        Loc name_loc = peek(p)->loc;
        s->var = new_var(ident(p), type, name_loc);
        expect(p, "in");
        s->expr = parse_expr(p);
        expect(p, "..");
        s->upper = parse_expr(p);
        expect(p, ")");
        parse_loop_spec(p, s);
        s->then_branch = parse_block(p);
        return s;
    }
    if (accept(p, "match")) return parse_match(p, loc);
    if (accept(p, "return")) {
        s = new_stmt(ST_RETURN, loc);
        if (!is(p, ";")) s->expr = parse_expr(p);
        expect(p, ";");
        return s;
    }
    if (accept(p, "break") || accept(p, "continue")) {
        s = new_stmt(p->tokens[p->pos - 1].text[0] == 'b' ? ST_BREAK : ST_CONTINUE, loc);
        expect(p, ";");
        return s;
    }
    if (accept(p, "delete")) {
        s = new_stmt(ST_DELETE, loc);
        s->expr = parse_expr(p);
        expect(p, ";");
        return s;
    }
    if (is(p, "fold") || is(p, "unfold")) {
        s = new_stmt(advance(p)->text[0] == 'f' ? ST_FOLD : ST_UNFOLD, loc);
        s->expr = parse_expr(p);
        expect(p, ";");
        return s;
    }
    if (accept(p, "assert")) {
        s = new_stmt(ST_ASSERT, loc);
        s->expr = paren_expr(p);
        expect(p, ";");
        return s;
    }
    if (looks_like_decl(p)) {
        s = new_stmt(ST_DECL, loc);
        TypeExpr *type = NULL;
        if (!accept(p, "auto")) type = parse_type(p);
        Loc name_loc = peek(p)->loc;
        s->var = new_var(ident(p), type, name_loc);
        if (!accept(p, "=")) {
            diag_error(name_loc, "syntax", "variable '%s' must be initialized", s->var->name);
            longjmp(p->recover, 1);
        }
        s->expr = parse_expr(p);
        expect(p, ";");
        return s;
    }
    return parse_simple(p, loc);
}

static void parse_params(Parser *p, Vec *params) {
    expect(p, "(");
    while (!accept(p, ")")) {
        TypeExpr *type = parse_type(p);
        Loc loc = peek(p)->loc;
        Var *param = new_var(ident(p), type, loc);
        if (accept(p, "where")) param->where = parse_expr(p);
        vec_push(params, param);
        if (!accept(p, ",")) {
            expect(p, ")");
            break;
        }
    }
}

static void parse_contracts(Parser *p, Func *func) {
    for (;;) {
        if (accept(p, "requires")) vec_push(&func->preconds, paren_expr(p));
        else if (accept(p, "ensures")) vec_push(&func->postconds, paren_expr(p));
        else if (accept(p, "decreases")) func->decreases = paren_expr(p);
        else if (accept(p, "diverges")) func->diverges = true;
        else return;
    }
}

static Func *parse_func_tail(Parser *p, TypeExpr *ret, char *name, Loc loc) {
    Func *func = xalloc(sizeof *func);
    func->name = name;
    func->loc = loc;
    func->ret_texpr = ret;
    parse_params(p, &func->params);
    return func;
}

static StructDecl *parse_struct(Parser *p, Loc loc) {
    StructDecl *sd = xalloc(sizeof *sd);
    sd->loc = loc;
    sd->name = ident(p);
    parse_generics(p);
    expect(p, "{");
    while (!accept(p, "}")) {
        if (accept(p, "invariant")) {
            vec_push(&sd->invariants, paren_expr(p));
            expect(p, ";");
            continue;
        }
        bool is_static = accept(p, "static");
        TypeExpr *type = parse_type(p);
        Loc name_loc = peek(p)->loc;
        char *name = ident(p);
        if (is(p, "(")) {
            Func *method = parse_func_tail(p, type, name, name_loc);
            method->owner = sd;
            method->is_static = is_static;
            method->const_method = accept(p, "const");
            parse_contracts(p, method);
            method->body = parse_block(p);
            vec_push(&sd->methods, method);
        } else {
            Field *field = xalloc(sizeof *field);
            field->name = name;
            field->loc = name_loc;
            field->texpr = type;
            if (accept(p, "where")) field->where = parse_expr(p);
            expect(p, ";");
            vec_push(&sd->fields, field);
        }
    }
    accept(p, ";");
    return sd;
}

static EnumDecl *parse_enum(Parser *p, Loc loc) {
    EnumDecl *ed = xalloc(sizeof *ed);
    ed->loc = loc;
    ed->name = ident(p);
    parse_generics(p);
    expect(p, "{");
    while (!accept(p, "}")) {
        Variant *variant = xalloc(sizeof *variant);
        variant->loc = peek(p)->loc;
        variant->name = ident(p);
        variant->owner = ed;
        variant->index = ed->variants.len;
        if (accept(p, "(")) {
            while (!accept(p, ")")) {
                vec_push(&variant->texprs, parse_type(p));
                if (peek(p)->kind == TOK_IDENT) advance(p);
                if (!accept(p, ",")) {
                    expect(p, ")");
                    break;
                }
            }
        }
        if (accept(p, "=")) variant->value_expr = parse_expr(p);
        vec_push(&ed->variants, variant);
        if (!accept(p, ",")) {
            expect(p, "}");
            break;
        }
    }
    accept(p, ";");
    return ed;
}

static void add_decl(Parser *p, DeclKind kind, char *ns, char *name, Loc loc, void *node, bool is_private,
                     Decl **out) {
    Decl *decl = xalloc(sizeof *decl);
    decl->kind = kind;
    decl->name = name;
    decl->ns = ns;
    decl->full_name = ns[0] ? str_format("%s::%s", ns, name) : name;
    decl->loc = loc;
    decl->node = node;
    decl->module = p->module;
    decl->is_private = is_private;
    decl->generics = p->generics;
    decl->start = p->start;
    vec_push(&p->module->decls, decl);
    if (out) *out = decl;
}

static void parse_item(Parser *p, char *ns) {
    Loc loc = peek(p)->loc;
    p->start = p->pos;
    p->generics = (Vec){0};
    bool is_pub = accept(p, "pub");
    if (accept(p, "import")) {
        Import *import = xalloc(sizeof *import);
        import->loc = loc;
        import->is_pub = is_pub;
        import->is_string = peek(p)->kind == TOK_STRING;
        import->path = import->is_string ? advance(p)->text : path(p, ".");
        expect(p, ";");
        vec_push(&p->module->imports, import);
        return;
    }
    if (is_pub) syntax_error(p, "'import' after 'pub'");
    if (accept(p, "using")) {
        vec_push(&p->module->usings, path(p, "::"));
        expect(p, ";");
        return;
    }
    if (accept(p, "namespace")) {
        char *name = path(p, "::");
        char *inner = ns[0] ? str_format("%s::%s", ns, name) : name;
        expect(p, "{");
        while (!accept(p, "}")) {
            if (peek(p)->kind == TOK_EOF) syntax_error(p, "'}'");
            parse_item(p, inner);
        }
        return;
    }
    bool is_private = accept(p, "private");
    Decl *decl;
    if (accept(p, "struct")) {
        StructDecl *sd = parse_struct(p, loc);
        add_decl(p, DECL_STRUCT, ns, sd->name, sd->loc, sd, is_private, NULL);
    } else if (accept(p, "enum")) {
        EnumDecl *ed = parse_enum(p, loc);
        add_decl(p, DECL_ENUM, ns, ed->name, ed->loc, ed, is_private, NULL);
    } else if (accept(p, "type")) {
        char *name = ident(p);
        expect(p, "=");
        add_decl(p, DECL_ALIAS, ns, name, loc, NULL, is_private, &decl);
        decl->texpr = parse_type(p);
        if (accept(p, "where")) decl->where = parse_expr(p);
        expect(p, ";");
    } else if (accept(p, "predicate")) {
        Loc name_loc = peek(p)->loc;
        char *name = ident(p);
        parse_generics(p);
        Func *func = parse_func_tail(p, NULL, name, name_loc);
        func->is_predicate = true;
        expect(p, "{");
        func->assertion = parse_expr(p);
        accept(p, ";");
        expect(p, "}");
        add_decl(p, DECL_FUNC, ns, name, name_loc, func, is_private, NULL);
    } else if (accept(p, "const")) {
        TypeExpr *type = parse_type(p);
        char *name = ident(p);
        expect(p, "=");
        add_decl(p, DECL_CONST, ns, name, loc, NULL, is_private, &decl);
        decl->texpr = type;
        decl->value = parse_expr(p);
        expect(p, ";");
    } else {
        bool is_extern = accept(p, "extern");
        TypeExpr *ret = parse_type(p);
        Loc name_loc = peek(p)->loc;
        char *name = ident(p);
        parse_generics(p);
        Func *func = parse_func_tail(p, ret, name, name_loc);
        func->is_extern = is_extern;
        parse_contracts(p, func);
        if (is_extern) expect(p, ";");
        else func->body = parse_block(p);
        add_decl(p, DECL_FUNC, ns, name, name_loc, func, is_private, NULL);
    }
}

Decl *parse_again(const Decl *decl) {
    Module *module = decl->module;
    Parser *p = xalloc(sizeof *p);
    p->module = module;
    p->tokens = module->tokens;
    p->pos = decl->start;
    Vec decls = module->decls;
    module->decls = (Vec){0};
    parse_item(p, decl->ns);
    Decl *fresh = module->decls.items[0];
    module->decls = decls;
    return fresh;
}

void parse_module(Module *module) {
    Parser *p = xalloc(sizeof *p);
    p->module = module;
    p->tokens = module->tokens = lex(&module->source);
    if (setjmp(p->recover)) return;
    while (peek(p)->kind != TOK_EOF) parse_item(p, "");
}
