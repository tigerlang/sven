#include "verify.h"

static Term guarded(const Chunk *chunk, Term goal) { return chunk->guard ? t_and(chunk->guard, goal) : goal; }

static bool holds(Verifier *v, Term goal) {
    return solver_prove(v->st->facts, v->st->nfacts, goal, NULL, 0, NULL);
}

static int match_chunk(Verifier *v, Chunk **chunks, int count, const Func *pred, const StructDecl *sd, Term *args,
                       int nargs) {
    for (int exact = 1; exact >= 0; exact--) {
        for (int i = 0; i < count; i++) {
            Chunk *chunk = chunks[i];
            if (chunk->pred != pred || chunk->sd != sd) continue;
            if (exact) {
                bool same = !chunk->guard;
                for (int a = 0; a < nargs; a++) same &= term_same(chunk->args[a], args[a]);
                if (same) return i;
                continue;
            }
            Term equal = term_bool(true);
            for (int a = 0; a < nargs; a++) equal = t_and(equal, t_eq(chunk->args[a], args[a]));
            if (holds(v, guarded(chunk, equal))) return i;
        }
    }
    return -1;
}

static void add_cell(Verifier *v, StructDecl *sd, Term address, SVal *value) {
    assume(v, t_ne(address, term_int(0)));
    for (int i = 0; i < v->st->nchunks; i++) {
        Chunk *other = v->st->chunks[i];
        if (other->sd != sd) continue;
        Term distinct = t_ne(address, other->args[0]);
        assume(v, other->guard ? t_implies(other->guard, distinct) : distinct);
    }
    Chunk *chunk = xalloc(sizeof *chunk);
    chunk->sd = sd;
    chunk->nargs = 1;
    chunk->args = xcopy(&address, sizeof address);
    chunk->value = value;
    chunk_add(v->st, chunk);
}

static void add_instance(Verifier *v, Func *pred, Term *args) {
    Chunk *chunk = xalloc(sizeof *chunk);
    chunk->pred = pred;
    chunk->args = args;
    chunk->nargs = pred->params.len;
    chunk_add(v->st, chunk);
}

int access_cell(Verifier *v, StructDecl *sd, Term address, Loc loc, const char *name) {
    Chunk **chunks = v->view ? v->view : v->st->chunks;
    int count = v->view ? v->nview : v->st->nchunks;
    int found = match_chunk(v, chunks, count, NULL, sd, &address, 1);
    if (found >= 0) {
        if (!v->spec) v->separation_proofs++;
        return found;
    }
    diag_error(loc, "separation", "no permission to access '%s'; 'acc' or 'unfold' is required", name);
    Chunk *chunk = xalloc(sizeof *chunk);
    chunk->sd = sd;
    chunk->nargs = 1;
    chunk->args = xcopy(&address, sizeof address);
    chunk->value = sv_fresh(v, sd->type, "cell");
    if (!v->view) {
        chunk_add(v->st, chunk);
        return v->st->nchunks - 1;
    }
    v->view = xgrow(v->view, v->nview + 1, sizeof *v->view);
    v->view[v->nview] = chunk;
    return v->nview++;
}

SVal *allocate_cell(Verifier *v, Type *type, SVal *content) {
    Term address = term_var(false, "addr");
    assume(v, t_gt(address, term_int(0)));
    add_cell(v, type->elem->sd, address, content);
    return sv_scalar(type, address);
}

void release_cell(Verifier *v, StructDecl *sd, Term address, Loc loc, const char *name) {
    if (holds(v, t_eq(address, term_int(0)))) return;
    int found = match_chunk(v, v->st->chunks, v->st->nchunks, NULL, sd, &address, 1);
    if (found < 0) {
        diag_error(loc, "separation", "'%s' is deleted without permission (double free or not held)", name);
        return;
    }
    v->separation_proofs++;
    chunk_remove(v->st, found);
}

static bool spatial(const Expr *e) {
    switch (e->kind) {
    case EX_ACC:
    case EX_PRED: return true;
    case EX_BINARY:
        if (e->op == OP_LAND) return spatial(e->lhs) || spatial(e->rhs);
        return e->op == OP_IMPLIES && spatial(e->rhs);
    case EX_TERNARY: return spatial(e->rhs) || spatial(e->third);
    default: return false;
    }
}

static Term *instance_args(Verifier *v, const Expr *e) {
    Term *args = xalloc(sizeof *args * (e->args.len + 1));
    for (int i = 0; i < e->args.len; i++) args[i] = spec_term(v, e->args.items[i]);
    return args;
}

typedef struct {
    SVal **vars;
    int nvars;
} Frame;

static Frame enter_predicate(Verifier *v, Func *pred, Term *args) {
    Frame saved = {v->st->vars, v->st->nvars};
    SVal **vars = xalloc(sizeof *vars * (pred->nvars + 1));
    for (int i = 0; i < pred->params.len; i++) vars[i] = sv_scalar(((Var *)pred->params.items[i])->type, args[i]);
    v->st->vars = vars;
    v->st->nvars = pred->nvars;
    return saved;
}

static void leave_predicate(Verifier *v, Frame saved) {
    v->st->vars = saved.vars;
    v->st->nvars = saved.nvars;
}

static void prune(Verifier *v) {
    for (int i = v->st->nchunks - 1; i >= 0; i--)
        if (v->st->chunks[i]->guard && holds(v, t_not(v->st->chunks[i]->guard))) chunk_remove(v->st, i);
}

static void branch(Verifier *v, const Expr *cond_expr, const Expr *then_part, const Expr *else_part, Loc loc,
                   const char *what) {
    Term cond = spec_term(v, (Expr *)cond_expr);
    bool producing = !what;
    const Expr *only = NULL;
    bool decided = true;
    if (holds(v, cond)) only = then_part;
    else if (holds(v, t_not(cond))) only = else_part;
    else decided = false;
    if (decided) {
        if (only && producing) produce(v, (Expr *)only);
        else if (only) consume(v, (Expr *)only, loc, what);
        return;
    }
    int mark = v->st->nfacts;
    State *other = state_clone(v->st), *first;
    state_assume(v->st, cond);
    if (producing) produce(v, (Expr *)then_part);
    else consume(v, (Expr *)then_part, loc, what);
    first = v->st;
    v->st = other;
    state_assume(v->st, t_not(cond));
    if (else_part && producing) produce(v, (Expr *)else_part);
    else if (else_part) consume(v, (Expr *)else_part, loc, what);
    State *branches[] = {first, v->st};
    v->st = state_merge(v, branches, 2, mark, NULL, NULL, loc);
    prune(v);
}

void produce(Verifier *v, Expr *e) {
    if (!spatial(e)) {
        assume(v, spec_term(v, e));
    } else if (e->kind == EX_ACC) {
        Term address = spec_term(v, e->lhs);
        StructDecl *sd = e->lhs->type->elem->sd;
        add_cell(v, sd, address, sv_fresh(v, sd->type, "cell"));
    } else if (e->kind == EX_PRED) {
        add_instance(v, e->func, instance_args(v, e));
    } else if (e->kind == EX_TERNARY) {
        branch(v, e->lhs, e->rhs, e->third, e->loc, NULL);
    } else if (e->op == OP_IMPLIES) {
        branch(v, e->lhs, e->rhs, NULL, e->loc, NULL);
    } else {
        produce(v, e->lhs);
        produce(v, e->rhs);
    }
}

void consume(Verifier *v, Expr *e, Loc loc, const char *what) {
    if (!spatial(e)) {
        prove(v, spec_term(v, e), loc, "refinement", e, "%s", what);
    } else if (e->kind == EX_ACC) {
        Term address = spec_term(v, e->lhs);
        int found = match_chunk(v, v->st->chunks, v->st->nchunks, NULL, e->lhs->type->elem->sd, &address, 1);
        if (found < 0) diag_error(loc, "separation", "%s: missing 'acc' permission", what);
        else chunk_remove(v->st, found), v->separation_proofs++;
    } else if (e->kind == EX_PRED) {
        Term *args = instance_args(v, e);
        int found = match_chunk(v, v->st->chunks, v->st->nchunks, e->func, NULL, args, e->args.len);
        if (found < 0) diag_error(loc, "separation", "%s: missing predicate '%s'", what, e->func->name);
        else chunk_remove(v->st, found), v->separation_proofs++;
    } else if (e->kind == EX_TERNARY) {
        branch(v, e->lhs, e->rhs, e->third, loc, what);
    } else if (e->op == OP_IMPLIES) {
        branch(v, e->lhs, e->rhs, NULL, loc, what);
    } else {
        consume(v, e->lhs, loc, what);
        consume(v, e->rhs, loc, what);
    }
}

void produce_all(Verifier *v, const Vec *assertions) {
    for (int i = 0; i < assertions->len; i++) produce(v, assertions->items[i]);
}

void consume_all(Verifier *v, const Vec *assertions, Loc loc, const char *what) {
    Chunk **saved = v->view;
    int nsaved = v->nview;
    v->nview = v->st->nchunks;
    v->view = xalloc(sizeof *v->view * (v->nview + 1));
    if (v->nview) memcpy(v->view, v->st->chunks, sizeof *v->view * v->nview);
    for (int i = 0; i < assertions->len; i++) {
        Expr *assertion = assertions->items[i];
        consume(v, assertion, loc.source ? loc : assertion->loc, what);
    }
    v->view = saved;
    v->nview = nsaved;
}

void fold_predicate(Verifier *v, Expr *e, bool unfold) {
    Func *pred = e->func;
    Term *args = instance_args(v, e);
    if (unfold) {
        int found = match_chunk(v, v->st->chunks, v->st->nchunks, pred, NULL, args, e->args.len);
        if (found < 0) {
            diag_error(e->loc, "separation", "cannot unfold '%s': the predicate is not held", pred->name);
            return;
        }
        v->separation_proofs++;
        chunk_remove(v->st, found);
    }
    Frame saved = enter_predicate(v, pred, args);
    if (unfold) {
        produce(v, pred->assertion);
    } else {
        Vec body = {0};
        vec_push(&body, pred->assertion);
        consume_all(v, &body, e->loc, str_format("cannot fold '%s'", pred->name));
    }
    leave_predicate(v, saved);
    if (!unfold) add_instance(v, pred, args);
}

void check_predicate(Verifier *v, Func *pred) {
    Term *args = xalloc(sizeof *args * (pred->params.len + 1));
    for (int i = 0; i < pred->params.len; i++) {
        Var *param = pred->params.items[i];
        args[i] = sv_fresh(v, param->type, param->name)->term;
    }
    Frame saved = enter_predicate(v, pred, args);
    produce(v, pred->assertion);
    leave_predicate(v, saved);
    if (solver_quick(v->st->facts, v->st->nfacts, term_bool(false))) diag_warning(pred->loc, "predicate '%s' is contradictory", pred->name);
}

void check_no_chunks(Verifier *v, Loc loc, const char *when) {
    for (int i = 0; i < v->st->nchunks; i++) {
        Chunk *chunk = v->st->chunks[i];
        Term released = chunk->guard ? t_not(chunk->guard) : term_bool(false);
        if (chunk->pred)
            prove(v, released, loc, "separation", NULL, "memory leak: predicate '%s' is still held %s",
                  chunk->pred->name, when);
        else
            prove(v, released, loc, "separation", NULL, "memory leak: a '%s' cell is still held %s", chunk->sd->name,
                  when);
    }
    v->st->nchunks = 0;
}
