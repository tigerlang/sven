#include "verify.h"

static Term both(Term guard, Term extra) { return guard ? t_and(guard, extra) : extra; }

static Term unreachable_under(Term guard) { return guard ? t_not(guard) : term_bool(false); }

bool check_live(Verifier *v, const SVal *value, Loc loc, const char *name) {
    if (v->spec) return true;
    if (!value->gone) {
        v->separation_proofs++;
        return true;
    }
    prove(v, term_bool(false), loc, "separation", NULL, "use of '%s' after it was %s", name,
          value->gone == FREED ? "deleted" : "moved");
    return false;
}

void heap_unfold(Verifier *v, const Place *pointer, Loc loc, Expr *context) {
    SVal *ptr = read_place(v, pointer);
    if (!v->spec) {
        const char *name = context->kind == EX_VAR ? context->var->name
                           : context->kind == EX_FIELD ? context->name
                                                       : "pointer";
        check_live(v, ptr, loc, name);
        prove(v, t_ne(ptr->term, term_int(0)), loc, "separation", context, "possible null pointer dereference");
    }
    if (ptr->chunk >= 0) return;
    SVal *content = sv_fresh(v, ptr->type->elem, "cell");
    rank_below(v, content, ptr);
    SVal *open = sv_dup(ptr);
    open->chunk = heap_add(v->st, content);
    write_place(v, pointer, open);
}

void check_no_resources(Verifier *v, SVal *value, Term guard, Loc loc, const char *name, const char *reason) {
    if (!value || !type_is_linear(value->type) || value->type->kind == TY_REF) return;
    if (value->kind == SV_STRUCT) {
        for (int i = 0; i < value->nitems; i++) {
            Field *field = value->type->sd->fields.items[i];
            check_no_resources(v, value->items[i], guard, loc, str_format("%s.%s", name, field->name), reason);
        }
        return;
    }
    if (value->gone) return;
    Term empty = value->kind == SV_PTR ? t_eq(value->term, term_int(0)) : term_bool(false);
    prove(v, guard ? t_implies(guard, empty) : empty, loc, "separation", NULL, "memory leak: '%s' %s", name, reason);
}

static void check_intact(Verifier *v, SVal *value, Term guard, Loc loc, const char *name) {
    if (value->kind == SV_STRUCT) {
        for (int i = 0; i < value->nitems; i++) {
            Field *field = value->type->sd->fields.items[i];
            check_intact(v, value->items[i], guard, loc, str_format("%s.%s", name, field->name));
        }
        return;
    }
    if (!type_is_linear(value->type) && value->kind != SV_PTR) return;
    if (value->gone) {
        prove(v, unreachable_under(guard), loc, "separation", NULL, "'%s' was %s and not restored", name,
              value->gone == FREED ? "deleted" : "moved out");
    } else if (value->kind == SV_PTR && value->chunk >= 0) {
        check_intact(v, v->st->heap[value->chunk], both(guard, t_ne(value->term, term_int(0))), loc, name);
    }
}

void check_sealed(Verifier *v, SVal *value, Term guard, Loc loc, const char *name) {
    check_intact(v, value, guard, loc, name);
    check_invariants(v, value, guard, loc, NULL);
}

void check_disjoint(Verifier *v, const Place *a, const Place *b, Loc loc, const char *name) {
    if (a->var != b->var) {
        v->separation_proofs++;
        return;
    }
    Term overlap = term_bool(true);
    for (int i = 0; i < a->len && i < b->len; i++) {
        const Step *x = &a->steps[i], *y = &b->steps[i];
        if (x->kind != y->kind || (x->kind == STEP_FIELD && x->field != y->field)) {
            v->separation_proofs++;
            return;
        }
        if (x->kind == STEP_INDEX) overlap = t_and(overlap, t_and(t_lt(x->lo, y->hi), t_lt(y->lo, x->hi)));
    }
    prove(v, t_not(overlap), loc, "separation", NULL,
          "aliasing: '%s' is passed mutably while another argument may refer to the same memory", name);
}

SVal *havoc_path(Verifier *v, SVal *value, const Place *path, int depth) {
    if (!value) return NULL;
    if (depth == path->len) return sv_refresh(v, value);
    switch (path->steps[depth].kind) {
    case STEP_FIELD: {
        SVal *copy = sv_dup(value);
        int field = path->steps[depth].field;
        copy->items[field] = havoc_path(v, copy->items[field], path, depth + 1);
        return copy;
    }
    case STEP_DEREF:
        if (value->chunk >= 0) {
            SVal *content = havoc_path(v, v->st->heap[value->chunk], path, depth + 1);
            v->st->heap[value->chunk] = content;
        }
        return value;
    default: {
        SVal *copy = sv_dup(value);
        copy->content = content_base(element_type(value->type));
        return copy;
    }
    }
}
