#include "verify.h"

struct Content {
    enum { C_BASE, C_FILL, C_STORE, C_HAVOC, C_ITE } kind;
    Term fun, value, index, lo, hi, cond;
    Content *prev, *other;
};

State *state_clone(const State *st) {
    State *copy = xcopy(st, sizeof *st);
    copy->vars = xcopy(st->vars, sizeof *st->vars * st->nvars);
    copy->heap_cap = st->nheap + 8;
    copy->heap = xalloc(sizeof *copy->heap * copy->heap_cap);
    if (st->nheap) memcpy(copy->heap, st->heap, sizeof *st->heap * st->nheap);
    copy->facts_cap = st->nfacts + 32;
    copy->facts = xalloc(sizeof *copy->facts * copy->facts_cap);
    if (st->nfacts) memcpy(copy->facts, st->facts, sizeof *st->facts * st->nfacts);
    copy->chunks_cap = st->nchunks + 8;
    copy->chunks = xalloc(sizeof *copy->chunks * copy->chunks_cap);
    if (st->nchunks) memcpy(copy->chunks, st->chunks, sizeof *st->chunks * st->nchunks);
    return copy;
}

void chunk_add(State *st, Chunk *chunk) {
    if (st->nchunks == st->chunks_cap) {
        st->chunks_cap = st->chunks_cap * 2 + 8;
        st->chunks = xgrow(st->chunks, st->chunks_cap, sizeof *st->chunks);
    }
    st->chunks[st->nchunks++] = chunk;
}

void chunk_remove(State *st, int index) {
    st->nchunks--;
    memmove(st->chunks + index, st->chunks + index + 1, sizeof *st->chunks * (st->nchunks - index));
}

void assume(Verifier *v, Term fact) {
    if (v->bound.len) v->bound_facts = v->bound_facts ? t_and(v->bound_facts, fact) : fact;
    else state_assume(v->st, fact);
}

void rank_fresh(Verifier *v, SVal *pointer) {
    pointer->rank = term_var(false, "rank");
    assume(v, t_ge(pointer->rank, term_int(0)));
    assume(v, t_eq(t_eq(pointer->term, term_int(0)), t_eq(pointer->rank, term_int(0))));
}

void rank_below(Verifier *v, const SVal *content, const SVal *pointer) {
    if (!content) return;
    if (content->kind == SV_STRUCT) {
        for (int i = 0; i < content->nitems; i++) rank_below(v, content->items[i], pointer);
    } else if (content->kind == SV_PTR && content->rank && !content->gone) {
        assume(v, t_implies(t_ne(pointer->term, term_int(0)), t_lt(content->rank, pointer->rank)));
    }
}

void state_assume(State *st, Term fact) {
    if (st->nfacts == st->facts_cap) {
        st->facts_cap = st->facts_cap * 2 + 32;
        st->facts = realloc(st->facts, sizeof *st->facts * st->facts_cap);
    }
    st->facts[st->nfacts++] = fact;
}

void state_assume_under(State *st, Term guard, Term fact) {
    state_assume(st, guard ? t_implies(guard, fact) : fact);
}

static int next_chunk;

void heap_reset(void) { next_chunk = 0; }

static void heap_reserve(State *st, int count) {
    if (count > st->heap_cap) {
        st->heap_cap = count * 2 + 8;
        st->heap = xgrow(st->heap, st->heap_cap, sizeof *st->heap);
    }
    while (st->nheap < count) st->heap[st->nheap++] = NULL;
}

int heap_add(State *st, SVal *value) {
    int index = next_chunk++;
    heap_reserve(st, index + 1);
    st->heap[index] = value;
    return index;
}

SVal *sv_new(SKind kind, Type *type) {
    SVal *value = xalloc(sizeof *value);
    value->kind = kind;
    value->type = type;
    value->chunk = -1;
    return value;
}

SVal *sv_dup(const SVal *value) {
    SVal *copy = xcopy(value, sizeof *value);
    if (value->nitems) copy->items = xcopy(value->items, sizeof *value->items * value->nitems);
    return copy;
}

SVal *sv_scalar(Type *type, Term term) {
    SVal *value = sv_new(SV_SCALAR, type);
    value->term = term;
    return value;
}

int payload_offset(const Variant *variant) {
    int offset = 0;
    for (int i = 0; i < variant->index; i++) offset += ((Variant *)variant->owner->variants.items[i])->types.len;
    return offset;
}

static Content *content_new(int kind) {
    Content *content = xalloc(sizeof *content);
    content->kind = kind;
    return content;
}

Content *content_base(Type *elem) {
    Content *content = content_new(C_BASE);
    content->fun = term_fun(1, elem->kind == TY_BOOL, "elems");
    return content;
}

Content *content_fill(Term value) {
    Content *content = content_new(C_FILL);
    content->value = value;
    return content;
}

Content *content_store(Content *prev, Term index, Term value) {
    Content *content = content_new(C_STORE);
    content->prev = prev;
    content->index = index;
    content->value = value;
    return content;
}

Content *content_havoc(Content *prev, Term lo, Term hi, Content *fresh) {
    Content *content = content_new(C_HAVOC);
    content->prev = prev;
    content->other = fresh;
    content->lo = lo;
    content->hi = hi;
    return content;
}

Content *content_ite(Term cond, Content *then_content, Content *else_content) {
    Content *content = content_new(C_ITE);
    content->cond = cond;
    content->prev = then_content;
    content->other = else_content;
    return content;
}

Term content_load(const Content *content, Term index) {
    switch (content->kind) {
    case C_BASE: return term_app(content->fun, index);
    case C_FILL: return content->value;
    case C_STORE:
        return term_ite(t_eq(index, content->index), content->value, content_load(content->prev, index));
    case C_HAVOC:
        return term_ite(t_and(t_le(content->lo, index), t_lt(index, content->hi)),
                        content_load(content->other, index), content_load(content->prev, index));
    default:
        return term_ite(content->cond, content_load(content->prev, index), content_load(content->other, index));
    }
}

Type *element_type(Type *type) {
    static Type byte = {.kind = TY_INT, .bits = 8};
    return type->kind == TY_STR ? &byte : type->elem;
}

SVal *sv_fresh(Verifier *v, Type *type, const char *name) {
    SVal *value;
    switch (type->kind) {
    case TY_STRUCT: {
        value = sv_new(SV_STRUCT, type);
        value->nitems = type->sd->fields.len;
        value->items = xalloc(sizeof *value->items * value->nitems);
        for (int i = 0; i < value->nitems; i++) {
            Field *field = type->sd->fields.items[i];
            value->items[i] = sv_fresh(v, field->type, field->name);
        }
        break;
    }
    case TY_ENUM:
        value = sv_new(SV_ENUM, type);
        value->term = term_var(false, name);
        for (int i = 0; i < type->ed->variants.len; i++)
            value->nitems += ((Variant *)type->ed->variants.items[i])->types.len;
        value->items = xalloc(sizeof *value->items * value->nitems);
        break;
    case TY_ARRAY:
    case TY_SLICE:
    case TY_OWNSLICE:
    case TY_STR:
        value = sv_new(SV_VIEW, type);
        value->len = type->kind == TY_ARRAY ? term_int((int64_t)type->len) : term_var(false, "len");
        value->offset = term_int(0);
        value->content = content_base(element_type(type));
        break;
    case TY_PTR:
    case TY_REF:
        value = sv_new(SV_PTR, type);
        value->term = term_var(false, name);
        rank_fresh(v, value);
        break;
    case TY_RAW: value = sv_scalar(type, term_var(false, name)); break;
    default:
        value = sv_scalar(type, term_var(type->kind == TY_BOOL, name));
        break;
    }
    assume_type(v, value, type);
    return value;
}

SVal *sv_refresh(Verifier *v, SVal *value) {
    if (value->kind == SV_STRUCT && type_is_linear(value->type)) {
        SVal *copy = sv_dup(value);
        for (int i = 0; i < copy->nitems; i++) copy->items[i] = sv_refresh(v, copy->items[i]);
        for (int i = 0; i < value->type->sd->invariants.len; i++)
            state_assume(v->st, predicate_term(v, value->type->sd->invariants.items[i], copy));
        return copy;
    }
    SVal *fresh = sv_fresh(v, value->type, "havoc");
    fresh->gone = value->gone;
    return fresh;
}

SVal *sv_gone(SVal *value, int reason) {
    SVal *copy = sv_dup(value);
    if (value->kind == SV_PTR || (value->kind == SV_VIEW && value->type->kind == TY_OWNSLICE)) {
        copy->gone = reason;
        copy->chunk = -1;
    } else if (value->kind == SV_STRUCT) {
        for (int i = 0; i < copy->nitems; i++)
            if (type_is_linear(copy->items[i]->type)) copy->items[i] = sv_gone(copy->items[i], reason);
    }
    return copy;
}

typedef struct {
    Verifier *v;
    State **states;
    Term *selectors;
    int count;
    State *out;
    Loc loc;
} Merge;

static Term select_term(Merge *m, Term *terms) {
    Term result = terms[m->count - 1];
    for (int i = m->count - 2; i >= 0; i--) result = term_ite(m->selectors[i], terms[i], result);
    return result;
}

static bool provably_null(Merge *m, int branch, const SVal *value) {
    State *st = m->states[branch];
    return solver_prove(st->facts, st->nfacts, t_eq(value->term, term_int(0)), NULL, 0, NULL);
}

static SVal *merge_values(Merge *m, SVal **values, const char *name) {
    for (int i = 0; i < m->count; i++)
        if (!values[i]) return NULL;
    SVal *first = values[0];
    bool same = true;
    for (int i = 1; i < m->count; i++) same &= values[i] == first;
    bool owns = first->kind == SV_PTR || (first->kind == SV_STRUCT && type_is_linear(first->type));
    if (same && !owns) return first;
    SVal *merged = sv_dup(first);
    SVal **parts = xalloc(sizeof *parts * m->count);
    Term *terms = xalloc(sizeof *terms * m->count);

    if (first->kind == SV_STRUCT) {
        for (int f = 0; f < first->nitems; f++) {
            for (int i = 0; i < m->count; i++) parts[i] = values[i]->items[f];
            Field *field = first->type->sd->fields.items[f];
            merged->items[f] = merge_values(m, parts, field->name);
            same &= merged->items[f] == first->items[f];
        }
        return same ? first : merged;
    }

    int gone = HELD;
    for (int i = 0; i < m->count; i++)
        if (values[i]->gone) gone = values[i]->gone;
    if (gone) {
        for (int i = 0; i < m->count; i++) {
            if (values[i]->gone) continue;
            if (values[i]->kind != SV_PTR || !provably_null(m, i, values[i])) {
                diag_error(m->loc, "separation", "'%s' is still owned on some paths but released on others", name);
                break;
            }
        }
        merged->gone = gone;
        merged->chunk = -1;
    }

    if (first->kind == SV_VIEW) {
        for (int i = 0; i < m->count; i++) terms[i] = values[i]->len;
        merged->len = select_term(m, terms);
        for (int i = 0; i < m->count; i++) terms[i] = values[i]->offset;
        merged->offset = select_term(m, terms);
        Content *content = values[m->count - 1]->content;
        for (int i = m->count - 2; i >= 0; i--)
            if (values[i]->content != content) content = content_ite(m->selectors[i], values[i]->content, content);
        merged->content = content;
        return merged;
    }

    if (first->term && !same) {
        for (int i = 0; i < m->count; i++) terms[i] = values[i]->term;
        merged->term = select_term(m, terms);
    }

    if (first->kind == SV_ENUM) {
        for (int slot = 0; slot < first->nitems; slot++) {
            Type *type = NULL;
            bool present = false;
            for (int i = 0; i < m->count; i++)
                if (values[i]->items[slot]) present = true, type = values[i]->items[slot]->type;
            if (!present) continue;
            for (int i = 0; i < m->count; i++) {
                parts[i] = values[i]->items[slot];
                if (parts[i]) continue;
                State *saved = m->v->st;
                m->v->st = m->out;
                parts[i] = sv_fresh(m->v, type, "payload");
                m->v->st = saved;
            }
            merged->items[slot] = merge_values(m, parts, name);
        }
        return merged;
    }

    if (first->kind == SV_PTR) {
        bool equal = true, null = true;
        for (int i = 0; i < m->count; i++) {
            equal &= values[i]->rank == first->rank;
            null &= values[i]->is_null;
            terms[i] = values[i]->rank ? values[i]->rank : term_int(0);
        }
        merged->is_null = null;
        if (!equal) merged->rank = select_term(m, terms);
    }

    if (first->kind != SV_PTR || gone) return merged;

    bool unfolded = false, folded = false;
    for (int i = 0; i < m->count; i++) unfolded |= values[i]->chunk >= 0;
    if (!unfolded) {
        merged->chunk = -1;
        return same ? first : merged;
    }
    for (int i = 0; i < m->count; i++)
        folded |= values[i]->chunk < 0 && !provably_null(m, i, values[i]);
    if (folded) {
        for (int i = 0; i < m->count; i++) {
            if (values[i]->chunk < 0) continue;
            State *saved = m->v->st;
            m->v->st = m->states[i];
            check_sealed(m->v, m->states[i]->heap[values[i]->chunk], t_ne(values[i]->term, term_int(0)), m->loc, name);
            m->v->st = saved;
        }
        merged->chunk = -1;
        return merged;
    }
    SVal *fallback = NULL;
    for (int i = 0; i < m->count; i++)
        if (values[i]->chunk >= 0) fallback = m->states[i]->heap[values[i]->chunk];
    for (int i = 0; i < m->count; i++)
        parts[i] = values[i]->chunk >= 0 ? m->states[i]->heap[values[i]->chunk] : fallback;
    SVal *content = merge_values(m, parts, name);
    bool shared = same && content == parts[0];
    for (int i = 0; i < m->count; i++) shared &= values[i]->chunk == first->chunk;
    if (shared) return first;
    merged->chunk = heap_add(m->out, content);
    return merged;
}

static bool same_args(const Chunk *a, const Chunk *b) {
    for (int i = 0; i < a->nargs; i++)
        if (!term_same(a->args[i], b->args[i])) return false;
    return true;
}

static void merge_chunks(Merge *m) {
    bool **used = xalloc(sizeof *used * m->count);
    for (int i = 0; i < m->count; i++) used[i] = xalloc(m->states[i]->nchunks + 1);
    Chunk **parts = xalloc(sizeof *parts * m->count);
    Term *terms = xalloc(sizeof *terms * m->count);
    SVal **values = xalloc(sizeof *values * m->count);
    m->out->nchunks = 0;
    for (int exact = 1; exact >= 0; exact--) {
        for (int i = 0; i < m->count; i++) {
            for (int c = 0; c < m->states[i]->nchunks; c++) {
                if (used[i][c]) continue;
                Chunk *first = m->states[i]->chunks[c];
                memset(parts, 0, sizeof *parts * m->count);
                parts[i] = first;
                used[i][c] = true;
                int found = 1;
                for (int j = i + 1; j < m->count; j++) {
                    for (int d = 0; d < m->states[j]->nchunks; d++) {
                        Chunk *other = m->states[j]->chunks[d];
                        if (used[j][d] || other->pred != first->pred || other->sd != first->sd) continue;
                        if (exact && !same_args(first, other)) continue;
                        parts[j] = other;
                        used[j][d] = true;
                        found++;
                        break;
                    }
                }
                if (exact && found < m->count) {
                    for (int j = i; j < m->count; j++)
                        for (int d = 0; d < m->states[j]->nchunks; d++)
                            if (m->states[j]->chunks[d] == parts[j]) used[j][d] = false;
                    continue;
                }
                bool shared = found == m->count;
                for (int j = 0; j < m->count; j++) shared &= parts[j] == first;
                if (shared) {
                    chunk_add(m->out, first);
                    continue;
                }
                Chunk *merged = xcopy(first, sizeof *first);
                merged->args = xalloc(sizeof *merged->args * (first->nargs + 1));
                for (int a = 0; a < first->nargs; a++) {
                    for (int j = 0; j < m->count; j++) terms[j] = parts[j] ? parts[j]->args[a] : first->args[a];
                    merged->args[a] = select_term(m, terms);
                }
                if (first->value) {
                    for (int j = 0; j < m->count; j++) values[j] = parts[j] ? parts[j]->value : first->value;
                    merged->value = merge_values(m, values, "cell");
                }
                bool always = found == m->count;
                for (int j = 0; j < m->count; j++) always &= !parts[j] || !parts[j]->guard;
                merged->guard = NULL;
                for (int j = 0; j < m->count && !always; j++) {
                    if (!parts[j]) continue;
                    Term here = parts[j]->guard ? t_and(m->selectors[j], parts[j]->guard) : m->selectors[j];
                    merged->guard = merged->guard ? t_or(merged->guard, here) : here;
                }
                chunk_add(m->out, merged);
            }
        }
    }
}

State *state_merge(Verifier *v, State **branches, int count, int mark, SVal **results, SVal **result, Loc loc) {
    Merge m = {.v = v, .loc = loc};
    m.states = xalloc(sizeof *m.states * (count + 1));
    SVal **live_results = xalloc(sizeof *live_results * (count + 1));
    for (int i = 0; i < count; i++) {
        if (branches[i]->dead) continue;
        if (results) live_results[m.count] = results[i];
        m.states[m.count++] = branches[i];
    }
    if (m.count < 2) {
        State *only = m.count ? m.states[0] : branches[0];
        if (result) *result = m.count ? live_results[0] : results[0];
        return only;
    }
    State *out = state_clone(m.states[0]);
    heap_reserve(out, next_chunk);
    for (int i = 0; i < m.count; i++) {
        heap_reserve(m.states[i], next_chunk);
        for (int c = 0; c < next_chunk; c++)
            if (!out->heap[c]) out->heap[c] = m.states[i]->heap[c];
    }
    for (int i = 0; i < m.count; i++)
        for (int c = 0; c < next_chunk; c++)
            if (!m.states[i]->heap[c]) m.states[i]->heap[c] = out->heap[c];
    out->nfacts = mark;
    m.out = out;
    m.selectors = xalloc(sizeof *m.selectors * m.count);
    Term any = NULL;
    for (int i = 0; i < m.count; i++) {
        m.selectors[i] = term_var(true, "path");
        any = any ? t_or(any, m.selectors[i]) : m.selectors[i];
    }
    state_assume(out, any);
    for (int i = 0; i < m.count; i++)
        for (int f = mark; f < m.states[i]->nfacts; f++)
            state_assume_under(out, m.selectors[i], m.states[i]->facts[f]);
    SVal **values = xalloc(sizeof *values * m.count);
    for (int var = 0; var < out->nvars; var++) {
        for (int i = 0; i < m.count; i++) values[i] = m.states[i]->vars[var];
        const char *name = "value";
        for (int k = 0; k < v->scope.len; k++)
            if (((Var *)v->scope.items[k])->id == var) name = ((Var *)v->scope.items[k])->name;
        out->vars[var] = merge_values(&m, values, name);
    }
    merge_chunks(&m);
    if (result) *result = results ? merge_values(&m, live_results, "result") : NULL;
    return out;
}
