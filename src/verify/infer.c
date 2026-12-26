#include "verify.h"

#define BOUND_LIMIT (1LL << 62)

typedef enum { G_ENTRY_FLOOR, G_ENTRY_CEIL, G_RATE_FLOOR, G_RATE_CEIL, G_SERIES, G_LIMIT } GuessKind;

typedef struct {
    GuessKind kind;
    int target;
    int64_t factor, shift;
    Expr *limit;
    bool upward, after_tick;
} Guess;

struct Inference {
    const LoopShape *shape;
    Term *start;
    int ticker;
    int64_t tick;
    int64_t *floor, *ceil;
    bool *has_floor, *has_ceil;
    Vec guesses;
};

typedef struct {
    State *saved;
    int scope_len, refinement_proofs, separation_proofs;
    bool assuming;
    Loc loc;
    Term *head;
} Trial;

static SVal *target_value(Verifier *v, const Inference *inf, int index) {
    const Place *path = inf->shape->paths.items[index];
    if (path->cell >= 0 || !v->st->vars[path->var]) return NULL;
    for (int i = 0; i < path->len; i++)
        if (path->steps[i].kind != STEP_FIELD) return NULL;
    SVal *value = read_place(v, path);
    return value && value->kind == SV_SCALAR && value->type->kind == TY_INT ? value : NULL;
}

static Term current(Verifier *v, const Inference *inf, int index) { return target_value(v, inf, index)->term; }

static Term iterations(Verifier *v, const Inference *inf) {
    const Stmt *s = inf->shape->stmt;
    if (s->kind == ST_FOR) return t_sub(v->st->vars[s->var->id]->term, inf->shape->lo);
    if (inf->ticker < 0) return NULL;
    Term now = current(v, inf, inf->ticker), start = inf->start[inf->ticker];
    return inf->tick > 0 ? t_sub(now, start) : t_sub(start, now);
}

static Term series_base(const Inference *inf, bool after_tick) {
    if (inf->shape->stmt->kind == ST_FOR) return inf->shape->lo;
    Term start = inf->start[inf->ticker];
    return after_tick ? t_add(start, term_int(inf->tick)) : start;
}

static Term guess_term(Verifier *v, const Inference *inf, const Guess *guess) {
    Term now = current(v, inf, guess->target), start = inf->start[guess->target];
    switch (guess->kind) {
    case G_ENTRY_FLOOR: return t_ge(now, start);
    case G_ENTRY_CEIL: return t_le(now, start);
    case G_RATE_FLOOR: return t_ge(now, t_add(start, t_mul(term_int(guess->factor), iterations(v, inf))));
    case G_RATE_CEIL: return t_le(now, t_add(start, t_mul(term_int(guess->factor), iterations(v, inf))));
    case G_SERIES: {
        Term count = iterations(v, inf), base = series_base(inf, guess->after_tick);
        int64_t step = inf->shape->stmt->kind == ST_FOR ? 1 : inf->tick;
        Term first = t_add(t_mul(term_int(guess->factor), base), term_int(guess->shift));
        Term growth = t_mul(term_int(guess->factor * step), t_sub(count, term_int(1)));
        Term total = t_mul(count, t_add(t_mul(term_int(2), first), growth));
        return t_eq(t_mul(term_int(2), t_sub(now, start)), total);
    }
    default: {
        Term limit = t_add(spec_term(v, guess->limit), term_int(guess->shift));
        Term inside = guess->upward ? t_le(start, limit) : t_ge(start, limit);
        Term edge = term_ite(inside, limit, start);
        return guess->upward ? t_le(now, edge) : t_ge(now, edge);
    }
    }
}

void assume_inferred(Verifier *v, const Inference *inf) {
    for (int i = 0; i < inf->guesses.len; i++) state_assume(v->st, guess_term(v, inf, inf->guesses.items[i]));
}

static Trial begin_trial(Verifier *v, const Inference *inf) {
    Trial trial = {.saved = v->st, .scope_len = v->scope.len, .refinement_proofs = v->refinement_proofs,
                   .separation_proofs = v->separation_proofs,
                   .assuming = v->assuming, .loc = v->loc};
    int count = inf->shape->paths.len;
    trial.head = xalloc(sizeof *trial.head * count);
    diag_muted++;
    v->assuming = true;
    v->st = state_clone(trial.saved);
    Term cond = loop_head(v, inf->shape);
    assume_inferred(v, inf);
    for (int i = 0; i < count; i++)
        if (inf->start[i]) trial.head[i] = current(v, inf, i);
    Loop loop = {.parent = v->loop, .scope_mark = v->scope.len, .frame = inf->shape->frame,
                 .nframe = inf->shape->nframe};
    loop_body(v, inf->shape, &loop, cond);
    diag_muted--;
    v->assuming = trial.assuming;
    return trial;
}

static void end_trial(Verifier *v, const Trial *trial) {
    v->st = trial->saved;
    v->scope.len = trial->scope_len;
    v->refinement_proofs = trial->refinement_proofs;
    v->separation_proofs = trial->separation_proofs;
    v->loc = trial->loc;
}

static void settle(Verifier *v, Inference *inf) {
    bool dropped = true;
    while (dropped && inf->guesses.len) {
        Trial trial = begin_trial(v, inf);
        int kept = 0;
        for (int i = 0; i < inf->guesses.len; i++) {
            Guess *guess = inf->guesses.items[i];
            if (v->st->dead || solver_quick(v->st->facts, v->st->nfacts, guess_term(v, inf, guess)))
                inf->guesses.items[kept++] = guess;
        }
        end_trial(v, &trial);
        dropped = kept != inf->guesses.len;
        inf->guesses.len = kept;
    }
}

static bool holds(const State *st, Term value, int64_t bound, int *unknowns) {
    int verdict = solver_decide(st->facts, st->nfacts, t_le(value, term_int(bound)));
    if (verdict < 0) (*unknowns)++;
    return verdict > 0;
}

static bool least_upper_bound(const State *st, Term value, bool known, int64_t *out) {
    int unknowns = 0;
    int64_t low, high, step = 1;
    if (known && holds(st, value, *out, &unknowns) && !holds(st, value, *out - 1, &unknowns)) return true;
    if (holds(st, value, 0, &unknowns)) {
        high = 0;
        while (holds(st, value, high - step, &unknowns)) {
            high -= step;
            if (step >= BOUND_LIMIT / 2) return false;
            step *= 2;
        }
        low = high - step;
    } else {
        low = 0;
        while (!holds(st, value, low + step, &unknowns)) {
            low += step;
            if (step >= BOUND_LIMIT / 2 || unknowns > 3) return false;
            step *= 2;
        }
        high = low + step;
    }
    while (high - low > 1) {
        int64_t mid = low + (high - low) / 2;
        if (holds(st, value, mid, &unknowns)) high = mid;
        else low = mid;
        if (unknowns > 3) return false;
    }
    *out = high;
    return true;
}

static bool add_guess(Inference *inf, Guess guess) {
    for (int i = 0; i < inf->guesses.len; i++) {
        const Guess *other = inf->guesses.items[i];
        if (other->kind == guess.kind && other->target == guess.target && other->factor == guess.factor &&
            other->shift == guess.shift && other->limit == guess.limit && other->upward == guess.upward)
            return false;
    }
    vec_push(&inf->guesses, xcopy(&guess, sizeof guess));
    return true;
}

static int target_of(const Inference *inf, const Expr *e) {
    if (e->kind != EX_VAR) return -1;
    for (int i = 0; i < inf->shape->paths.len; i++) {
        const Place *path = inf->shape->paths.items[i];
        if (inf->start[i] && !path->len && path->var == e->var->id) return i;
    }
    return -1;
}

static bool is_pure(const Expr *e) {
    switch (e->kind) {
    case EX_INT:
    case EX_VAR: return true;
    case EX_LEN:
    case EX_FIELD: return is_pure(e->lhs);
    case EX_BINARY: return (e->op == OP_ADD || e->op == OP_SUB || e->op == OP_MUL) && is_pure(e->lhs) && is_pure(e->rhs);
    default: return false;
    }
}

static bool limit_guess(Inference *inf, Expr *cond, int target, const int64_t *floor, const int64_t *ceil) {
    if (cond->kind != EX_BINARY) return false;
    if (cond->op == OP_LAND) {
        bool left = limit_guess(inf, cond->lhs, target, floor, ceil);
        return limit_guess(inf, cond->rhs, target, floor, ceil) || left;
    }
    Op op = cond->op;
    Expr *limit = cond->rhs;
    if (target_of(inf, cond->lhs) != target) {
        if (target_of(inf, cond->rhs) != target) return false;
        limit = cond->lhs;
        op = op == OP_LT ? OP_GT : op == OP_GT ? OP_LT : op == OP_LE ? OP_GE : op == OP_GE ? OP_LE : op;
    }
    if (!is_pure(limit)) return false;
    Guess guess = {.kind = G_LIMIT, .target = target, .limit = limit};
    if (ceil && *ceil > 0 && (op == OP_LT || op == OP_LE || (op == OP_NE && *ceil == 1))) {
        guess.upward = true;
        guess.shift = op == OP_LT ? *ceil - 1 : op == OP_LE ? *ceil : 0;
    } else if (floor && *floor < 0 && (op == OP_GT || op == OP_GE || (op == OP_NE && *floor == -1))) {
        guess.shift = op == OP_GT ? *floor + 1 : op == OP_GE ? *floor : 0;
    } else {
        return false;
    }
    return add_guess(inf, guess);
}

static bool propose(Verifier *v, Inference *inf, const Trial *trial) {
    int count = inf->shape->paths.len;
    bool counted = inf->shape->stmt->kind == ST_FOR, added = false;
    int64_t *floor = inf->floor, *ceil = inf->ceil;
    bool *has_floor = inf->has_floor, *has_ceil = inf->has_ceil;
    for (int i = 0; i < count; i++) {
        if (!inf->start[i]) continue;
        Term delta = t_sub(current(v, inf, i), trial->head[i]);
        int64_t negated = has_floor[i] ? -floor[i] : 0;
        has_ceil[i] = least_upper_bound(v->st, delta, has_ceil[i], &ceil[i]);
        has_floor[i] = least_upper_bound(v->st, t_sub(term_int(0), delta), has_floor[i], &negated);
        if (has_floor[i]) floor[i] = -negated;
        bool unit = has_floor[i] && has_ceil[i] && floor[i] == ceil[i] && (floor[i] == 1 || floor[i] == -1);
        if (!counted && inf->ticker < 0 && unit) {
            inf->ticker = i;
            inf->tick = floor[i];
        }
    }
    bool clocked = counted || inf->ticker >= 0;
    for (int i = 0; i < count; i++) {
        if (!inf->start[i]) continue;
        if (has_floor[i] && floor[i] >= 0) added |= add_guess(inf, (Guess){.kind = G_ENTRY_FLOOR, .target = i});
        if (has_ceil[i] && ceil[i] <= 0) added |= add_guess(inf, (Guess){.kind = G_ENTRY_CEIL, .target = i});
        if (clocked && has_floor[i])
            added |= add_guess(inf, (Guess){.kind = G_RATE_FLOOR, .target = i, .factor = floor[i]});
        if (clocked && has_ceil[i])
            added |= add_guess(inf, (Guess){.kind = G_RATE_CEIL, .target = i, .factor = ceil[i]});
        if (!counted)
            added |= limit_guess(inf, inf->shape->stmt->expr, i, has_floor[i] ? &floor[i] : NULL,
                                 has_ceil[i] ? &ceil[i] : NULL);
    }
    return added;
}

static bool linear(const Expr *e, int counter, int64_t *factor, int64_t *shift) {
    int64_t a, b, c, d;
    switch (e->kind) {
    case EX_INT:
        *factor = 0;
        *shift = (int64_t)e->int_value;
        return *shift >= -(1 << 20) && *shift <= 1 << 20;
    case EX_VAR:
        *factor = 1;
        *shift = 0;
        return e->var->id == counter;
    case EX_CAST: return e->type->kind == TY_INT && linear(e->lhs, counter, factor, shift);
    case EX_BINARY:
        if (!linear(e->lhs, counter, &a, &b) || !linear(e->rhs, counter, &c, &d)) return false;
        if (e->op == OP_ADD) *factor = a + c, *shift = b + d;
        else if (e->op == OP_SUB) *factor = a - c, *shift = b - d;
        else if (e->op == OP_MUL && (!a || !c)) *factor = a * d + c * b, *shift = b * d;
        else return false;
        return llabs(*factor) <= 1 << 20 && llabs(*shift) <= 1 << 20;
    default: return false;
    }
}

static int assignment_to(const Stmt *body, int var) {
    for (int i = 0; i < body->body.len; i++) {
        const Stmt *s = body->body.items[i];
        if (s->kind == ST_ASSIGN && s->target->kind == EX_VAR && s->target->var->id == var) return i;
    }
    return -1;
}

static bool series_guesses(Inference *inf) {
    const Stmt *loop = inf->shape->stmt, *body = loop->then_branch;
    bool counted = loop->kind == ST_FOR, added = false;
    if (!counted && inf->ticker < 0) return false;
    int counter = counted ? loop->var->id : ((Place *)inf->shape->paths.items[inf->ticker])->var;
    int tick_at = counted ? -1 : assignment_to(body, counter);
    for (int i = 0; i < body->body.len; i++) {
        const Stmt *s = body->body.items[i];
        if (s->kind != ST_ASSIGN) continue;
        int target = target_of(inf, s->target);
        if (target < 0 || target == inf->ticker) continue;
        const Expr *step = s->expr;
        bool negated = s->op == OP_SUB;
        if (s->op == OP_NONE && step->kind == EX_BINARY && (step->op == OP_ADD || step->op == OP_SUB)) {
            negated = step->op == OP_SUB;
            if (target_of(inf, step->lhs) == target) step = step->rhs;
            else if (!negated && target_of(inf, step->rhs) == target) step = step->lhs;
            else continue;
        } else if (s->op != OP_ADD && s->op != OP_SUB) {
            continue;
        }
        int64_t factor, shift;
        if (!linear(step, counter, &factor, &shift) || !factor) continue;
        Guess guess = {.kind = G_SERIES, .target = target, .factor = negated ? -factor : factor,
                       .shift = negated ? -shift : shift, .after_tick = !counted && i > tick_at};
        added |= add_guess(inf, guess);
    }
    return added;
}

const Inference *infer_loop(Verifier *v, const LoopShape *shape) {
    Inference *inf = xalloc(sizeof *inf);
    inf->shape = shape;
    inf->ticker = -1;
    int count = shape->paths.len;
    inf->start = xalloc(sizeof *inf->start * count);
    inf->floor = xalloc(sizeof *inf->floor * count);
    inf->ceil = xalloc(sizeof *inf->ceil * count);
    inf->has_floor = xalloc(count);
    inf->has_ceil = xalloc(count);
    bool tracked = false;
    for (int i = 0; i < shape->paths.len; i++) {
        SVal *value = target_value(v, inf, i);
        if (!value) continue;
        inf->start[i] = value->term;
        tracked = true;
    }
    if (!tracked) return inf;
    for (int round = 0; round < 3; round++) {
        Trial trial = begin_trial(v, inf);
        bool added = !v->st->dead && propose(v, inf, &trial);
        end_trial(v, &trial);
        if (!added) break;
        settle(v, inf);
    }
    if (series_guesses(inf)) settle(v, inf);
    return inf;
}
