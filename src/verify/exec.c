#include "verify.h"

static SVal *eval(Verifier *v, Expr *e);
static void exec(Verifier *v, Stmt *s);

static Type bool_type = {.kind = TY_BOOL};
static Type len_type = {.kind = TY_INT, .bits = 64, .is_signed = true};

static SVal *boolean(Term term) { return sv_scalar(&bool_type, term); }

Term spec_term(Verifier *v, Expr *e) {
    v->spec++;
    SVal *value = eval(v, e);
    v->spec--;
    return value->term;
}

Term predicate_term(Verifier *v, Expr *pred, SVal *self) {
    SVal **vars = v->st->vars, *frame[1] = {self};
    int nvars = v->st->nvars;
    v->st->vars = frame;
    v->st->nvars = 1;
    Term term = spec_term(v, pred);
    v->st->vars = vars;
    v->st->nvars = nvars;
    return term;
}

static SVal *as_type(SVal *value, Type *type) {
    if (!value || value->type == type) return value;
    SVal *copy = sv_dup(value);
    copy->type = type;
    return copy;
}

static bool trackable(Type *type) {
    if (type->kind != TY_ENUM) return type_is_scalar(type) || type->kind == TY_RAW;
    for (int i = 0; i < type->ed->variants.len; i++)
        if (((Variant *)type->ed->variants.items[i])->types.len) return false;
    return true;
}

static SVal *load_element(Verifier *v, SVal *view, Term index) {
    Type *elem = element_type(view->type);
    if (!trackable(elem)) return sv_fresh(v, elem, "element");
    SVal *value = sv_new(elem->kind == TY_ENUM ? SV_ENUM : SV_SCALAR, elem);
    value->term = content_load(view->content, t_add(view->offset, index));
    assume_type(v, value, elem);
    return value;
}

SVal *read_place(Verifier *v, const Place *place) {
    SVal *value;
    if (place->cell < 0) value = v->st->vars[place->var];
    else value = (v->view ? v->view : v->st->chunks)[place->cell]->value;
    for (int i = 0; i < place->len; i++) {
        const Step *step = &place->steps[i];
        if (step->kind == STEP_FIELD) value = value->items[step->field];
        else if (step->kind == STEP_INDEX) value = load_element(v, value, step->lo);
        else if (value->chunk >= 0) value = v->st->heap[value->chunk];
        else value = sv_fresh(v, value->type->elem, "cell");
    }
    return value;
}

static SVal *update(Verifier *v, SVal *current, const Place *place, int depth, SVal *value) {
    if (depth == place->len) return value;
    const Step *step = &place->steps[depth];
    if (step->kind == STEP_DEREF) {
        if (current->chunk >= 0) {
            SVal *content = update(v, v->st->heap[current->chunk], place, depth + 1, value);
            v->st->heap[current->chunk] = content;
        }
        return current;
    }
    SVal *copy = sv_dup(current);
    if (step->kind == STEP_FIELD) {
        copy->items[step->field] = update(v, copy->items[step->field], place, depth + 1, value);
    } else if (trackable(element_type(current->type)) && depth + 1 == place->len) {
        copy->content = content_store(current->content, t_add(current->offset, step->lo), value->term);
    } else {
        SVal *element = update(v, load_element(v, current, step->lo), place, depth + 1, value);
        check_invariants(v, element, NULL, v->loc, NULL);
    }
    return copy;
}

void write_place(Verifier *v, const Place *place, SVal *value) {
    if (place->cell >= 0) {
        Chunk *chunk = xcopy(v->st->chunks[place->cell], sizeof *chunk);
        chunk->value = update(v, chunk->value, place, 0, value);
        v->st->chunks[place->cell] = chunk;
        return;
    }
    SVal *root = update(v, v->st->vars[place->var], place, 0, value);
    v->st->vars[place->var] = root;
}

static bool is_place_expr(const Expr *e) {
    switch (e->kind) {
    case EX_VAR: return true;
    case EX_FIELD:
    case EX_INDEX:
    case EX_DEREF: return is_place_expr(e->lhs);
    default: return false;
    }
}

static const char *describe(const Expr *e) {
    if (e->kind == EX_VAR) return e->var->name;
    return e->kind == EX_FIELD ? e->name : "value";
}

static char *at(Loc loc) {
    return loc.source ? str_format("%s:%d:%d", loc.source->path, loc.line, loc.col) : str_format("-");
}

static void push_step(Place *place, Step step) {
    if (place->len == (int)(sizeof place->steps / sizeof *place->steps)) fatal("expression is nested too deeply");
    place->steps[place->len++] = step;
}

static Term check_index(Verifier *v, Expr *e, SVal *view, Term index) {
    if (!v->spec)
        prove(v, t_and(t_ge(index, term_int(0)), t_lt(index, view->len)), e->loc, "refinement", e,
              "index may be out of bounds");
    return index;
}

static void shake_ranks(Verifier *v, const Place *place) {
    if (place->cell >= 0 || !v->st->vars[place->var]) return;
    for (int i = 0; i < place->len; i++) {
        if (place->steps[i].kind != STEP_DEREF) continue;
        Place prefix = *place;
        prefix.len = i;
        SVal *pointer = sv_dup(read_place(v, &prefix));
        rank_fresh(v, pointer);
        write_place(v, &prefix, pointer);
        if (pointer->chunk < 0) return;
    }
}

static void place_of(Verifier *v, Expr *e, Place *place) {
    switch (e->kind) {
    case EX_VAR:
        if (e->var->borrow) {
            *place = v->aliases[e->var->id];
            for (int i = 0; i < place->len; i++) {
                if (place->steps[i].kind != STEP_DEREF) continue;
                Place prefix = *place;
                prefix.len = i;
                heap_unfold(v, &prefix, e->loc, e);
            }
            break;
        }
        place->var = e->var->id;
        place->cell = -1;
        place->len = 0;
        break;
    case EX_FIELD:
        place_of(v, e->lhs, place);
        push_step(place, (Step){.kind = STEP_FIELD, .field = e->index});
        break;
    case EX_INDEX: {
        Term index = eval(v, e->rhs)->term;
        place_of(v, e->lhs, place);
        SVal *view = read_place(v, place);
        if (view->gone) check_live(v, view, e->loc, describe(e->lhs));
        check_index(v, e, view, index);
        push_step(place, (Step){.kind = STEP_INDEX, .lo = index, .hi = t_add(index, term_int(1))});
        break;
    }
    default:
        if (e->lhs->type->kind == TY_RAW) {
            Term address = eval(v, e->lhs)->term;
            place->cell = access_cell(v, e->lhs->type->elem->sd, address, e->loc, describe(e->lhs));
            place->var = -1;
            place->len = 0;
            break;
        }
        place_of(v, e->lhs, place);
        heap_unfold(v, place, e->loc, e->lhs);
        push_step(place, (Step){.kind = STEP_DEREF});
        break;
    }
}

static SVal *eval_place(Verifier *v, Expr *e) {
    Place place;
    place_of(v, e, &place);
    SVal *value = read_place(v, &place);
    if (v->spec) return value;
    if (value->kind == SV_PTR || (value->type->kind == TY_OWNSLICE)) check_live(v, value, e->loc, describe(e));
    if (e->is_move) write_place(v, &place, sv_gone(value, MOVED));
    return value;
}

static SVal *null_value(Type *type) {
    if (type->kind == TY_RAW) return sv_scalar(type, term_int(0));
    SVal *value = sv_new(SV_PTR, type);
    value->term = term_int(0);
    value->rank = term_int(0);
    value->is_null = true;
    return value;
}

static SVal *new_view(Type *type, Term len, Content *content) {
    SVal *value = sv_new(SV_VIEW, type);
    value->len = len;
    value->offset = term_int(0);
    value->content = content;
    return value;
}

static void slice_bounds(Verifier *v, Expr *e, SVal *view, Term *lo, Term *hi) {
    if (!*lo) *lo = e->rhs ? eval(v, e->rhs)->term : term_int(0);
    if (!*hi) *hi = e->third ? eval(v, e->third)->term : view->len;
    if (!v->spec && (e->rhs || e->third))
        prove(v, t_and(t_and(t_ge(*lo, term_int(0)), t_le(*lo, *hi)), t_le(*hi, view->len)), e->loc, "refinement",
              e->rhs ? e->rhs : e->third, "slice may be out of bounds");
}

static SVal *subview(SVal *view, Type *type, Term lo, Term hi) {
    SVal *part = sv_dup(view);
    part->type = type;
    part->offset = t_add(view->offset, lo);
    part->len = t_sub(hi, lo);
    return part;
}

static Term guarded_term(Verifier *v, Term guard, Expr *e) {
    int mark = v->st->nfacts;
    State *skipped = state_clone(v->st);
    state_assume(skipped, term_not(guard));
    state_assume(v->st, guard);
    SVal *value = eval(v, e), *merged;
    State *branches[] = {v->st, skipped};
    SVal *results[] = {value, value};
    v->st = state_merge(v, branches, 2, mark, results, &merged, e->loc);
    return merged->term;
}

static SVal *ternary(Verifier *v, Expr *e) {
    Term cond = eval(v, e->lhs)->term;
    if (v->spec) {
        SVal *first = eval(v, e->rhs), *second = eval(v, e->third);
        SVal *result = sv_dup(first);
        result->term = term_ite(cond, first->term, second->term);
        return result;
    }
    int mark = v->st->nfacts;
    State *other = state_clone(v->st), *first_state;
    state_assume(other, term_not(cond));
    state_assume(v->st, cond);
    SVal *results[2], *merged;
    results[0] = eval(v, e->rhs);
    first_state = v->st;
    v->st = other;
    results[1] = eval(v, e->third);
    State *branches[] = {first_state, v->st};
    v->st = state_merge(v, branches, 2, mark, results, &merged, e->loc);
    return merged;
}

static SVal *binary(Verifier *v, Expr *e) {
    Op op = e->op;
    if (op == OP_LAND || op == OP_LOR || op == OP_IMPLIES) {
        Term lhs = eval(v, e->lhs)->term;
        Term rhs = v->spec ? eval(v, e->rhs)->term
                           : guarded_term(v, op == OP_LOR ? term_not(lhs) : lhs, e->rhs);
        return boolean(op == OP_LAND ? t_and(lhs, rhs) : op == OP_LOR ? t_or(lhs, rhs) : t_implies(lhs, rhs));
    }
    if (e->lhs->kind == EX_NULL || e->rhs->kind == EX_NULL) {
        Expr *other = e->lhs->kind == EX_NULL ? e->rhs : e->lhs;
        Term is_null = other->kind == EX_NULL ? term_bool(true) : t_eq(eval(v, other)->term, term_int(0));
        return boolean(op == OP_EQ ? is_null : term_not(is_null));
    }
    SVal *left = eval(v, e->lhs), *right = eval(v, e->rhs);
    if (e->lhs->type->kind == TY_F64)
        return sv_scalar(e->type, term_var(op >= OP_EQ && op <= OP_GE, "float"));
    Term a = left->term, b = right->term;
    switch (op) {
    case OP_EQ: return boolean(t_eq(a, b));
    case OP_NE: return boolean(t_ne(a, b));
    case OP_LT: return boolean(t_lt(a, b));
    case OP_LE: return boolean(t_le(a, b));
    case OP_GT: return boolean(t_gt(a, b));
    case OP_GE: return boolean(t_ge(a, b));
    default: return sv_scalar(e->type, arithmetic(v, op, e->type, a, b, e->rhs, e->loc, e));
    }
}

static SVal *unary(Verifier *v, Expr *e) {
    Term a = eval(v, e->lhs)->term;
    if (e->op == OP_NOT) return boolean(term_not(a));
    if (e->type->kind == TY_F64) return sv_scalar(e->type, term_var(false, "float"));
    if (e->op == OP_NEG) {
        Term result = term_neg(a);
        if (!v->spec)
            prove(v, t_le(result, type_bound(e->type, true)), e->loc, "refinement", e->lhs,
                  "integer overflow in negation");
        return sv_scalar(e->type, result);
    }
    Term base = e->type->is_signed ? term_int(-1) : type_bound(e->type, true);
    return sv_scalar(e->type, t_sub(base, a));
}

static SVal *cast(Verifier *v, Expr *e) {
    SVal *from = eval(v, e->lhs);
    Type *to = e->type;
    Term term = from->term;
    if (to->kind == TY_F64) return sv_scalar(to, term_var(false, "float"));
    if (e->lhs->type->kind == TY_F64) {
        term = term_var(false, "truncated");
        state_assume(v->st, t_and(t_le(type_bound(to, false), term), t_le(term, type_bound(to, true))));
    } else {
        if (e->lhs->type->kind == TY_BOOL) term = term_ite(term, term_int(1), term_int(0));
        if (!v->spec)
            prove(v, t_and(t_le(type_bound(to, false), term), t_le(term, type_bound(to, true))), e->loc,
                  "refinement", e->lhs, "value may not fit in %s", type_name(to));
    }
    SVal *result = sv_scalar(to, term);
    if (!v->spec) check_type(v, result, to, e->loc, e->lhs);
    return result;
}

static SVal *struct_literal(Verifier *v, Expr *e) {
    SVal *value = sv_new(SV_STRUCT, e->type);
    value->nitems = e->args.len;
    value->items = xalloc(sizeof *value->items * value->nitems);
    for (int i = 0; i < e->args.len; i++) {
        Expr *arg = e->args.items[i];
        Field *field = e->type->sd->fields.items[i];
        value->items[i] = as_type(eval(v, arg), field->type);
        check_type(v, value->items[i], field->type, arg->loc, arg);
        if (value->items[i]->kind == SV_STRUCT) check_sealed(v, value->items[i], NULL, arg->loc, field->name);
    }
    check_invariants(v, value, NULL, e->loc, e);
    return value;
}

static SVal *array_literal(Verifier *v, Expr *e) {
    Type *elem = e->type->elem;
    Content *content = content_base(elem);
    bool repeat = e->kind == EX_ARRAY_REPEAT;
    int count = repeat ? 1 : e->args.len;
    for (int i = 0; i < count; i++) {
        Expr *item = repeat ? e->lhs : e->args.items[i];
        SVal *value = as_type(eval(v, item), elem);
        check_type(v, value, elem, item->loc, item);
        if (!trackable(elem)) check_sealed(v, value, NULL, item->loc, "element");
        else if (repeat) content = content_fill(value->term);
        else content = content_store(content, term_int(i), value->term);
    }
    return new_view(e->type, term_int((int64_t)e->type->len), content);
}

static SVal *box_value(Verifier *v, Type *type, SVal *content) {
    SVal *pointer = sv_new(SV_PTR, type);
    pointer->term = term_var(false, "addr");
    state_assume(v->st, t_gt(pointer->term, term_int(0)));
    rank_fresh(v, pointer);
    rank_below(v, content, pointer);
    pointer->chunk = heap_add(v->st, content);
    return pointer;
}

static SVal *new_object(Verifier *v, Expr *e) {
    SVal *content = as_type(eval(v, e->lhs), e->type->elem);
    check_type(v, content, e->type->elem, e->loc, e->lhs);
    check_sealed(v, content, NULL, e->loc, "allocation");
    if (e->type->kind == TY_RAW) return allocate_cell(v, e->type, content);
    return box_value(v, e->type, content);
}

static SVal *new_slice(Verifier *v, Expr *e) {
    Type *elem = e->type->elem;
    Term len = eval(v, e->rhs)->term;
    prove(v, t_and(t_ge(len, term_int(0)), t_le(len, term_int(1LL << 40))), e->loc, "refinement", e->rhs,
          "allocation length may be outside 0..2^40");
    SVal *fill = as_type(eval(v, e->lhs), elem);
    check_type(v, fill, elem, e->lhs->loc, e->lhs);
    Content *content = content_base(elem);
    if (trackable(elem)) content = content_fill(fill->term);
    else check_sealed(v, fill, NULL, e->lhs->loc, "element");
    return new_view(e->type, len, content);
}

static void collect_expr(Expr *e, Vec *paths);

static bool paths_overlap(const Place *a, const Place *b) {
    if (a->var != b->var) return false;
    for (int i = 0; i < a->len && i < b->len; i++) {
        if (a->steps[i].kind != b->steps[i].kind) return false;
        if (a->steps[i].kind == STEP_FIELD && a->steps[i].field != b->steps[i].field) return false;
    }
    return true;
}

static void check_argument_order(Verifier *v, Expr *e, const Place *borrows, const bool *has_place) {
    for (int j = 1; j < e->args.len; j++) {
        Expr *later = e->args.items[j];
        if (later->is_move) continue;
        Vec paths = {0};
        collect_expr(later, &paths);
        for (int i = 0; i < j; i++) {
            for (int k = 0; has_place[i] && k < paths.len; k++) {
                if (!paths_overlap(&borrows[i], paths.items[k])) continue;
                prove(v, term_bool(false), later->loc, "separation", NULL,
                      "argument %d modifies memory that argument %d has already borrowed", j + 1, i + 1);
                return;
            }
        }
    }
}

static SVal *old_value(Verifier *v, Expr *e);

static Term measure(Verifier *v, Expr *e) {
    v->spec++;
    SVal *value = eval(v, e);
    v->spec--;
    return value->kind == SV_PTR ? value->rank : value->term;
}

static void unfold_olds(Verifier *v, Func *func) {
    v->spec++;
    for (int i = 0; i < func->olds.len; i++) eval(v, ((Expr *)func->olds.items[i])->lhs);
    v->spec--;
}

static SVal *call(Verifier *v, Expr *e) {
    Func *func = e->func;
    int count = func->params.len;
    SVal **args = xalloc(sizeof *args * (count + 1));
    Place *places = xalloc(sizeof *places * (count + 1)), *access = xalloc(sizeof *access * (count + 1));
    bool *has_place = xalloc(count + 1), *accessed = xalloc(count + 1), *writes = xalloc(count + 1);

    for (int i = 0; i < count; i++) {
        Var *param = func->params.items[i];
        Expr *arg = e->args.items[i];
        SVal *value;
        if (param->by_ref) {
            if (is_place_expr(arg)) {
                place_of(v, arg, &places[i]);
                value = read_place(v, &places[i]);
                has_place[i] = accessed[i] = true;
                writes[i] = !param->is_const;
                access[i] = places[i];
            } else {
                value = eval(v, arg);
            }
        } else if (param->type->kind == TY_REF) {
            if (arg->kind == EX_NULL) {
                value = null_value(param->type);
            } else {
                Expr *place = arg->kind == EX_ADDR ? arg->lhs : arg;
                place_of(v, place, &places[i]);
                value = read_place(v, &places[i]);
                has_place[i] = accessed[i] = true;
                writes[i] = !param->type->is_const;
                access[i] = places[i];
                if (arg->kind == EX_ADDR) {
                    value = box_value(v, param->type, value);
                } else {
                    check_live(v, value, arg->loc, describe(arg));
                    push_step(&access[i], (Step){.kind = STEP_DEREF});
                }
            }
        } else if (param->type->kind == TY_SLICE) {
            Expr *base = arg->lhs;
            SVal *view;
            Term lo = arg->rhs ? eval(v, arg->rhs)->term : NULL;
            Term hi = arg->third ? eval(v, arg->third)->term : NULL;
            bool based = is_place_expr(base);
            if (based) {
                place_of(v, base, &places[i]);
                view = read_place(v, &places[i]);
                if (view->gone) check_live(v, view, arg->loc, describe(base));
            } else {
                view = eval(v, base);
            }
            slice_bounds(v, arg, view, &lo, &hi);
            value = subview(view, param->type, lo, hi);
            if (based) {
                has_place[i] = accessed[i] = true;
                writes[i] = !param->type->is_const;
                access[i] = places[i];
                push_step(&access[i], (Step){.kind = STEP_INDEX, .lo = lo, .hi = hi});
            }
        } else {
            if (arg->is_move && is_place_expr(arg)) {
                place_of(v, arg, &access[i]);
                accessed[i] = writes[i] = true;
            }
            value = eval(v, arg);
        }
        args[i] = as_type(value, param->type);
    }
    check_argument_order(v, e, access, has_place);
    for (int i = 0; i < count; i++) {
        Var *param = func->params.items[i];
        if (has_place[i] && param->by_ref) args[i] = as_type(read_place(v, &places[i]), param->type);
    }
    for (int i = 0; i < count; i++)
        for (int j = i + 1; j < count; j++)
            if (accessed[i] && accessed[j] && (writes[i] || writes[j]))
                check_disjoint(v, &access[i], &access[j], e->loc,
                               ((Var *)func->params.items[writes[i] ? i : j])->name);

    for (int i = 0; i < count; i++) {
        Var *param = func->params.items[i];
        Expr *arg = e->args.items[i];
        if (param->type->kind == TY_SLICE) continue;
        if (param->type->kind == TY_REF) {
            if (args[i]->chunk >= 0)
                check_sealed(v, v->st->heap[args[i]->chunk], t_ne(args[i]->term, term_int(0)), arg->loc, param->name);
            continue;
        }
        if (!param->by_ref || param->is_const) check_type(v, args[i], param->type, arg->loc, arg);
        if (args[i]->kind == SV_STRUCT || args[i]->kind == SV_PTR || param->type->kind == TY_OWNSLICE)
            check_sealed(v, args[i], NULL, arg->loc, param->name);
    }

    SVal **vars = v->st->vars, **frame = xalloc(sizeof *frame * (func->nvars + 1));
    State *saved_old = v->old;
    int nvars = v->st->nvars;
    for (int i = 0; i < count; i++) frame[i] = args[i];
    v->st->vars = frame;
    v->st->nvars = func->nvars;
    unfold_olds(v, func);
    v->old = state_clone(v->st);
    bool recursive = func->component && func->component == v->func->component && !v->func->diverges;
    Term smaller = recursive ? measure(v, func->decreases) : NULL;
    consume_all(v, &func->preconds, e->loc, str_format("precondition of '%s' may not hold", func->name));
    frame = v->st->vars;
    v->st->vars = vars;
    v->st->nvars = nvars;
    if (recursive)
        prove(v, t_and(t_ge(smaller, term_int(0)), t_lt(smaller, v->measure)), e->loc, "refinement", NULL,
              "recursive call may not terminate: 'decreases' of '%s' does not get smaller", func->name);

    for (int i = 0; i < count; i++) {
        Var *param = func->params.items[i];
        Expr *arg = e->args.items[i];
        if (!has_place[i]) continue;
        if (param->by_ref && !param->is_const) {
            frame[i] = sv_refresh(v, args[i]);
            write_place(v, &places[i], frame[i]);
            if (type_is_linear(param->type)) shake_ranks(v, &places[i]);
        } else if (param->type->kind == TY_REF && !param->type->is_const) {
            if (type_is_linear(param->type->elem)) {
                frame[i] = sv_dup(frame[i]);
                rank_fresh(v, frame[i]);
                shake_ranks(v, &places[i]);
            }
            if (frame[i]->chunk >= 0) {
                SVal *content = sv_refresh(v, v->st->heap[frame[i]->chunk]);
                v->st->heap[frame[i]->chunk] = content;
                if (arg->kind == EX_ADDR) write_place(v, &places[i], content);
            }
        } else if (param->type->kind == TY_SLICE && !param->type->is_const) {
            SVal *view = sv_dup(read_place(v, &places[i]));
            Content *fresh = content_base(param->type->elem);
            Term covers = t_and(t_eq(view->offset, args[i]->offset), t_eq(view->len, args[i]->len));
            bool whole = solver_quick(v->st->facts, v->st->nfacts, covers);
            view->content = whole ? fresh
                                  : content_havoc(view->content, args[i]->offset,
                                                  t_add(args[i]->offset, args[i]->len), fresh);
            write_place(v, &places[i], view);
            frame[i] = sv_dup(args[i]);
            frame[i]->content = fresh;
        }
    }

    SVal *result = NULL;
    if (func->result) frame[func->result->id] = result = sv_fresh(v, func->ret, "result");
    v->st->vars = frame;
    v->st->nvars = func->nvars;
    produce_all(v, &func->postconds);
    for (int i = 0; i < count; i++) args[i] = v->st->vars[i];
    if (result) result = v->st->vars[func->result->id];
    v->st->vars = vars;
    v->st->nvars = nvars;
    v->old = saved_old;
    for (int i = 0; i < count; i++) {
        Var *param = func->params.items[i];
        Expr *arg = e->args.items[i];
        if (!has_place[i]) continue;
        if (param->by_ref && !param->is_const) write_place(v, &places[i], args[i]);
        else if (param->type->kind == TY_REF && arg->kind != EX_ADDR) write_place(v, &places[i], args[i]);
    }
    return result;
}

static SVal *old_value(Verifier *v, Expr *e) {
    State *st = v->st, *old = v->old, saved = *st;
    Chunk **view = v->view;
    v->view = NULL;
    st->vars = old->vars;
    st->nvars = old->nvars;
    st->heap = old->heap;
    st->nheap = old->nheap;
    st->heap_cap = old->heap_cap;
    st->chunks = old->chunks;
    st->nchunks = old->nchunks;
    st->chunks_cap = old->chunks_cap;
    SVal *value = eval(v, e->lhs);
    old->heap = st->heap;
    old->nheap = st->nheap;
    old->heap_cap = st->heap_cap;
    st->vars = saved.vars;
    st->nvars = saved.nvars;
    st->heap = saved.heap;
    st->nheap = saved.nheap;
    st->heap_cap = saved.heap_cap;
    st->chunks = saved.chunks;
    st->nchunks = saved.nchunks;
    st->chunks_cap = saved.chunks_cap;
    v->view = view;
    return value;
}

static SVal *quantifier(Verifier *v, Expr *e) {
    Term lo = eval(v, e->lhs)->term, hi = eval(v, e->rhs)->term;
    Term bound = term_bound(e->var->name), outer = v->bound_facts;
    vec_push(&v->bound, e->var);
    vec_push(&v->bound_values, sv_scalar(e->var->type, bound));
    v->bound_facts = NULL;
    Term body = eval(v, e->third)->term;
    Term range = t_and(t_le(lo, bound), t_lt(bound, hi));
    Term typed = v->bound_facts;
    v->bound.len--;
    v->bound_values.len--;
    v->bound_facts = outer;
    if (typed) assume(v, term_quantifier(true, bound, t_implies(range, typed)));
    bool universal = e->kind == EX_FORALL;
    return boolean(term_quantifier(universal, bound, universal ? t_implies(range, body) : t_and(range, body)));
}

static SVal *eval(Verifier *v, Expr *e) {
    switch (e->kind) {
    case EX_INT: {
        Term term = e->type->is_signed || e->int_value <= INT64_MAX
                        ? term_int((int64_t)e->int_value)
                        : term_number(str_format("%llu", (unsigned long long)e->int_value));
        return sv_scalar(e->type, term);
    }
    case EX_BOOL: return boolean(term_bool(e->int_value));
    case EX_FLOAT: return sv_scalar(e->type, term_var(false, "float"));
    case EX_STR: return new_view(e->type, term_int(e->str_len), content_base(element_type(e->type)));
    case EX_NULL: return null_value(e->type);
    case EX_VAR:
        for (int i = v->bound.len - 1; i >= 0; i--)
            if (v->bound.items[i] == e->var) return v->bound_values.items[i];
        return eval_place(v, e);
    case EX_DEREF: return eval_place(v, e);
    case EX_FORALL:
    case EX_EXISTS: return quantifier(v, e);
    case EX_FIELD:
        if (is_place_expr(e)) return eval_place(v, e);
        return eval(v, e->lhs)->items[e->index];
    case EX_INDEX: {
        if (is_place_expr(e)) return eval_place(v, e);
        SVal *view = eval(v, e->lhs);
        return load_element(v, view, check_index(v, e, view, eval(v, e->rhs)->term));
    }
    case EX_SLICE: {
        SVal *view = eval(v, e->lhs);
        Term lo = NULL, hi = NULL;
        slice_bounds(v, e, view, &lo, &hi);
        return subview(view, e->type, lo, hi);
    }
    case EX_LEN: {
        SVal *view;
        if (is_place_expr(e->lhs)) {
            Place place;
            place_of(v, e->lhs, &place);
            view = read_place(v, &place);
            if (view->gone) check_live(v, view, e->loc, describe(e->lhs));
        } else {
            view = eval(v, e->lhs);
        }
        return sv_scalar(&len_type, view->len);
    }
    case EX_BINARY: return binary(v, e);
    case EX_UNARY: return unary(v, e);
    case EX_CAST: return cast(v, e);
    case EX_TERNARY: return ternary(v, e);
    case EX_IS: return boolean(t_eq(eval(v, e->lhs)->term, term_int(e->variant->value)));
    case EX_OLD: return old_value(v, e);
    case EX_STRUCT_LIT: return struct_literal(v, e);
    case EX_ENUM_LIT: {
        SVal *value = sv_new(SV_ENUM, e->type);
        value->term = term_int(e->variant->value);
        for (int i = 0; i < e->type->ed->variants.len; i++)
            value->nitems += ((Variant *)e->type->ed->variants.items[i])->types.len;
        value->items = xalloc(sizeof *value->items * value->nitems);
        for (int i = 0; i < e->args.len; i++) {
            Expr *arg = e->args.items[i];
            Type *type = e->variant->types.items[i];
            SVal *item = as_type(eval(v, arg), type);
            check_type(v, item, type, arg->loc, arg);
            value->items[payload_offset(e->variant) + i] = item;
        }
        return value;
    }
    case EX_ARRAY_LIT:
    case EX_ARRAY_REPEAT: return array_literal(v, e);
    case EX_NEW: return new_object(v, e);
    case EX_NEW_SLICE: return new_slice(v, e);
    case EX_TAKE: {
        Expr *target = e->args.items[0];
        Place place;
        place_of(v, target, &place);
        SVal *value = read_place(v, &place);
        check_live(v, value, e->loc, describe(target));
        write_place(v, &place, null_value(value->type));
        return value;
    }
    case EX_PRINT:
        for (int i = 0; i < e->args.len; i++) eval(v, e->args.items[i]);
        return NULL;
    case EX_CALL: return call(v, e);
    default: fatal("internal: unexpected expression in verifier");
    }
}

static void leave_scope(Verifier *v, int mark, Loc loc) {
    for (int i = v->scope.len - 1; i >= mark && !v->st->dead; i--) {
        Var *var = v->scope.items[i];
        check_no_resources(v, v->st->vars[var->id], NULL, loc, var->name, "still owns memory at the end of its scope");
        v->st->vars[var->id] = NULL;
    }
    v->scope.len = mark;
}

static void restore_frame(State *st, const Loop *loop) {
    for (int i = 0; i < loop->nframe; i++) chunk_add(st, loop->frame[i]);
}

static void check_exit(Verifier *v, SVal *result, Loc loc) {
    Func *func = v->func;
    if (result) {
        check_type(v, result, func->ret, loc, NULL);
        check_sealed(v, result, NULL, loc, "result");
    }
    SVal **vars = v->st->vars, **frame = xalloc(sizeof *frame * v->st->nvars);
    for (int i = 0; i < func->params.len; i++) {
        Var *param = func->params.items[i];
        bool borrowed = param->by_ref || param->type->kind == TY_REF || param->type->kind == TY_SLICE;
        frame[i] = borrowed ? vars[i] : v->entry[i];
        if (param->by_ref && !param->is_const) check_sealed(v, vars[i], NULL, loc, param->name);
        if (param->type->kind == TY_REF && !param->type->is_const && vars[i]->chunk >= 0)
            check_sealed(v, v->st->heap[vars[i]->chunk], t_ne(vars[i]->term, term_int(0)), loc, param->name);
    }
    if (result) frame[func->result->id] = result;
    v->st->vars = frame;
    consume_all(v, &func->postconds, loc, str_format("postcondition of '%s' may not hold", func->name));
    v->st->vars = vars;
    for (int i = 0; i < v->scope.len; i++) {
        Var *var = v->scope.items[i];
        if (var->by_ref || var->type->kind == TY_REF || var->type->kind == TY_SLICE) continue;
        check_no_resources(v, v->st->vars[var->id], NULL, loc, var->name, "still owns memory on return");
    }
    check_no_chunks(v, loc, "at return");
}

static bool ast_path(const Expr *e, Place *path) {
    switch (e->kind) {
    case EX_VAR:
        if (e->var->borrow) return ast_path(e->var->borrow, path);
        path->var = e->var->id;
        path->cell = -1;
        path->len = 0;
        return true;
    case EX_ADDR: return ast_path(e->lhs, path);
    case EX_FIELD:
    case EX_INDEX:
    case EX_DEREF:
    case EX_SLICE:
        if (e->kind == EX_DEREF && e->lhs->type->kind == TY_RAW) return false;
        if (!ast_path(e->lhs, path)) return false;
        push_step(path, (Step){.kind = e->kind == EX_FIELD ? STEP_FIELD : e->kind == EX_DEREF ? STEP_DEREF : STEP_INDEX,
                               .field = e->index});
        return true;
    default: return false;
    }
}

static void add_path(Vec *paths, const Expr *e, int deref) {
    Place path;
    if (!ast_path(e, &path)) return;
    if (deref) push_step(&path, (Step){.kind = STEP_DEREF});
    vec_push(paths, xcopy(&path, sizeof path));
}

static void collect_expr(Expr *e, Vec *paths) {
    if (!e) return;
    if (e->is_move) add_path(paths, e, 0);
    if (e->kind == EX_TAKE) add_path(paths, e->args.items[0], 0);
    if (e->kind == EX_CALL) {
        for (int i = 0; i < e->func->params.len; i++) {
            Var *param = e->func->params.items[i];
            Expr *arg = e->args.items[i];
            if (param->by_ref && !param->is_const) add_path(paths, arg, 0);
            if (param->type->kind == TY_REF && !param->type->is_const) add_path(paths, arg, arg->kind != EX_ADDR);
            if (param->type->kind == TY_SLICE && !param->type->is_const) add_path(paths, arg, 0);
        }
    }
    collect_expr(e->lhs, paths);
    collect_expr(e->rhs, paths);
    collect_expr(e->third, paths);
    for (int i = 0; i < e->args.len; i++) collect_expr(e->args.items[i], paths);
}

static void collect_stmt(Stmt *s, Vec *paths) {
    if (!s) return;
    if (s->kind == ST_ASSIGN) add_path(paths, s->target, 0);
    if (s->kind == ST_DELETE && s->expr->type->kind != TY_RAW) add_path(paths, s->expr, 0);
    if (s->kind != ST_ASSERT) {
        collect_expr(s->expr, paths);
        collect_expr(s->target, paths);
        collect_expr(s->upper, paths);
    }
    for (int i = 0; i < s->body.len; i++) collect_stmt(s->body.items[i], paths);
    collect_stmt(s->then_branch, paths);
    collect_stmt(s->else_branch, paths);
    for (int i = 0; i < s->arms.len; i++) collect_stmt(((Arm *)s->arms.items[i])->body, paths);
}

static void check_shape(Verifier *v, State *head, SVal *before, SVal *after, const char *name) {
    if (!before || !after) return;
    if (after->kind == SV_STRUCT) {
        for (int i = 0; i < after->nitems; i++) {
            Field *field = after->type->sd->fields.items[i];
            check_shape(v, head, before->items[i], after->items[i], field->name);
        }
        return;
    }
    if (after->kind != SV_PTR && after->type->kind != TY_OWNSLICE) return;
    if (after->gone && !before->gone) {
        prove(v, term_bool(false), v->loc, "separation", NULL,
              "'%s' is released inside the loop and not restored before the next iteration", name);
    } else if (!after->gone && before->gone) {
        Term empty = after->kind == SV_PTR ? t_eq(after->term, term_int(0)) : term_bool(false);
        prove(v, empty, v->loc, "separation", NULL, "memory owned by '%s' would leak in the next iteration", name);
    } else if (!after->gone && after->kind == SV_PTR && after->chunk >= 0) {
        SVal *content = v->st->heap[after->chunk];
        if (before->chunk >= 0) check_shape(v, head, head->heap[before->chunk], content, name);
        else check_sealed(v, content, t_ne(after->term, term_int(0)), v->loc, name);
    }
}

static const char *var_name(Verifier *v, int id) {
    for (int i = 0; i < v->scope.len; i++)
        if (((Var *)v->scope.items[i])->id == id) return ((Var *)v->scope.items[i])->name;
    return "value";
}

Term loop_head(Verifier *v, const LoopShape *shape) {
    Stmt *s = shape->stmt;
    for (int i = 0; i < shape->paths.len; i++) {
        Place *path = shape->paths.items[i];
        if (v->st->vars[path->var]) check_invariants(v, v->st->vars[path->var], NULL, s->loc, NULL);
    }
    for (int i = 0; i < shape->paths.len; i++) {
        Place *path = shape->paths.items[i];
        SVal *value = havoc_path(v, v->st->vars[path->var], path, 0);
        v->st->vars[path->var] = value;
        shake_ranks(v, path);
    }
    for (int i = 0; i < shape->paths.len; i++) {
        Place *path = shape->paths.items[i];
        if (v->st->vars[path->var]) assume_invariants(v, v->st->vars[path->var], NULL);
    }
    Term counter = NULL;
    if (s->kind == ST_FOR) {
        SVal *value = sv_fresh(v, s->var->type, s->var->name);
        counter = value->term;
        v->st->vars[s->var->id] = value;
        Term end = term_ite(t_le(shape->lo, shape->hi), shape->hi, shape->lo);
        state_assume(v->st, t_and(t_le(shape->lo, counter), t_le(counter, end)));
    }
    v->st->nchunks = 0;
    produce_all(v, &s->invariants);
    return counter ? t_lt(counter, shape->hi) : eval(v, s->expr)->term;
}

void loop_body(Verifier *v, const LoopShape *shape, Loop *loop, Term cond) {
    Stmt *s = shape->stmt;
    int mark = v->st->nfacts;
    Term counter = s->kind == ST_FOR ? v->st->vars[s->var->id]->term : NULL;
    state_assume(v->st, cond);
    v->loop = loop;
    exec(v, s->then_branch);
    v->loop = loop->parent;
    vec_push(&loop->continues, v->st);
    v->st = state_merge(v, (State **)loop->continues.items, loop->continues.len, mark, NULL, NULL, s->loc);
    if (counter && !v->st->dead) v->st->vars[s->var->id] = sv_scalar(s->var->type, t_add(counter, term_int(1)));
}

static void exec_loop(Verifier *v, Stmt *s) {
    bool counted = s->kind == ST_FOR;
    if (counted)
        explain_line(v, 0, "%s for (%s in %s..%s)", at(s->loc), s->var->name, expr_text(s->expr), expr_text(s->upper));
    else explain_line(v, 0, "%s while (%s)", at(s->loc), expr_text(s->expr));
    v->depth++;
    int scope_mark = v->scope.len;
    LoopShape shape = {.stmt = s};
    if (counted) {
        shape.lo = eval(v, s->expr)->term;
        shape.hi = eval(v, s->upper)->term;
        v->st->vars[s->var->id] = sv_scalar(s->var->type, shape.lo);
        vec_push(&v->scope, s->var);
    }
    consume_all(v, &s->invariants, (Loc){0}, "loop invariant may not hold on entry");
    shape.nframe = v->st->nchunks;
    shape.frame = xalloc(sizeof *shape.frame * (shape.nframe + 1));
    if (shape.nframe) memcpy(shape.frame, v->st->chunks, sizeof *shape.frame * shape.nframe);
    if (!counted) collect_expr(s->expr, &shape.paths);
    collect_stmt(s->then_branch, &shape.paths);

    const Inference *inferred = v->infer ? infer_loop(v, &shape) : NULL;
    Term cond = loop_head(v, &shape);
    if (inferred) assume_inferred(v, inferred);
    State *head = state_clone(v->st), *exit_state = state_clone(v->st);
    int mark = v->st->nfacts;
    state_assume(exit_state, term_not(cond));
    Term variant = NULL;
    if (s->decreases) {
        state_assume(v->st, cond);
        variant = measure(v, s->decreases);
        prove(v, t_ge(variant, term_int(0)), s->decreases->loc, "refinement", s->decreases,
              "loop variant may be negative");
    }
    Loop loop = {.parent = v->loop, .scope_mark = v->scope.len, .frame = shape.frame, .nframe = shape.nframe};
    loop_body(v, &shape, &loop, cond);

    if (!v->st->dead) {
        v->loc = s->loc;
        Term next = variant ? measure(v, s->decreases) : NULL;
        consume_all(v, &s->invariants, (Loc){0}, "loop invariant may not be preserved by the loop body");
        check_no_chunks(v, s->loc, "at the end of the loop body");
        if (variant)
            prove(v, t_lt(next, variant), s->decreases->loc, "refinement", s->decreases,
                  "loop variant may not decrease");
        for (int i = 0; i < shape.paths.len; i++) {
            int var = ((Place *)shape.paths.items[i])->var;
            if (!head->vars[var]) continue;
            check_shape(v, head, head->vars[var], v->st->vars[var], var_name(v, var));
            check_invariants(v, v->st->vars[var], NULL, s->loc, NULL);
        }
    }
    vec_push(&loop.breaks, exit_state);
    for (int i = 0; i < loop.breaks.len; i++) restore_frame(loop.breaks.items[i], &loop);
    v->st = state_merge(v, (State **)loop.breaks.items, loop.breaks.len, mark, NULL, NULL, s->loc);
    if (counted) leave_scope(v, scope_mark, s->loc);
    v->depth--;
}

static void exec_match(Verifier *v, Stmt *s) {
    SVal *subject = eval(v, s->expr);
    explain_line(v, 0, "%s match (%s)", at(s->loc), expr_text(s->expr));
    bool is_bool = s->expr->type->kind == TY_BOOL;
    State *base = v->st, **states = xalloc(sizeof *states * (s->arms.len + 1));
    int mark = base->nfacts;
    for (int i = 0; i < s->arms.len; i++) {
        Arm *arm = s->arms.items[i];
        v->st = state_clone(base);
        for (int j = 0; j < s->arms.len; j++) {
            Arm *other = s->arms.items[j];
            if (arm->wildcard ? other->wildcard : j != i) continue;
            Term value = is_bool ? term_bool(other->value) : term_int(other->value);
            state_assume(v->st, arm->wildcard ? t_ne(subject->term, value) : t_eq(subject->term, value));
        }
        int scope_mark = v->scope.len;
        for (int j = 0; j < arm->binds.len; j++) {
            Var *bind = arm->binds.items[j];
            SVal *item = subject->items[payload_offset(arm->variant) + j];
            v->st->vars[bind->id] = item ? as_type(item, bind->type) : sv_fresh(v, bind->type, bind->name);
            vec_push(&v->scope, bind);
        }
        const char *name = arm->wildcard ? "_" : arm->variant ? arm->variant->name : arm->value ? "true" : "false";
        explain_line(v, 1, "arm %s", name);
        v->depth += 2;
        exec(v, arm->body);
        v->depth -= 2;
        leave_scope(v, scope_mark, arm->loc);
        states[i] = v->st;
    }
    v->st = state_merge(v, states, s->arms.len, mark, NULL, NULL, s->loc);
}

static void exec(Verifier *v, Stmt *s) {
    if (v->st->dead) return;
    v->loc = s->loc;
    switch (s->kind) {
    case ST_BLOCK: {
        int mark = v->scope.len;
        for (int i = 0; i < s->body.len; i++) exec(v, s->body.items[i]);
        leave_scope(v, mark, s->loc);
        break;
    }
    case ST_DECL: {
        if (s->var->borrow) {
            eval_place(v, s->expr);
            place_of(v, s->expr, &v->aliases[s->var->id]);
            break;
        }
        SVal *value = as_type(eval(v, s->expr), s->var->type);
        check_type(v, value, s->var->type, s->loc, s->expr);
        v->st->vars[s->var->id] = value;
        vec_push(&v->scope, s->var);
        break;
    }
    case ST_ASSIGN: {
        SVal *value = eval(v, s->expr);
        Type *type = s->target->type;
        Place place;
        place_of(v, s->target, &place);
        SVal *current = read_place(v, &place);
        if (s->op != OP_NONE) {
            Term term = type->kind == TY_F64 ? term_var(false, "float")
                                             : arithmetic(v, s->op, type, current->term, value->term, s->expr, s->loc,
                                                          s->expr);
            value = sv_scalar(type, term);
        } else if (type_is_linear(type)) {
            check_no_resources(v, current, NULL, s->loc, describe(s->target), "is overwritten while it owns memory");
        }
        value = as_type(value, type);
        check_type(v, value, type, s->loc, s->expr);
        write_place(v, &place, value);
        if (place.cell >= 0) check_invariants(v, v->st->chunks[place.cell]->value, NULL, s->loc, NULL);
        else if (type_is_linear(type) && !value->is_null) shake_ranks(v, &place);
        break;
    }
    case ST_IF: {
        Term cond = eval(v, s->expr)->term;
        explain_line(v, 0, "%s if (%s)", at(s->loc), expr_text(s->expr));
        int mark = v->st->nfacts;
        State *other = state_clone(v->st);
        state_assume(other, term_not(cond));
        state_assume(v->st, cond);
        v->depth++;
        explain_line(v, 0, "then");
        v->depth++;
        exec(v, s->then_branch);
        v->depth--;
        State *branches[2] = {v->st, other};
        v->st = other;
        v->depth++;
        explain_line(v, 0, "else");
        v->depth++;
        if (s->else_branch) exec(v, s->else_branch);
        v->depth -= 2;
        branches[1] = v->st;
        v->st = state_merge(v, branches, 2, mark, NULL, NULL, s->loc);
        break;
    }
    case ST_WHILE:
    case ST_FOR: exec_loop(v, s); break;
    case ST_MATCH: exec_match(v, s); break;
    case ST_RETURN: {
        SVal *result = s->expr ? as_type(eval(v, s->expr), v->func->ret) : NULL;
        for (Loop *loop = v->loop; loop; loop = loop->parent) restore_frame(v->st, loop);
        check_exit(v, result, s->loc);
        v->st->dead = true;
        break;
    }
    case ST_BREAK:
    case ST_CONTINUE:
        for (int i = v->scope.len - 1; i >= v->loop->scope_mark; i--) {
            Var *var = v->scope.items[i];
            check_no_resources(v, v->st->vars[var->id], NULL, s->loc, var->name,
                               "still owns memory when leaving the loop body");
        }
        vec_push(s->kind == ST_BREAK ? &v->loop->breaks : &v->loop->continues, state_clone(v->st));
        v->st->dead = true;
        break;
    case ST_DELETE: {
        if (s->expr->type->kind == TY_RAW) {
            Term address = eval(v, s->expr)->term;
            release_cell(v, s->expr->type->elem->sd, address, s->loc, describe(s->expr));
            break;
        }
        Place place;
        place_of(v, s->expr, &place);
        SVal *value = read_place(v, &place);
        if (value->gone) {
            prove(v, term_bool(false), s->loc, "separation", NULL,
                  value->gone == FREED ? "double free of '%s'" : "'%s' is deleted after it was moved",
                  describe(s->expr));
            break;
        }
        v->separation_proofs++;
        if (value->kind == SV_PTR && type_is_linear(value->type->elem)) {
            SVal *content = value->chunk >= 0 ? v->st->heap[value->chunk] : sv_fresh(v, value->type->elem, "cell");
            check_no_resources(v, content, t_ne(value->term, term_int(0)), s->loc, describe(s->expr),
                               "is deleted while it still owns memory");
        }
        write_place(v, &place, sv_gone(value, FREED));
        break;
    }
    case ST_ASSERT:
        prove(v, spec_term(v, s->expr), s->loc, "refinement", s->expr, "assertion may fail");
        break;
    case ST_FOLD:
    case ST_UNFOLD: fold_predicate(v, s->expr, s->kind == ST_UNFOLD); break;
    case ST_EXPR: {
        SVal *value = eval(v, s->expr);
        if (value && type_is_linear(value->type))
            check_no_resources(v, value, NULL, s->loc, "temporary", "is discarded while it owns memory");
        break;
    }
    }
}

static State *new_state(int nvars) {
    heap_reset();
    State *st = xalloc(sizeof *st);
    st->nvars = nvars;
    st->vars = xalloc(sizeof *st->vars * (nvars + 1));
    return st;
}

static void run_function(Verifier *v, Func *func) {
    v->st = new_state(func->nvars);
    v->func = func;
    v->scope = (Vec){0};
    v->loop = NULL;
    v->loc = func->loc;
    v->old = NULL;
    v->depth = 0;
    explain_line(v, 0, "function %s", func->name);
    v->depth = 1;
    v->aliases = xalloc(sizeof *v->aliases * (func->nvars + 1));
    for (int i = 0; i < func->params.len; i++) {
        Var *param = func->params.items[i];
        v->st->vars[i] = sv_fresh(v, param->type, param->name);
        vec_push(&v->scope, param);
    }
    produce_all(v, &func->preconds);
    v->vacuous = solver_quick(v->st->facts, v->st->nfacts, term_bool(false));
    unfold_olds(v, func);
    v->old = state_clone(v->st);
    v->measure = func->decreases ? measure(v, func->decreases) : NULL;
    v->entry = xcopy(v->st->vars, sizeof *v->st->vars * func->nvars);
    exec(v, func->body);
    if (v->st->dead) return;
    if (func->result)
        prove(v, term_bool(false), func->loc, "refinement", NULL,
              "function '%s' may finish without returning a value", func->name);
    else check_exit(v, NULL, func->loc);
}

static bool has_loop(const Stmt *s) {
    if (!s) return false;
    if (s->kind == ST_WHILE || s->kind == ST_FOR) return true;
    for (int i = 0; i < s->body.len; i++)
        if (has_loop(s->body.items[i])) return true;
    for (int i = 0; i < s->arms.len; i++)
        if (has_loop(((Arm *)s->arms.items[i])->body)) return true;
    return has_loop(s->then_branch) || has_loop(s->else_branch);
}

static bool proves_as_written(Verifier *v, Func *func) {
    int refinement = v->refinement_proofs, separation = v->separation_proofs;
    v->silent = true;
    v->suppressed_before = diag_suppressed;
    diag_muted++;
    run_function(v, func);
    diag_muted--;
    v->silent = false;
    if (diag_suppressed == v->suppressed_before) return true;
    v->refinement_proofs = refinement;
    v->separation_proofs = separation;
    return false;
}

static void verify_function(Verifier *v, Func *func) {
    bool loops = has_loop(func->body);
    if (!loops) {
        run_function(v, func);
    } else if (!proves_as_written(v, func)) {
        v->infer = true;
        run_function(v, func);
        v->infer = false;
    } else if (verify_explain || solver_emitting()) {
        int refinement = v->refinement_proofs, separation = v->separation_proofs;
        run_function(v, func);
        v->refinement_proofs = refinement;
        v->separation_proofs = separation;
    }
    if (v->vacuous) diag_warning(func->loc, "precondition of '%s' is contradictory", func->name);
}

static void check_contract(Verifier *v, Func *func) {
    v->st = new_state(func->nvars);
    for (int i = 0; i < func->params.len; i++) {
        Var *param = func->params.items[i];
        v->st->vars[i] = sv_fresh(v, param->type, param->name);
    }
    for (int i = 0; i < func->preconds.len; i++) state_assume(v->st, spec_term(v, func->preconds.items[i]));
    if (func->result) v->st->vars[func->result->id] = sv_fresh(v, func->ret, "result");
    for (int i = 0; i < func->postconds.len; i++) state_assume(v->st, spec_term(v, func->postconds.items[i]));
    if (solver_quick(v->st->facts, v->st->nfacts, term_bool(false)))
        diag_error(func->loc, "security", "contract of extern '%s' is contradictory", func->name);
}

static void check_satisfiable(Verifier *v, Type *type, Loc loc, const char *kind, const char *name) {
    v->st = new_state(0);
    sv_fresh(v, type, name);
    if (solver_quick(v->st->facts, v->st->nfacts, term_bool(false)))
        diag_warning(loc, "%s '%s' is contradictory", kind, name);
}

bool verify_program(Program *program, int *refinement_proofs, int *separation_proofs) {
    solver_init();
    Verifier v = {0};
    for (int i = 0; i < program->structs.len; i++) {
        StructDecl *sd = program->structs.items[i];
        diag_note = sd->note;
        if (sd->invariants.len) check_satisfiable(&v, sd->type, sd->loc, "invariant of struct", sd->name);
    }
    diag_note = NULL;
    for (int i = 0; i < program->decls.len; i++) {
        Decl *decl = program->decls.items[i];
        if (decl->kind == DECL_ALIAS && decl->type->refine)
            check_satisfiable(&v, decl->type, decl->loc, "refinement of type", decl->name);
    }
    for (int i = 0; i < program->funcs.len; i++) {
        Func *func = program->funcs.items[i];
        diag_note = func->note;
        if (func->is_predicate) {
            v.st = new_state(0);
            v.func = func;
            check_predicate(&v, func);
        } else if (func->is_extern) check_contract(&v, func);
        else verify_function(&v, func);
    }
    diag_note = NULL;
    *refinement_proofs = v.refinement_proofs;
    *separation_proofs = v.separation_proofs;
    return !diag_errors;
}
