#include "verify.h"

static Cvc5TermManager *manager;
static Cvc5 *solver;
static FILE *smt_file;

void solver_init(void) {
    if (solver) return;
    manager = cvc5_term_manager_new();
    solver = cvc5_new(manager);
    cvc5_set_option(solver, "incremental", "true");
    cvc5_set_option(solver, "produce-models", "true");
    cvc5_set_option(solver, "tlimit-per", "8000");
    cvc5_set_option(solver, "enum-inst", "true");
    cvc5_set_option(solver, "purify-triggers", "true");
    cvc5_set_option(solver, "nl-ext-tplanes", "true");
    cvc5_set_logic(solver, "UFNIA");
}

void solver_emit_file(const char *path) {
    if (!path) return;
    smt_file = fopen(path, "wb");
    if (!smt_file) fatal("cannot write '%s'", path);
}

bool solver_emitting(void) { return smt_file != NULL; }

typedef struct {
    FILE *file;
    char *data;
    size_t len, cap;
} Sink;

static void sink_write(Sink *sink, const char *text, size_t size) {
    if (sink->file) {
        fwrite(text, 1, size, sink->file);
        return;
    }
    if (sink->len + size + 1 > sink->cap) {
        sink->cap = (sink->len + size + 1) * 2 + 64;
        sink->data = xgrow(sink->data, (int)sink->cap, 1);
    }
    memcpy(sink->data + sink->len, text, size);
    sink->len += size;
    sink->data[sink->len] = 0;
}

static void sink_puts(Sink *sink, const char *text) { sink_write(sink, text, strlen(text)); }

static void print_symbol(Sink *out, const char *symbol, bool pretty) {
    if (pretty) {
        const char *bang = strchr(symbol, '!');
        if (bang) {
            sink_write(out, symbol, bang - symbol);
            return;
        }
    }
    sink_puts(out, symbol);
}

static void print_term(Sink *out, Term term, bool pretty);

static void print_sort(Sink *out, Cvc5Sort sort) {
    if (cvc5_sort_is_boolean(sort)) sink_puts(out, "Bool");
    else if (cvc5_sort_is_integer(sort)) sink_puts(out, "Int");
    else if (cvc5_sort_is_fun(sort)) {
        size_t count = 0;
        const Cvc5Sort *domain = cvc5_sort_fun_get_domain(sort, &count);
        sink_puts(out, "(");
        for (size_t i = 0; i < count; i++) {
            if (i) sink_puts(out, " ");
            print_sort(out, domain[i]);
        }
        sink_puts(out, ") ");
        print_sort(out, cvc5_sort_fun_get_codomain(sort));
    } else fatal("cannot print SMT-LIB sort '%s'", cvc5_sort_to_string(sort));
}

static void print_signature(Sink *out, Cvc5Sort sort) {
    if (!cvc5_sort_is_fun(sort)) {
        sink_puts(out, "() ");
        print_sort(out, sort);
        return;
    }
    print_sort(out, sort);
}

static const char *operator_name(Cvc5Kind kind) {
    switch (kind) {
    case CVC5_KIND_ADD: return "+";
    case CVC5_KIND_SUB: return "-";
    case CVC5_KIND_MULT: return "*";
    case CVC5_KIND_INTS_DIVISION: return "div";
    case CVC5_KIND_INTS_MODULUS: return "mod";
    case CVC5_KIND_EQUAL: return "=";
    case CVC5_KIND_LT: return "<";
    case CVC5_KIND_LEQ: return "<=";
    case CVC5_KIND_GT: return ">";
    case CVC5_KIND_GEQ: return ">=";
    case CVC5_KIND_AND: return "and";
    case CVC5_KIND_OR: return "or";
    case CVC5_KIND_IMPLIES: return "=>";
    case CVC5_KIND_NOT: return "not";
    case CVC5_KIND_NEG: return "-";
    default: return NULL;
    }
}

static void print_term(Sink *out, Term term, bool pretty) {
    if (cvc5_term_is_integer_value(term)) {
        const char *value = cvc5_term_get_integer_value(term);
        if (value[0] == '-') {
            sink_puts(out, "(- ");
            sink_puts(out, value + 1);
            sink_puts(out, ")");
        } else sink_puts(out, value);
        return;
    }
    if (cvc5_term_is_boolean_value(term)) {
        sink_puts(out, cvc5_term_get_boolean_value(term) ? "true" : "false");
        return;
    }
    Cvc5Kind kind = cvc5_term_get_kind(term);
    size_t count = cvc5_term_get_num_children(term);
    const char *op = operator_name(kind);
    if (op) {
        sink_puts(out, "(");
        sink_puts(out, op);
        for (size_t i = 0; i < count; i++) {
            sink_puts(out, " ");
            print_term(out, cvc5_term_get_child(term, i), pretty);
        }
        sink_puts(out, ")");
        return;
    }
    switch (kind) {
    case CVC5_KIND_CONSTANT:
    case CVC5_KIND_VARIABLE:
        print_symbol(out, cvc5_term_get_symbol(term), pretty);
        return;
    case CVC5_KIND_APPLY_UF:
        sink_puts(out, "(");
        print_term(out, cvc5_term_get_child(term, 0), pretty);
        for (size_t i = 1; i < count; i++) {
            sink_puts(out, " ");
            print_term(out, cvc5_term_get_child(term, i), pretty);
        }
        sink_puts(out, ")");
        return;
    case CVC5_KIND_ITE:
        sink_puts(out, "(ite ");
        print_term(out, cvc5_term_get_child(term, 0), pretty);
        sink_puts(out, " ");
        print_term(out, cvc5_term_get_child(term, 1), pretty);
        sink_puts(out, " ");
        print_term(out, cvc5_term_get_child(term, 2), pretty);
        sink_puts(out, ")");
        return;
    case CVC5_KIND_FORALL:
    case CVC5_KIND_EXISTS: {
        sink_puts(out, kind == CVC5_KIND_FORALL ? "(forall (" : "(exists (");
        Term bound = cvc5_term_get_child(term, 0);
        size_t variables = cvc5_term_get_num_children(bound);
        for (size_t i = 0; i < variables; i++) {
            if (i) sink_puts(out, " ");
            Term variable = cvc5_term_get_child(bound, i);
            sink_puts(out, "(");
            sink_puts(out, cvc5_term_get_symbol(variable));
            sink_puts(out, " ");
            print_sort(out, cvc5_term_get_sort(variable));
            sink_puts(out, ")");
        }
        sink_puts(out, ") ");
        print_term(out, cvc5_term_get_child(term, 1), pretty);
        sink_puts(out, ")");
        return;
    }
    default: fatal("cannot print SMT-LIB term of kind %d", (int)kind);
    }
}

char *term_text(Term term) {
    Sink out = {0};
    print_term(&out, term, true);
    return out.data ? out.data : str_format("");
}

typedef struct {
    const char **names;
    Cvc5Sort *sorts;
    int len, cap;
} Decls;

static void declare(Decls *decls, const char *name, Cvc5Sort sort) {
    for (int i = 0; i < decls->len; i++)
        if (!strcmp(decls->names[i], name)) return;
    if (decls->len == decls->cap) {
        decls->cap = decls->cap ? decls->cap * 2 : 16;
        decls->names = xgrow(decls->names, decls->cap, sizeof *decls->names);
        decls->sorts = xgrow(decls->sorts, decls->cap, sizeof *decls->sorts);
    }
    decls->names[decls->len] = name;
    decls->sorts[decls->len++] = sort;
}

static void collect_decls(Decls *decls, Term term) {
    if (cvc5_term_is_integer_value(term) || cvc5_term_is_boolean_value(term)) return;
    Cvc5Kind kind = cvc5_term_get_kind(term);
    if (kind == CVC5_KIND_CONSTANT) {
        if (cvc5_term_has_symbol(term))
            declare(decls, str_format("%s", cvc5_term_get_symbol(term)), cvc5_term_get_sort(term));
        return;
    }
    if (kind == CVC5_KIND_VARIABLE) return;
    size_t count = cvc5_term_get_num_children(term);
    for (size_t i = 0; i < count; i++) collect_decls(decls, cvc5_term_get_child(term, i));
}

void solver_dump(Term *facts, int count, Term goal, const char *label) {
    if (!smt_file) return;
    fprintf(smt_file, "; %s\n(reset)\n(set-logic UFNIA)\n", label ? label : "goal");
    Decls decls = {0};
    for (int i = 0; i < count; i++) collect_decls(&decls, facts[i]);
    collect_decls(&decls, goal);
    Sink out = {.file = smt_file};
    for (int i = 0; i < decls.len; i++) {
        sink_puts(&out, "(declare-fun ");
        sink_puts(&out, decls.names[i]);
        sink_puts(&out, " ");
        print_signature(&out, decls.sorts[i]);
        sink_puts(&out, ")\n");
    }
    for (int i = 0; i < count; i++) {
        sink_puts(&out, "(assert ");
        print_term(&out, facts[i], false);
        sink_puts(&out, ")\n");
    }
    sink_puts(&out, "(assert (not ");
    print_term(&out, goal, false);
    sink_puts(&out, "))\n(check-sat)\n\n");
    fflush(smt_file);
}

static Cvc5Result check(Term *facts, int count, Term goal) {
    cvc5_push(solver, 1);
    for (int i = 0; i < count; i++) cvc5_assert_formula(solver, facts[i]);
    cvc5_assert_formula(solver, term_not(goal));
    return cvc5_check_sat(solver);
}

static Term mk(Cvc5Kind kind, int count, Term *args) { return cvc5_mk_term(manager, kind, count, args); }

Term term_int(int64_t value) { return cvc5_mk_integer_int64(manager, value); }

Term term_number(const char *digits) { return cvc5_mk_integer(manager, digits); }

Term term_bool(bool value) { return cvc5_mk_boolean(manager, value); }

static Cvc5Sort sort_of(bool boolean) {
    return boolean ? cvc5_get_boolean_sort(manager) : cvc5_get_integer_sort(manager);
}

Term term_var(bool boolean, const char *name) {
    static int counter;
    return cvc5_mk_const(manager, sort_of(boolean), str_format("%s!%d", name, counter++));
}

Term term_fun(int arity, bool boolean, const char *name) {
    static int counter;
    Cvc5Sort args[2] = {sort_of(false), sort_of(false)};
    Cvc5Sort sort = cvc5_mk_fun_sort(manager, arity, args, sort_of(boolean));
    return cvc5_mk_const(manager, sort, str_format("%s!f%d", name, counter++));
}

Term term_app(Term fun, Term arg) { return mk(CVC5_KIND_APPLY_UF, 2, (Term[]){fun, arg}); }

Term term_app2(Term fun, Term first, Term second) {
    return mk(CVC5_KIND_APPLY_UF, 3, (Term[]){fun, first, second});
}

Term term_op(Cvc5Kind kind, Term lhs, Term rhs) { return mk(kind, 2, (Term[]){lhs, rhs}); }

Term term_not(Term value) { return mk(CVC5_KIND_NOT, 1, &value); }

Term term_neg(Term value) { return mk(CVC5_KIND_NEG, 1, &value); }

Term term_ite(Term cond, Term then_value, Term else_value) {
    return mk(CVC5_KIND_ITE, 3, (Term[]){cond, then_value, else_value});
}

Term term_bound(const char *name) { return cvc5_mk_var(manager, sort_of(false), name); }

Term term_quantifier(bool universal, Term bound, Term body) {
    Term list = mk(CVC5_KIND_VARIABLE_LIST, 1, &bound);
    return mk(universal ? CVC5_KIND_FORALL : CVC5_KIND_EXISTS, 2, (Term[]){list, body});
}

bool term_same(Term lhs, Term rhs) { return cvc5_term_is_equal(lhs, rhs); }

static char *render_value(Term value) {
    const char *text = cvc5_term_to_string(value);
    if (!strncmp(text, "(- ", 3)) return str_format("-%.*s", (int)strlen(text) - 4, text + 3);
    return str_format("%s", text);
}

SolverStatus solver_check(Term *facts, int count, Term goal, Term *probes, int nprobes, char **values,
                          const char **reason) {
    Cvc5Result result = check(facts, count, goal);
    SolverStatus status = cvc5_result_is_unsat(result)    ? SOLVER_UNSAT
                          : cvc5_result_is_sat(result)    ? SOLVER_SAT
                                                          : SOLVER_UNKNOWN;
    if (status == SOLVER_SAT)
        for (int i = 0; i < nprobes; i++) values[i] = render_value(cvc5_get_value(solver, probes[i]));
    if (status == SOLVER_UNKNOWN && reason) {
        Cvc5UnknownExplanation why = cvc5_result_get_unknown_explanation(result);
        *reason = str_format("%s", cvc5_unknown_explanation_to_string(why));
    }
    cvc5_pop(solver, 1);
    return status;
}

bool solver_entails(Term *facts, int count, Term goal) {
    return solver_check(facts, count, goal, NULL, 0, NULL, NULL) == SOLVER_UNSAT;
}

int solver_decide(Term *facts, int count, Term goal) {
    cvc5_set_option(solver, "tlimit-per", "500");
    SolverStatus status = solver_check(facts, count, goal, NULL, 0, NULL, NULL);
    cvc5_set_option(solver, "tlimit-per", "8000");
    return status == SOLVER_UNSAT ? 1 : status == SOLVER_SAT ? 0 : -1;
}

bool solver_quick(Term *facts, int count, Term goal) { return solver_decide(facts, count, goal) > 0; }
