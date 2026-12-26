#include "verify.h"

static Cvc5TermManager *manager;
static Cvc5 *solver;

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

static Cvc5Result check(Term *facts, int count, Term goal) {
    cvc5_push(solver, 1);
    for (int i = 0; i < count; i++) cvc5_assert_formula(solver, facts[i]);
    cvc5_assert_formula(solver, term_not(goal));
    return cvc5_check_sat(solver);
}

bool solver_prove(Term *facts, int count, Term goal, Term *probes, int nprobes, char **values) {
    Cvc5Result result = check(facts, count, goal);
    bool proven = cvc5_result_is_unsat(result);
    if (!proven && cvc5_result_is_sat(result))
        for (int i = 0; i < nprobes; i++) values[i] = render_value(cvc5_get_value(solver, probes[i]));
    cvc5_pop(solver, 1);
    return proven;
}

int solver_decide(Term *facts, int count, Term goal) {
    cvc5_set_option(solver, "tlimit-per", "500");
    Cvc5Result result = check(facts, count, goal);
    int verdict = cvc5_result_is_unsat(result) ? 1 : cvc5_result_is_sat(result) ? 0 : -1;
    cvc5_pop(solver, 1);
    cvc5_set_option(solver, "tlimit-per", "8000");
    return verdict;
}

bool solver_quick(Term *facts, int count, Term goal) { return solver_decide(facts, count, goal) > 0; }
