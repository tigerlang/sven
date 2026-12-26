#ifndef SVEN_VERIFY_H
#define SVEN_VERIFY_H

#include <cvc5/c/cvc5.h>

#include "../ast.h"

typedef Cvc5Term Term;

typedef enum { SOLVER_UNSAT, SOLVER_SAT, SOLVER_UNKNOWN } SolverStatus;

void solver_init(void);
void solver_emit_file(const char *path);
bool solver_emitting(void);
SolverStatus solver_check(Term *facts, int count, Term goal, Term *probes, int nprobes, char **values,
                          const char **reason);
bool solver_entails(Term *facts, int count, Term goal);
bool solver_quick(Term *facts, int count, Term goal);
int solver_decide(Term *facts, int count, Term goal);
void solver_dump(Term *facts, int count, Term goal, const char *label);
char *term_text(Term term);
char *expr_text(const Expr *e);
Term term_int(int64_t value);
Term term_number(const char *digits);
Term term_bool(bool value);
Term term_var(bool boolean, const char *name);
Term term_bound(const char *name);
Term term_quantifier(bool universal, Term bound, Term body);
bool term_same(Term lhs, Term rhs);
Term term_fun(int arity, bool boolean, const char *name);
Term term_app(Term fun, Term arg);
Term term_app2(Term fun, Term first, Term second);
Term term_op(Cvc5Kind kind, Term lhs, Term rhs);
Term term_not(Term value);
Term term_neg(Term value);
Term term_ite(Term cond, Term then_value, Term else_value);

#define t_add(a, b) term_op(CVC5_KIND_ADD, a, b)
#define t_sub(a, b) term_op(CVC5_KIND_SUB, a, b)
#define t_mul(a, b) term_op(CVC5_KIND_MULT, a, b)
#define t_div(a, b) term_op(CVC5_KIND_INTS_DIVISION, a, b)
#define t_mod(a, b) term_op(CVC5_KIND_INTS_MODULUS, a, b)
#define t_eq(a, b) term_op(CVC5_KIND_EQUAL, a, b)
#define t_not(a) term_not(a)
#define t_ne(a, b) term_not(t_eq(a, b))
#define t_lt(a, b) term_op(CVC5_KIND_LT, a, b)
#define t_le(a, b) term_op(CVC5_KIND_LEQ, a, b)
#define t_gt(a, b) term_op(CVC5_KIND_GT, a, b)
#define t_ge(a, b) term_op(CVC5_KIND_GEQ, a, b)
#define t_and(a, b) term_op(CVC5_KIND_AND, a, b)
#define t_or(a, b) term_op(CVC5_KIND_OR, a, b)
#define t_implies(a, b) term_op(CVC5_KIND_IMPLIES, a, b)

typedef struct Content Content;
typedef struct Verifier Verifier;
typedef struct Inference Inference;
typedef struct SVal SVal;

extern bool verify_explain;
void verify_configure(bool explain, const char *smt_path);
void explain_line(struct Verifier *v, int extra, const char *format, ...);

typedef enum { SV_SCALAR, SV_STRUCT, SV_ENUM, SV_VIEW, SV_PTR } SKind;
enum { HELD, MOVED, FREED };

struct SVal {
    SKind kind;
    Type *type;
    Term term;
    Term len, offset;
    Content *content;
    SVal **items;
    int nitems;
    int chunk;
    int gone;
    Term rank;
    bool is_null;
};

typedef struct {
    Func *pred;
    StructDecl *sd;
    Term *args;
    int nargs;
    SVal *value;
    Term guard;
} Chunk;

typedef struct {
    SVal **vars;
    int nvars;
    SVal **heap;
    int nheap, heap_cap;
    Term *facts;
    int nfacts, facts_cap;
    Chunk **chunks;
    int nchunks, chunks_cap;
    bool dead;
} State;

typedef enum { STEP_FIELD, STEP_DEREF, STEP_INDEX } StepKind;

typedef struct {
    StepKind kind;
    int field;
    Term lo, hi;
} Step;

typedef struct {
    int var;
    int cell;
    int len;
    Step steps[24];
} Place;

typedef struct Loop {
    struct Loop *parent;
    int scope_mark;
    Vec breaks, continues;
    Chunk **frame;
    int nframe;
} Loop;

typedef struct {
    Stmt *stmt;
    Vec paths;
    Term lo, hi;
    Chunk **frame;
    int nframe;
} LoopShape;

struct Verifier {
    Func *func;
    State *st;
    SVal **entry;
    State *old;
    Term measure;
    Place *aliases;
    Chunk **view;
    int nview;
    Vec bound, bound_values;
    Term bound_facts;
    Vec scope;
    Loop *loop;
    int spec;
    bool silent, assuming, infer, vacuous;
    int suppressed_before, depth;
    Loc loc;
    int refinement_proofs, separation_proofs;
};

State *state_clone(const State *st);
void state_assume(State *st, Term fact);
void state_assume_under(State *st, Term guard, Term fact);
void assume(Verifier *v, Term fact);
void chunk_add(State *st, Chunk *chunk);
void chunk_remove(State *st, int index);
void rank_fresh(Verifier *v, SVal *pointer);
void rank_below(Verifier *v, const SVal *content, const SVal *pointer);
int heap_add(State *st, SVal *value);
void heap_reset(void);
State *state_merge(Verifier *v, State **branches, int count, int mark, SVal **results, SVal **result, Loc loc);

SVal *sv_new(SKind kind, Type *type);
SVal *sv_dup(const SVal *value);
SVal *sv_scalar(Type *type, Term term);
SVal *sv_fresh(Verifier *v, Type *type, const char *name);
SVal *sv_refresh(Verifier *v, SVal *value);
SVal *sv_gone(SVal *value, int reason);
int payload_offset(const Variant *variant);

Content *content_base(Type *elem);
Content *content_fill(Term value);
Content *content_store(Content *prev, Term index, Term value);
Content *content_havoc(Content *prev, Term lo, Term hi, Content *fresh);
Content *content_ite(Term cond, Content *then_content, Content *else_content);
Term content_load(const Content *content, Term index);
Type *element_type(Type *type);

bool prove(Verifier *v, Term goal, Loc loc, const char *category, Expr *context, const char *format, ...);
Term spec_term(Verifier *v, Expr *e);
Term predicate_term(Verifier *v, Expr *pred, SVal *self);

Term type_bound(Type *type, bool upper);
void assume_type(Verifier *v, SVal *value, Type *type);
void check_type(Verifier *v, SVal *value, Type *type, Loc loc, Expr *context);
void assume_invariants(Verifier *v, SVal *value, Term guard);
void check_invariants(Verifier *v, SVal *value, Term guard, Loc loc, Expr *context);
Term arithmetic(Verifier *v, Op op, Type *type, Term lhs, Term rhs, const Expr *rhs_expr, Loc loc, Expr *context);

void heap_unfold(Verifier *v, const Place *pointer, Loc loc, Expr *context);
bool check_live(Verifier *v, const SVal *value, Loc loc, const char *name);
void check_no_resources(Verifier *v, SVal *value, Term guard, Loc loc, const char *name, const char *reason);
void check_sealed(Verifier *v, SVal *value, Term guard, Loc loc, const char *name);
void check_disjoint(Verifier *v, const Place *a, const Place *b, Loc loc, const char *name);
SVal *havoc_path(Verifier *v, SVal *value, const Place *path, int depth);

SVal *read_place(Verifier *v, const Place *place);
void write_place(Verifier *v, const Place *place, SVal *value);

int access_cell(Verifier *v, StructDecl *sd, Term address, Loc loc, const char *name);
SVal *allocate_cell(Verifier *v, Type *type, SVal *content);
void release_cell(Verifier *v, StructDecl *sd, Term address, Loc loc, const char *name);
void produce(Verifier *v, Expr *assertion);
void consume(Verifier *v, Expr *assertion, Loc loc, const char *what);
void produce_all(Verifier *v, const Vec *assertions);
void consume_all(Verifier *v, const Vec *assertions, Loc loc, const char *what);
void fold_predicate(Verifier *v, Expr *instance, bool unfold);
void check_predicate(Verifier *v, Func *pred);
void check_no_chunks(Verifier *v, Loc loc, const char *when);

Term loop_head(Verifier *v, const LoopShape *shape);
void loop_body(Verifier *v, const LoopShape *shape, Loop *loop, Term cond);
const Inference *infer_loop(Verifier *v, const LoopShape *shape);
void assume_inferred(Verifier *v, const Inference *inf);

bool verify_program(Program *program, int *refinement_proofs, int *separation_proofs);

#endif
