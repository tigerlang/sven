# Sven 0.1.2

A compiled language with C++-like syntax where safety is proven before the program is built.

- **Refinement types** cover values: overflow, division by zero, array bounds, casts, contracts.
- **Separation logic** covers memory: use after free, double free, leaks, null, aliasing.

No runtime checks are generated. Proofs use cvc5, code is produced with LLVM.

## Build

Linux (x86-64, arm64), macOS (Apple silicon, Intel) and Windows (x86-64, MSYS2). `make cvc5` downloads the
solver for the current system. Libraries also need `git`, `curl`, `tar` and `ssh-keygen`.

| System | Packages |
| --- | --- |
| Debian, Ubuntu | `apt install gcc make curl unzip llvm-18-dev zlib1g-dev` |
| macOS | `brew install llvm@18` and the Xcode command line tools |
| Windows, MSYS2 UCRT64 | `pacman -S make unzip curl mingw-w64-ucrt-x86_64-{gcc,llvm,zlib}` |

Set `LLVM_CONFIG` to use another LLVM installation.

```sh
make cvc5
make
make test
sudo make install
```

```sh
sven new hello && cd hello && sven run
```

## Language

```cpp
import std.io;

type Percent = i32 where self >= 0 && self <= 100;

struct Meter {
    i32 used;
    i32 limit;
    invariant(0 <= used && used <= limit);

    bool add(i32 amount)
        requires(amount >= 0)
    {
        if (amount > limit - used) {
            return false;
        }
        used += amount;
        return true;
    }
}

enum Request { Take(i32 amount), Stop }

Percent share(const Meter& meter)
    requires(meter.limit > 0 && meter.limit <= 1000)
{
    return meter.used * 100 / meter.limit;
}

struct Node { i64 value; own Node*? next; }

void destroy(own Node*? head) {
    own Node*? current = head;
    while (current != null)
        decreases(current)
    {
        own Node*? next = take(current.next);
        delete current;
        current = next;
    }
}

void main() {
    Meter meter = Meter{0, 500};
    Request request = Request::Take(125);
    match (request) {
        Request::Take(amount) => {
            if (amount >= 0) {
                meter.add(amount);
            }
        }
        Request::Stop => return;
    }
    if (meter.limit > 0 && meter.limit <= 1000) {
        println("used ", share(meter), "%");
    }

    own Node*? list = null;
    for (i64 i in 0..3) {
        list = new Node{i, list};
    }
    destroy(list);
}
```

- Every variable is initialized. Conversions are explicit (`as`). `+%`, `-%`, `*%` wrap.
- Parameters: `T` copies or moves, `T&` / `const T&` borrow, `T&?` may be null, `T[]` / `const T[]` are slices. Slices exist only as parameters.
- Heap: `own T*`, `own T*?`, `own T[]`, `new`, `delete`, `take`.
- Contracts: `requires`, `ensures`, `result`, `old()`, `==>`, `invariant`, `decreases`, `diverges`, `forall`, `exists`, `assert`.
- Modules: `import "file.sven";`, `import std.math;`, `import library.module;`, `pub import`, `namespace`, `using`, `private`. An import is not passed on unless it is `pub`.
- Standard library: `std.io`, `std.math`, `std.text`, `std.slice`.

Functions are checked one at a time: a caller knows only what `ensures` says.

## Generics

Structs, enums, functions and predicates take type parameters. Type arguments are inferred from the values and the
expected type, or written out. Methods use the parameters of their struct.

```cpp
struct Pair<K, V> { K key; V value; }
enum Option<T> { Some(T value), None }

T max<T>(T lhs, T rhs)
    ensures(result >= lhs && result >= rhs)
{
    return lhs > rhs ? lhs : rhs;
}

Pair<i32, bool> pair = Pair{7, true};
Option<i64> empty = Option::None;
i64 larger = max<i64>(3, 10);
```

Each set of type arguments is compiled, type checked and proven on its own, so `max<bool>` is rejected at `>` with a
note naming the place that asked for it. A generic that is never used is only parsed.

## Loop invariants

Counters and sums need no `invariant`. When a function with loops does not verify as written, bounds are derived for
the integers its loops change: how far they move per iteration, their limit from a `while` condition and the closed
form of sums over the counter. Only facts proven to be preserved by the loop are used.

```cpp
i32 sum = 0;
for (i32 i in 0..10) {
    sum += i;
}
assert(sum == 45);
```

Facts about array contents, heap structures and termination (`decreases`) are still written by hand.

## Quantifiers

`forall(i in lo..hi: condition)` and `exists(i in lo..hi: condition)` are allowed in every specification.

```cpp
void fill(i64[] values, i64 value)
    ensures(forall(i in 0..values.len: values[i] == value))
{
    for (i64 i in 0..values.len)
        invariant(forall(j in 0..i: values[j] == value))
    {
        values[i] = value;
    }
}
```

## Local references

`T&` and `const T&` name a variable, field or element. While a reference is in scope, its source cannot be
assigned, moved or deleted through the original name. A mutable reference is exclusive.

```cpp
i64& balance = account.balance;
balance += 5;
```

## Heap pointers and predicates

`T*` is a copyable, nullable pointer to a struct without `own` fields. Access needs the permission `acc(p)`,
and every permission must be released or returned. In contracts, loop invariants and predicates `&&`
separates permissions: `acc(p) && acc(q)` implies `p != q`.

A predicate names a heap shape, possibly recursively. `fold` packs its body into the predicate and `unfold`
opens it.

```cpp
struct Node { i64 value; Node* prev; Node* next; }

predicate dll(Node* node, Node* prev, i64 length) {
    node == null
        ? length == 0
        : length > 0 && acc(node) && node.prev == prev && dll(node.next, node, length - 1)
}
```

A loop body holds only the permissions listed in its invariants; the rest is kept for the code after the loop.
`examples/dlist.sven` is a complete doubly linked list.

## Termination

Every `while` loop and recursive function needs `decreases(measure)`. The measure is a non-negative integer or
an owned structure that gets smaller. `for` loops need nothing. `diverges` opts out, and every caller of a
diverging function must be marked too.

```cpp
void show(const Tree&? tree)
    decreases(tree)
{
    if (tree != null) {
        show(tree.left);
        show(tree.right);
    }
}

void server() diverges {
    while (true) {
    }
}
```

Contradictory preconditions, predicates, struct invariants and type refinements produce a warning.

## Slices

`std.slice` is generic over the element type: `fill`, `copy`, `reverse_copy`, `equals`, `index_of`, `min_index`,
`max_index`, `is_sorted`, `sort`, `lower_bound`, `binary_search`. Each function is checked for the element type it
is used with, so `equals` works for `bool[]` and `sort` needs an order (`i64[]`, `i32[]`, ...). `sum` stays
`i64[]`-only because its overflow contract is written for `i64`. `sort` guarantees order; that the result is a
permutation of the input is not part of its contract.

```cpp
import std.slice;
using std::slice;

i64[4] data = [3, 1, 4, 1];
sort(data);
i64 position = binary_search(data, 4);
```

## Commands

| Command | Action |
|---|---|
| `sven build` / `run` | verify and compile (`--release` to optimize) |
| `sven verify` | check proofs only |
| `sven compile file.sven` | build a single file |
| `sven install [user/repo[@tag]]` | install dependencies, or add one |
| `sven update [name]` | move to newer tags |
| `sven remove name` | drop a dependency |
| `sven tree` | dependency tree |
| `sven audit` | files, tags, signatures, C access |
| `sven package --sign key` | make release files for your library |

`--explain` prints the proof goal tree under each assert and branch. A failed goal shows the solver model as a
counterexample; an `unknown` result from the solver is an error, never a proof. `--emit-smt <file>` writes each goal
as an SMT-LIB2 query with its assumptions and negated goal, ready for cvc5 or another solver.

## Libraries

There is no central registry. A library is a GitHub repository with `sven.toml`, `lib.sven` (or `src/lib.sven`) and everything inside `namespace <repository name>`.

```toml
[package]
name = "app"
version = "0.1.0"

[dependencies]
mathlib = "https://github.com/user/mathlib/releases/tag/v1.0.0"
shapes = "https://github.com/user/shapes/tree/v0.3.0"
local = "libs/local"

[allow]
shapes = ["putchar"]
```

A `releases/tag` link downloads the package attached to the release. A `tree` link builds the tagged sources. Both are verified before installation.

To publish: `sven package --sign ~/.ssh/id_ed25519`, then attach the files from `dist/` to a GitHub release.

## Security

- `sven.lock` pins the commit, a SHA-256 of the contents and the signing key. Commit it.
- A moved tag, changed files or a different signer stop the build or install.
- Installing runs nothing from the library. Only sources are unpacked; links and paths leaving the package are rejected.
- A library cannot call C functions unless you list them under `[allow]`, and cannot attach unproven guarantees to them.
- Signing keys are trusted on first use. Check the fingerprint with the author.

## Not covered by proofs

Stack depth, termination of `diverges` functions, floating point values, out of memory (the program traps), and contracts on `extern` functions in your own code.
