#!/bin/sh
cd "$(dirname "$0")/.." || exit 1
sven=$PWD/sven
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
failed=0

report() {
    echo "FAIL $1"
    sed 's/^/    /' "$work/log"
    failed=1
}

for test in tests/fail/*.sven; do
    expected=$(sed -n '1s|^// error: ||p' "$test")
    if "$sven" verify "$test" >"$work/log" 2>&1 || ! grep -qF -- "$expected" "$work/log"; then
        report "$test"
    fi
done

for test in tests/pass/*.sven; do
    for mode in "" --release; do
        if ! "$sven" compile "$test" -o "$work/bin" $mode >"$work/log" 2>&1 ||
            ! "$work/bin" >"$work/log" 2>&1 || ! diff --strip-trailing-cr "${test%.sven}.out" "$work/log" >/dev/null; then
            report "$test $mode"
        fi
    done
done

for test in examples/*.sven; do
    "$sven" compile "$test" -o "$work/bin" >"$work/log" 2>&1 && "$work/bin" >"$work/log" 2>&1 || report "$test"
done

cat >"$work/diagnostics.sven" <<'SVEN_EOF'
void main() {
    i64 value = 1;
    if (value > 0) {
        assert(value == 2);
    } else {
        assert(value == 1);
    }
}
SVEN_EOF
"$sven" verify "$work/diagnostics.sven" --explain >"$work/log" 2>&1
status=$?
if [ $status = 0 ] || ! grep -q "^function main$" "$work/log" || ! grep -q "if (value > 0)" "$work/log" ||
    ! grep -q "goal: (=" "$work/log" || ! grep -q "not proved: counterexample: value = 1" "$work/log"; then
    report explain
fi

cat >"$work/smt.sven" <<'SVEN_EOF'
void main() {
    i64 value = 4;
    assert(value + 1 == 5);
}
SVEN_EOF
if ! "$sven" verify "$work/smt.sven" --emit-smt "$work/vc.smt2" >"$work/log" 2>&1 ||
    ! grep -q "(set-logic UFNIA)" "$work/vc.smt2" || ! grep -q "(check-sat)" "$work/vc.smt2"; then
    report emit-smt
fi
cvc5_bin=third_party/cvc5/bin/cvc5
[ -x "$cvc5_bin.exe" ] && cvc5_bin="$cvc5_bin.exe"
if [ -x "$cvc5_bin" ]; then
    if ! "$cvc5_bin" "$work/vc.smt2" >"$work/log" 2>&1 ||
        grep -q "^sat$" "$work/log" || ! grep -q "^unsat$" "$work/log"; then
        report emit-smt-cvc5
    fi
fi

SVEN="$sven" sh tests/packages.sh "$work" >"$work/log" 2>&1 || report tests/packages.sh

[ $failed = 0 ] && echo "all tests passed"
exit $failed
