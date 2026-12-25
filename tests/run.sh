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

SVEN="$sven" sh tests/packages.sh "$work" >"$work/log" 2>&1 || report tests/packages.sh

[ $failed = 0 ] && echo "all tests passed"
exit $failed
