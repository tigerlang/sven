#!/bin/sh
set -e
sven=${SVEN:-$(cd "$(dirname "$0")/.." && pwd)/sven}
root=${1:-$(mktemp -d)}/packages
mkdir -p "$root/mirror"
if command -v cygpath >/dev/null; then
    export SVEN_GITHUB_MIRROR="file:///$(cygpath -m "$root/mirror")"
    export GIT_CONFIG_GLOBAL="$root/gitconfig"
    git config --global "url.file://$root/mirror/.insteadOf" "$SVEN_GITHUB_MIRROR/"
else
    export SVEN_GITHUB_MIRROR="file://$root/mirror"
fi
export GIT_AUTHOR_NAME=sven GIT_AUTHOR_EMAIL=sven@test GIT_COMMITTER_NAME=sven GIT_COMMITTER_EMAIL=sven@test

publish() {
    git -C "$1" add -A -- sven.toml src
    git -C "$1" commit -qm "$2"
    git -C "$1" tag -f "$2" >/dev/null
    mkdir -p "$1/archive/refs/tags"
    git -C "$1" archive --format=tar.gz --prefix=repo/ "$2" >"$1/archive/refs/tags/$2.tar.gz"
}

library() {
    mkdir -p "$1/src"
    git -C "$1" init -q
    printf '[package]\nname = "%s"\nversion = "%s"\n' "$2" "$3" >"$1/sven.toml"
    printf 'namespace %s {\n%s\n}\n' "$2" "$4" >"$1/src/lib.sven"
}

rejects() {
    pattern=$1
    shift
    if "$sven" "$@" >"$root/out" 2>&1 || ! grep -qF -- "$pattern" "$root/out"; then
        echo "expected '$pattern' from: sven $*"
        cat "$root/out"
        exit 1
    fi
}

math=$root/mirror/alice/mathlib
library "$math" mathlib 1.0.0 'i64 triple(i64 v) requires(v >= 0 && v <= 100) ensures(result == v * 3) { return v * 3; }'
publish "$math" v1.0.0

geom=$root/mirror/bob/geom
library "$geom" geom 0.2.0 'i64 square(i64 v) requires(v >= 0 && v <= 100) ensures(result >= 0 && result <= 10000) { return v * v; }'
ssh-keygen -q -t ed25519 -N '' -f "$root/key"
ssh-keygen -q -t ed25519 -N '' -f "$root/other"
release() {
    (cd "$geom" && "$sven" package --sign "$1" >/dev/null)
    mkdir -p "$geom/releases/download/v0.2.0"
    cp "$geom"/dist/* "$geom/releases/download/v0.2.0/"
}
publish "$geom" v0.2.0
release "$root/key"

cd "$root"
"$sven" new app >/dev/null
cd app
"$sven" install alice/mathlib >/dev/null
"$sven" install bob/geom@v0.2.0 >/dev/null
cat >src/main.sven <<'SRC'
import mathlib;
import geom;

void main() {
    println(mathlib::triple(7) + geom::square(3));
}
SRC
[ "$("$sven" run | tail -1 | tr -d '\r')" = 30 ]
"$sven" tree | grep -q 'geom 0.2.0 (github bob/geom@v0.2.0, release, signed)'
"$sven" audit | grep -q '0 problems'

echo '// patched' >>.sven/deps/mathlib/src/lib.sven
rejects "does not match sven.lock" build
rejects "MODIFIED" audit
"$sven" install >/dev/null
"$sven" audit --offline >/dev/null

cp sven.lock "$root/lock.good"
echo '// moved' >>"$math/src/lib.sven"
publish "$math" v1.0.0
rejects "MOVED" audit
rm -rf .sven
rejects "was moved" install
cmp -s sven.lock "$root/lock.good"
"$sven" update mathlib >/dev/null

publish_next() {
    printf '[package]\nname = "mathlib"\nversion = "1.1.0"\n' >"$math/sven.toml"
    publish "$math" v1.1.0
}
publish_next
"$sven" update mathlib | grep -q 'mathlib v1.0.0 -> v1.1.0'

rm -rf .sven
release "$root/other"
rejects "signer of 'geom' changed" install
rejects "signer of 'geom' changed" update geom
printf 'x' >>"$geom/releases/download/v0.2.0/sven-package.tar.gz"
rejects "checksum mismatch" install
(cd "$geom/releases/download/v0.2.0" && sha256sum sven-package.tar.gz >sven-package.tar.gz.sha256)
rejects "invalid package signature" install
release "$root/key"
"$sven" install >/dev/null

evil=$root/mirror/mallory/evil
library "$evil" evil 1.0.0 'extern i32 system(str command);
void run() { system("id"); }'
publish "$evil" v1.0.0
cp sven.toml "$root/toml.good"
rejects "without permission" install mallory/evil
cmp -s sven.toml "$root/toml.good"
[ ! -e .sven/deps/evil ]

library "$evil" evil 2.0.0 'extern void trust() ensures(false);
void run() { trust(); }'
publish "$evil" v2.0.0
rejects "unproven guarantees" install mallory/evil --allow trust

library "$evil" evil 3.0.0 'void run() {}'
printf /etc/passwd >"$evil/src/leak.sven"
git -C "$evil" config core.symlinks false
link=$(git -C "$evil" hash-object -w src/leak.sven)
git -C "$evil" update-index --add --cacheinfo "120000,$link,src/leak.sven"
publish "$evil" v3.0.0
rejects "link or special file" install mallory/evil

"$sven" remove geom >/dev/null
[ ! -e .sven/deps/geom ]
! grep -q geom sven.lock
