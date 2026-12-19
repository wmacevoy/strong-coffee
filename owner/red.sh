#!/bin/sh
# owner/red.sh: each red owner of red/, put in place of src/strong/owner/link.h in a copy of this
# directory, must not be proved, for the reason its file names:
#   1. run small: claims/Link.claims.cpp compiled and run as prove.sh runs it (-DPROOC_RUN, the
#      sanitizers), against the red owner: the HOLDS named must be false (a test, not a proof: seen red);
#   2. prove.sh (same PROVER, LEAN, PYTHON) must fail, saying what is named.
# Prints a line a case and "owner red: PASS (N not proved)". Copies go under /var/tmp, and are removed.
set -e
cd "$(dirname "$0")"
: "${PROVER:?owner red: cannot start: set PROVER as for prove.sh}"
CXX=${CXX:-c++}
# name | the HOLDS run small must find false (empty: none, as it is refused before) | what prove.sh must say
cases='out_of_order.h|HOLDS( r == 0 )|FAIL: Link: a proof does not hold
copies_end.h||prooc: refused
copies_end_local.h||call to deleted constructor of
two_pairs.h|HOLDS( t == 1 \&\& a == 1 \&\& c == 0 )|FAIL: Link: a proof does not hold
credulous.h|HOLDS( took == 1 |FAIL: Link: a HOLDS of claims/Link.claims.cpp is not proved'
n=0
while IFS='|' read -r red small want; do
    w=$(mktemp -d /var/tmp/owner-red.XXXXXX)
    cp -r src from claims proofs prove.sh "$w/"
    [ ! -d build ] || cp -r build "$w/"     # (Tx's and Rx's verdicts kept: only Link is checked again)
    cp "red/$red" "$w/src/strong/owner/link.h"
    said=""
    if [ -n "$small" ]; then
        "$CXX" -std=c++17 -O1 -g -DPROOC_RUN -DPROOC_CHECKED -fsanitize=address,undefined -fno-sanitize-recover=all \
            '-Dpre(condition)=' '-Dpost(condition)=' -I"$PROVER/trusted" -I"$PROVER/model" -I"$w/src" \
            "$w/claims/Link.claims.cpp" -o "$w/run" 2> "$w/run.err" || { echo "red $red: FAIL: its claims do not compile"; cat "$w/run.err"; rm -rf "$w"; exit 1; }
        if ASAN_OPTIONS=detect_leaks=0 "$w/run" > "$w/run.out" 2>&1; then echo "red $red: FAIL: run small, every HOLDS held"; rm -rf "$w"; exit 1; fi
        grep -qF "false when run at small bounds: $(printf '%s' "$small" | sed 's/\\//g')" "$w/run.out" \
            || { echo "red $red: FAIL: run small, not the HOLDS named:"; tail -n 3 "$w/run.out"; rm -rf "$w"; exit 1; }
        said="run small, false: $(printf '%s' "$small" | sed 's/\\//g')...; "
    fi
    if sh "$w/prove.sh" > "$w/out" 2>&1; then echo "red $red: FAIL: proved, and it must not be"; rm -rf "$w"; exit 1; fi
    got=$(grep -hF "$want" "$w/out" "$w/build/owner.log" | head -n 1)
    [ -n "$got" ] || { echo "red $red: FAIL: not proved, but not for its reason:"; tail -n 5 "$w/out"; rm -rf "$w"; exit 1; }
    why=$(grep -A1 '^prooc: refused' "$w/build/owner.log" | sed -n 2p | sed 's/^ *[^ ]*: //' | cut -c1-90)
    echo "red $red: not proved: ${said}${got}${why:+: $why}"
    rm -rf "$w"
    n=$((n + 1))
done <<EOF
$cases
EOF
echo "owner red: PASS ($n not proved)"
