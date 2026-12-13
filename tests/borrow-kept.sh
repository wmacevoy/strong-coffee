#!/bin/sh
# tests/borrow-kept.sh: a borrow kept is refused. A copy of this tree, with vend made to name the
# credit it is lent a second time (a local reference, which could outlive the call), is put through
# tools/proofs.sh: the prover refuses it before any proof, saying why. The tree itself is not changed.
# Prints "borrow-kept: PASS" if it is refused so, and fails otherwise.
set -e
here=$(cd "$(dirname "$0")/.." && pwd)
# Lean and the Python are this tree's (the copy has no .tools or .pixi): as tools/proofs.sh finds them
: "${LEAN:=$here/.tools/lean-4.36.0-linux/bin/lean}"
: "${PYTHON:=$here/.pixi/envs/default/bin/python}"
export LEAN PYTHON
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
tar -C "$here" -c --exclude=build --exclude=.tools --exclude=.pixi src tools | tar -x -C "$work"
old='  if ( credit.getBalance() < price ) return 1;'
new='  const Credit\& kept = credit;\n  if ( kept.getBalance() < price ) return 1;'
grep -qF "$old" "$work/src/strong/vend.h"
sed -i "s|^$old\$|$new|" "$work/src/strong/vend.h"
grep -q "const Credit& kept = credit;" "$work/src/strong/vend.h"
out=$(PROVER="${PROVER:-$here/tools/prover}" sh "$work/tools/proofs.sh" 2>&1) && { echo "$out" | tail -n 5; echo "borrow-kept: FAIL: vend keeps a borrow, and it is not refused"; exit 1; }
echo "$out" | grep -E "REFUSED|refused" | head -n 3
if echo "$out" | grep -q "a reference that is not a parameter"; then
    echo "borrow-kept: PASS"
else
    echo "$out" | tail -n 5; echo "borrow-kept: FAIL: refused, but not for the borrow"; exit 1
fi
