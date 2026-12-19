#!/bin/sh
# owner/prove.sh: the owner toy (OWNER.md) proved by strong-domains' prover: Tx and Rx, the two ends,
# each proved alone with its claims made its laws; then Link, their owner, proved with the ends as
# parts, seen through those laws alone, and its claims. Prints the prover's PROVED lines, and
# "owner: PASS" when all of it is proved.
#
# PROVER is strong-domains' prover/ directory at the commit this toy was proved with (PIN below), not
# tools/prover: stage 5's copy is 293 commits older and has neither the laws a part is seen through
# nor the exchange rules the toy is set beside. A prover at another commit is refused unless
# PIN=any. Needs Lean 4.36.0 (LEAN; tools/lean.sh fetches it) and a Python with libclang (PYTHON).
set -e
cd "$(dirname "$0")"
WANT=ee55bf41c23f2689b986b0180be580f950383da1
: "${PROVER:?owner: cannot start: set PROVER to strong-domains prover/ at $WANT}"
: "${LEAN:=$PWD/../.tools/lean-4.36.0-linux/bin/lean}"
[ -n "$PYTHON" ] || { [ -x ../.pixi/envs/default/bin/python ] && PYTHON=$PWD/../.pixi/envs/default/bin/python; } || PYTHON=python3
export LEAN PYTHON
[ -x "$LEAN" ] || { echo "owner: cannot start: no Lean at $LEAN (sh tools/lean.sh, or set LEAN)"; exit 2; }
at=$(git -C "$PROVER" rev-parse HEAD 2>/dev/null || echo unknown)
[ "${PIN:-}" = any ] || [ "$at" = "$WANT" ] || { echo "owner: cannot start: PROVER is at $at, not $WANT (PIN=any to try it anyway)"; exit 2; }
mkdir -p build
SUBJECT=$PWD/src DOMAIN=$PWD sh "$PROVER/prove.sh" Tx Rx Link > build/owner.log 2>&1 || { grep -E '^(FAIL|prooc|  )' build/owner.log | tail -n 5; echo "owner: FAIL (owner/build/owner.log)"; exit 1; }
grep -E '^(PROVED|LAWS) ' build/owner.log
echo "owner: PASS"
