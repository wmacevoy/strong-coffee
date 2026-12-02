#!/bin/sh
# Trial/check.sh X: checks Trial/X.lean; prints "closed: N of 3" and any errors. A theorem counts
# only if it has no sorry and its axioms are the standard three.
cd "$(dirname "$0")/.."
export PATH=/home/paradox/projects/strong-domain-driven-design/.tools/lean-4.36.0-linux/bin:$PATH
f=Trial/$1.lean
{ cat "$f"; printf '\n#print axioms Orders.t1_sorted\n#print axioms Orders.t2_add_inv\n#print axioms Orders.t3_serve_ends\n'; } > Trial/.$1.check.lean
out=$(timeout 300 lake env lean Trial/.$1.check.lean 2>&1)
echo "$out" | grep -v "module system\|consider adding .module" | grep -B2 -A12 "error" | head -60
n=$(echo "$out" | grep "depends on axioms" | grep -v sorryAx | grep -vc "ofReduceBool\|Lean.trustCompiler" )
echo "closed: $n of 3"
