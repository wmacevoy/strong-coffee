#!/bin/sh
# Trial/checkline.sh X: checks Trial/LineX.lean; prints Lean's errors and "closed: N of 2"
# (t4_add, t5_serve; a theorem counts only with no sorry).
cd "$(dirname "$0")/.."
export PATH=/home/paradox/projects/strong-domain-driven-design/.tools/lean-4.36.0-linux/bin:$PATH
f=Trial/Line$1.lean
{ cat "$f"; printf '\n#print axioms Line.Laws.t4_add\n#print axioms Line.Laws.t5_serve\n'; } > Trial/.Line$1.check.lean
out=$(timeout 300 lake env lean Trial/.Line$1.check.lean 2>&1)
echo "$out" | grep -v "module system\|consider adding .module" | grep -B2 -A12 "error" | head -60
n=$(echo "$out" | grep "depends on axioms" | grep -v sorryAx | grep -vc "ofReduceBool\|Lean.trustCompiler")
echo "closed: $n of 2"
