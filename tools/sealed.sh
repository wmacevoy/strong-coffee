#!/bin/sh
# tools/sealed.sh: the domains' proofs built again as Lean modules, each domain's bodies sealed
# from every file but its own proof (STAGE.md). Run tools/proofs.sh first: this takes
# the generated models from build/proofs/gen. Prints "sealed: PASS" when
#   - every domain's own proof checks, seeing inside its own model only (`import all`);
#   - Machine's proofs (what is owed, and what it claims) check seeing its parts' laws, not their bodies;
#   - a user of Line proves from its laws that the ticket served is the least;
#   - and 6-parts' Machine proof, which reached inside its parts, is refused.
set -e
cd "$(dirname "$0")/.."
: "${LEAN:=$PWD/.tools/lean-4.36.0-linux/bin/lean}"
GEN=build/proofs/gen
[ -f "$GEN/MachineModel.lean" ] || { echo "sealed: cannot start: no $GEN (sh tools/proofs.sh first)"; exit 2; }
W=build/sealed; rm -rf "$W"; mkdir -p "$W/build"
PYTHON=${PYTHON:-python3} "${PYTHON:-python3}" - "$W" "$GEN" <<'PY'
import re, sys, os, subprocess
w, gen = sys.argv[1], sys.argv[2]
uses = {'Machine': ['Credit', 'PodRack', 'WaterTank']}
domains = ['Credit', 'PodRack', 'WaterTank', 'Line', 'Machine']
def body(t): return re.sub(r'^import .*\n', '', t, flags=re.M)
def put(name, head, t): open(os.path.join(w, name + '.lean'), 'w').write('module\n\n' + head + body(t) + '\nend\n')
put('Prooc', '@[expose] public section\n', open('tools/prover/Prooc.lean').read())
for d in domains:
    m = open(os.path.join(gen, d + 'Model.lean')).read()
    # an instance of a public section cannot unfold a body it does not expose; nothing here needs it
    m = re.sub(r'^instance \(me : \w+\) : Decidable \(Inv me\).*\n', '', m, flags=re.M)
    put(d + 'Model', ''.join('public import %sModel\n' % u for u in ['Prooc'][:0] + uses.get(d, [])) + 'public import Prooc\npublic section\n', m)
    put(d + 'Owed', 'public import %sModel\npublic section\n' % d, open(os.path.join(gen, d + 'Owed.lean')).read())
    own = 'public import %sOwed\nimport all %sModel\n' % (d, d) + ''.join('import %sProof\n' % u for u in uses.get(d, []))
    put(d + 'Proof', own + 'public section\n', open('src/strong/%s.proof.lean' % d).read())
# Machine's own claim (a full machine sells exactly when the credit covers the price), from laws too
put('MachineClaimsOwed', 'public import MachineModel\npublic section\n', open(os.path.join(gen, 'MachineClaimsOwed.lean')).read())
put('MachineClaimsProof', 'public import MachineClaimsOwed\nimport all MachineModel\nimport CreditProof\nimport PodRackProof\nimport WaterTankProof\npublic section\n',
    open('src/strong/Machine.claims-proof.lean').read())
put('LineUser', 'import LineModel\nimport LineProof\nsection\n', open('src/strong/LineUser.lean').read())
# 6-parts' proof of Machine, which unfolds its parts' bodies (a fresh clone may have only origin's branch)
show = lambda b: subprocess.run(['git', 'show', b + ':src/strong/Machine.proof.lean'], capture_output=True, text=True)
r = show('6-parts')
old = (r if r.returncode == 0 else show('origin/6-parts')).stdout
assert old, 'sealed: no 6-parts branch to read its Machine proof from'
# read in today's names: REQUIREMENTS_v5 dropped `_checked` (`Credit.pay_checked` is `Credit.pay`; `at` is `«at»`
# in Lean), so that what refuses it is the seal and not a name that is gone
old = re.sub(r'\b(\w+)\.(\w+)_checked\b', lambda m: '%s.%s' % (m.group(1), '«at»' if m.group(2) == 'at' else m.group(2)), old)
old = re.sub(r'\b(\w+)_checked_(safe|same|inv|ends)\b', r'\1_\2', old)
old = re.sub(r'\b(\w+)_checked\b', r'Machine.\1', old)
put('MachineReachesInside', 'import MachineOwed\nimport all MachineModel\nimport CreditProof\nimport PodRackProof\nimport WaterTankProof\nsection\n', old)
PY
cd "$W"
run() { LEAN_PATH=build "$LEAN" "$@" 2>&1 | grep -E "error" | head -5; }
for m in Prooc CreditModel CreditOwed CreditProof PodRackModel PodRackOwed PodRackProof WaterTankModel WaterTankOwed WaterTankProof \
         LineModel LineOwed LineProof MachineModel MachineOwed MachineProof MachineClaimsOwed MachineClaimsProof; do
    out=$(run -o "build/$m.olean" "$m.lean")
    [ -z "$out" ] || { echo "$out"; echo "sealed: FAIL: $m"; exit 1; }
    echo "sealed: ok: $m"
done
out=$(run LineUser.lean); [ -z "$out" ] || { echo "$out"; echo "sealed: FAIL: LineUser"; exit 1; }
echo "sealed: ok: a user of Line, from its laws: the ticket served is the least"
# refused by the seal itself, not by some other error: Lean names a body it does not expose
n=$(LEAN_PATH=build "$LEAN" MachineReachesInside.lean 2>&1 | grep -c "Expected a definition with an exposed body" || true)
[ "$n" -gt 0 ] || { echo "sealed: FAIL: 6-parts' Machine proof, which reads inside its parts, was not refused by the seal"; exit 1; }
echo "sealed: ok: 6-parts' Machine proof, which reads inside its parts, refused: $n reaches into a sealed body"
echo "sealed: PASS"
