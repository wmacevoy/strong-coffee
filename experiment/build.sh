#!/bin/sh
# experiment/build.sh: the domains' proofs built again as Lean modules, each part's bodies sealed
# from every file but its own proof (experiment/README.md). Run tools/proofs.sh first: this takes
# the generated models from build/proofs/gen. Prints "sealed: PASS" when
#   - every domain's own proof checks, seeing inside its own model only (`import all`);
#   - Machine's proofs (what is owed, and what it claims) check seeing its parts' laws, not their bodies;
#   - a user of Orders proves from its laws that the ticket served is the least;
#   - and the original Machine proof of main, which reached inside its parts, is refused.
set -e
cd "$(dirname "$0")/.."
: "${LEAN:=$PWD/.tools/lean-4.36.0-linux/bin/lean}"
GEN=build/proofs/gen
[ -f "$GEN/MachineModel.lean" ] || { echo "sealed: cannot start: no $GEN (sh tools/proofs.sh first)"; exit 2; }
W=experiment/work; rm -rf "$W"; mkdir -p "$W/build"
PYTHON=${PYTHON:-python3} "${PYTHON:-python3}" - "$W" "$GEN" <<'PY'
import re, sys, os, subprocess
w, gen = sys.argv[1], sys.argv[2]
uses = {'Machine': ['Credit', 'PodRack', 'WaterTank']}
domains = ['Credit', 'PodRack', 'WaterTank', 'Orders', 'Machine']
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
put('MachineProofOwed', 'public import MachineModel\npublic section\n', open(os.path.join(gen, 'MachineProofOwed.lean')).read())
put('MachineClaimsProof', 'public import MachineProofOwed\nimport all MachineModel\nimport CreditProof\nimport PodRackProof\nimport WaterTankProof\npublic section\n',
    open('src/strong/Machine.claims-proof.lean').read())
put('OrdersUser', 'import OrdersModel\nimport OrdersProof\nsection\n', open('experiment/OrdersUser.lean').read())
old = subprocess.run(['git', 'show', 'main:src/strong/Machine.claims.lean'], capture_output=True, text=True, check=True).stdout
put('MachineReachesInside', 'import MachineOwed\nimport all MachineModel\nimport CreditProof\nimport PodRackProof\nimport WaterTankProof\nsection\n', old)
PY
cd "$W"
run() { LEAN_PATH=build "$LEAN" "$@" 2>&1 | grep -E "error" | head -5; }
for m in Prooc CreditModel CreditOwed CreditProof PodRackModel PodRackOwed PodRackProof WaterTankModel WaterTankOwed WaterTankProof \
         OrdersModel OrdersOwed OrdersProof MachineModel MachineOwed MachineProof MachineProofOwed MachineClaimsProof; do
    out=$(run -o "build/$m.olean" "$m.lean")
    [ -z "$out" ] || { echo "$out"; echo "sealed: FAIL: $m"; exit 1; }
    echo "sealed: ok: $m"
done
out=$(run OrdersUser.lean); [ -z "$out" ] || { echo "$out"; echo "sealed: FAIL: OrdersUser"; exit 1; }
echo "sealed: ok: a user of Orders, from its laws: the ticket served is the least"
# refused by the seal itself, not by some other error: Lean names a body it does not expose
n=$(LEAN_PATH=build "$LEAN" MachineReachesInside.lean 2>&1 | grep -c "Expected a definition with an exposed body" || true)
[ "$n" -gt 0 ] || { echo "sealed: FAIL: main's Machine proof, which reads inside its parts, was not refused by the seal"; exit 1; }
echo "sealed: ok: main's Machine proof, which reads inside its parts, refused: $n reaches into a sealed body"
echo "sealed: PASS"
