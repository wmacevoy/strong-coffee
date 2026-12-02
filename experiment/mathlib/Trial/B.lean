import Spike.OrdersModel
import Mathlib.Tactic.IntervalCases
import Mathlib.Order.Interval.Set.Monotone
import Mathlib.Order.SuccPred.Nat
set_option maxHeartbeats 400000
namespace Orders

/-- T1, the sorted law: of any two places in line, the earlier holds the smaller ticket. -/
theorem t1_sorted (o : Orders) (i j a b n : BitVec 32) : Inv o → Orders.size_checked o = some (o, n) →
    Orders.at_checked o i = some (o, a) → Orders.at_checked o j = some (o, b) → i < j → j < n → a < b := by
  sorry

/-- T2: adding a ticket keeps the invariant. -/
theorem t2_add_inv (me : Orders) (t : BitVec 32) (me' : Orders) (r : BitVec 8) :
    Orders.Inv me → Orders.add_checked me t = some (me', r) → Orders.Inv me' := by
  sorry

/-- T3: serving the first in line ends, with enough fuel, and keeps the invariant. -/
theorem t3_serve_ends (me : Orders) : Orders.Inv me →
    ∃ (fuel : Nat) (me' : Orders) (r : BitVec 32), Orders.serve_checked fuel me = some (me', r) ∧ Orders.Inv me' := by
  sorry

end Orders
