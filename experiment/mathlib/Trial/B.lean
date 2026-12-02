import Spike.OrdersModel
import Mathlib.Tactic.IntervalCases
import Mathlib.Order.Interval.Set.Monotone
import Mathlib.Order.SuccPred.Nat
set_option maxHeartbeats 400000
namespace Orders

/-- T1, the sorted law: of any two places in line, the earlier holds the smaller ticket. -/
theorem t1_sorted (o : Orders) (i j a b n : BitVec 32) : Inv o → Orders.size_checked o = some (o, n) →
    Orders.at_checked o i = some (o, a) → Orders.at_checked o j = some (o, b) → i < j → j < n → a < b := by
  intro hi hsize ha hb hij hjn
  simp [Orders.size_checked] at hsize
  subst hsize
  have hnoti : ¬ (o.count ≤ i) := by bv_omega
  have hnotj : ¬ (o.count ≤ j) := by bv_omega
  simp [Orders.at_checked, hnoti] at ha
  simp [Orders.at_checked, hnotj] at hb
  simp only [Orders.Inv] at hi
  obtain ⟨I, hI⟩ : ∃ I, i.toNat = I := ⟨_, rfl⟩
  obtain ⟨J, hJ⟩ : ∃ J, j.toNat = J := ⟨_, rfl⟩
  rw [hI] at ha
  rw [hJ] at hb
  have hIJ : I < J := by bv_omega
  have hJ8 : J < 8 := by bv_omega
  interval_cases J <;> interval_cases I <;> simp [Prooc.get] at ha hb ⊢ <;> subst ha hb <;> bv_omega

/-- T2: adding a ticket keeps the invariant. -/
theorem t2_add_inv (me : Orders) (t : BitVec 32) (me' : Orders) (r : BitVec 8) :
    Orders.Inv me → Orders.add_checked me t = some (me', r) → Orders.Inv me' := by
  intro hi h
  obtain ⟨ticket, count⟩ := me
  simp only [Orders.Inv] at hi
  have hc : count = 0#32 ∨ count = 1#32 ∨ count = 2#32 ∨ count = 3#32 ∨ count = 4#32 ∨ count = 5#32 ∨
      count = 6#32 ∨ count = 7#32 ∨ count = 8#32 := by bv_omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [Orders.add_checked, Prooc.get, Prooc.set] at h <;>
    (try split_ifs at h with hg) <;>
    (try obtain ⟨h1, -⟩ := h) <;>
    (try rcases h with ⟨h1, -⟩ | ⟨h1, -⟩) <;>
    subst_vars <;>
    simp [Orders.Inv, Prooc.get, Prooc.set, Vector.getElem_set] at hi ⊢ <;> bv_omega

/-- T3: serving the first in line ends, with enough fuel, and keeps the invariant. -/
theorem t3_serve_ends (me : Orders) : Orders.Inv me →
    ∃ (fuel : Nat) (me' : Orders) (r : BitVec 32), Orders.serve_checked fuel me = some (me', r) ∧ Orders.Inv me' := by
  intro hi
  obtain ⟨ticket, count⟩ := me
  simp only [Orders.Inv] at hi
  have hc : count = 0#32 ∨ count = 1#32 ∨ count = 2#32 ∨ count = 3#32 ∨ count = 4#32 ∨ count = 5#32 ∨
      count = 6#32 ∨ count = 7#32 ∨ count = 8#32 := by bv_omega
  refine ⟨8, ?_⟩
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [Orders.serve_checked, Orders.serve_checked.loop1, Orders.serve_checked.round1, Prooc.get, Prooc.set,
      Orders.Inv] at hi ⊢ <;> bv_omega

end Orders
