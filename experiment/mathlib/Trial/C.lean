import Spike.OrdersModel
set_option maxHeartbeats 400000
namespace Orders

/-- T1, the sorted law: of any two places in line, the earlier holds the smaller ticket. -/
theorem t1_sorted (o : Orders) (i j a b n : BitVec 32) : Inv o → Orders.size_checked o = some (o, n) →
    Orders.at_checked o i = some (o, a) → Orders.at_checked o j = some (o, b) → i < j → j < n → a < b := by
  intro hi hsz hat hbt hij hjn
  simp [Orders.size_checked] at hsz
  subst hsz
  obtain ⟨tk, cnt⟩ := o
  simp only [Orders.Inv] at hi
  have hI : i.toNat < 8 := by bv_omega
  have hJ : j.toNat < 8 := by bv_omega
  have hIJ : i.toNat < j.toNat := by bv_omega
  have hjc : j.toNat < cnt.toNat := by bv_omega
  have hi' : ¬ (i ≥ cnt) := by bv_omega
  have hj' : ¬ (j ≥ cnt) := by bv_omega
  simp [Orders.at_checked, hi', hj', Prooc.get_of_lt tk hI, Prooc.get_of_lt tk hJ] at hat hbt
  subst hat hbt
  generalize i.toNat = I at *
  generalize j.toNat = J at *
  rcases (by omega : I = 0 ∨ I = 1 ∨ I = 2 ∨ I = 3 ∨ I = 4 ∨ I = 5 ∨ I = 6 ∨ I = 7) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases (by omega : J = 0 ∨ J = 1 ∨ J = 2 ∨ J = 3 ∨ J = 4 ∨ J = 5 ∨ J = 6 ∨ J = 7) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  bv_omega

/-- T2: adding a ticket keeps the invariant. -/
theorem t2_add_inv (me : Orders) (t : BitVec 32) (me' : Orders) (r : BitVec 8) :
    Orders.Inv me → Orders.add_checked me t = some (me', r) → Orders.Inv me' := by
  intro hi h
  obtain ⟨tk, cnt⟩ := me
  have hv : cnt = 0#32 ∨ cnt = 1#32 ∨ cnt = 2#32 ∨ cnt = 3#32 ∨ cnt = 4#32 ∨ cnt = 5#32 ∨
      cnt = 6#32 ∨ cnt = 7#32 ∨ cnt = 8#32 := by
    simp only [Orders.Inv] at hi
    bv_omega
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp [Orders.add_checked, Prooc.get_of_lt, Prooc.set_of_lt, Vector.getElem_set, Orders.Inv] at h hi ⊢ <;>
  (repeat' split at h) <;>
  (try simp at h) <;>
  (try obtain ⟨rfl, -⟩ := h) <;>
  (try simp_all [Vector.getElem_set]) <;> (try bv_omega)

/-- T3: serving the first in line ends, with enough fuel, and keeps the invariant. -/
theorem t3_serve_ends (me : Orders) : Orders.Inv me →
    ∃ (fuel : Nat) (me' : Orders) (r : BitVec 32), Orders.serve_checked fuel me = some (me', r) ∧ Orders.Inv me' := by
  intro hi
  refine ⟨8, ?_⟩
  obtain ⟨tk, cnt⟩ := me
  have hv : cnt = 0#32 ∨ cnt = 1#32 ∨ cnt = 2#32 ∨ cnt = 3#32 ∨ cnt = 4#32 ∨ cnt = 5#32 ∨
      cnt = 6#32 ∨ cnt = 7#32 ∨ cnt = 8#32 := by
    simp only [Orders.Inv] at hi
    bv_omega
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp [Orders.serve_checked, Orders.serve_checked.loop1, Orders.serve_checked.round1,
    Prooc.get_of_lt, Prooc.set_of_lt, Vector.getElem_set, Orders.Inv] at hi ⊢ <;>
  (try bv_omega)

end Orders
