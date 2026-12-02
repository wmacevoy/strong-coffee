import Spike.OrdersModel
set_option maxHeartbeats 400000
namespace Orders

/-- T1, the sorted law: of any two places in line, the earlier holds the smaller ticket. -/
theorem t1_sorted (o : Orders) (i j a b n : BitVec 32) : Inv o → Orders.size_checked o = some (o, n) →
    Orders.at_checked o i = some (o, a) → Orders.at_checked o j = some (o, b) → i < j → j < n → a < b := by
  intro hi hn ha hb hij hjn
  obtain ⟨tk, c⟩ := o
  simp [Orders.size_checked] at hn; subst hn
  simp only [Orders.Inv] at hi
  have hc : c ≤ 8#32 := hi.1.1.1.1.1.1.1
  have hi8 : i.toNat < 8 := by bv_omega
  have hj8 : j.toNat < 8 := by bv_omega
  simp [Orders.at_checked, Prooc.get_of_lt, hi8, hj8, show ¬ i ≥ c by bv_omega, show ¬ j ≥ c by bv_omega] at ha hb
  subst ha hb
  generalize hI : i.toNat = I at *
  generalize hJ : j.toNat = J at *
  have hIJ : I < J := by bv_omega
  have hJc : J < c.toNat := by bv_omega
  have hc' : c.toNat ≤ 8 := by bv_omega
  simp only [BitVec.le_def, BitVec.lt_def] at hi
  simp only [BitVec.lt_def]
  have : I < 8 := hi8
  have : J < 8 := hj8
  have hI8 : I = 0 ∨ I = 1 ∨ I = 2 ∨ I = 3 ∨ I = 4 ∨ I = 5 ∨ I = 6 ∨ I = 7 := by omega
  have hJ8 : J = 0 ∨ J = 1 ∨ J = 2 ∨ J = 3 ∨ J = 4 ∨ J = 5 ∨ J = 6 ∨ J = 7 := by omega
  rcases hI8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases hJ8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp at hIJ hi ⊢ <;> omega

/-- T2: adding a ticket keeps the invariant. -/
theorem t2_add_inv (me : Orders) (t : BitVec 32) (me' : Orders) (r : BitVec 8) :
    Orders.Inv me → Orders.add_checked me t = some (me', r) → Orders.Inv me' := by
  intro hi h
  obtain ⟨tk, c⟩ := me
  simp only [Orders.add_checked] at h
  by_cases f : c ≥ 8#32
  · simp [f] at h; obtain ⟨rfl, -⟩ := h; exact hi
  have hk : c = 0#32 ∨ c = 1#32 ∨ c = 2#32 ∨ c = 3#32 ∨ c = 4#32 ∨ c = 5#32 ∨ c = 6#32 ∨ c = 7#32 := by bv_omega
  simp only [Orders.Inv] at hi ⊢
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  · simp [Prooc.get_of_lt, Prooc.set_of_lt] at h
    (try split at h) <;> (try simp at h) <;> obtain ⟨rfl, -⟩ := h <;> simp_all [Vector.getElem_set] <;> bv_omega

/-- T3: serving the first in line ends, with enough fuel, and keeps the invariant. -/
theorem t3_serve_ends (me : Orders) : Orders.Inv me →
    ∃ (fuel : Nat) (me' : Orders) (r : BitVec 32), Orders.serve_checked fuel me = some (me', r) ∧ Orders.Inv me' := by
  intro hi
  obtain ⟨tk, c⟩ := me
  refine ⟨8, ?_⟩
  simp only [Orders.Inv] at hi
  have hk : c = 0#32 ∨ c = 1#32 ∨ c = 2#32 ∨ c = 3#32 ∨ c = 4#32 ∨ c = 5#32 ∨ c = 6#32 ∨ c = 7#32 ∨ c = 8#32 := by bv_omega
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  · simp [Orders.serve_checked, Orders.serve_checked.loop1, Orders.serve_checked.round1, Prooc.get_of_lt, Prooc.set_of_lt, Orders.Inv, Vector.getElem_set] at hi ⊢
    try bv_omega
    try (simp_all; done)

end Orders
