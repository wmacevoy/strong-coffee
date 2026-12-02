import OrdersOwed

/-! The proofs about Orders: a DRAFT by draft.py. Nothing here is trusted, and nothing here says
what is owed: that is `Orders.Owed`, generated from the class. Each statement was tried by the
automatic proofs; a statement they did not close is `sorry`, marked LEFT, which the audit refuses. -/

set_option maxHeartbeats 400000

namespace Orders
namespace Claims

theorem new_safe : Orders.new.isSome := by
  intros; simp_all [Orders.Inv, Orders.raw, Orders.new, Orders.size_checked, Orders.at_checked, Orders.add_checked, Orders.serve_checked.round1, Orders.serve_checked.loop1, Orders.serve_checked, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.Bytes.read, Prooc.Bytes.size_toNat, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind

theorem new_inv : ∀ (me : Orders), Orders.new = some me → Orders.Inv me := by
  intros; simp_all [Orders.Inv, Orders.raw, Orders.new, Orders.size_checked, Orders.at_checked, Orders.add_checked, Orders.serve_checked.round1, Orders.serve_checked.loop1, Orders.serve_checked, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.Bytes.read, Prooc.Bytes.size_toNat, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind

theorem size_checked_safe : ∀ (me : Orders), Orders.Inv me → (Orders.size_checked me).isSome := by
  intros; simp_all [Orders.Inv, Orders.raw, Orders.new, Orders.size_checked, Orders.at_checked, Orders.add_checked, Orders.serve_checked.round1, Orders.serve_checked.loop1, Orders.serve_checked, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.Bytes.read, Prooc.Bytes.size_toNat, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind

theorem size_checked_same : ∀ (me : Orders) (me' : Orders) (r : BitVec 32), Orders.size_checked me = some (me', r) → me' = me := by
  intros; simp_all [Orders.Inv, Orders.raw, Orders.new, Orders.size_checked, Orders.at_checked, Orders.add_checked, Orders.serve_checked.round1, Orders.serve_checked.loop1, Orders.serve_checked, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.Bytes.read, Prooc.Bytes.size_toNat, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind

theorem at_checked_safe : ∀ (me : Orders) (place : BitVec 32), Orders.Inv me → (Orders.at_checked me place).isSome := by
  intros; simp_all [Orders.Inv, Orders.raw, Orders.new, Orders.size_checked, Orders.at_checked, Orders.add_checked, Orders.serve_checked.round1, Orders.serve_checked.loop1, Orders.serve_checked, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.Bytes.read, Prooc.Bytes.size_toNat, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind

theorem at_checked_same : ∀ (me : Orders) (place : BitVec 32) (me' : Orders) (r : BitVec 32), Orders.at_checked me place = some (me', r) → me' = me := by
  intros; simp_all [Orders.Inv, Orders.raw, Orders.new, Orders.size_checked, Orders.at_checked, Orders.add_checked, Orders.serve_checked.round1, Orders.serve_checked.loop1, Orders.serve_checked, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.Bytes.read, Prooc.Bytes.size_toNat, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind

theorem add_checked_safe : ∀ (me : Orders) (t : BitVec 32), Orders.Inv me → (Orders.add_checked me t).isSome := by
  intros; (try simp (disch := omega) [Orders.Inv, Orders.raw, Orders.new, Orders.size_checked, Orders.at_checked, Orders.add_checked, Orders.serve_checked.round1, Orders.serve_checked.loop1, Orders.serve_checked, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.Bytes.size_toNat, BitVec.lt_def, BitVec.le_def, Prooc.Bytes.read_of_lt] at *) <;> (try split) <;> (try split at *) <;> (try simp (disch := omega) [Orders.Inv, Orders.raw, Orders.new, Orders.size_checked, Orders.at_checked, Orders.add_checked, Orders.serve_checked.round1, Orders.serve_checked.loop1, Orders.serve_checked, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.Bytes.size_toNat, BitVec.lt_def, BitVec.le_def, Prooc.Bytes.read_of_lt] at *) <;> (try split) <;> (try split at *) <;> (try simp (disch := omega) [Orders.Inv, Orders.raw, Orders.new, Orders.size_checked, Orders.at_checked, Orders.add_checked, Orders.serve_checked.round1, Orders.serve_checked.loop1, Orders.serve_checked, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.Bytes.size_toNat, BitVec.lt_def, BitVec.le_def, Prooc.Bytes.read_of_lt] at *) <;> (try split) <;> (try split at *) <;> (try simp_all [Orders.Inv, Orders.raw, Orders.new, Orders.size_checked, Orders.at_checked, Orders.add_checked, Orders.serve_checked.round1, Orders.serve_checked.loop1, Orders.serve_checked, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.Bytes.size_toNat, BitVec.lt_def, BitVec.le_def]) <;> grind [Prooc.Bytes.size_toNat]

theorem add_checked_inv : ∀ (me : Orders) (t : BitVec 32) (me' : Orders) (r : BitVec 8), Orders.Inv me → Orders.add_checked me t = some (me', r) → Orders.Inv me' := by
  intro me t me' r hi h
  obtain ⟨tk, c⟩ := me
  simp only [Orders.add_checked] at h
  by_cases f : c ≥ 8#32
  · simp [f] at h; obtain ⟨rfl, -⟩ := h; exact hi
  have hk : c = 0#32 ∨ c = 1#32 ∨ c = 2#32 ∨ c = 3#32 ∨ c = 4#32 ∨ c = 5#32 ∨ c = 6#32 ∨ c = 7#32 := by bv_omega
  simp only [Orders.Inv] at hi ⊢
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  · simp [Prooc.get_of_lt, Prooc.set_of_lt] at h
    (try split at h) <;> (try simp at h) <;> obtain ⟨rfl, -⟩ := h <;> simp_all [Vector.getElem_set] <;> bv_omega

theorem serve_checked_ends : ∀ (me : Orders), Orders.Inv me → ∃ (fuel : Nat) (me' : Orders) (r : BitVec 32), Orders.serve_checked fuel me = some (me', r) ∧ Orders.Inv me' := by
  intro me hi
  obtain ⟨tk, c⟩ := me
  refine ⟨8, ?_⟩
  simp only [Orders.Inv] at hi
  have hk : c = 0#32 ∨ c = 1#32 ∨ c = 2#32 ∨ c = 3#32 ∨ c = 4#32 ∨ c = 5#32 ∨ c = 6#32 ∨ c = 7#32 ∨ c = 8#32 := by bv_omega
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  · simp [Orders.serve_checked, Orders.serve_checked.loop1, Orders.serve_checked.round1, Prooc.get_of_lt, Prooc.set_of_lt, Orders.Inv, Vector.getElem_set] at hi ⊢
    try bv_omega
    try (simp_all; done)

/-- Everything owed. -/
theorem owed : Orders.Owed :=
  { new_safe, new_inv, size_checked_safe, size_checked_same, at_checked_safe, at_checked_same, add_checked_safe, add_checked_inv, serve_checked_ends }

end Claims

/-! THE LAWS of Orders: what a domain that has one may know of it, over every value that keeps the
invariant, said by what its methods give back and never by its fields. Among them THE SORTED
CLAIM: of any two places in line, the earlier holds the smaller ticket. -/
namespace Laws

theorem size (o : Orders) : ∃ n, Orders.size_checked o = some (o, n) := ⟨o.count, rfl⟩

theorem size_le (o : Orders) (n : BitVec 32) : Inv o → Orders.size_checked o = some (o, n) → n ≤ 8#32 := by
  intro h e; simp [Orders.size_checked] at e; subst e; exact h.1.1.1.1.1.1.1

theorem at_ (o : Orders) (i : BitVec 32) : Inv o → ∃ a, Orders.at_checked o i = some (o, a) := by
  intro hv
  have hc : o.count ≤ 8#32 := hv.1.1.1.1.1.1.1
  simp only [Orders.at_checked]
  split
  · exact ⟨_, rfl⟩
  · have hi : i.toNat < 8 := by bv_omega
    simp [Prooc.get_of_lt, hi]

/-- THE SORTED CLAIM: of any two places in line, the earlier holds the smaller ticket. -/
theorem sorted (o : Orders) (i j a b n : BitVec 32) : Inv o → Orders.size_checked o = some (o, n) →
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

/-- Serving: the first in line is given, and everyone else moves up one place. -/
theorem serve (o : Orders) (n : BitVec 32) : Inv o → Orders.size_checked o = some (o, n) → 0#32 < n →
    ∃ fuel o' r, Orders.serve_checked fuel o = some (o', r) ∧ Inv o' ∧ Orders.at_checked o 0#32 = some (o, r) ∧
      Orders.size_checked o' = some (o', n - 1#32) ∧
      ∀ i a, i < n - 1#32 → Orders.at_checked o (i + 1#32) = some (o, a) → Orders.at_checked o' i = some (o', a) := by
  intro hv hn hp
  obtain ⟨tk, c⟩ := o
  simp [Orders.size_checked] at hn; subst hn
  refine ⟨8, ?_⟩
  simp only [Orders.Inv] at hv
  have hk : c = 1#32 ∨ c = 2#32 ∨ c = 3#32 ∨ c = 4#32 ∨ c = 5#32 ∨ c = 6#32 ∨ c = 7#32 ∨ c = 8#32 := by bv_omega
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  · simp [Orders.serve_checked, Orders.serve_checked.loop1, Orders.serve_checked.round1, Prooc.get_of_lt, Prooc.set_of_lt,
      Orders.Inv, Orders.at_checked, Orders.size_checked, and_assoc, exists_eq_left', exists_and_left] at hv ⊢
    all_goals (repeat' apply And.intro) <;> first
      | bv_omega
      | (intro i a hi ha
         have hi8 : i = 0#32 ∨ i = 1#32 ∨ i = 2#32 ∨ i = 3#32 ∨ i = 4#32 ∨ i = 5#32 ∨ i = 6#32 := by bv_omega
         rcases hi8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all [Prooc.get_of_lt] <;> bv_omega)

end Laws

end Orders
