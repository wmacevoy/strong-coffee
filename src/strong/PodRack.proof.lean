import PodRackOwed

/-! The proofs of what is owed of PodRack: no method reads or writes outside its four slots, and
each keeps the invariant, at most 10 pods in a slot. A slot is a number below 4 once it has been
tested (`slot ≥ 4` returns first), so each proof takes the four slots one at a time. -/

namespace PodRack
namespace Proof

theorem new_safe : PodRack.new.isSome := by simp [PodRack.new, Prooc.set_of_lt]

theorem new_inv : ∀ (me : PodRack), PodRack.new = some me → Inv me := by
  intro me h; simp [PodRack.new, Prooc.set_of_lt] at h; subst h; simp [Inv, PodRack.raw]

theorem podsIn_safe : ∀ (me : PodRack) (slot : BitVec 32), Inv me → (PodRack.podsIn me slot).isSome := by
  intro me slot _
  simp only [PodRack.podsIn]
  split
  · simp
  · have hk : slot.toNat < 4 := by bv_omega
    simp [Prooc.get_of_lt, hk]

theorem podsIn_same : ∀ (me : PodRack) (slot : BitVec 32) (me' : PodRack) (r : BitVec 32),
    PodRack.podsIn me slot = some (me', r) → me' = me := by
  intro me slot me' r h
  simp only [PodRack.podsIn] at h
  split at h
  · simp at h; exact h.1.symm
  · have hk : slot.toNat < 4 := by bv_omega
    simp [Prooc.get_of_lt, hk] at h; exact h.1.symm

theorem take_safe : ∀ (me : PodRack) (slot : BitVec 32), Inv me → (PodRack.take me slot).isSome := by
  intro me slot _
  simp only [PodRack.take]
  split
  · simp
  · have hk : slot.toNat < 4 := by bv_omega
    simp [Prooc.get_of_lt, Prooc.set_of_lt, hk]
    split <;> simp

theorem take_inv : ∀ (me : PodRack) (slot : BitVec 32) (me' : PodRack) (r : BitVec 8),
    Inv me → PodRack.take me slot = some (me', r) → Inv me' := by
  intro me slot me' r hinv h
  simp only [PodRack.take] at h
  split at h
  · simp at h; rw [← h.1]; exact hinv
  · have hk : slot.toNat < 4 := by bv_omega
    simp [Prooc.get_of_lt, Prooc.set_of_lt, hk] at h
    split at h
    · simp at h; rw [← h.1]; exact hinv
    · simp at h
      rw [← h.1]
      rename_i hz
      generalize slot.toNat = k at hk hz
      have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
      simp only [Inv] at hinv ⊢
      rcases hcases with rfl | rfl | rfl | rfl <;> simp at hz ⊢ <;> bv_omega

theorem restock_safe : ∀ (me : PodRack) (slot pods : BitVec 32), Inv me → (PodRack.restock me slot pods).isSome := by
  intro me slot pods _
  simp only [PodRack.restock]
  split
  · simp
  · have hk : slot.toNat < 4 := by bv_omega
    simp [Prooc.get_of_lt, Prooc.set_of_lt, hk]
    split <;> simp

theorem restock_inv : ∀ (me : PodRack) (slot pods : BitVec 32) (me' : PodRack) (r : BitVec 8),
    Inv me → PodRack.restock me slot pods = some (me', r) → Inv me' := by
  intro me slot pods me' r hinv h
  simp only [PodRack.restock] at h
  split at h
  · simp at h; rw [← h.1]; exact hinv
  · have hk : slot.toNat < 4 := by bv_omega
    simp [Prooc.get_of_lt, Prooc.set_of_lt, hk] at h
    split at h
    · simp at h; rw [← h.1]; exact hinv
    · simp at h
      rw [← h.1]
      rename_i hfit
      generalize slot.toNat = k at hk hfit
      have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
      simp only [Inv] at hinv ⊢
      rcases hcases with rfl | rfl | rfl | rfl <;> simp at hfit ⊢ <;> bv_omega

theorem fits_safe : ∀ (me : PodRack) (p0 : BitVec 32) (p1 : BitVec 32) (p2 : BitVec 32) (p3 : BitVec 32), PodRack.Inv me → (PodRack.fits me p0 p1 p2 p3).isSome := by
  intros; simp_all [PodRack.Inv, PodRack.raw, PodRack.new, PodRack.podsIn, PodRack.take, PodRack.restock, PodRack.fits, PodRack.restore, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind

theorem fits_same : ∀ (me : PodRack) (p0 : BitVec 32) (p1 : BitVec 32) (p2 : BitVec 32) (p3 : BitVec 32) (me' : PodRack) (r : BitVec 8), PodRack.fits me p0 p1 p2 p3 = some (me', r) → me' = me := by
  intros; simp_all [PodRack.Inv, PodRack.raw, PodRack.new, PodRack.podsIn, PodRack.take, PodRack.restock, PodRack.fits, PodRack.restore, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

theorem restore_safe : ∀ (me : PodRack) (p0 : BitVec 32) (p1 : BitVec 32) (p2 : BitVec 32) (p3 : BitVec 32), PodRack.Inv me → (PodRack.restore me p0 p1 p2 p3).isSome := by
  intros; simp_all [PodRack.Inv, PodRack.raw, PodRack.new, PodRack.podsIn, PodRack.take, PodRack.restock, PodRack.fits, PodRack.restore, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind

theorem restore_inv : ∀ (me : PodRack) (p0 : BitVec 32) (p1 : BitVec 32) (p2 : BitVec 32) (p3 : BitVec 32) (me' : PodRack) (r : BitVec 8), PodRack.Inv me → PodRack.restore me p0 p1 p2 p3 = some (me', r) → PodRack.Inv me' := by
  intros; simp_all [PodRack.Inv, PodRack.raw, PodRack.new, PodRack.podsIn, PodRack.take, PodRack.restock, PodRack.fits, PodRack.restore, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

/-- Everything owed. -/
theorem owed : PodRack.Owed :=
  { new_safe, new_inv, podsIn_safe, podsIn_same, take_safe, take_inv,
    restock_safe, restock_inv, fits_safe, fits_same, restore_safe, restore_inv }

end Proof

/-! THE LAWS of PodRack: what a domain that has one may know of it, over every value that keeps the
invariant, said by what its methods give back and never by its fields. A user's proof rests on these
and on nothing inside (STAGE.md). They are written here in Lean because a C++ CLAIM
speaks only of a value made new; they are what a CLAIM over every value would be read as. -/
namespace Laws

theorem pods (r : PodRack) (s : BitVec 32) : ∃ n, PodRack.podsIn r s = some (r, n) := by
  simp only [PodRack.podsIn]
  split
  · exact ⟨_, rfl⟩
  · have hk : s.toNat < 4 := by bv_omega
    simp [Prooc.get_of_lt, hk]

theorem new : ∃ r, PodRack.new = some r ∧ Inv r ∧ ∀ s, s < 4#32 → PodRack.podsIn r s = some (r, 10#32) := by
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp (show PodRack.new.isSome by simp [PodRack.new, Prooc.set_of_lt])
  refine ⟨r, hr, ?_, ?_⟩
  · simp [PodRack.new, PodRack.raw, Prooc.set_of_lt] at hr; subst hr; simp [Inv]
  intro s hs
  simp [PodRack.new, PodRack.raw, Prooc.set_of_lt] at hr; subst hr
  have hk : s = 0#32 ∨ s = 1#32 ∨ s = 2#32 ∨ s = 3#32 := by bv_omega
  rcases hk with rfl | rfl | rfl | rfl <;> simp [PodRack.podsIn, Prooc.get_of_lt] <;> decide

theorem take (r : PodRack) (s : BitVec 32) : Inv r →
    ∃ r' x, PodRack.take r s = some (r', x) ∧ Inv r' ∧
      ∀ n, PodRack.podsIn r s = some (r, n) → n ≠ 0#32 → PodRack.podsIn r' s = some (r', n - 1#32) := by
  intro h
  simp only [PodRack.take, PodRack.podsIn]
  by_cases a : s ≥ 4#32
  · simp [a, h]
  · have hk : s.toNat < 4 := by bv_omega
    by_cases z : r.count[s.toNat] = 0#32
    · simp [a, hk, z, h, Prooc.get_of_lt]
    · simp [a, hk, z, Prooc.get_of_lt, Prooc.set_of_lt]
      generalize hn : s.toNat = k at hk z
      have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
      simp only [Inv] at h ⊢
      rcases hcases with rfl | rfl | rfl | rfl <;> simp at z ⊢ <;> bv_omega

theorem restock (r : PodRack) (s p : BitVec 32) : Inv r → ∃ r' x, PodRack.restock r s p = some (r', x) ∧ Inv r' := by
  intro h
  simp only [PodRack.restock]
  by_cases a : s ≥ 4#32
  · simp [a, h]
  · have hk : s.toNat < 4 := by bv_omega
    by_cases f : p > 10#32 - r.count[s.toNat]
    · simp [a, hk, f, h, Prooc.get_of_lt]
    · simp [a, hk, f, Prooc.get_of_lt, Prooc.set_of_lt]
      generalize hn : s.toNat = k at hk f
      have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
      simp only [Inv] at h ⊢
      rcases hcases with rfl | rfl | rfl | rfl <;> simp at f ⊢ <;> bv_omega

/-- Counts are asked of before they are restored: asking changes nothing. -/
theorem fits (r : PodRack) (p0 p1 p2 p3 : BitVec 32) : ∃ x, PodRack.fits r p0 p1 p2 p3 = some (r, x) := by
  intros; simp_all [PodRack.Inv, PodRack.raw, PodRack.new, PodRack.podsIn, PodRack.take, PodRack.restock, PodRack.fits, PodRack.restore, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

/-- Counts that fit are restored: the rack keeps its rule and each slot holds its count. -/
theorem restore (r : PodRack) (p0 p1 p2 p3 : BitVec 32) (x : BitVec 8) : Inv r → PodRack.fits r p0 p1 p2 p3 = some (r, x) → x ≠ 0#8 →
    ∃ r' y, PodRack.restore r p0 p1 p2 p3 = some (r', y) ∧ Inv r' ∧
      PodRack.podsIn r' 0#32 = some (r', p0) ∧ PodRack.podsIn r' 1#32 = some (r', p1) ∧
      PodRack.podsIn r' 2#32 = some (r', p2) ∧ PodRack.podsIn r' 3#32 = some (r', p3) := by
  intros; simp_all [PodRack.Inv, PodRack.raw, PodRack.new, PodRack.podsIn, PodRack.take, PodRack.restock, PodRack.fits, PodRack.restore, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

/-- Every saved set of counts fits. -/
theorem fits_saved (r q : PodRack) (p0 p1 p2 p3 : BitVec 32) : Inv r →
    PodRack.podsIn r 0#32 = some (r, p0) → PodRack.podsIn r 1#32 = some (r, p1) →
    PodRack.podsIn r 2#32 = some (r, p2) → PodRack.podsIn r 3#32 = some (r, p3) →
    ∃ x, PodRack.fits q p0 p1 p2 p3 = some (q, x) ∧ x ≠ 0#8 := by
  intros; simp_all [PodRack.Inv, PodRack.raw, PodRack.new, PodRack.podsIn, PodRack.take, PodRack.restock, PodRack.fits, PodRack.restore, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind


/-- What fits is said in numbers: at most 10 in each slot. -/
theorem fits_is (r : PodRack) (p0 p1 p2 p3 : BitVec 32) : PodRack.fits r p0 p1 p2 p3 =
    some (r, if p0 ≤ 10#32 ∧ p1 ≤ 10#32 ∧ p2 ≤ 10#32 ∧ p3 ≤ 10#32 then 1#8 else 0#8) := by
  intros; simp_all [PodRack.Inv, PodRack.raw, PodRack.new, PodRack.podsIn, PodRack.take, PodRack.restock, PodRack.fits, PodRack.restore, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

end Laws

end PodRack
