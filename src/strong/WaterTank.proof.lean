import WaterTankOwed

/-! The proofs of what is owed of WaterTank: no method commits a memory error, and each keeps the
invariant, at most 2000 ml. -/

namespace WaterTank
namespace Proof

theorem new_safe : WaterTank.new.isSome := by simp [WaterTank.new]

theorem new_inv : ∀ (me : WaterTank), WaterTank.new = some me → Inv me := by
  intro me h; simp [WaterTank.new] at h; subst h; simp [Inv]

theorem getLevel_safe : ∀ (me : WaterTank), Inv me → (WaterTank.getLevel me).isSome := by
  intro me _; simp [WaterTank.getLevel]

theorem getLevel_same : ∀ (me me' : WaterTank) (r : BitVec 32), WaterTank.getLevel me = some (me', r) → me' = me := by
  intro me me' r h; simp [WaterTank.getLevel] at h; exact h.1.symm

theorem fill_safe : ∀ (me : WaterTank) (ml : BitVec 32), Inv me → (WaterTank.fill me ml).isSome := by
  intro me ml _; simp only [WaterTank.fill]; split <;> simp

theorem fill_inv : ∀ (me : WaterTank) (ml : BitVec 32) (me' : WaterTank) (r : Unit),
    Inv me → WaterTank.fill me ml = some (me', r) → Inv me' := by
  intro me ml me' r hinv h
  simp only [WaterTank.fill] at h
  split at h
  · simp at h; rw [← h]; simp [Inv]
  · simp at h; rw [← h]; simp only [Inv] at *; bv_omega

theorem draw_safe : ∀ (me : WaterTank) (ml : BitVec 32), Inv me → (WaterTank.draw me ml).isSome := by
  intro me ml _; simp only [WaterTank.draw]; split <;> simp

theorem draw_inv : ∀ (me : WaterTank) (ml : BitVec 32) (me' : WaterTank) (r : BitVec 8),
    Inv me → WaterTank.draw me ml = some (me', r) → Inv me' := by
  intro me ml me' r hinv h
  simp only [WaterTank.draw] at h
  split at h
  · simp at h; rw [← h.1]; exact hinv
  · simp at h; rw [← h.1]; simp only [Inv] at *; bv_omega

theorem fits_safe : ∀ (me : WaterTank) (ml : BitVec 32), WaterTank.Inv me → (WaterTank.fits me ml).isSome := by
  intros; simp_all [WaterTank.Inv, WaterTank.raw, WaterTank.new, WaterTank.getLevel, WaterTank.fill, WaterTank.draw, WaterTank.fits, WaterTank.restore, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind

theorem fits_same : ∀ (me : WaterTank) (ml : BitVec 32) (me' : WaterTank) (r : BitVec 8), WaterTank.fits me ml = some (me', r) → me' = me := by
  intros; simp_all [WaterTank.Inv, WaterTank.raw, WaterTank.new, WaterTank.getLevel, WaterTank.fill, WaterTank.draw, WaterTank.fits, WaterTank.restore, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

theorem restore_safe : ∀ (me : WaterTank) (ml : BitVec 32), WaterTank.Inv me → (WaterTank.restore me ml).isSome := by
  intros; simp_all [WaterTank.Inv, WaterTank.raw, WaterTank.new, WaterTank.getLevel, WaterTank.fill, WaterTank.draw, WaterTank.fits, WaterTank.restore, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind

theorem restore_inv : ∀ (me : WaterTank) (ml : BitVec 32) (me' : WaterTank) (r : BitVec 8), WaterTank.Inv me → WaterTank.restore me ml = some (me', r) → WaterTank.Inv me' := by
  intros; simp_all [WaterTank.Inv, WaterTank.raw, WaterTank.new, WaterTank.getLevel, WaterTank.fill, WaterTank.draw, WaterTank.fits, WaterTank.restore, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

/-- Everything owed. -/
theorem owed : WaterTank.Owed :=
  { new_safe, new_inv, getLevel_safe, getLevel_same, fill_safe, fill_inv,
    draw_safe, draw_inv, fits_safe, fits_same, restore_safe, restore_inv }

end Proof

/-! THE LAWS of WaterTank: what a domain that has one may know of it, over every value that keeps the
invariant, said by what its methods give back and never by its fields. A user's proof rests on these
and on nothing inside (STAGE.md). They are written here in Lean because a C++ CLAIM
speaks only of a value made new; they are what a CLAIM over every value would be read as. -/
namespace Laws
theorem level (t : WaterTank) : ∃ l, WaterTank.getLevel t = some (t, l) := ⟨t.level, rfl⟩

theorem new : ∃ t, WaterTank.new = some t ∧ Inv t ∧ WaterTank.getLevel t = some (t, 2000#32) :=
  ⟨⟨2000#32⟩, rfl, by simp [Inv], rfl⟩

theorem draw (t : WaterTank) (ml l : BitVec 32) : Inv t → WaterTank.getLevel t = some (t, l) →
    ∃ t' x, WaterTank.draw t ml = some (t', x) ∧ Inv t' ∧
      (ml ≤ l → WaterTank.getLevel t' = some (t', l - ml)) := by
  intro h e
  simp [WaterTank.getLevel] at e; subst e
  simp only [Inv] at h
  by_cases a : t.level < ml
  · have : ¬ ml ≤ t.level := by bv_omega
    simp [WaterTank.draw, Inv, a, this, h]
  · have : ml ≤ t.level := by bv_omega
    simp [WaterTank.draw, WaterTank.getLevel, Inv, a, this]; bv_omega

theorem fill (t : WaterTank) (ml : BitVec 32) : Inv t → ∃ t', WaterTank.fill t ml = some (t', ()) ∧ Inv t' := by
  intro h
  simp only [Inv] at h
  by_cases a : ml > 2000#32 - t.level
  · simp [WaterTank.fill, Inv, a]
  · simp [WaterTank.fill, Inv, a]; bv_omega

/-- A level is asked of before it is restored: asking changes nothing. -/
theorem fits (t : WaterTank) (ml : BitVec 32) : ∃ x, WaterTank.fits t ml = some (t, x) := by
  intros; simp_all [WaterTank.Inv, WaterTank.raw, WaterTank.new, WaterTank.getLevel, WaterTank.fill, WaterTank.draw, WaterTank.fits, WaterTank.restore, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

/-- A level that fits is restored: the tank keeps its rule and holds that level. -/
theorem restore (t : WaterTank) (ml : BitVec 32) (x : BitVec 8) : Inv t → WaterTank.fits t ml = some (t, x) → x ≠ 0#8 →
    ∃ t' y, WaterTank.restore t ml = some (t', y) ∧ Inv t' ∧ WaterTank.getLevel t' = some (t', ml) := by
  intros; simp_all [WaterTank.Inv, WaterTank.raw, WaterTank.new, WaterTank.getLevel, WaterTank.fill, WaterTank.draw, WaterTank.fits, WaterTank.restore, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

/-- Every saved level fits. -/
theorem fits_saved (t u : WaterTank) (l : BitVec 32) : Inv t → WaterTank.getLevel t = some (t, l) →
    ∃ x, WaterTank.fits u l = some (u, x) ∧ x ≠ 0#8 := by
  intros; simp_all [WaterTank.Inv, WaterTank.raw, WaterTank.new, WaterTank.getLevel, WaterTank.fill, WaterTank.draw, WaterTank.fits, WaterTank.restore, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind


/-- What fits is said in numbers: a level of at most 2000 ml. -/
theorem fits_is (t : WaterTank) (ml : BitVec 32) : WaterTank.fits t ml = some (t, if ml ≤ 2000#32 then 1#8 else 0#8) := by
  intros; simp_all [WaterTank.Inv, WaterTank.raw, WaterTank.new, WaterTank.getLevel, WaterTank.fill, WaterTank.draw, WaterTank.fits, WaterTank.restore, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

end Laws

end WaterTank
