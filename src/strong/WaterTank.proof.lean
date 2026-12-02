import WaterTankOwed

/-! The proofs of what is owed of WaterTank: no method commits a memory error, and each keeps the
invariant, at most 2000 ml. -/

namespace WaterTank
namespace Claims

theorem new_safe : WaterTank.new.isSome := by simp [WaterTank.new]

theorem new_inv : ∀ (me : WaterTank), WaterTank.new = some me → Inv me := by
  intro me h; simp [WaterTank.new] at h; subst h; simp [Inv]

theorem getLevel_checked_safe : ∀ (me : WaterTank), Inv me → (WaterTank.getLevel_checked me).isSome := by
  intro me _; simp [WaterTank.getLevel_checked]

theorem getLevel_checked_same : ∀ (me me' : WaterTank) (r : BitVec 32), WaterTank.getLevel_checked me = some (me', r) → me' = me := by
  intro me me' r h; simp [WaterTank.getLevel_checked] at h; exact h.1.symm

theorem fill_checked_safe : ∀ (me : WaterTank) (ml : BitVec 32), Inv me → (WaterTank.fill_checked me ml).isSome := by
  intro me ml _; simp only [WaterTank.fill_checked]; split <;> simp

theorem fill_checked_inv : ∀ (me : WaterTank) (ml : BitVec 32) (me' : WaterTank) (r : Unit),
    Inv me → WaterTank.fill_checked me ml = some (me', r) → Inv me' := by
  intro me ml me' r hinv h
  simp only [WaterTank.fill_checked] at h
  split at h
  · simp at h; rw [← h]; simp [Inv]
  · simp at h; rw [← h]; simp only [Inv] at *; bv_omega

theorem draw_checked_safe : ∀ (me : WaterTank) (ml : BitVec 32), Inv me → (WaterTank.draw_checked me ml).isSome := by
  intro me ml _; simp only [WaterTank.draw_checked]; split <;> simp

theorem draw_checked_inv : ∀ (me : WaterTank) (ml : BitVec 32) (me' : WaterTank) (r : BitVec 8),
    Inv me → WaterTank.draw_checked me ml = some (me', r) → Inv me' := by
  intro me ml me' r hinv h
  simp only [WaterTank.draw_checked] at h
  split at h
  · simp at h; rw [← h.1]; exact hinv
  · simp at h; rw [← h.1]; simp only [Inv] at *; bv_omega

/-- Everything owed. -/
theorem owed : WaterTank.Owed :=
  { new_safe, new_inv, getLevel_checked_safe, getLevel_checked_same, fill_checked_safe, fill_checked_inv,
    draw_checked_safe, draw_checked_inv }

end Claims

/-! THE LAWS of WaterTank: what a domain that has one may know of it, over every value that keeps the
invariant, said by what its methods give back and never by its fields. A user's proof rests on these
and on nothing inside (experiment/README.md). They are written here in Lean because a C++ CLAIM
speaks only of a value made new; they are what a CLAIM over every value would be read as. -/
namespace Laws
theorem level (t : WaterTank) : ∃ l, WaterTank.getLevel_checked t = some (t, l) := ⟨t.level, rfl⟩

theorem new : ∃ t, WaterTank.new = some t ∧ Inv t ∧ WaterTank.getLevel_checked t = some (t, 2000#32) :=
  ⟨⟨2000#32⟩, rfl, by simp [Inv], rfl⟩

theorem draw (t : WaterTank) (ml l : BitVec 32) : Inv t → WaterTank.getLevel_checked t = some (t, l) →
    ∃ t' x, WaterTank.draw_checked t ml = some (t', x) ∧ Inv t' ∧
      (ml ≤ l → WaterTank.getLevel_checked t' = some (t', l - ml)) := by
  intro h e
  simp [WaterTank.getLevel_checked] at e; subst e
  simp only [Inv] at h
  by_cases a : t.level < ml
  · have : ¬ ml ≤ t.level := by bv_omega
    simp [WaterTank.draw_checked, Inv, a, this, h]
  · have : ml ≤ t.level := by bv_omega
    simp [WaterTank.draw_checked, WaterTank.getLevel_checked, Inv, a, this]; bv_omega

theorem fill (t : WaterTank) (ml : BitVec 32) : Inv t → ∃ t', WaterTank.fill_checked t ml = some (t', ()) ∧ Inv t' := by
  intro h
  simp only [Inv] at h
  by_cases a : ml > 2000#32 - t.level
  · simp [WaterTank.fill_checked, Inv, a]
  · simp [WaterTank.fill_checked, Inv, a]; bv_omega
end Laws

end WaterTank
