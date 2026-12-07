import CreditOwed

/-! The proofs of what is owed of Credit: that no method commits a memory error, and that each
keeps the invariant, never more than 1000 cents. Nothing here is trusted: `Credit.Owed`
(generated from the class) says what must be proved, and `owed`, at the end, is a proof of it,
which the audit and Lean's kernel check. Each proof opens the method (`simp`), takes each branch
(`split`), and leaves comparisons of 32-bit numbers to `bv_omega`. -/

namespace Credit
namespace Proof

theorem new_safe : Credit.new.isSome := by simp [Credit.new]

theorem new_inv : ∀ (me : Credit), Credit.new = some me → Inv me := by
  intro me h; simp [Credit.new] at h; subst h; simp [Inv]

theorem insert_safe : ∀ (me : Credit) (cents : BitVec 32), Inv me → (Credit.insert me cents).isSome := by
  intro me cents _; simp only [Credit.insert]; split <;> (try split) <;> simp

theorem insert_inv : ∀ (me : Credit) (cents : BitVec 32) (me' : Credit) (r : BitVec 8),
    Inv me → Credit.insert me cents = some (me', r) → Inv me' := by
  intro me cents me' r hinv h
  simp only [Credit.insert] at h
  split at h
  · simp at h; rw [← h.1]; exact hinv
  · split at h
    · simp at h; rw [← h.1]; exact hinv
    · simp at h; rw [← h.1]; simp only [Inv] at *; bv_omega

theorem getBalance_safe : ∀ (me : Credit), Inv me → (Credit.getBalance me).isSome := by
  intro me _; simp [Credit.getBalance]

theorem getBalance_same : ∀ (me me' : Credit) (r : BitVec 32), Credit.getBalance me = some (me', r) → me' = me := by
  intro me me' r h; simp [Credit.getBalance] at h; exact h.1.symm

theorem pay_safe : ∀ (me : Credit) (price : BitVec 32), Inv me → (Credit.pay me price).isSome := by
  intro me price _; simp only [Credit.pay]; split <;> simp

theorem pay_inv : ∀ (me : Credit) (price : BitVec 32) (me' : Credit) (r : BitVec 32),
    Inv me → Credit.pay me price = some (me', r) → Inv me' := by
  intro me price me' r hinv h
  simp only [Credit.pay] at h
  split at h
  · simp at h; rw [← h.1]; exact hinv
  · simp at h; rw [← h.1]; simp [Inv]

theorem refund_safe : ∀ (me : Credit), Inv me → (Credit.refund me).isSome := by
  intro me _; simp [Credit.refund]

theorem refund_inv : ∀ (me : Credit) (me' : Credit) (r : BitVec 32),
    Inv me → Credit.refund me = some (me', r) → Inv me' := by
  intro me me' r _ h; simp [Credit.refund] at h; rw [← h.1]; simp [Inv]

/-- Everything owed. -/
theorem owed : Credit.Owed :=
  { new_safe, new_inv, insert_safe, insert_inv, getBalance_safe,
    getBalance_same, pay_safe, pay_inv, refund_safe, refund_inv }

end Proof
end Credit
