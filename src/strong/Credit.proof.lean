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

/-! THE LAWS of Credit: what a domain that has one may know of it, over every value that keeps the
invariant, said by what its methods give back and never by its fields. A user's proof rests on these
and on nothing inside (STAGE.md). They are written here in Lean because a C++ CLAIM
speaks only of a value made new; they are what a CLAIM over every value would be read as. -/
namespace Laws

theorem balance (c : Credit) : ∃ b, Credit.getBalance c = some (c, b) := ⟨c.balance, rfl⟩

theorem balance_le (c : Credit) (b : BitVec 32) : Inv c → Credit.getBalance c = some (c, b) → b ≤ 1000#32 := by
  intro h e; simp [Credit.getBalance] at e; subst e; exact h

theorem new : ∃ c, Credit.new = some c ∧ Inv c ∧ Credit.getBalance c = some (c, 0#32) :=
  ⟨⟨0#32⟩, rfl, by simp [Inv], rfl⟩

theorem insert (c : Credit) (cents b : BitVec 32) : Inv c → Credit.getBalance c = some (c, b) →
    ∃ c' r, Credit.insert c cents = some (c', r) ∧ Inv c' ∧
      Credit.getBalance c' = some (c', if (cents = 5#32 ∨ cents = 10#32 ∨ cents = 25#32 ∨ cents = 100#32) ∧ cents ≤ 1000#32 - b then b + cents else b) := by
  intro h e
  simp [Credit.getBalance] at e; subst e
  simp only [Inv] at h
  by_cases v : cents = 5#32 ∨ cents = 10#32 ∨ cents = 25#32 ∨ cents = 100#32
  · have nv : ¬ (((cents ≠ 5#32 ∧ cents ≠ 10#32) ∧ cents ≠ 25#32) ∧ cents ≠ 100#32) := by
      rcases v with rfl | rfl | rfl | rfl <;> decide
    by_cases f : cents > 1000#32 - c.balance
    · have : ¬ cents ≤ 1000#32 - c.balance := by bv_omega
      simp [Credit.insert, Credit.getBalance, Inv, nv, f, this, h]
    · have : cents ≤ 1000#32 - c.balance := by bv_omega
      simp only [Credit.insert, Credit.getBalance, Inv, nv, f, this, v, ite_false, ite_true, and_self]
      simp
      bv_omega
  · have hv : ((cents ≠ 5#32 ∧ cents ≠ 10#32) ∧ cents ≠ 25#32) ∧ cents ≠ 100#32 := by
      simp only [not_or] at v; exact ⟨⟨⟨v.1, v.2.1⟩, v.2.2.1⟩, v.2.2.2⟩
    simp [Credit.insert, Credit.getBalance, Inv, hv, h]

theorem pay (c : Credit) (price b : BitVec 32) : Inv c → Credit.getBalance c = some (c, b) →
    ∃ c' r, Credit.pay c price = some (c', r) ∧ Inv c' ∧
      Credit.getBalance c' = some (c', if price ≤ b then 0#32 else b) := by
  intro h e
  simp [Credit.getBalance] at e; subst e
  simp only [Inv] at h
  by_cases p : price > c.balance
  · have : ¬ price ≤ c.balance := by bv_omega
    simp [Credit.pay, Credit.getBalance, Inv, p, this, h]
  · have : price ≤ c.balance := by bv_omega
    simp [Credit.pay, Credit.getBalance, Inv, p, this]

theorem refund (c : Credit) : Inv c →
    ∃ c' r, Credit.refund c = some (c', r) ∧ Inv c' ∧ Credit.getBalance c' = some (c', 0#32) := by
  intro _; simp [Credit.refund, Credit.getBalance, Inv]

end Laws

end Credit
