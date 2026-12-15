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

theorem fits_safe : ∀ (me : Credit) (b : BitVec 32), Credit.Inv me → (Credit.fits me b).isSome := by
  intros; simp_all [Credit.Inv, Credit.raw, Credit.new, Credit.insert, Credit.getBalance, Credit.pay, Credit.refund, Credit.fits, Credit.restore, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind

theorem fits_same : ∀ (me : Credit) (b : BitVec 32) (me' : Credit) (r : BitVec 8), Credit.fits me b = some (me', r) → me' = me := by
  intros; simp_all [Credit.Inv, Credit.raw, Credit.new, Credit.insert, Credit.getBalance, Credit.pay, Credit.refund, Credit.fits, Credit.restore, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

theorem restore_safe : ∀ (me : Credit) (b : BitVec 32), Credit.Inv me → (Credit.restore me b).isSome := by
  intros; simp_all [Credit.Inv, Credit.raw, Credit.new, Credit.insert, Credit.getBalance, Credit.pay, Credit.refund, Credit.fits, Credit.restore, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind

theorem restore_inv : ∀ (me : Credit) (b : BitVec 32) (me' : Credit) (r : BitVec 8), Credit.Inv me → Credit.restore me b = some (me', r) → Credit.Inv me' := by
  intros; simp_all [Credit.Inv, Credit.raw, Credit.new, Credit.insert, Credit.getBalance, Credit.pay, Credit.refund, Credit.fits, Credit.restore, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

/-- Everything owed. -/
theorem owed : Credit.Owed :=
  { new_safe, new_inv, insert_safe, insert_inv, getBalance_safe,
    getBalance_same, pay_safe, pay_inv, refund_safe, refund_inv, fits_safe, fits_same, restore_safe, restore_inv }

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


/-- A balance is asked of before it is restored: asking changes nothing. -/
theorem fits (c : Credit) (b : BitVec 32) : ∃ x, Credit.fits c b = some (c, x) := by
  intros; simp_all [Credit.Inv, Credit.raw, Credit.new, Credit.insert, Credit.getBalance, Credit.pay, Credit.refund, Credit.fits, Credit.restore, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

/-- A balance that fits is restored: the credit keeps its rule and holds that balance. -/
theorem restore (c : Credit) (b : BitVec 32) (x : BitVec 8) : Inv c → Credit.fits c b = some (c, x) → x ≠ 0#8 →
    ∃ c' y, Credit.restore c b = some (c', y) ∧ Inv c' ∧ Credit.getBalance c' = some (c', b) := by
  intros; simp_all [Credit.Inv, Credit.raw, Credit.new, Credit.insert, Credit.getBalance, Credit.pay, Credit.refund, Credit.fits, Credit.restore, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

/-- Every saved balance fits: what getBalance gives of a credit that keeps its rule, any credit takes. -/
theorem fits_saved (c d : Credit) (b : BitVec 32) : Inv c → Credit.getBalance c = some (c, b) →
    ∃ x, Credit.fits d b = some (d, x) ∧ x ≠ 0#8 := by
  intros; simp_all [Credit.Inv, Credit.raw, Credit.new, Credit.insert, Credit.getBalance, Credit.pay, Credit.refund, Credit.fits, Credit.restore, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind


/-- What fits is said in numbers: a balance of at most 10.00. -/
theorem fits_is (c : Credit) (b : BitVec 32) : Credit.fits c b = some (c, if b ≤ 1000#32 then 1#8 else 0#8) := by
  intros; simp_all [Credit.Inv, Credit.raw, Credit.new, Credit.insert, Credit.getBalance, Credit.pay, Credit.refund, Credit.fits, Credit.restore, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

end Laws

end Credit
