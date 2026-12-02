import Spike.OrdersModel
import Mathlib.Tactic.IntervalCases
namespace Orders
/-- The sorted law, with Mathlib's `interval_cases` in place of 64 hand-written cases. -/
theorem sorted (o : Orders) (i j a b n : BitVec 32) : Inv o → Orders.size_checked o = some (o, n) →
    Orders.at_checked o i = some (o, a) → Orders.at_checked o j = some (o, b) → i < j → j < n → a < b := by
  intro hi hn ha hb hij hjn
  obtain ⟨tk, c⟩ := o
  simp [Orders.size_checked] at hn; subst hn
  simp only [Orders.Inv] at hi
  have hi8 : i.toNat < 8 := by bv_omega
  have hj8 : j.toNat < 8 := by bv_omega
  simp [Orders.at_checked, Prooc.get_of_lt, hi8, hj8, show ¬ i ≥ c by bv_omega, show ¬ j ≥ c by bv_omega] at ha hb
  subst ha hb
  have hIJ : i.toNat < j.toNat := by bv_omega
  have hJc : j.toNat < c.toNat := by bv_omega
  simp only [BitVec.le_def, BitVec.lt_def] at hi ⊢
  generalize i.toNat = I at *
  generalize j.toNat = J at *
  interval_cases I <;> interval_cases J <;> simp at hi ⊢ <;> omega
end Orders
