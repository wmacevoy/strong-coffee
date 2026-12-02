import Spike.OrdersModel
import Mathlib.Tactic.IntervalCases
import Mathlib.Order.Interval.Set.Monotone
import Mathlib.Order.SuccPred.Nat
namespace Orders
/-- The sorted law, by "neighbours in order, so every pair in order": 8 cases, not 64, and the
step from neighbours to pairs is Mathlib's `strictMonoOn_Iic_of_lt_succ`, whatever the length. -/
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
  have hc : c.toNat ≤ 8 := by have := hi.1.1.1.1.1.1.1; bv_omega
  let ψ : Nat → Nat := fun m => (tk[m]?.getD 0#32).toNat
  have step : ∀ m, m < c.toNat - 1 → ψ m < ψ (Order.succ m) := by
    intro m hm
    simp only [BitVec.le_def, BitVec.lt_def] at hi
    have : m < 7 := by omega
    simp only [ψ, Nat.succ_eq_succ, Nat.succ_eq_add_one]
    interval_cases m <;> simp at hi ⊢ <;> omega
  have hm := strictMonoOn_Iic_of_lt_succ (n := c.toNat - 1) step
    (show i.toNat ∈ Set.Iic (c.toNat - 1) by simp; bv_omega)
    (show j.toNat ∈ Set.Iic (c.toNat - 1) by simp; bv_omega) (by bv_omega)
  simp [ψ, hi8, hj8] at hm
  exact BitVec.lt_def.mpr hm
end Orders
