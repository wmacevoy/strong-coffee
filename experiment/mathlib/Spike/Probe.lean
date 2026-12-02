import Spike.OrdersModel
import Mathlib.Tactic.IntervalCases
example (n : Nat) (h : n < 3) : n = 0 ∨ n = 1 ∨ n = 2 := by interval_cases n <;> simp
