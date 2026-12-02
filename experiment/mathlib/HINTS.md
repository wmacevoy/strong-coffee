# Hints for proving a domain's statements

For a model the prover generated (`DModel.lean`: a structure, `Inv`, and each method as a function
returning `Option`). Read the model first; then these.

## Core Lean (no Mathlib)

1. **Take the value apart first.** `obtain ⟨f1, f2⟩ := me` names its fields, so `simp` can see them.
2. **The invariant is nested `∧`.** `simp only [D.Inv] at hi ⊢` opens it; a conjunct is `hi.1.1...`.
3. **Unfold a method into its cases.** `simp only [D.method] at h`, then `split at h` for each `if`;
   `simp [Prooc.get_of_lt, Prooc.set_of_lt, Vector.getElem_set]` reads and writes an array at a
   known place.
4. **`BitVec` arithmetic, compare and bound: `bv_omega`.** It proves `i.toNat < 8` from `i < c`
   and `c ≤ 8#32`. Never `bv_decide` (it trusts the compiler, which the audit refuses).
5. **A bounded value, case by case.** `have : c = 0#32 ∨ c = 1#32 ∨ ... := by bv_omega` and then
   `rcases this with rfl | rfl | ...`, so each case has a literal and `simp` can compute. For a
   `Nat`: `have : I = 0 ∨ I = 1 ∨ ... := by omega`.
6. **To case on a `BitVec`'s value as a number**, `simp only [BitVec.lt_def, BitVec.le_def] at *`,
   then `generalize i.toNat = I at *`.
7. **Loops take fuel.** A method with a loop takes `fuel`; for "it ends" give the most rounds the
   loop can run (the array's length), e.g. `refine ⟨8, ?_⟩`, and then split on the count.
8. **After the cases**, `simp_all` then `bv_omega` (or `omega` on `Nat`) closes most of them; chain
   with `<;>` so one line serves every case.

## With Mathlib

Import only what is named: `Mathlib.Tactic.IntervalCases` (9), `Mathlib.Order.Interval.Set.Monotone`
and `Mathlib.Order.SuccPred.Nat` (10).

9. **`interval_cases I`** splits a bounded `Nat` into its values in place of hint 5's disjunction:
   it needs the bounds as hypotheses (`I < 8`, or `I < J` and `J < 8`). Two of them chain:
   `interval_cases I <;> interval_cases J <;> simp at h ⊢ <;> omega`.
10. **From neighbours to every pair**, for an array in order: rather than every pair `I < J` by
    cases, prove only `I` and `I + 1`, and let
    `strictMonoOn_Iic_of_lt_succ (n := last) step : StrictMonoOn ψ (Set.Iic last)` give every pair,
    with `ψ m := (v[m]?.getD 0#32).toNat`; in `step`, `simp only [Nat.succ_eq_succ, Nat.succ_eq_add_one]`
    turns `Order.succ m` into `m + 1`. Apply it as `h (show I ∈ Set.Iic last by simp; omega) (...) hIJ`.

## Collections (core Lean)

11. **A collection's laws are said of a view.** `view o : List _` is what it holds, in order; each
    method's law says what it does to that list (`add`: `view o' = view o ++ [t]`; `serve`:
    `view o = x :: rest → view o' = rest`). A bridge lemma, the invariant iff the list is
    `Pairwise (· < ·)`, is used rather than unfolding the invariant.
12. **A loop, by a lemma on its rounds.** For `D.m.loop1 fuel left me … i`, state what it returns
    by `induction left` (with `me` and `i` in the `∀`), assuming `count - i < left`; conclude
    `∃ me', … = some (.done (me', …)) ∧` what is true of `me'` in terms of `me` and `i`. In the
    step, show `round1 … = some (.next (me1, i + 1#32))` and then
    `simp only [D.m.loop1, hr, Option.bind_eq_bind, Option.bind_some]; exact ih_result`.
13. **`simp` rewrites `(i - 1#32).toNat`** to `(4294967295 + i.toNat) % 4294967296`, after which
    `Prooc.get_of_lt`/`set_of_lt` no longer match. Rewrite with them first:
    `simp only [D.m, Prooc.get_of_lt _ h, Prooc.set_of_lt _ _ h']`, then `simp`.
14. **List lemmas in core:** `List.ext_getElem`, `List.pairwise_iff_getElem`, `List.pairwise_cons`,
    `List.pairwise_append`, `List.getElem_take`, `Vector.getElem_toList`, `Vector.getElem_set`.
15. **A `let` is opaque to `omega`:** `have e : me1.count = me.count := rfl`, and `rw [e]`.
