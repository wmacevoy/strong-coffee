# Spike: Mathlib, and a list of hints for Haiku

Branch `experiment-mathlib`, from `experiment-claims`, 2026-12-02. The question (the owner): what
does Mathlib give, and does a short list of hints let a small model (Claude Haiku) close the common
cases the automatic proofs leave?

```sh
export PATH=<lean-4.36.0>/bin:$PATH
lake exe cache get            # Mathlib v4.36.0's build, 7.3 GB, in .lake (gitignored)
sh Trial/check.sh B           # closed: N of 3 (A, B, C: Haiku's; Z: the hand proofs)
```

## The trial

Three statements of Orders that the automatic proofs did not close (`Trial/statements.lean`):
- t1, the sorted law, which needs every pair;
- t2, add keeps the invariant;
- t3, serve ends and keeps it.

Haiku, once per condition. It saw only the model, Prooc and (B, C) `HINTS.md`, and was told to open
nothing else, with 40 check runs at most. Every result was checked again here (`check.sh`, which
counts a theorem only with no `sorry`; seen to say 3 of 3 on the hand proofs and 0 on `sorry`).

| condition | closed | check runs | tokens | minutes | proof lines |
|---|---|---|---|---|---|
| A: no hints, core Lean | 3 of 3 | 21 | 216k | 12.6 | ~220 |
| C: hints 1–8, core Lean | 3 of 3 | 3 | 101k | 3.5 | ~40 |
| B: hints 1–10, with Mathlib | 3 of 3 | 5 | 109k | 4.3 | ~35 |
| hand proofs (`Z`) | 3 of 3 | | | | ~40 |

## Findings

1. **The hints are the gain, not Mathlib.** With them Haiku closes all three in a few runs, at half
   the tokens and a quarter of the time, and its proofs are as short as the hand ones. Without them
   it still closed all three, but by long exploration (an induction on fuel for serve, 220 lines).
   The hints are plain core Lean: take the value apart, unfold, case on a bounded value, `bv_omega`.
2. **Mathlib saved lines, not attempts.** `interval_cases` makes the sorted law's 64 cases one
   line (B used it); hint 10, neighbours to every pair by `strictMonoOn_Iic_of_lt_succ`, works
   (`Spike/Sorted2.lean`: 8 cases, for an array of any length) but Haiku did not reach for it. With
   8 places, the disjunction of hint 5 does the same as `interval_cases`.
3. **What Mathlib costs.** Per file, +0.7 s of import (1.75 s against 1.07 s for the model alone)
   and peak memory from 0.8 to 1.7 GB; proof time about the same (sorted law: 1.8 s by hand,
   1.9 s by `interval_cases`, 2.1 s neighbours-to-pairs). On disk 7.3 GB for the whole cache, of
   which the three imports' closure (1,652 modules) is 1.1 GB. A dependency of 1,652 modules, all of
   which a proof's checker then trusts as definitions (not as axioms: no new axiom appears).
4. **Mathlib is built for the module system** (it warns when a plain file imports it), so it fits
   the seal of `experiment-claims`.
5. **Finding the import is a hint too.** `strictMonoOn_Iic_of_lt_succ` failed until
   `Mathlib.Order.SuccPred.Nat` was imported, for the instance `SuccOrder ℕ`.

## What this suggests (the owner decides)

- Put hints 1–8 where the prover's draft is read: they cost nothing to carry.
- Mathlib is worth it when an array grows past a few places (hint 10 scales; cases do not), or for
  the loop invariants of item 45 (f). Not for Orders at 8.

## Not done

- One run per condition: the numbers are one sample each, not a rate.
- Credit's insert law and the Machine statements were not tried.
- `nlinarith`/`positivity` (division and non-linear bounds): no statement here needed them.
