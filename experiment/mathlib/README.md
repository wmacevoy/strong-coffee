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

## Collections (Line: Orders at 64 places)

At 64 places case splits give out, and the invariant is a loop. Done in two steps.

**By hand** (`Spike/LineModel.lean`, `Spike/Line.lean`, core Lean, 2.4 s): the laws said of a view,
`view o : List`, what it holds in order. `add`: `view o' = view o ++ [t]` or nothing changes;
`serve`: from `view o = x :: rest`, it gives `x` and `view o' = rest`; sorted:
`(view o).Pairwise (· < ·)`. One bridge lemma, the invariant's neighbours in order iff the view is
`Pairwise`, and after it everything is `List`'s lemmas. Serve's loop is one lemma by induction on the
rounds left. No count is ever split: 64 costs what 8 did. No Mathlib.

**By the generator** (`tools/prover`, the copy here; the owner: "make the generator emit the view
and bridge lemma"). The reader now takes an invariant of `if ( !( c ) ) return false;` statements,
loops over neighbours, and a last `return c;`. A loop over neighbours must be exactly
`for ( T i = 1; i < count; i++ ) if ( !( a[i - 1] < a[i] ) ) return false;` (or `<=`), of an array
field of unsigned numbers and an unsigned count field, after `if ( !( count <= N ) ) return false;`
with N the array's length; any other loop in an invariant is still refused (item 45 (f)). It is
`Prooc.Sorted` in `Inv`, and the model has, for each such array, `view_a`, `length_view_a`,
`getElem_view_a`, and the bridge `sorted_a_iff`, each a line on `Prooc`'s lemmas (proved once there,
for any transitive order). `src/strong/line.h` is a domain now: `proofs: PASS`, Line's 9 statements
proved from its laws, and model and C++ agree on 2001 lines, the invariant among them (so `Sorted`
means what the C++ loop computes). The prover's tests pass, with four new refusals.

**Haiku, on `add` and `serve` given the view and bridge** (one run each, checked here):

| condition | closed | tokens | minutes | lines in file |
|---|---|---|---|---|
| D: hints 1–8 and 11–15 | 2 of 2 | 260k | 13.6 | 270 |
| E: hints 1–8 | 2 of 2 | 167k | 8.2 | 251 |
| by hand (`LineZ`) | 2 of 2 | | | 187 |

Both closed both, with loop lemmas of their own by induction. The collection hints did not help in
this one sample (E's run counts are low because it compiled scratch copies outside the checker:
tokens and minutes are the fair measure). What made collections tractable is the view and the
bridge, which the generator now gives, not the hints.
