# Experiment: a domain is its ABI and its claims

Branch `experiment-claims`, 2026-12-02. The question (the owner): does "a strong domain has proven
claims; a domain has claims to reason about" hold up, if a proof may use only the *claims* of the
domains it uses, never their insides? Tried here on the coffee machine, with a container whose
claim is sorted order.

```sh
sh tools/proofs.sh        # proofs: PASS (every domain, with the prover in tools/prover)
sh experiment/build.sh    # sealed: PASS (the same proofs, each part's insides sealed by Lean)
```

## What changed

- **Words.** A domain's C++ claims are `CLAIM( name ) { HOLDS( ... ); }` in `D.claims.cpp`; the
  Lean that shows what is owed is `D.proof.lean`, and that shows the claims `D.claims-proof.lean`.
  (The prover's own directories keep their old names; `tools/proofs.sh` maps them.)
- **Laws.** Each part's proof file ends in `namespace Laws`: what a user may know of it, over every
  value that keeps its invariant, said by what its methods give back and never by its fields.
  Credit 6, PodRack 4, WaterTank 4, Orders 5.
- **Machine from laws alone.** Its 20 owed statements (`Machine.proof.lean`, 226 lines, was 231)
  and its claim that a full machine sells exactly when the credit covers the price
  (`Machine.claims-proof.lean`) name no part's method body or invariant: only the laws.
- **Orders**, a container: tickets in a fixed array, served in order. Its invariant is the sorted
  claim; its laws state it by the observers (of any two places, the earlier holds the smaller
  ticket), and what `add` and `serve` do. `OrdersUser.lean` proves, from the laws alone, that the
  ticket served is less than every ticket left.

## The seal

Lean 4.36's module system enforces it, with no new trust: a model is a `module` whose definitions'
bodies are not exposed; a domain's own proof says `import all` of its model and sees inside; a user
imports the model and the laws, and Lean refuses `simp`, `unfold` or `rfl` into a body ("Expected a
definition with an exposed body"). So the one thing an audit must check is a line: only a domain's
own proof files `import all` its model. `build.sh` shows both sides: main's Machine proof, which
reached inside its parts, is refused by the seal 21 times; and the user's probe that unfolds
`serve` fails when sealed and succeeds when given `import all` (seen both ways).

Tried and not enough: `attribute [irreducible]` (an explicit `simp [f]` still unfolds), and
auditing the proof term (`simp` unfolds by definitional equality, which leaves no trace).

## Findings

1. **It holds up.** Every proof of the machine went through from the parts' laws, at about the same
   length. Reasoning about Machine needs its own model and 14 laws, not three other models.
2. **Laws are a full contract over the observers.** For small domains they restate the model
   through its getters: they hide the fields, not the behaviour. That is the ABI's meaning, and it
   is what a user proof needs; a law too weak shows up as a user proof that cannot close.
3. **A C++ CLAIM cannot yet state a law.** It speaks only of values made new (`Credit c;`), not
   of every value that keeps the invariant. Laws are written in Lean by hand here. The prover would
   need a `for ( Credit c : every<Credit>() )` read as "every value with the invariant", and to
   generate the law statements from it.
4. **A law can be wrong, and Lean says so.** The first serve law said `i + 1 < n`; at
   `i = 2^32 - 1` that wraps to 0 and the law is false. Restated as `i < n - 1`.
5. **The sorted claim is item 45 (f).** A loop in an invariant is refused, as is a loop in a
   constructor; written out over the 8 places it is read, and the two statements the automatic
   proof left (add keeps order; serve ends and keeps order) are case splits of a few lines. The
   sorted law over every pair, from neighbours, is 64 cases: `interval_cases` (Mathlib) or a
   `List.Sorted` lemma would make it a line.
6. **The generator's `Decidable (Inv me)` instance** cannot unfold `Inv` in a module; `build.sh`
   drops it (nothing here uses it). A generator for modules would mark it private or not emit it.
7. **The prover's "N PROVEs in M proofs" line counts words in the file**, so after the rename it
   read 0 while the claims were read and proved (`proofs.py` refuses a file with none); its count
   now takes both words.
8. **Lean refuses a file outside its root**, so a lab cannot live in the scratch directory; and
   `tools/proofs.sh` empties `build/proofs` each run: work kept there was lost twice. Everything is
   in `src/strong` and `experiment/` now.

## Not done

- The C++ side of laws (finding 3), and generating models as modules (finding 6), in the prover.
- Mathlib: a separate branch, to measure what a short list of hints saves.
