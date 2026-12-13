# Stage 7: claims

In `6-parts` the machine was proved, but its proof read inside its parts. It unfolded
`Credit.pay`, `PodRack.take` and `WaterTank.draw`, line by line. If a part changes how it keeps
its state, the machine's proof breaks, even though nothing the machine relies on has changed.

Here each domain is used only through its **interface**: its vocabulary, its ABI and its claims.

```sh
make test                  # PASS: the machine says what it said on 6-parts
sh tools/proofs.sh         # proofs: PASS (every domain)
sh tools/sealed.sh         # sealed: PASS (the same proofs, each domain's inside sealed by Lean)
```

## A domain is its vocabulary, its ABI and its claims

That is a **Claim-Boundary Domain**, "domain" for short.

- **The vocabulary** is the few words the claims use, each with one meaning: *balance*, *price*, *change*.
- **The ABI**, its boundary, is what the C++ declares: each public method, what it takes and what it gives back.
  What it takes is a value, or a borrow (`const T&`, `T&`) lent for that one call and kept by no one
  after it (`3-domains`); here every call takes and gives numbers, as the machine has its parts.
- **The claims** say what holds. They speak only through the ABI, never of a field:
  - the **invariant**, true of every value between calls (`invariant()`);
  - a **law**, between methods, over every value that keeps the invariant. For example: after
    `pay( p )`, `getBalance` gives 0 if `p` was at most the balance (the rest goes back as
    change), and the balance as it was if not.

Each domain's proof file ends in `namespace Laws`: Credit has 6, PodRack 4, WaterTank 4 and Line
8. Each law is proved there, from the domain's own model. A user may rest on the laws and on
nothing else.

**Strong means the claims are proved.** A domain whose claims are not proved can still be used.
Its claims are then assumptions (K4s) of whoever uses it, written down, and the user is strong
given them. A user's proof reads the same either way.

## Machine, from laws alone

Machine's proof (`Machine.proof.lean`, 226 lines; it was 231) names no part's method body and no
part's invariant, only their laws. That covers all 20 of the statements it owes, and its claim
that a full machine sells exactly when the credit covers the price (`Machine.claims-proof.lean`).
Reasoning about Machine now needs its own model and 14 laws, not three other models.

## The seal: Lean refuses to look inside

`tools/sealed.sh` builds every proof again as a Lean `module`:
- a model's bodies are not exposed;
- only a domain's own proof says `import all` of its model;
- a user imports the model and the laws.

Then Lean itself refuses `simp`, `unfold` or `rfl` into a used body: "Expected a definition with
an exposed body". So an audit has one line to check: who says `import all`.

The script shows the seal working both ways:
- Every proof checks sealed, Machine's among them.
- `6-parts`' Machine proof, which reached inside its parts, is refused 21 times.
- A user of Line proves from Line's laws that the ticket served is the least of the line
  (`src/strong/LineUser.lean`). Its probe that unfolds `serve` fails sealed, and succeeds
  with `import all`.

`attribute [irreducible]` is not enough: an explicit `simp [f]` still unfolds it.

## A collection: Line, and its view

`Line` (`src/strong/line.h`) is a line of tickets, served in order, held in a fixed array of 64.
Its invariant is a loop:

```cpp
if ( !( count <= MOST ) ) return false;
for ( uint32_t i = 1; i < count; i++ )
  if ( !( ticket[i - 1] < ticket[i] ) ) return false;
return true;
```

A proof at 64 places cannot split on the count, so the prover gives two things from this loop:
- **The view**, `view_ticket`: what the line holds, in order, as a `List`.
- **The bridge**, `sorted_ticket_iff`: the loop's "each ticket is less than the next" is exactly
  the list being `Pairwise (· < ·)`. It is proved once, in `Prooc.lean`, for any order that is
  transitive.

Line's laws are then said of the list:
- `add`: the view is the old one with `t` at its end, or is unchanged.
- `serve`: from `x :: rest`, it gives `x` and leaves `rest`.
- `sorted`: the view is `Pairwise (· < ·)`.

After that the proofs use the lemmas of `List`, and 64 places cost what 8 would. Serve's loop is
one lemma, by induction on the rounds left.

The prover reads exactly this shape of loop, and only after the guard that the count fits the
array. It refuses any other loop in an invariant.

## What a law cannot yet be

In the C++ a claim is `CLAIM( name ) { HOLDS( ... ); }`: it says what holds, and the Lean proves it.
It speaks only of values the claim makes (`Credit c;`), not of every value that keeps the invariant. So the laws are
written in Lean, by hand. To write them in C++, the prover would need two things:
- to read `for ( Credit c : every<Credit>() )` as "every value with the invariant";
- to generate the laws' statements from it.

A law can be wrong, and Lean says so. A first serve law said `i + 1 < n`. At `i = 2^32 - 1` that
wraps to 0, and the law is false. It was restated as `i < n - 1`.

## Words

| File | What it holds |
| ---- | ------------- |
| `D.claims.cpp` | the domain's C++ claims, with `CLAIM`/`HOLDS` |
| `D.proof.lean` | the Lean that proves what is owed, and the laws |
| `D.claims-proof.lean` | the Lean that proves the claims |

The prover's directories are the same: `proofs/` for the Lean and `claims/` for the C++. `tools/proofs.sh`
only copies each file where the prover looks.

## What it rests on

The same as `6-parts`, and one thing more: Lean's module system, which keeps a body sealed. That
adds no new trust: it is the same Lean that checks the proofs.

What is **not** proved: that the edge prints the right words, and that it hands `buy` the right
price for a slot. Those are tested.

`tools/prover` is a copy of the prover of the project `strong-domains` (formerly
strong-domain-driven-design), from its branch `batch-borrow` at 88f264a (its main at 0a97369, and
the ABI's borrow read), which has the collections (its item 45 (f)), reads REQUIREMENTS_v5's rule,
and makes its prelude and audit once. So since 2026-12-07 no
stage has `_checked`: each domain has one ABI, which every caller uses, and each entry says what it
may throw. Here that is `noexcept` everywhere: a refused coin or a drink that cannot be made is an
answer, not a throw.
