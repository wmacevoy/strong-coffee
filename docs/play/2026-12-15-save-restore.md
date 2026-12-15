# Play: moving a running Machine (save and restore), 2026-12-15

*Play, not a task: no done sentence. Branch `play-save-restore`.*

## What was tried

The "journeyman" idea: a coffee Machine mid-use saves its state, moves, and goes on. The guess
under test: restore must be the strong type's constructor, refusing any save past an invariant; so
a save format is a codec ("reads back what was written" plus "refuses garbage"), and moving a
strong domain is sending it to yourself as a datagram.

- **The save** is what the Machine already says through its boundary: `getBalance`, `podsIn(0..3)`,
  `getLevel`, and one new read, `getChange`. Nothing new had to be said to save it.
- **The restore** is a method, `Machine::restore( balance, p0, p1, p2, p3, level, owed )`, and on
  each part one restore through its own boundary (`Credit::restore`, `PodRack::restore`,
  `WaterTank::restore`), never their insides. Each part also got a const `fits( ... )`: whether a
  saved value keeps its rule, asked without changing anything. The Machine asks every part
  `fits` and its own rule (the credit and the change at most 10.00) first, and only then restores.
- **Claims** (`Machine.claims.cpp`): a save that keeps every rule is read back; a forged save
  (balance over 10.00, 11 pods, 2500 ml) handed to a machine with a coin in is refused and the
  machine is as it was; a save owing 12.00 in all is refused and changes nothing.
- **Laws** (`Machine.proof.lean`, `namespace Laws`): `round_trip`, the save of any machine that
  keeps its rules, handed to any machine that keeps its rules, is taken and read back; `refused`,
  a restore that answers 0 changes nothing. The parts got laws `fits`, `fits_is`, `restore`,
  `fits_saved` (every saved value fits).
- That a restored machine keeps every invariant needed no claim: the prover owes it of any method
  (`restore_inv`).

## What happened

- `proofs: PASS`, `sealed: PASS` (Machine's owed, claims and laws proved through its parts' laws
  alone, bodies sealed), `make test` and `make safe` pass.
- The draft closed every statement each part owed, and all four new laws per part, with no
  agent. For Machine it also closed all 24 owed statements, but only by unfolding the parts, which
  sealing refuses. So the nine statements that cross a boundary (restore_safe, restore_inv,
  getChange_safe and _same, `round_trip`, `refused`, and the three claims) each went to one Haiku
  agent. All nine came back proved, and none said a law was missing. `refused` needed no law at
  all: a refusal returns before anything is touched, whatever the parts are.
- The claim vocabulary has no arithmetic (`owed <= 1000 - balance` is refused, "a number this
  does not read"). So the Machine's own rule is claimed with the balance fixed at 5.00, and the
  forgery claims vary only one slot to keep the small run small. The laws in Lean cover all seven
  numbers.
- Red, run at small bounds: two other `Machine::restore`s, one that trusts its save and one that
  restores each part in turn. Each is false at `a_forged_save_is_refused_and_changes_nothing`
  (line 67). Neither was taken to Lean.

## What it says about the guess

Half right, and the wrong half is the interesting one.

- *Right:* restore is a constructor that refuses. Each part's `restore` keeps its own rule alone,
  and the prover owes `restore_inv` of it with no claim written: a restore that trusted its save
  would be refused by the same proof that refuses an `insert` that trusts its coin. Nothing new
  was needed to say "a restored machine keeps every invariant".
- *Wrong:* "refuses garbage" is not where the danger was. The red case `trusts` (the Machine
  restores without asking) still could not put 2500 ml in the tank: the tank, being strong,
  refused it. What broke was **all or nothing**. The tank refused, but the credit had already taken
  the forged balance, so the machine came out half-moved. The second red case, `inturn` (each
  part restored in turn, stopping at the first refusal), shows the same thing with no trust at
  all. A strong part cannot be lied to. A whole made of strong parts can still be left torn, and
  the cure is `fits`: ask every part, then change any. (Both red cases are false when the claims
  are run at small bounds, `a_forged_save_is_refused_and_changes_nothing`, line 67.)
- So a save format is two things, not one. One is a **codec** (bytes to numbers and back, which
  Head already shows; for Head every eight bytes are some count, so it has no garbage at all).
  The other is the **constructor** (numbers to a state, refusing whatever breaks an invariant).
  The lie (2500 ml) is well-formed bytes. Only the constructor can catch it, and only if it is
  atomic.

## The exchange draft and `Codec.Is`

No, not unchanged. Read, not run (strong-domains `origin/main` at bc1e3f4, `prover/Network.lean`,
`prover/README.md`):

- `draft.py --exchange A_B` drafts the claims of two *ends*: classes with a constructor of no
  arguments, `Term receive( const Term& )` and `act( const Term& )`. Machine is neither. Sending
  it to yourself would need a wrapper end whose `receive` reads a save out of a term and calls
  `restore`, and terms carry `pub n` numbers, so seven numbers would be a nest of `pair`s.
- `Network.Codec` reads a head as `Option Nat`, and its `back` is total (`decode (encode n) = some n`
  for every n). It has no invariant: no "the n's that are states". `Codec.Is.garbage` (a head that
  is no number changes nothing and sends nothing) is the right *shape* for refusal. But it fires
  only on a head that does not parse, never on a parsed lie like 2500 ml.
- What is missing, then: a codec indexed by an invariant. `decode : bytes → Option S` with
  `decode b = some s → Inv s` (refuses past the invariant) and `Inv s → decode (encode s) = some s`
  (the round trip, only over states that keep it), plus the garbage clause for every `none`.
  Here that is `Machine.Laws.round_trip` and `refused` with the save's getters as `encode` and
  `restore` as `decode`. The exchange's `Reach` already gives the network the forger's power (any
  head on any body it knows), so once that codec exists, `Codec.reach`'s argument should carry
  over. That is a guess, not checked.

## One idea it gave

**`fits` is the invariant asked of a candidate.** In every part it came out as `invariant()` with
the field replaced by the argument (`b <= 1000`, `ml <= 2000`, each count `<= 10`), written a third
time beside `invariant()` and `restore`'s own test. The prover could generate it: given
`invariant()`, owe (or write) `fits(x) == Inv{field := x}` and a restore that is "if fits, set". Then
every strong domain would get a save and restore that are right by construction, and a whole
would get its all-or-nothing restore by asking each part's `fits` before calling any `restore`.
That is the two-phase commit inside one process, and the prover could check its order (no
`restore` of a part before every `fits` of every part).
