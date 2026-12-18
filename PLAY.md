# Play: a migration as a strong domain

Branch `play/migration`, 2026-12-18, about 75 agent minutes. Play: no done sentence; not for main.

## What I tried

Expand / contract, the classic safe schema migration, as one small domain: `Menu`
(`src/strong/menu.h`), two drinks' prices. v1 keeps cents; v2 keeps mills (tenths of a cent).
The phase is a field: 0 v1 only, 1 expanded (both columns written, the new one backfilled one
drink at a time by `fill`), 2 switched (v2 reads mills; only once every price is filled), 3
contracted (cents dropped). Every step has its undo: `unexpand`, `unswitchReads`, `uncontract`.
The v1 code and the v2 code are separate methods (`readOld`/`writeOld`, `readNew`/`writeNew`),
so "old code running beside new" is in the ABI.

The safety of the whole migration is the invariant: while there are cents, a filled price in
mills is exactly ten times its cents; from the switch on, every price is filled.

## What proved

`sh tools/proofs.sh` (all six domains): `proofs: PASS`, under a 2 GB cap.

- **What is owed** (26 statements: every method safe, every method keeps the invariant).
  `draft.py` closed 24; I proved `writeOld_inv` and `writeNew_inv` by hand (drink as 0 or 1,
  each `if` in turn, and two facts of `/ 10` and `% 10` proved over `Nat`).
- **Laws, of every state that keeps the invariant** (`Menu.proof.lean`, namespace `Laws`):
  - `readers_agree`: a v1 reader and a v2 reader read every price the same (x = y * 10) while
    there are cents;
  - `expand_undone`, `switch_undone`, `contract_undone`: each step, undone, gives back exactly
    the state before it;
  - `fill_twice`: a backfill done twice is the backfill done once (idempotent, SE1/D4).
- **What does not hold**, each shown by one state:
  - `unexpand_redone_is_not_the_same`: undo then redo of expand is not the state before (the
    filled mills are lost), though no reader can tell;
  - `the_door_closes_at_a_price_cents_cannot_hold`: after the contract, one write of 5 mills by
    the v2 code and `uncontract` refuses.
- **A CLAIM** (`Menu.claims.cpp`): a new menu walked through the whole migration; after it the v1
  reader reads nothing and a v2 write of any price up to $1000 reads back as written.

## What surprised me

1. **The one-way door is not the contract.** `contract_undone` proves the contract reversible:
   the cents come back from the mills, because ×10 is injective and cannot wrap under $1000. The
   door closes at the first value the old schema cannot hold (an odd mill). Real migrations treat
   "drop the column" as the point of no return; the proof says the point is "the first write the
   old reader could not represent", which no runbook I know watches for.
2. **Exact undo is the wrong claim for expand.** unexpand then expand loses data, yet the readers
   cannot tell. The right equality for a migration is what readers see, not the state.
3. **`uint8_t` fields cost the automation.** With `phase` and `filled` as `uint8_t`, `draft.py`
   left 10 of 26; as `uint32_t`, 2. A `uint8_t` compared with an `int` literal is promoted, so the
   model compares signed 32-bit values of a widened byte (`BitVec.sle (x.setWidth 32) 3#32`), and
   the drafted tactics do not see through it. A refactor signal for the prover, not for the code.
4. **The claim the migration is for cannot be a CLAIM.** `HOLDS( menu.readNew( 0 ) ==
   menu.readOld( 0 ) * 10 )` is refused: a HOLDS reads no arithmetic yet. So the central claim
   lives as a Lean law, which a programmer who reads only C++ would not see.

## What it suggests for proving real migrations

- **The invariant is the migration's safety.** "Old and new readers agree" is not a test run at
  each step; it is the domain's invariant, and the prover owes that every method (every write by
  either version of the code, every step and undo) keeps it. That is the whole of expand/contract
  in one sentence a machine checks.
- **Name the transform's inverse, and its domain.** Reversibility came down to `mills / 10 =
  cents` where `mills = cents * 10` and cents ≤ 100000. A real migration (a split column, a type
  widened, a unit changed) could be proved reversible the same way, and the bound that makes it so
  becomes a check the v2 writer must make while the old column exists.
- **What the prover would need:**
  - arithmetic in a HOLDS (at least a constant multiple), so the agreement is a CLAIM in C++;
  - CLAIMs over every state that keeps the invariant, not only one made new: every law here is
    of that kind, and they are only in Lean;
  - "equal as readers see it" as a statement the prover owes (an observational equality, from
    the const methods), for undo laws like unexpand's;
  - two versions of a class at once (v1's `Menu` and v2's), rather than one class with both
    readers in it: the real case is two binaries over one store. That is the larger step, and
    where a `Storage` domain between them would earn its name.

Not done: more than two records (a loop over N would need loop invariants for `fill`), a real
store, and any change to the prover.
