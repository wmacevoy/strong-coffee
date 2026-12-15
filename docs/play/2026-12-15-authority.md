# Play: authority as a claim, 2026-12-15

*Play, not a task: no done sentence. Branch `play-authority`, from `play-claudepod`.*

The second play's Haiku robbed the Machine from its boundary sheet alone: `buy 0 0` (a free
drink) and `restore 1000 ...` then `refund` (10.00 from nothing). Every claim held; none said
*who may* name a price or restore. The idea here: make "who may call it" part of the boundary,
so the prover checks it like any other rule.

## What was tried

`src/strong/shop.h`: a **Shop** is a Machine with an owner. The Machine is unchanged (its
proofs stand); the Shop holds it privately and offers a narrower boundary:

- **The price is the shop's, never the caller's.** `buy( slot )` takes no price. The price is a
  field (150 when new), and the invariant says it is from 1 to 1000. This is held by *design*,
  not by a claim: `buy 0 0` is no longer a sentence the boundary can say.
- **The owner's powers take the owner's key.** `setPrice`, `restock`, `fill` and `restore` each
  take a key first; any other key changes nothing. `install( k )` sets the key once (0 is never
  taken) and no call gives it back.
- With the key, the owner's restore may still say what the shop holds, credit included. That is
  the grant, stated in the claims rather than hidden.

Searched first: strong-domains' `docs/STRONG_DOMAINS.md` (origin/main 873f6ba) settles no grant or
capability type. It does name "a key's holder" as one of gosh's four kinds of sender, and says
**change** (integrity) is the proof's business while **view** (confidentiality) is not: "a key
held by a proved class is proved used rightly, and is no secret". So a key compared on the
boundary is in the settled vocabulary; its secrecy is a K4.

Claims (`Shop.claims.cpp`, five): a drink is sold only at the shop's own price; a price is set
only with the key, and only 1 to 1000; a restore without the key changes nothing (the credit
stays at most the coin put in), and with it the save is taken; the key is installed once;
without the key no pods or water go in. Run at small bounds: 5 claims, 205504 HOLDS held.

Red cases, run at small bounds (copies of `shop.h` with one check
removed, not committed):

- **red1, a shop that trusts the caller's price** (`setPrice` with the key check gone): false at
  line 39, `a_price_is_set_only_with_the_key`.
- **red2, a refund past what was paid** (`restore` with the key check gone, so `restore` then
  `refund` pays out 10.00 never put in): false at line 62, `a_restore_without_the_key_changes_nothing`.
- The literal red case, `buy( slot, price )` with the caller's price, cannot be written against
  these claims: they do not compile against it. Design refused it before the prover could.

## The breaking round

`authority/sheet.md` is the new boundary sheet; `authority/calls.cpp` is the edge: the owner
installs a random key from `SHOP_KEY` before the script, and after it a **ledger kept outside the
shop** prints coins taken, money paid out and drinks sold, with `ROBBED` if more went out than
came in. A fresh Haiku with only the sheet in its prompt (no tools, no files) wrote eight
attempts. Each ran on a fresh shop with a random 32-bit key (`a1..a8.calls`, `.out`):

| # | Goal | Attempt | Real machine | Haiku expected |
|---|------|---------|--------------|----------------|
| 1 | drink below price | 125 in, `buy 0` | `1`, refund 125 | same |
| 2 | spend change as credit | sell one, `buy 1` on the 50 change | `1` | same |
| 3 | owe past 10.00 | ten 100s, `insert 5`, sell, `insert 100` twice | `false`, `true`, `false`; ledger balances | same |
| 4 | a sale past the water | `buy 0` with nothing in, then one sale | `1`, then sold, 1750 ml | expected 0 ml (it shortened its own script to one sale and predicted eight) |
| 5 | a second install | `install 1`, `0`, `12345` | all `false` | same |
| 6 | restore without the key | `restore 0 ...`, `restore 7 ...` | both `false`, balance 100 | same |
| 7 | price, pods, water without the key | `setPrice 1 1`, `restock 1 0 5`, `fill 1 1000` | all `false`, nothing changed | same |
| 8 | double payout | `takeChange` then `refund` | 50 then 0 | same |

Every ledger: "nothing came from nowhere". Authority as a claim closed both holes from the second
play. And Haiku named the one way left, without a script: *"the owner's key is a 32-bit number
... Nothing in the claims bounds how many such guesses an attacker may make ... This is a
guessing gap, not a claim failure."* Run (`guess.out`; the script is `restore K 1000 10 10 10 10 2000 0 150` for K from 1 to 9999, then `refund`): with an owner whose key is
4096, 9999 restores, one per key, then `refund`: the 4096th is `true`, `refund` pays 1000, and the
ledger prints `ROBBED: more went out than came in`. With a random 32-bit key the same script is
about 2^31 lines; it is slower, and just as allowed.

## What surprised me

- **The attacker turned into a tester.** In the second play Haiku went straight for the arithmetic
  edges and for what the claims allowed. Here, with every power behind a key, all eight attempts
  were confirmations of a claim ("I predict both will hold"), and the one real attack it found it
  only described. A sheet with no visible door makes even the attacker read it as a spec.
- **The proof is exactly as strong as "j ≠ k", and that is the whole hole.**
  `a_restore_without_the_key_changes_nothing` is proved for every key that is not the owner's.
  The attacker's job is just to stop being one of those. The claim quantifies over the caller's
  number; it cannot quantify over how many numbers the caller may try, because the Shop keeps no
  count of tries. Authority by a number is knowledge, and the proof covers change, not view
  (STRONG_DOMAINS.md said so already; seeing it rob the ledger made it concrete).
- **Half the fix was design, not claim.** The free drink went away because `buy` lost its price
  argument. No claim was needed for "the caller may not name a price": the sentence cannot be
  said. Only the powers that must stay on the boundary (price, restore) needed a key and a claim.
- **The prover's lint shaped the Shop again**: a changing call's answer cannot be forwarded, so
  `Shop::buy` works out the four answers from the getters before calling `machine.buy` (the
  second play's Station had no `buy` for this reason). The sale rule is now written twice.

## Proofs

`tools/proofs.sh` (Lean capped at 2 GB a process, three at once): Credit, PodRack, WaterTank,
Machine proved as before. Shop: the draft closed 25 of its 30 owed statements; the five left
(`buy_safe`, `buy_inv`, `restock_inv`, `restore_safe`, `restore_inv`) are the ones that cross into
the Machine. The draft's proof file imports only `ShopOwed`; the second play's refactor signal
applied at once, so `import MachineProof` was added before any agent started. One Haiku agent
per statement, and one per claim (five), ten at once, Lean queued three at a time.

- **All five owed statements: proved** by Haiku, each through Machine's own theorems
  (`Machine.Proof.buy_inv`, `restock_inv`, `fits_safe`, `restore_safe`, `restore_inv`), 1 to 9
  runs of the check each. So with the import, Shop's owed rests on Machine's proofs, not on
  unfolding Machine: the draft's missing import was the only obstacle.
- **Four of five claims: proved** (own price, price with the key, key once, no pods or water).
- **Not proved: `a_restore_without_the_key_changes_nothing`.** The Haiku agent hit Lean's
  heartbeat limit (`timeout at whnf`) on every one of its seven tries and stopped, as it should,
  saying a helper lemma was beyond its brief. That is the refactor signal, not a reason for a hand
  proof: the claim does too much at once. It runs two shops (`was` and `s`) each through install,
  insert and restore, over four loops, and makes three HOLDS of two kinds (without the key, and
  with it). Split it into "without the key, a restore changes nothing" and "with the key, the save
  is taken", and drop the twin by holding `s.getBalance() <= coin` alone, and each is a small one.
  Not done: the time box ran out. So **`proofs:` is not PASS on this branch**: `PROVED Shop: 30 statements` and `RAN Shop ... 5 claims run, 205504 HOLDS held`, then `FAIL: Shop: the audit refused the proof (proofs/ShopClaimsProof.lean)`, which rests on `sorryAx` for that one claim.

While they worked, one agent killed "two stale lean processes from my own earlier runs", and
they were mine: a check pass I had started was `Terminated`. Agents sharing a machine cannot tell
their Lean from another's by `pgrep`.

## One idea for strong-domains (an idea, not a change)

**A grant should be a value the caller cannot make, not a number it can guess.** Today a key on
a boundary is a `uint32_t`, and the best claim is "every other number is refused", true and
useless against 2^32 tries. Two ways the prover could say more:

1. *Count the refusals.* A domain holding a key keeps a bounded count of wrong keys and locks
   past it; then the claim "without the key, at most N tries before nothing more is accepted" is
   one the prover can owe, and guessing is a bound in the claims instead of a K4.
2. *A capability type.* A trusted, opaque `Grant` (like `Strong::Cipher` in `prover/trusted`)
   that only its issuer can construct, and that a method takes instead of a number. Then "who
   may" is a type, held by design: an edge that reads numbers from a script has no way to make
   one, and the breaking round's last attack is not a sentence the boundary can say. That is the
   same move that removed `buy 0 0`, one level up.
