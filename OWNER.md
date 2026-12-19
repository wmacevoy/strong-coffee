# The owner proves its parts: a toy

*(2026-12-18, branch `owner-proves-parts`; strong-domains issue #8, item 3. Toy first: the shape, not
the savings. Nothing on `main` rests on it.)*

The next consumers hold the two ends of an exchange, and the state they share, in one class. Today
four things about such a program are **stated trust**, not proof: the ends are called in the order
the exchange allows; no end is copied; one pair of ends per key; and (the design accepted
2026-12-18) a payload reaches an end as a handle to a slot the owner holds, "the handle denotes the
bytes lent in this call", and the owner reads that slot only when a step says the datagram was taken
in this call, else wipes it. This toy asks whether a class that **owns** the ends, proved with the
ends as its **parts** (seen through their laws alone), turns each of the four into a property of the
owner that the prover proves, and where it cannot, what the prover would need.

## The toy

`owner/`, beside the coffee machine and apart from it:

| File | What it is |
| ---- | ---------- |
| `src/strong/owner/tx.h` | `Tx`, the sending end: made with a key; `act()` seals the next payload under nonce `sent()` (its `pre`: `sent() < LAST`, so it stops rather than wrap) |
| `src/strong/owner/rx.h` | `Rx`, the receiving end: `take( n )` takes a datagram whose nonce is not behind `expects()`, and says so only by `got()` moving |
| `src/strong/owner/link.h` | `Link`, the owner: the key, a `Tx` and an `Rx` as parts, the count of datagrams taken, and the slot (16 bytes) a payload lands in |
| `claims/Tx.claims.cpp`, `claims/Rx.claims.cpp` | the ends' claims, which the prover makes their laws: all `Link` may know of them |
| `claims/Link.claims.cpp` | the four trusts, said as claims of the owner |
| `proofs/` | the proofs: `TxProof`, `RxProof` (drafted whole), `LinkProof` and the three claims proofs (by hand, this session) |
| `red/` | five owners that break one trust each |
| `prove.sh`, `red.sh` | prove the toy; see each red owner not proved |

```sh
PROVER=/path/to/strong-domains/prover sh owner/prove.sh   # owner: PASS (about 35 s with Tx and Rx cached)
PROVER=/path/to/strong-domains/prover sh owner/red.sh     # owner red: PASS (5 not proved)
```

`PROVER` is strong-domains' `prover/` at `ee55bf4` (its main, 2026-12-18), not `tools/prover`, which
is 293 commits older and has neither the laws a part is seen through nor the exchange rules this is
set beside. LEAN and PYTHON as for `tools/proofs.sh`.

## What proved

Run here, 2026-12-18, at `ee55bf4`:

```
PROVED Tx: 8 statements          (drafted whole)        LAWS Tx: 20 laws over its ABI
PROVED Rx: 10 statements         (drafted whole)        LAWS Rx: 20 laws over its ABI
PROVED Link: 10 statements; model and C++ agree on 2016 lines, the invariant among them
PROVED Link, as claims/Link.claims.cpp says it: 9 HOLDS in 5 claims, every round of every loop
```

`Link` is proved over its parts' laws alone (`Tx.Laws Tx_S`, `Rx.Laws Rx_S`): what is proved holds of
every `Tx` and `Rx` that keep those laws, and never unfolds their code.

| Trust | As a property of the owner | Status | Red owner, and what it gets |
| ----- | -------------------------- | ------ | --------------------------- |
| The ends are called in the order the exchange allows | `Link`'s invariant, `tx.keyed() == key && tx.sent() <= taken`: a reply (`tx.act()`) only to a datagram `Rx` took, one each, kept by every method; claims `a_new_link_replies_nothing`, `one_reply_to_each_datagram_taken` | **proved** (the toy's order, written by the owner: see 2 below) | `out_of_order.h`, replies whether or not one was taken: run small false, `HOLDS( r == 0 )`; its proof does not hold |
| No end is copied | a part is never copied, assigned or handed on (the prover's reader); and each of `Tx`, `Rx` and `Link` deletes its copy constructor, so no code, proved or not, makes a copy by it | **refused**: a copy by the deleted constructor, naming it; an assignment only by a gap of the reader's subset (5, 6 below) | `copies_end.h` (`tx = Tx( key )`, a restart: nonce 1 again): refused by the reader ("unexposed expr"); `copies_end_local.h` (`Tx spare = tx`): refused, "call to deleted constructor of 'Tx'" |
| One pair of ends per key | within one owner: the key is the `Link`'s, both ends are made with it in its constructor, only its one `Tx` seals; claims `a_nonce_never_comes_twice` (two datagrams of any nonces, taken or not: the second reply is above the first, or none) and `two_replies_two_nonces` (1 and 2) | **proved within one owner**; across owners not sayable (5 below) | `two_pairs.h`, a second `Tx` under the same key, replying in turn: run small false, `HOLDS( t == 1 && a == 1 && c == 0 )` (one datagram, and two replies, both under nonce 1); its proof does not hold |
| The slot is read only when this call's datagram was taken, else wiped | claim `the_slot_is_read_only_when_taken_in_this_call`: after a datagram taken, a second of any nonce; refused, every byte of the slot reads 0 (nothing of either payload); taken, the slot is the payload lent in that call | **proved** | `credulous.h`, which leaves the payload on refusal: its own proof holds (the invariant does not speak of the slot), and run small finds the claim false, `HOLDS( took == 1 \|\| ... )` |

So three of the four trusts became owner properties, proved; the fourth (no copy) is refused, as
the parts rule says, though by the subset's gaps.

### Haiku as the measure

The six `Link` statements and the six claims proofs above (five `Link` claims, `Rx`'s
`it_takes_one_then_two`) were written by hand. So each was given again, 2026-12-19, to its own Haiku
agent: the draft's brief, the statement with `sorry -- LEFT`, the other statements as the draft
leaves them, none of the hand proofs or their shared lemmas (`made`, `delivered`, `delivered_taken`,
`replied`, `tx_run`, `rx_run`), 12 runs of `check.sh`, Lean capped at 2 GB. Every closed proof was
run again here: no error, and no `sorryAx` among its axioms.

| Statement | Haiku | Runs | Lemmas it added |
| --------- | ----- | ---- | --------------- |
| `Link` `new_safe` | closed | 1 | none |
| `Link` `new_inv` | closed | 1 | none |
| `Link` `deliver_safe` | closed | 3 | none |
| `Link` `deliver_inv` | **not closed** | 12 | none; the last run fails at `bv_omega` in the branch that adds 1 to `taken` |
| `Link` `reply_safe` | closed | 3 | none |
| `Link` `reply_inv` | closed | 6 | none |
| `Rx` `it_takes_one_then_two` | closed | 2 | none |
| `a_new_link_replies_nothing` | closed | 2 | none |
| `one_reply_to_each_datagram_taken` | closed | 4 | none |
| `two_replies_two_nonces` | closed | 2 | `deliver_value`, `reply_step` |
| `a_nonce_never_comes_twice` | closed | 9 | `deliver_ret` (0 or 1), `reply_step` |
| `the_slot_is_read_only_when_taken_in_this_call` | closed | 2 | `at_slot`, `deliver_shape` |

Eleven of twelve closed. The proofs are kept in `/var/tmp/owner-haiku`, outside this repository.

**The refactor signal, `deliver_inv`.** The invariant ties a value seen through a part's law
(`tx.sent()`) to the owner's own field (`taken`). `deliver` never touches `tx`. Yet its model runs
four binds through the parts (copy, `got`, `take`, `got`) to three exits. The proof must therefore
carry `tx`'s getters across every bind, and hold the guard `taken != LAST` until the `+ 1` at the
end. Haiku lost that guard after a `simp_all`. The hand proof is 40 lines of exactly this
bookkeeping. Two changes would make the statement short:

- In the prover, and recommended: a frame law at the owner, saying a method that assigns no
  field of part `P` leaves `P` as it was. The `tx` half of the invariant then holds by one rewrite,
  leaving `sent <= taken -> sent <= taken + 1` under the guard. This is item 4 below, at the
  owner's own method rather than a part's.
- In the code: keep the guard beside the increment, for example
  `if ( rx.got() != before && taken < LAST )`, so that no fact has to be carried from the early
  return to the end.

## What could not be said, and what the prover would need

Each was met here, run, and is a finding; none was worked round in the prover.

1. **An end of terms cannot be a part.** A `Link` over the prover's own sample ends (`Sender`,
   `Receiver`: `Strong::Term act( const Strong::Term& )`) is refused: "a Strong::Term handed to `act`,
   which is not one of term.h's functions". A part's methods are handed numbers alone. So the shape
   the consumers need, an owner of `Network.End`s (or of ends over `Strong::Frames`), cannot be proved
   today, and the toy's ends are of numbers. *Needs:* a part's step handed a term (`const
   Strong::Term&`), read as the end's step in the part's laws.
2. **The order is the owner's to write, not the exchange's.** With number ends there is no exchange
   model; "the order allowed" is the owner's invariant (`tx.sent() <= taken`), proved, but a person
   must read that it is the right order. *Needs:* an owner that says in `from/` which exchange it
   owns (`owns A_B`), and owes that every sequence of calls it makes on its parts is a step of that
   exchange's model (`Network.Reach`, or its order); then the order is checked against the
   exchange's text, not restated.
3. **A part's step can neither be lent the payload nor give back its verdict.** A window lent to a
   part's method is refused ("an argument that is not the parameter's own type (a part's method is
   handed numbers)"), and so is a changing part call whose result is kept ("a call on a part that is
   not to a public const method ... (one that changes the part is a statement of its own)"). So the
   toy's `Rx` never sees the payload (the owner keeps it, and reads its slot on the end's word), and
   the end's word is `got()` moving in this call (`before` read, `take`, `got()` read again). It works
   and is proved, but the handle of the accepted design (the end handed one opaque handle to the
   owner's slot, valid for this call) has no form here. *Needs:* a part's step lent a window (a
   borrow, as a domain's ABI already is), and a changing part call whose result is kept, as a claim
   already may (`bool now = lamp.toggle();`).
4. **No law for what a step with a branch leaves alone.** `Rx.take` has an `if`, so its laws say
   nothing of `keyed()` after it (`after_M_G` is made only of a method that is assignments alone), and
   the claims language has no "the value before" to say it. So `Link`'s invariant says the `Tx` holds
   its key, and cannot say the `Rx` does. *Needs:* a frame law, `M` leaves `G` as it was, for each
   getter `G` whose fields `M`'s tree assigns nowhere, branch or not.
5. **One pair per key, across owners, is not sayable.** Two `Link( 7 )` seal the same nonces under
   the same key; the key is a number handed to a constructor, and nothing says a key is made once.
   A copy of a `Link` is refused by its deleted copy constructor (the reader accepts `= delete` there),
   but not an assignment, `a = b`: the reader refuses `Link& operator=( const Link& ) = delete;` ("an
   operator"), and the exchange lint (`EXCHANGE_ENDS`) refuses copies only of exchange ends and what
   holds them. *Needs:* a deleted assignment read as the deleted copy constructor is (or the lint's
   rule extended to an owner of parts), and the key a part that is made once (from a source the K4
   names), so that one key, one owner is by construction; until then this stays the stated trust it is
   (FINDINGS 58).
6. **The copy of a part is refused by gaps, not by its rule.** `tx = Tx( key )` is refused as
   "unexposed expr (not in the spike's subset ...)", and `Tx spare = tx` (before `Tx`'s copy
   constructor was deleted) as "the type 'const Tx' is not one the model knows exactly". The rule (README, *A part*: "never copied, assigned or handed
   on") has no refusal of its own words; a widening of the subset could let one through silently.
   *Needs:* a refusal that names the rule, held by red cases like these two.
7. **Two faults of the prover met on the way** (each a bug, not a design question):
   - a claim over every value of a class with parts, `for ( Link l : all<Link>() )`, writes
     `(l'1 : Link)` without its type parameters in `gen/LinkClaimsOwed.lean`, which does not compile
     ("type expected"); so the toy's claims are of runs from a new `Link` (any nonces, any payload),
     not of every state, which is what was meant;
   - a loop over `i` after a changing call (`took = l.deliver( ... ); for ( i ... ) HOLDS( took == 1
     || l.at( i ) == 0 )`) was written with `took'5`, bound only in the statement of the loop around
     it, unbound in its own; written instead with sixteen `l.at( k )`, by literal index.
8. **Hygiene**: `draft.py` left ten Lean runs of `LinkProof`'s statements going about 13 minutes
   after the draft had ended (killed by hand), so its 30 s a statement does not bound a stuck
   `grind`; and `subarray.h` ends with `#undef pre`, so a header with `pre` included after it, in a
   claims file compiled with `-Dpre(condition)=`, does not compile (`link.h` includes the ends first).

In order of what the consumers need: 1 and 3 (the real ends as parts), then 2 (the order checked),
then 5 (one key, one owner), then 4, 6 and 7.

## What it rests on

As every proof of strong-coffee's (STAGE.md, "What it rests on"), and: the parts' laws are made from
their claims and code by the prover and proved of their models (`LAWS`); `Link` is proved of every
implementation that keeps them. Not proved: that the toy's order is the order a real exchange allows
(2); one key, one owner across owners (5); that nothing outside assigns one `Link` over another (5).

Drafted by Claude Opus 5.5.
