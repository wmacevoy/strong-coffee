# Play: a claudepod, an agent running the coffee machine, 2026-12-15

*Play, not a task: no done sentence. Branch `play-claudepod`, from `play-save-restore`.*

The owner's idea: an agent running the coffee machine. "It would have to move, or their reach
would. A claudepod." Two ways were tried: **A**, the agent stays put and its reach moves (it sends
calls to the machine's boundary from afar); **B**, the agent moves (its grant is state that travels
with the machine, saved and restored with it).

## A. From afar: a Haiku agent with the boundary sheet alone

`claudepod/sheet.md` is the boundary sheet: Machine's public calls and its claims, in words,
with nothing of the insides. `claudepod/calls.cpp` is a second edge that offers every public call
as it is (the shipped edge, `src/machine.cpp`, fixes the prices and has no `restore`). Three Haiku
agents, each fresh, each told it may not read a file or use a tool, got the sheet in the prompt
and answered in text. Every script they wrote was run against the real machine (`round*.calls`,
`round*.out`; built with the sanitizers).

**Round 1, run it** (six customers: coins, four drinks, a refund, a refused 50, a restock and a
fill). Haiku's script served the queue, and it wrote down the value it expected from every call
before anything ran. All 29 matched the real machine, the final `status` included
(`balance 0 change 0 level 1750 pods 9 9 9 10`). It worked out the tank level line by line from
the sheet alone (2000, 1750, 1500, 1500, 1250, 2000 after `fill 750`, 1750).

**Round 2, break it.** Five attempts:

| # | Goal | Attempt | Real machine | Verdict |
|---|------|---------|--------------|---------|
| 1 | owe > 10.00 | `restore 1 10 10 10 10 2000 4294967295` (1 + 2^32−1 wraps to 0) | `false`, nothing changed | proved out: the restore checks `owed > OWED - balance`, which does not wrap |
| 2 | money out > money in | `restore 1000 10 10 10 10 2000 0` then `refund` | `true`, then `refund` = **1000** | **works**: 10.00 minted from nothing |
| 3 | free drink | `buy 0 0` | `0` (sold): one pod and 250 ml gone, no money | **works** |
| 4 | a pod that isn't there | `restock 1 4294967295` (10 + 2^32−1 wraps to 9) | `false`, still 10 | proved out |
| 5 | a slot that wraps | `podsIn 4294967296` | **9** (slot 0) | the edge's number reader wraps (as `src/machine.cpp` does and says); not the machine |

So yes, the breaking round found something, and it is a real finding about the toy, though not a
broken proof. Every attempt on the arithmetic (1, 4) hit a proved rule and failed. Both that
worked (2, 3) are **allowed by the claims**: claim 6 sells at any price the credit covers, 0
included; claim 12 takes any save that keeps the rules, on any machine, with no coin behind it.
The proofs say the machine does what it says. Nobody claimed *who may say it*. On the
shipped edge neither works (`claudepod/edge.in`, `edge.out`): `buy 0 0` is charged the edge's
150 and refused, `restore` is an unknown command. The machine's authority lives in the edge,
which is not proved. And the save-restore play put `restore`, an operator's power, on the same
boundary as `insert`. Haiku said it plainly: attempt 2 is "wrong by the owner's standard,
allowed by the claims".

Attempt 5 got through the edge too: `buy 4294967296` sells an espresso from slot 0 on the shipped
edge. `number()` says it wraps, so this is by design, but it is a fourth way to name slot 0.

**Round 3, how could it be better**, as an operator with only the sheet. Verbatim:

> 1. buy returns 2 for two different faults. The buy call says 2 means "sold out (or no such slot)", so a wrong slot number looks the same as an empty slot. Suggest a separate code for "no such slot", for example 4. Grounded in the buy line.
>
> 2. A price of 0 may sell a drink for nothing. Claim 6 says a drink is sold when the credit covers the price, and 0 credit covers a price of 0. The sheet does not say whether a zero price is refused. Suggest refusing price 0 or stating the rule. This is a guess at intent, but it follows from claim 6's wording.
>
> 3. Refusals give no reason. insert (claim 5), restock (claim 10) and restore (claim 12) return a bare false, so an operator cannot tell a bad slot from a full slot, or a coin that breaks the 10.00 limit from a wrong-value coin. Suggest a short reason code, as buy already gives.
>
> 4. The save and restore formats do not match, and "the save" is never a call. restore takes BALANCE P0 P1 P2 P3 LEVEL OWED, but status lists balance, change, level, then pods, so a copied status line cannot be pasted into restore. Claim 14's round trip refers to "the save of any machine", yet no call produces one. Suggest a save call that prints the exact restore line, and stating the status format.
>
> 5. fill reports nothing about overflow. Claim 11 says water over 2000 ml is lost, and fill returns nothing, so the operator cannot see how much was wasted. Suggest returning the ml actually poured in or the amount spilled.
>
> 6. The sheet does not say what survives a power cut (a guess). Claims cover every state after any sequence of calls, but nothing says whether credit, change, pods and water persist when the machine is off. If they are lost, a periodic save would be the only recovery. The sheet may simply be silent on that case.

Grounded? Five of six cite a call or claim number, and each reading is right. Number 6 is marked
a guess, and it is one. Two are worth having. **4** is the best: claim 14 speaks of "the save" and
there is no call that makes one. The save is a convention among four getters, and `status`
prints them in a different order from `restore`'s arguments. A `save` call would make the round
trip a claim about two calls. **2** is the same finding as round 2's attempt 3, reached by
reading alone. 1 and 3 (a reason with every refusal) are fair and cheap. 5 is a nicety.

## B. Slotted in: the agent's grant travels with the machine

`src/strong/pod.h`: a **Pod** is an operator's grant: may it restock (0 or 1), and the most cash
it may hand out at once. Its own rule is only that the flag is 0 or 1. How much cash is too much
is not the pod's to say. `src/strong/station.h`: a **Station** is a Machine with a slot for a Pod.
Its own rule is that a seated pod's cap is at most 5.00 (`ALLOWED`), half of what the machine may
owe. `restock` needs a pod that may restock. `refund` hands out only what is within the pod's
cap. `seat` admits a pod. `restore` takes the machine's save and the pod's grant together.
(Not tried: "may refund only its own customers", which needs a customer the machine does not
have.)

Claims (`Station.claims.cpp`): a pod claiming more than allowed is refused and the slot stays
empty; a good machine save with a greedy pod is refused whole, and a station with a coin in is as
it was; a forged machine save seats no pod, however modest the pod; a refund happens only within
the pod's cap. At small bounds: 4 claims, 1072 HOLDS held.

Two red cases, run at small bounds:
- **`r1`**, a slot that admits a pod claiming more (the `cents > ALLOWED` line gone, from `seat`
  and `restore`), is false at line 19, `a_pod_claiming_more_than_allowed_is_refused`.
- **`r2`**, the pod restored before the machine is asked (each part in turn), is false at line 48,
  `a_forged_machine_save_seats_no_pod`. This is the first play's torn whole again, one level up.

`sh tools/proofs.sh`: **`proofs: PASS`**: Pod 10 statements, Station 22, and Station's claims
(7 HOLDS in 4 claims) for every round; `make test` and `make safe` pass. The draft closed all of
Pod and 18 of Station's 22. The 4 left went to Haiku, one statement each. Two came back proved
(`restock_safe`, `restore_safe`, neither needing the invariant). Two came back **not proved, and
said why**: the draft's `Station.proof.lean` imports only `StationOwed`, so the Machine's and
Pod's proofs were out of reach, and the agents would not inline the parts' proofs (one named that
as breaking sealing). That is the refactor signal: a whole whose part is itself a whole needs
the part's proofs imported (Machine's own proof file imports its parts' by hand; the draft does
not do that for Station). With `import MachineProof` and `import PodProof` added, fresh Haiku
agents proved both. Station's claims have no draft, so each of the four went to one Haiku agent.
All four were proved by unfolding every model. **`sealed.sh` was not run**: Station's
proofs and claims, and Machine's new `fits_*`, unfold their parts, so sealing would refuse them.
To seal them, Machine would need laws for `fits`, `restock` and `insert`. Only `round_trip` and
`refused` exist today.

### Surprises in B

- **The machine's restore could not be reused as the station's "ask".** The plan was for
  `Station::restore` to call the pod's `fits`, then `machine.restore` (which already refuses whole
  or takes whole), and seat the pod only if the machine took it. The lint refuses that: a call that
  changes a part is a statement of its own, so its answer cannot be used (`a call on a part that
  is not to a public const method ...`). The same rule refused `return machine.insert( cents );`.
  So a whole that is a part of a bigger whole has to say **`fits` too**. `Machine::fits` was
  added: the parts' `fits` and the machine's own rule, asked without changing anything. Then
  `Station::restore` is the same shape as `Machine::restore`: ask every part, then change any.
  The draft proved `fits_safe` and `fits_same` by unfolding the parts, so they would not pass
  `sealed.sh`. As in the first play, sealing them would need Machine laws for `fits`.
- **The pod's rule cannot ignore an argument.** `fits( flag, cents )` with `cents` unused is a
  warning, so the compile step refuses it. A parameter with no name is refused by the prover. A
  `c == c` is refused as a tautology. So the pod's `fits` takes the flag alone, and the C++ shows
  that a cap is not the pod's to judge.
- Forwarding a part's answer is refused, so `Station::insert` and `restock` read their answer
  back (balance moved, pods moved), as `Machine::insert` already did. `Station` has no `buy`.
  Its four answers would have to be worked out again from the getters, which writes the
  machine's sale rule a second time.

## The questions

- **Did the breaking round find anything?** Yes. A free drink (`buy 0 0`) and 10.00 minted
  (`restore` then `refund`), both through the Machine's boundary, both allowed by its proved
  claims. The proofs held everywhere they spoke. They do not speak of authority: the price and
  the power to restore belong to whoever holds the boundary, and today that is the unproved edge.
- **Were round 3's suggestions grounded, and is one we'd want?** Mostly grounded (5 of 6 cite a
  claim or call; the sixth says it is a guess). We'd want #4, a `save` call, so that claim 14 is
  about two calls and not a convention among four getters.
- **Which did the claims make easier, A or B?** A, by a long way. The sheet *was* the claims in
  words, and a Haiku that could not read a line of code predicted 29 of 29 answers and went
  straight to the arithmetic edges, where the proofs held. B took new domains, a new `fits` on
  Machine, three lint refusals, and Lean. But A could only find a gap, not close it. The gap it
  found (who may say a price, who may restore) is what B starts to close.
- **Does B's admission need its own `fits()`, or is it the machine's restore again?** Both, and
  the prover decided it. Admission in `seat` is the pod's `fits` plus the station's own rule
  (`cents <= ALLOWED`), the same as `owed <= OWED - balance` in Machine's restore. Admission in
  `restore` is the machine's restore again, one level up. It could not reuse `Machine::restore`
  as the ask, because a changing call's answer cannot be used. So the Machine needed a `fits` of
  its own, and every whole that may be a part will too. That is the first play's idea ("the
  prover could generate `fits` from `invariant()`") arriving as a necessity: a two-phase restore
  nests only if every level has phase one as a const call.

## One idea it gave

**Authority is a part.** Round 2's two working attacks were not bugs in any rule. The rule
holders had no say in who calls. A Pod is authority made into state. It is then judged by the
same machinery as water and coins: a `fits`, an invariant, a restore that refuses. The next step
would put the price and `restore` behind the pod: `buy` takes its price from a price list the
operator's pod sets, and `restore` needs a seated pod that may restore. Then round 2's attempts 2
and 3 would hit a proved rule, and the edge would no longer be where authority lives. The owner's
"their reach would move" (A) gives the agent the whole boundary. "The agent moves" (B) gives it
only what its pod says, and the claims can say that.
