# Play: a checkpoint carried over a hostile link, 2026-12-16

*Play, not a task: no done sentence. Branch `play-checkpoint`, from `main`.*

The owner's muse, "claudepod": an agent whose filesystem moves under its session. The toy here is a
log-structured store with a checkpoint (SQLite's WAL, an ext4 journal) whose checkpoints are
carried to a second machine over a link the adversary holds, with a power cut that can land after
any block write on either side. The guess to test: **one claim covers both threats**: "whatever the
disk or the link did, the far end only ever mounts a complete checkpoint, and never loses a record
from before the last checkpoint it mounted."

## What was tried

Files in `docs/play/checkpoint/`, written as lesson 12's two ends (strong-domains
`course/12-the-network-is-a-player.md`, main ad6e198):

- `Logger.hpp` (the near end, ~120 lines). Two disk blocks, each written whole by one call: the
  superblock (seq, the body of checkpointed records, how many) and the log block (the records since
  the checkpoint, how many, `lseq`, the checkpoint this log follows: SQLite's salt, and a count of
  every record ever logged). A checkpoint is two writes: the superblock, folding the log in if it is
  this checkpoint's, then the log restarted. The checkpoint is sent sealed under nonce `2 * seq` as
  soon as its superblock is down, so one seq is one seal.
- `Mirror.hpp` (the far end). Two slots and a block saying which is mounted. An image that opens,
  under an even nonce past the one mounted, is written to the slot not mounted; the next write
  switches to it.

**The power and the disk are given to the network.** In lesson 12 an end's step is atomic, so a
power cut inside a step cannot be said. So each call does one block write, and the network decides
when: handed `pub( 1 )`, an end does its next block write; handed `pub( 0 )`, its power is cut (RAM
gone, the disk as the last write left it). The network may always write any `pub( n )`, so in
`Network.Reach` it holds the power switch and both disks' schedules as well as the link. That is
how the two threats were made one player: by construction, not by discovery.

Claims (`Logger_Mirror.claims.cpp`): the network never learns the key or a record; **the guess,
first half**, the mirror's mounted image is one the logger sent (`has( w.seen(), mounted )`);
**second half**, nothing the network can hand the mirror next (a term, a write, a cut) lowers its
mounted seq (and the same two steps on, a copy so that a run made small reaches as far); not in
the guess, no record is checkpointed twice (`checkpointed() <= logged()`); and a checkpoint is
mounted at all.

Run small, with my copy of `runs.h` (`runs.h.diff`: steps from 4 to 6, and `pub( 1 )` handed as
well as `pub( 0 )`): **6 claims, 21,154,086 HOLDS held.** `check.sh` (with `SD=` a strong-domains
checkout) runs the design and every red case; `check.out` is its output.

| Red | Change | Run small |
|---|---|---|
| `logger` | the data-logger bug: the checkpoint never restarts the log, and there is no salt | false at **no record checkpointed twice**; **the guess alone holds** (4 to 6 steps, ~11M HOLDS, `guess-only.out`) |
| `nosalt` | the log restarted, but no salt: a cut between the two writes leaves it to be folded again | the same: false only at "twice"; the guess holds |
| `norestart` | the salt kept, the restart write gone | **holds everywhere** |
| `torn` | the mirror writes in place, nonce block then seal block | false at the first half: a cut between mounts a nonce of one checkpoint with the seal of another |
| `forget` | the mirror keeps "the newest taken" in RAM | false at the second half, at 6 steps: mount 2, cut, then checkpoint 1 (held back, never replayed) mounts over it |

Proving, with strong-domains main's prover (`course/prove.sh Logger_Mirror` from a copy in a
scratch worktree; strong-domains was not changed), 2 GB cap: **Logger PROVED, 10 statements**, after
one change: the draft left `receive_inv`, because the invariant did not say `lseq <= seq` (a log
following a checkpoint not yet made would have been folded later). Logger's draft then closed
everything (no proof file kept: the draft is the proof). **Mirror PROVED, 10 statements**: the draft
closed all but `receive_inv`, which one Haiku agent proved (`checkpoint/Mirror.proof.lean`: split
every branch, `simp_all`, `grind`, `bv_omega`). **The claims of the exchange: the draft left 7 of
8** (all but `sent`: `accepts` and the six claims), each an induction over `Network.Reach`; not
tried in the hour.

## What surprised me

- **The guess does not see the bug it was meant for.** A checkpoint that does not restart the log
  loses nothing: it folds the same records in again. The mirror mounts complete checkpoints, each
  newer than the last, every record there, some twice. "Complete and never loses" is a claim about
  loss; the logger's bug is duplication. The claim that catches it is about the near end alone,
  `checkpointed <= logged`, and it is its *invariant*: the network adds nothing to finding it.
- **"Doesn't restart the log" is harmless once there is a salt.** With `lseq`, an append that finds
  the log following an older checkpoint starts it again itself, and the next checkpoint ignores a
  stale log. The restart write becomes an optimisation. The bug needs *both* missing, which is what
  a data logger without a WAL salt has: the salt, not the restart, is the load-bearing line.
- **The power cut and the link are one player in the model, and two in the bugs.** `torn` is a
  power-cut bug and fails at the same HOLDS a forged checkpoint would: the far end mounting what
  nobody sent. `forget` needs both: the cut alone loses nothing (the slots are on the disk), the
  delayed packet alone is refused (`high` is still set); a cut, then an old checkpoint the network
  held back, rolls the mirror back. Not even a replay: the post office of lesson 12, which never
  copies, can do it. Giving the network the power switch is what let one claim see this.
- **A block write is atomic is the K4 everything rests on**, and it is mine: each method is one
  write. A torn write inside a block, a reordered write cache, a disk that lies about a flush are
  not in the model; `torn` is only there because I wrote the slot as two calls.
- **Run small needed help.** The rollback needs six steps before the claim's own; four (the
  prover's bound) find nothing, and seven do not fit in memory (every run is kept). The two-step
  copy of the claim is a test-depth trick, implied by the one-step claim in any proof.

## What would come next

The record-level half of the guess ("no record from before the last mounted checkpoint lost") was
said only as "the seq never goes back", which leans on the logger making each body extend the last
(`body = pair( log, body )`); a claim that says so of the logger's steps, and the exchange's claims
proved over `Network.Reach`, are the work left.
