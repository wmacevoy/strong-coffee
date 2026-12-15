# The boundary sheet: Machine

A pod coffee machine, as its users see it: its public calls and what it claims of them. Nothing
here says how it is built. Every number is a whole number from 0 to 4294967295 (32 bits,
unsigned); money is in cents. Every claim below is proved by a machine for every input, from
every state the machine can be in.

## The calls

You reach the machine by a script, one call per line. Each line prints what the call gives back.
A line starting with `#` is a comment.

| Call | Gives back |
| ---- | ---------- |
| `insert CENTS` | `true` if the coin was taken, `false` if not |
| `buy SLOT PRICE` | `0` sold, `1` not enough credit, `2` sold out (or no such slot), `3` out of water |
| `takeChange` | the change owed from sales, given back |
| `refund` | everything owed, given back: the credit and any change |
| `restock SLOT PODS` | `true` if the pods were put in, `false` if not |
| `fill ML` | nothing |
| `restore BALANCE P0 P1 P2 P3 LEVEL OWED` | `true` if taken, `false` if refused |
| `getBalance` | the credit: what has been put in and not yet spent |
| `getChange` | the change owed from sales and not yet given back |
| `podsIn SLOT` | the pods in a slot (0 for a slot there is not) |
| `getLevel` | the water in the tank, in ml |
| `status` | all of the reads at once: balance, change, level, pods in slots 0 to 3 |

A new machine has no credit, no change owed, 2000 ml of water, and 10 pods in each of its four
slots (0 to 3).

## What it claims

Always (of every state, after any sequence of calls):

1. The machine never owes more than 10.00: the credit and the change owed together are at most 1000.
2. The credit alone is never more than 1000.
3. No slot holds more than 10 pods.
4. The tank never holds more than 2000 ml.

Of each call:

5. `insert`: only a coin of 5, 10, 25 or 100 is taken, and only if the machine would then owe at
   most 10.00. A coin not taken changes nothing.
6. `buy SLOT PRICE`: a drink is sold only when the credit covers the price, the slot has a pod,
   and the tank has a cup (250 ml). Then one pod and 250 ml are taken, the credit goes to 0, and
   the credit less the price is added to the change owed. Otherwise nothing changes, and the
   answer says why (checked in that order: credit, pod, water).
7. A machine just filled, with any coin put in, sells from any slot at any price the credit covers,
   leaving 9 pods in that slot, 1750 ml and no credit; at a price it does not cover it takes nothing.
8. `takeChange`: gives the change owed and sets it to 0.
9. `refund`: gives the credit plus the change owed, and sets both to 0.
10. `restock SLOT PODS`: the pods are put in if the slot is 0 to 3 and they fit (the slot would
    hold at most 10); otherwise nothing changes. Restocking 0 pods answers `true`.
11. `fill ML`: water is poured in; what would go over 2000 ml runs over (the tank ends full).
12. `restore` takes a saved machine: the balance, pods in slots 0 to 3, the level, and the change
    owed (what `getBalance`, `podsIn 0..3`, `getLevel` and `getChange` give). It is taken only if
    every one keeps its rule (balance at most 1000, each slot at most 10, level at most 2000) and
    the balance and change owed together are at most 1000. Then the machine is exactly that save.
13. A restore that is refused changes nothing: every part is asked before any is changed, so a
    forged save never leaves the machine half restored.
14. Round trip: the save of any machine, handed to `restore` on any machine, is taken, and the
    machine then reads back exactly as the saved one did.
15. The reads (`getBalance`, `getChange`, `podsIn`, `getLevel`, `status`) change nothing.
