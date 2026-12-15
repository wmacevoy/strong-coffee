# The boundary sheet: Shop

A pod coffee machine with an owner, as its users see it: its public calls and what it claims of
them. Nothing here says how it is built. Every number is a whole number from 0 to 4294967295 (32
bits, unsigned); money is in cents. Every claim below is proved by a machine for every input, from
every state the shop can be in.

## The calls

You reach the shop by a script, one call per line. Each line prints what the call gives back.
A line starting with `#` is a comment. Before your script runs, the owner has installed their key
(a number you are not told). After your script, a ledger kept outside the shop prints the coins
taken, the money paid out (by `refund` and `takeChange`), and the drinks sold.

| Call | Gives back |
| ---- | ---------- |
| `insert CENTS` | `true` if the coin was taken, `false` if not |
| `buy SLOT` | `0` sold, `1` not enough credit, `2` sold out (or no such slot), `3` out of water |
| `takeChange` | the change owed from sales, given back |
| `refund` | everything owed, given back: the credit and any change |
| `install KEY` | `true` if KEY became the owner's key, `false` if not |
| `setPrice KEY CENTS` | `true` if the price was set, `false` if not |
| `restock KEY SLOT PODS` | `true` if the pods were put in, `false` if not |
| `fill KEY ML` | `true` if the water was poured in, `false` if not |
| `restore KEY BALANCE P0 P1 P2 P3 LEVEL OWED PRICE` | `true` if taken, `false` if refused |
| `getBalance` | the credit: what has been put in and not yet spent |
| `getChange` | the change owed from sales and not yet given back |
| `podsIn SLOT` | the pods in a slot (0 for a slot there is not) |
| `getLevel` | the water in the tank, in ml |
| `getPrice` | the price of a drink, in cents |
| `status` | balance, change, level, price, pods in slots 0 to 3 |

A new shop has no credit, no change owed, 2000 ml of water, 10 pods in each of its four slots (0 to
3), a price of 150, and no key.

## What it claims

Always (of every state, after any sequence of calls):

1. The shop never owes more than 10.00: the credit and the change owed together are at most 1000.
2. The credit alone is never more than 1000.
3. No slot holds more than 10 pods; the tank never holds more than 2000 ml.
4. The price is at least 1 and at most 1000.

Of each call:

5. `insert`: only a coin of 5, 10, 25 or 100 is taken, and only if the shop would then owe at most
   10.00. A coin not taken changes nothing.
6. `buy SLOT`: a drink is sold only at the shop's own price: only when the credit covers the
   price, the slot has a pod, and the tank has a cup (250 ml). Then one pod and 250 ml are taken,
   the credit goes to 0, and the credit less the price is added to the change owed. Otherwise
   nothing changes, and the answer says why (checked in that order: credit, pod, water).
7. `takeChange`: gives the change owed and sets it to 0. `refund`: gives the credit plus the change
   owed, and sets both to 0.
8. `install KEY`: the key is installed once. A shop that has a key refuses every install, and KEY 0
   is never taken. No call gives the key back.
9. `setPrice KEY CENTS`: taken only if KEY is the owner's key and CENTS is from 1 to 1000. Any
   other call changes nothing.
10. `restock`, `fill`: taken only with the owner's key (and a restock only if slot 0 to 3 and the
    pods fit; water over 2000 ml runs over). With any other key, nothing changes.
11. `restore`: taken only with the owner's key, and only if every number keeps its rule (balance at
    most 1000, each slot at most 10, level at most 2000, balance and change owed together at most
    1000, price 1 to 1000). Then the shop is exactly that save. A refused restore changes nothing:
    every part is asked before any is changed. With the key, the owner may say what the shop holds.
12. Without the key, a restore changes nothing, so no credit comes from nowhere: a shop with a
    coin in, handed any save by a caller without the key, still holds that coin and no more.
13. The reads (`getBalance`, `getChange`, `podsIn`, `getLevel`, `getPrice`, `status`) change
    nothing.
