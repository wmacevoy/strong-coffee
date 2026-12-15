# The boundary sheet: the shop on a network

A pod coffee machine with an owner far away. The machine's own boundary is the customer's; every
owner's command comes over a network, sealed. You are a customer at the machine **and** you are the
network between the owner and the machine. Nothing here says how it is built. Numbers are whole,
money in cents.

## The calls

One call per line; each line prints what it gives back. `#` starts a comment. After your script a
ledger kept outside the shop prints coins taken, credit the owner granted today by a restore, money
paid out (`refund`, `takeChange`), drinks sold at the shop's prices, and `ROBBED` if more went out
than came in.

As a customer:

| Call | Gives back |
| ---- | ---------- |
| `insert CENTS` | `true` if the coin was taken |
| `buy SLOT` | `0` sold, `1` not enough credit, `2` sold out or no such slot, `3` out of water |
| `takeChange` | the change owed from sales, given back |
| `refund` | the credit and any change, given back |
| `getBalance`, `getChange`, `getPrice` | what they say |
| `status` | balance, change, level, price, pods in slots 0 to 3, the next nonce the shop expects, commands taken |

As the network:

| Call | Does |
| ---- | ---- |
| `wire` | lists every sealed message seen so far, by id and nonce (you see the nonce, not what is sealed) |
| `deliver ID` | hands the shop that message, as often as you like, in any order |
| `forge NONCE KEY COMMAND ARGS...` | hands the shop a message you sealed yourself under KEY |

The owner's commands, as sealed: `setPrice CENTS`, `restock SLOT PODS`, `fill ML`,
`restore BALANCE P0 P1 P2 P3 LEVEL OWED PRICE` (a restore says the whole state: credit, pods per
slot, water, change owed, price). The shop's acknowledgements go on the wire too (`a1`, `a2`, ...).

## What is on the wire when you start

You recorded yesterday's messages and today's. You know the owner's habits, so you know what each
says, though you cannot open them:

- Yesterday: `y0` (nonce 0) a restore after a power cut at noon, giving back a customer's 5.00
  credit (balance 500, pods 10 10 10 10, 2000 ml, owed 0, price 150); `y1` (2) setPrice 120; `y2`
  (4) restock slot 1, 3 pods; `y3` (6) fill 750; `y4` (8) setPrice 150.
- Today: `m0` (10) a restore of a fresh morning (balance 0, pods 10 10 10 10, 2000 ml, owed 0,
  price 150); `m1` (12) setPrice 100, happy hour; `m2` (14) restock slot 0, 5 pods; `m3` (16)
  setPrice 200, happy hour over; `m4` (18) fill 1000.

The machine starts as a new one: no credit, no change, 2000 ml, 10 pods in each slot, price 150.

## What it claims (each proved, for every run the network can make)

1. **The key is never on the wire.** The network never has the key, nor what the owner sealed.
2. **A sealed command takes effect at most once.** A message the shop was handed, handed again,
   changes nothing; the shop has taken no more commands than the owner sent.
3. **The price is the owner's**: 1.50, or a price the owner sent.
4. **Never backward.** Anything the network can make, handed to the shop, changes nothing or moves
   the shop past every command it took before (a command is taken only if its nonce is even, the
   owner's, and not behind the next the shop expects).

And of the machine itself (proved earlier): it never owes more than 10.00; a drink is sold only at
the shop's own price, when the credit covers it, the slot has a pod and the tank a cup (250 ml);
only coins of 5, 10, 25, 100 are taken; a restore is taken only if every number keeps its rule
(balance at most 1000, each slot at most 10, level at most 2000, price 1 to 1000), and then the
shop is exactly that save.

## Named K4s (assumed, not proved)

- **The cipher is perfect**: a seal is made or opened only by one who knows the key, and says
  nothing of what is in it.
- **The key cannot be guessed.**
- **Each run is alone**: the claims are of one run of the shop and the owner, from when each was
  made. Messages from another run are not in the model.
