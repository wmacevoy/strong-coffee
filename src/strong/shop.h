/*
  Shop: a Machine with an owner (the authority play). The second play's Haiku robbed the Machine
  through its boundary with `buy 0 0` and `restore 1000 ...` then `refund`: every claim held, and
  none said who may name a price or restore. Here "who may" is part of the boundary, so it is
  claimed and proved like any other rule:

  - the price is the shop's own, never the caller's: buy takes a slot alone;
  - the price, a restore, a restock and a fill are the owner's: each takes the owner's key, and a
    call with any other key changes nothing;
  - the key is installed once, and no call gives it back.

  The key is a number, so authority here is knowing it. The proof says a wrong key is refused; it
  says nothing of whether the key stays secret (that is view, not change: STRONG_DOMAINS.md).
*/
#pragma once
#include <cstdint>

#include "machine.h"

namespace Strong {

class Shop
{
public:
  static const uint32_t PRICE = 150;  /* a new shop's price, in cents */
  static const uint32_t MOST = 1000;  /* the most a price may be: what the machine may owe */

  Shop() noexcept : machine(), key( 0 ), price( PRICE ) {}

  /* The owner's key, installed once; 0 is no key. A shop with no key obeys no owner. */
  bool install( uint32_t k ) noexcept
  {
    if ( key != 0 ) return false;
    if ( k == 0 ) return false;
    key = k;
    return true;
  }

  /* A coin put in, as the machine takes it (read back: taken if the credit moved). */
  bool insert( uint32_t cents ) noexcept
  {
    uint32_t before = machine.getBalance();
    machine.insert( cents );
    return machine.getBalance() != before;
  }

  /* A drink from a slot, at the shop's own price: 0 sold, 1 not enough credit, 2 sold out (or no
     such slot), 3 out of water, as the machine answers (worked out first, since a call that
     changes a part cannot hand its answer on). */
  uint32_t buy( uint32_t slot ) noexcept
  {
    if ( machine.getBalance() < price ) return 1;
    if ( machine.podsIn( slot ) == 0 ) return 2;
    if ( machine.getLevel() < Machine::CUP ) return 3;
    machine.buy( slot, price );
    return 0;
  }

  /* The change of what was sold, given back. */
  uint32_t takeChange() noexcept
  {
    uint32_t c = machine.getChange();
    machine.takeChange();
    return c;
  }

  /* Everything owed, given back: the credit and any change. */
  uint32_t refund() noexcept
  {
    uint32_t all = machine.getBalance() + machine.getChange();
    machine.refund();
    return all;
  }

  /* The owner sets the price: taken only with the key, and only from 0.01 to 10.00. */
  bool setPrice( uint32_t k, uint32_t cents ) noexcept
  {
    if ( key == 0 ) return false;
    if ( k != key ) return false;
    if ( cents == 0 ) return false;
    if ( cents > MOST ) return false;
    price = cents;
    return true;
  }

  /* The owner restocks a slot: only with the key, and only if the pods fit. */
  bool restock( uint32_t k, uint32_t slot, uint32_t pods ) noexcept
  {
    if ( key == 0 ) return false;
    if ( k != key ) return false;
    if ( slot >= 4 ) return false;
    uint32_t before = machine.podsIn( slot );
    machine.restock( slot, pods );
    return pods == 0 || machine.podsIn( slot ) != before;
  }

  /* The owner pours water in: only with the key; what does not fit runs over. */
  bool fill( uint32_t k, uint32_t ml ) noexcept
  {
    if ( key == 0 ) return false;
    if ( k != key ) return false;
    machine.fill( ml );
    return true;
  }

  /* The owner restores a saved shop: the machine's save and the price. Taken only with the key,
     and only if all of it keeps every rule; each is asked before anything changes. */
  bool restore( uint32_t k, uint32_t balance, uint32_t p0, uint32_t p1, uint32_t p2, uint32_t p3, uint32_t level,
                uint32_t owed, uint32_t cents ) noexcept
  {
    if ( key == 0 ) return false;
    if ( k != key ) return false;
    if ( cents == 0 ) return false;
    if ( cents > MOST ) return false;
    if ( !machine.fits( balance, p0, p1, p2, p3, level, owed ) ) return false;
    machine.restore( balance, p0, p1, p2, p3, level, owed );
    price = cents;
    return true;
  }

  uint32_t getBalance() const noexcept { return machine.getBalance(); }
  uint32_t getChange() const noexcept { return machine.getChange(); }
  uint32_t podsIn( uint32_t slot ) const noexcept { return machine.podsIn( slot ); }
  uint32_t getLevel() const noexcept { return machine.getLevel(); }
  uint32_t getPrice() const noexcept { return price; }

  /* A price is never free and never more than the machine may owe. */
  bool invariant() const { return price >= 1 && price <= MOST; }

private:
  Machine machine;
  uint32_t key;
  uint32_t price;
};

}
