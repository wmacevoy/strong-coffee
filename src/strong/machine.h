/*
  Machine: the coffee machine whole. It has a Credit, a PodRack and a WaterTank, and is the one
  home of the rules that span them. Until this stage the edge kept those rules, and the edge is
  not proved:

  - a drink is sold only when the credit covers its price, its slot has a pod, and the tank has a
    cup of water; then one pod, one cup and the price are taken, and the rest is change (buy);
  - the machine owes at most 10.00 at once: the credit not yet spent and the change not yet given
    back (the invariant).

  Each part is proved alone and knows nothing of the others or of drinks. The machine changes a
  part only by that part's own methods, so each part keeps its own rule here too.
*/
#pragma once
#include <cstdint>

#include "credit.h"
#include "podrack.h"
#include "watertank.h"

namespace Strong {

class Machine
{
public:
  static const uint32_t CUP = 250;    /* ml of water a cup takes */
  static const uint32_t OWED = 1000;  /* the most the machine owes at once, in cents */

  Machine() noexcept : credit(), rack(), tank(), change( 0 ) {}

  /* A coin put in: taken if the credit takes it and the machine would owe no more than 10.00. */
  bool insert( uint32_t cents ) noexcept
  {
    if ( cents > OWED - credit.getBalance() - change ) return false;
    uint32_t before = credit.getBalance();
    credit.insert( cents );
    return credit.getBalance() != before;
  }

  /* A drink from a slot, at a price. It answers
       0  sold: a pod and a cup of water are taken, the price is paid, the rest is change
       1  not enough credit
       2  sold out (or no such slot)
       3  out of water
     and changes nothing unless it is sold. */
  uint32_t buy( uint32_t slot, uint32_t price ) noexcept
  {
    uint32_t paid = credit.getBalance();
    if ( paid < price ) return 1;
    if ( rack.podsIn( slot ) == 0 ) return 2;
    if ( tank.getLevel() < CUP ) return 3;
    rack.take( slot );
    tank.draw( CUP );
    credit.pay( price );
    change = change + ( paid - price );
    return 0;
  }

  /* The change of what was sold, given back. */
  uint32_t takeChange() noexcept
  {
    uint32_t c = change;
    change = 0;
    return c;
  }

  /* Everything owed, given back: the credit, and any change. */
  uint32_t refund() noexcept
  {
    uint32_t all = credit.getBalance() + change;
    credit.refund();
    change = 0;
    return all;
  }

  /* Pods put in a slot, if they fit (the rack's own rule). */
  bool restock( uint32_t slot, uint32_t pods ) noexcept
  {
    if ( slot >= 4 ) return false;
    uint32_t before = rack.podsIn( slot );
    rack.restock( slot, pods );
    return pods == 0 || rack.podsIn( slot ) != before;
  }

  /* Water poured in; what does not fit runs over (the tank's own rule). */
  void fill( uint32_t ml ) noexcept { tank.fill( ml ); }

  /* A machine saved, to go on elsewhere: what getBalance, podsIn (0 to 3), getLevel and getChange
     give back. Taken as this machine's state if every part and the machine's own rule keep it;
     each is asked first, so a forged save is refused and nothing changes. */
  bool restore( uint32_t balance, uint32_t p0, uint32_t p1, uint32_t p2, uint32_t p3, uint32_t level, uint32_t owed ) noexcept
  {
    if ( !credit.fits( balance ) ) return false;
    if ( !rack.fits( p0, p1, p2, p3 ) ) return false;
    if ( !tank.fits( level ) ) return false;
    if ( owed > OWED - balance ) return false;
    credit.restore( balance );
    rack.restore( p0, p1, p2, p3 );
    tank.restore( level );
    change = owed;
    return true;
  }

  /* Whether a save would be taken by restore, asked without changing anything (the claudepod
     play: a whole that has this machine as a part asks it before changing any part). */
  bool fits( uint32_t balance, uint32_t p0, uint32_t p1, uint32_t p2, uint32_t p3, uint32_t level, uint32_t owed ) const noexcept
  {
    if ( !credit.fits( balance ) ) return false;
    if ( !rack.fits( p0, p1, p2, p3 ) ) return false;
    if ( !tank.fits( level ) ) return false;
    return owed <= OWED - balance;
  }

  uint32_t getChange() const noexcept { return change; }
  uint32_t getBalance() const noexcept { return credit.getBalance(); }
  uint32_t podsIn( uint32_t slot ) const noexcept { return rack.podsIn( slot ); }
  uint32_t getLevel() const noexcept { return tank.getLevel(); }

  /* It never owes more than 10.00: the credit and the change together. */
  bool invariant() const { return change <= OWED - credit.getBalance(); }

private:
  Credit credit;
  PodRack rack;
  WaterTank tank;
  uint32_t change;
};

}
