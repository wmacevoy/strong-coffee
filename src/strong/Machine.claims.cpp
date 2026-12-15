/*
  What is claimed of Machine, as a test that cannot be run: each loop is over every 32-bit number.
  The prover reads it as a statement about every round, and Lean checks a proof of it
  (Machine.claims-proof.lean).
*/
#include <cstdint>

#include "src/strong/machine.h"

#include "forall.h"

/* A machine just filled, whatever coin is put in, sells any drink the credit covers, from any slot:
   one pod, one cup of water and the whole credit are taken. And a drink the credit does not cover
   takes nothing. */
CLAIM( a_full_machine_sells_exactly_when_the_credit_covers_the_price )
{
  for ( uint32_t coin : all<uint32_t>() ) {
    for ( uint32_t price : all<uint32_t>() ) {
      for ( uint32_t slot : all<uint32_t>( 0, 3 ) ) {
        /* two machines given the same coin: one shows what was paid, the other buys */
        Strong::Machine paid;
        paid.insert( coin );
        Strong::Machine machine;
        machine.insert( coin );
        machine.buy( slot, price );
        HOLDS( paid.getBalance() < price
               || ( machine.podsIn( slot ) == 9 && machine.getLevel() == 1750 && machine.getBalance() == 0 ) );
        HOLDS( paid.getBalance() >= price
               || ( machine.podsIn( slot ) == 10 && machine.getLevel() == 2000
                    && machine.getBalance() == paid.getBalance() ) );
      }
    }
  }
}

/* A save that keeps every rule is read back as it was written: the balance, the pods and the
   water. (Slots 0, 2 and 3 are saved full and only slot 1 varies, and no change is owed, to keep
   the run small; the change is the next claim but one.) */
CLAIM( a_save_that_keeps_every_rule_is_read_back )
{
  for ( uint32_t balance : all<uint32_t>() ) {
    for ( uint32_t level : all<uint32_t>() ) {
      for ( uint32_t pods : all<uint32_t>() ) {
        Strong::Machine m;
        m.restore( balance, 10, pods, 10, 10, level, 0 );
        HOLDS( balance > 1000 || pods > 10 || level > 2000
               || ( m.getBalance() == balance && m.getChange() == 0 && m.getLevel() == level
                    && m.podsIn( 0 ) == 10 && m.podsIn( 1 ) == pods && m.podsIn( 2 ) == 10 && m.podsIn( 3 ) == 10 ) );
      }
    }
  }
}

/* A save that breaks a part's rule (2500 ml in a 2000 ml tank, 11 pods in a slot, a balance over
   10.00) is refused, and the machine it was handed to, a coin already in, is as it was. */
CLAIM( a_forged_save_is_refused_and_changes_nothing )
{
  for ( uint32_t coin : all<uint32_t>() ) {
    for ( uint32_t balance : all<uint32_t>() ) {
      for ( uint32_t level : all<uint32_t>() ) {
        for ( uint32_t pods : all<uint32_t>() ) {
          Strong::Machine was;
          was.insert( coin );
          Strong::Machine m;
          m.insert( coin );
          m.restore( balance, 10, pods, 10, 10, level, 0 );
          HOLDS( ( balance <= 1000 && pods <= 10 && level <= 2000 )
                 || ( m.getBalance() == was.getBalance() && m.getChange() == was.getChange()
                      && m.getLevel() == was.getLevel() && m.podsIn( 1 ) == was.podsIn( 1 ) ) );
        }
      }
    }
  }
}

/* The machine's own rule: with 5.00 of credit saved, change owed up to 5.00 is read back, and
   more (owing 12.00 in all) is refused and changes nothing. */
CLAIM( a_save_owing_more_than_10_is_refused )
{
  for ( uint32_t owed : all<uint32_t>() ) {
    Strong::Machine was;
    Strong::Machine m;
    m.restore( 500, 10, 10, 10, 10, 2000, owed );
    HOLDS( owed > 500 || ( m.getChange() == owed && m.getBalance() == 500 ) );
    HOLDS( owed <= 500 || ( m.getChange() == was.getChange() && m.getBalance() == was.getBalance() ) );
  }
}
