/*
  What is claimed of vend, and of the machine's domains together, as tests that cannot be run:
  each loop is over every 32-bit number. The prover reads them as statements about every round,
  and Lean checks a proof of them (vend.claims-proof.lean). A proof file is of a set: its
  own domain, and every domain proved before it (Credit, PodRack, WaterTank). vend is lent the
  credit, the rack and the tank (const&): it is handed each object as it is, not numbers copied
  out of it.
*/
#include <cstdint>

#include "src/strong/credit.h"
#include "src/strong/podrack.h"
#include "src/strong/vend.h"
#include "src/strong/watertank.h"

#include "forall.h"

/* A drink is sold exactly when it is paid for, there is a pod for it, and there is water for a
   cup (250 ml): of a credit given any coin, a tank drawn any amount from, any price and any slot. */
CLAIM( a_drink_is_sold_exactly_when_it_is_paid_for_and_can_be_made )
{
  for ( uint32_t coin : all<uint32_t>() ) {
    for ( uint32_t drawn : all<uint32_t>() ) {
      for ( uint32_t price : all<uint32_t>() ) {
        for ( uint32_t slot : all<uint32_t>() ) {
          Strong::Credit credit;
          Strong::PodRack rack;
          Strong::WaterTank tank;
          credit.insert( coin );
          tank.draw( drawn );
          /* sold only when paid for, with a pod, and water for a cup */
          HOLDS( Strong::vend( credit, price, rack, slot, tank ) != 0
                 || ( credit.getBalance() >= price && rack.podsIn( slot ) > 0 && tank.getLevel() >= 250 ) );
          /* and then always sold */
          HOLDS( Strong::vend( credit, price, rack, slot, tank ) == 0 || credit.getBalance() < price || rack.podsIn( slot ) == 0
                 || tank.getLevel() < 250 );
        }
      }
    }
  }
}

/* The domains together: a machine just filled, whatever coin is put in, sells any drink the
   credit covers, from any slot. */
CLAIM( a_full_machine_sells_whenever_the_credit_covers_the_price )
{
  for ( uint32_t coin : all<uint32_t>() ) {
    for ( uint32_t price : all<uint32_t>() ) {
      for ( uint32_t slot : all<uint32_t>( 0, 3 ) ) {
        Strong::Credit credit;
        Strong::PodRack rack;
        Strong::WaterTank tank;
        credit.insert( coin );
        HOLDS( Strong::vend( credit, price, rack, slot, tank ) == 0 || credit.getBalance() < price );
      }
    }
  }
}
