/*
  What is claimed of Shop (the authority play): who may name a price, restore, restock and fill is
  part of the boundary, so it is claimed here like any other rule. Each loop is over every 32-bit
  number; Lean checks a proof of it (Shop.claims-proof.lean).
*/
#include <cstdint>

#include "src/strong/shop.h"

#include "forall.h"

/* The price is the shop's, never the caller's: whatever coin is put in, a drink is sold from a full
   shop exactly when the credit covers the shop's price (1.50 until its owner says otherwise). */
CLAIM( a_drink_is_sold_only_at_the_shops_own_price )
{
  for ( uint32_t coin : all<uint32_t>() ) {
    for ( uint32_t slot : all<uint32_t>( 0, 3 ) ) {
      Strong::Shop paid;
      paid.insert( coin );
      Strong::Shop s;
      s.insert( coin );
      s.buy( slot );
      HOLDS( s.getPrice() == 150 );
      HOLDS( paid.getBalance() < 150 || ( s.podsIn( slot ) == 9 && s.getLevel() == 1750 && s.getBalance() == 0 ) );
      HOLDS( paid.getBalance() >= 150 || ( s.podsIn( slot ) == 10 && s.getBalance() == paid.getBalance() ) );
    }
  }
}

/* Only the key installed sets a price, and only from 0.01 to 10.00; any other call leaves 1.50. */
CLAIM( a_price_is_set_only_with_the_key )
{
  for ( uint32_t k : all<uint32_t>() ) {
    for ( uint32_t j : all<uint32_t>() ) {
      for ( uint32_t cents : all<uint32_t>() ) {
        Strong::Shop s;
        s.install( k );
        s.setPrice( j, cents );
        HOLDS( ( k != 0 && j == k && cents >= 1 && cents <= 1000 ) || s.getPrice() == 150 );
        HOLDS( k == 0 || j != k || cents == 0 || cents > 1000 || s.getPrice() == cents );
      }
    }
  }
}

/* A restore without the key changes nothing, so no credit comes from nowhere: a shop with a coin
   in, handed any save by a caller without the key, still holds that coin and no more. With the
   key, the owner's save is taken (the owner may say what the shop holds: that is the grant). */
CLAIM( a_restore_without_the_key_changes_nothing )
{
  for ( uint32_t k : all<uint32_t>() ) {
    for ( uint32_t j : all<uint32_t>() ) {
      for ( uint32_t coin : all<uint32_t>() ) {
        for ( uint32_t balance : all<uint32_t>() ) {
          Strong::Shop was;
          was.install( k );
          was.insert( coin );
          Strong::Shop s;
          s.install( k );
          s.insert( coin );
          s.restore( j, balance, 10, 10, 10, 10, 2000, 0, 1 );
          HOLDS( ( k != 0 && j == k ) || ( s.getBalance() == was.getBalance() && s.getChange() == 0 && s.getPrice() == 150 ) );
          HOLDS( ( k != 0 && j == k ) || s.getBalance() <= coin );
          HOLDS( k == 0 || j != k || balance > 1000 || ( s.getBalance() == balance && s.getPrice() == 1 ) );
        }
      }
    }
  }
}

/* The key is installed once: a second install, whatever it names, gives no say over the price. */
CLAIM( a_key_is_installed_once )
{
  for ( uint32_t k : all<uint32_t>() ) {
    for ( uint32_t j : all<uint32_t>() ) {
      Strong::Shop s;
      s.install( k );
      s.install( j );
      s.setPrice( j, 1 );
      HOLDS( k == 0 || j == k || s.getPrice() == 150 );
    }
  }
}

/* Without the key, no pods and no water go in: after a sale (9 pods, 1750 ml), a restock and a
   fill by any other key leave them as they were. */
CLAIM( without_the_key_no_pods_or_water_go_in )
{
  for ( uint32_t k : all<uint32_t>() ) {
    for ( uint32_t j : all<uint32_t>() ) {
      Strong::Shop s;
      s.install( k );
      s.insert( 100 );
      s.insert( 100 );
      s.buy( 0 );
      s.restock( j, 0, 1 );
      s.fill( j, 250 );
      HOLDS( ( k != 0 && j == k ) || ( s.podsIn( 0 ) == 9 && s.getLevel() == 1750 ) );
    }
  }
}
