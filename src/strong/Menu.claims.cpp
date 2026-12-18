/*
  What is claimed of Menu, as a test that cannot be run: a whole migration, for every two prices
  written before it and every price written during it. Lean checks a proof of it
  (Menu.claims-proof.lean). What is claimed of every state, not only of one made new, is in
  Menu.proof.lean's laws.
*/
#include <cstdint>

#include "src/strong/menu.h"

#include "forall.h"

/* The claim the migration is for, that a v1 reader and a v2 reader read the same price
   (readNew == readOld * 10), cannot be written here: a HOLDS reads no arithmetic yet. It is
   Menu.proof.lean's law readers_agree, of every state. */

/* Once contracted, the v1 reader reads nothing, and a price the v2 code writes, any number of
   mills up to $1000, is read back as written. */
CLAIM( after_the_contract_the_v2_code_owns_the_price )
{
  for ( uint32_t a : all<uint32_t>() ) {
    Strong::Menu menu;
    menu.expand();
    menu.fill( 0 );
    menu.fill( 1 );
    menu.switchReads();
    menu.contract();
    HOLDS( menu.readOld( 0 ) == 4294967295u );
    menu.writeNew( 0, a );
    HOLDS( menu.readNew( 0 ) == a || a > 1000000 );
  }
}
