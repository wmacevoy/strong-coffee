/*
  What is claimed of Tx, its laws: what its owner (Link) knows of it, and nothing of its inside.
*/
#include <cstdint>

#include "strong/owner/tx.h"

#include "forall.h"

/* Made with a key, it holds that key and has sealed nothing. */
CLAIM( made_it_holds_its_key_and_has_sealed_nothing )
{
  for ( uint32_t k : all<uint32_t>() ) {
    Tx t( k );
    HOLDS( t.keyed() == k );
    HOLDS( t.sent() == 0 );
  }
}
