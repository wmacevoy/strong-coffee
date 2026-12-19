/*
  What is claimed of Rx, its laws: what its owner (Link) knows of it, and nothing of its inside.
*/
#include <cstdint>

#include "strong/owner/rx.h"

#include "forall.h"

/* Made with a key, it holds that key, has taken nothing, and expects nonce 1 first. */
CLAIM( made_it_holds_its_key_and_has_taken_nothing )
{
  for ( uint32_t k : all<uint32_t>() ) {
    Rx r( k );
    HOLDS( r.keyed() == k );
    HOLDS( r.got() == 0 );
    HOLDS( r.expects() == 1 );
  }
}

/* New, it takes nonce 1, and then nonce 2: the first two datagrams of an honest run. */
CLAIM( it_takes_one_then_two )
{
  for ( uint32_t k : all<uint32_t>() ) {
    Rx r( k );
    r.take( 1 );
    HOLDS( r.got() == 1 );
    r.take( 2 );
    HOLDS( r.got() == 2 );
  }
}
