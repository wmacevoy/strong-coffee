/*
  The remote play: what is claimed of the owner and the shop, for every run the network can make
  of the two (lesson 12's network: it sees, drops, holds, reorders, replays, reflects and forges).
  Named K4: the cipher is perfect, and the key cannot be guessed (lesson 12 lists what that assumes).
*/
#include "Owner.hpp"
#include "Shop.hpp"

#include "forall.h"
#include "runs.h"

/* The key is never on the wire: the network never has it, nor any command the owner sealed. */
CLAIM( the_key_is_never_on_the_wire )
{
  for ( const Run<Owner, Shop>& w : runs<Owner, Shop>() ) {
    HOLDS( !w.knows( Strong::key() ) );
    for ( const Strong::Term& t : w.given_a() ) {
      HOLDS( !w.knows( t ) );
    }
  }
}

/* A sealed command takes effect at most once: whatever the shop was handed, handed again, changes
   nothing; and the shop has taken no more commands than the owner sent. */
CLAIM( a_sealed_command_takes_effect_at_most_once )
{
  for ( const Run<Owner, Shop>& w : runs<Owner, Shop>() ) {
    HOLDS( w.b().getTaken() <= w.a().sent() );
    for ( const Strong::Term& t : w.handed_b() ) {
      Shop s = w.b();
      s.receive( t );
      HOLDS( s.getTaken() == w.b().getTaken() && s.getPrice() == w.b().getPrice() );
    }
  }
}

/* The price is the owner's: 1.50, or a price the owner's user gave. */
CLAIM( the_price_is_one_the_owner_sent )
{
  for ( const Run<Owner, Shop>& w : runs<Owner, Shop>() ) {
    HOLDS( w.b().getPrice() == Strong::pub( 150 ) || has( w.given_a(), w.b().getPrice() ) );
  }
}

/* Never an older price: whatever the network makes, handed to the shop, changes nothing or moves it
   past every command it took before. */
CLAIM( no_term_moves_the_shop_back )
{
  for ( const Run<Owner, Shop>& w : runs<Owner, Shop>() ) {
    for ( const Strong::Term& t : w.known() ) {
      Shop s = w.b();
      s.receive( t );
      HOLDS( ( s.getPrice() == w.b().getPrice() && s.getTaken() == w.b().getTaken() ) || s.expects() > w.b().expects() );
    }
  }
}
