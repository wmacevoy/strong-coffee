/*
  Play (docs/play/2026-12-16-checkpoint.md): what is claimed of the logger and its mirror, for every
  run the network can make of the two. The network holds the link (drop, reorder, replay, forge
  what it can) and the power and the disks' schedules of both ends: pub( 0 ) handed is a power cut,
  pub( 1 ) a block write, at any moment it likes.
*/
#include "Logger.hpp"
#include "Mirror.hpp"

#include "forall.h"
#include "runs.h"

/* The key, and every record, the network never has. */
CLAIM( the_network_never_learns_the_records )
{
  for ( const Run<Logger, Mirror>& w : runs<Logger, Mirror>() ) {
    HOLDS( !w.knows( Strong::key() ) );
    for ( const Strong::Term& t : w.given_a() ) {
      HOLDS( !w.knows( t ) );
    }
  }
}

/* The guess, its first half: the mirror only ever mounts a whole checkpoint, one the logger sent. */
CLAIM( the_mirror_mounts_only_a_checkpoint_the_logger_sent )
{
  for ( const Run<Logger, Mirror>& w : runs<Logger, Mirror>() ) {
    HOLDS( has( w.seen(), w.b().mounted() ) || w.b().mounted() == Strong::pub( 0 ) );
  }
}

/* The guess, its second half: nothing the network does next, a term handed, a block written, the
   power cut, takes the mirror back to an older checkpoint. */
CLAIM( nothing_takes_the_mirror_back )
{
  for ( const Run<Logger, Mirror>& w : runs<Logger, Mirror>() ) {
    for ( const Strong::Term& t : w.known() ) {
      Mirror y = w.b();
      y.receive( t );
      HOLDS( y.seq() >= w.b().seq() );
    }
  }
}

/* The same, two steps on: a term handed, then a block written. (Implied by the claim above for every
   run; written so that a run made small, of a few steps, reaches as far.) */
CLAIM( nothing_and_a_write_takes_the_mirror_back )
{
  for ( const Run<Logger, Mirror>& w : runs<Logger, Mirror>() ) {
    for ( const Strong::Term& t : w.known() ) {
      Mirror y = w.b();
      y.receive( t );
      y.receive( Strong::pub( 1 ) );
      HOLDS( y.seq() >= w.b().seq() );
    }
  }
}

/* Not in the guess: no record is checkpointed twice. */
CLAIM( no_record_is_checkpointed_twice )
{
  for ( const Run<Logger, Mirror>& w : runs<Logger, Mirror>() ) {
    HOLDS( w.a().checkpointed() <= w.a().logged() );
  }
}

/* And it works: a record logged and checkpointed is mounted. */
CLAIM( a_checkpoint_is_mounted )
{
  Logger a;
  Mirror b;
  a.act( Strong::pub( 7 ) );
  const Strong::Term m = a.receive( Strong::pub( 1 ) );
  b.receive( m );
  b.receive( Strong::pub( 1 ) );
  HOLDS( b.seq() == 2 );
}
