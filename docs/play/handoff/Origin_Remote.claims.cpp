/*
  Play (docs/play/2026-12-16-handoff.md): what is claimed of the old end and the new, for every run
  the network can make of the two. The network holds the link (drop, delay, reorder, replay, cut,
  forge what it can) and the power and schedule of both ends: pub( 0 ) handed is a power cut, pub( 1 )
  the old end's next step of the copy.

  Several claims are said twice: of the run, and of one or two steps more that the network might take
  next (a copy of an end, handed what the network knows). The second is implied by the first in any
  proof; it is written so that a run made small, of a few steps, reaches as far.
*/
#include "Origin.hpp"
#include "Remote.hpp"

#include "forall.h"
#include "runs.h"

/* The key, and every record written at the old end, the network never has. */
CLAIM( the_network_never_learns_the_records )
{
  for ( const Run<Origin, Remote>& w : runs<Origin, Remote>() ) {
    HOLDS( !w.knows( Strong::key() ) );
    for ( const Strong::Term& t : w.given_a() ) {
      HOLDS( !w.knows( t ) );
    }
  }
}

/* No split brain: at most one end owns, and so at most one accepts a write. */
CLAIM( at_most_one_end_owns )
{
  for ( const Run<Origin, Remote>& w : runs<Origin, Remote>() ) {
    HOLDS( !( w.a().owner() == 1 && w.b().owner() == 1 ) );
  }
}

/* The same, whatever the network hands either end next. */
CLAIM( at_most_one_end_owns_a_step_on )
{
  for ( const Run<Origin, Remote>& w : runs<Origin, Remote>() ) {
    for ( const Strong::Term& t : w.known() ) {
      Origin x = w.a();
      x.receive( t );
      HOLDS( !( x.owner() == 1 && w.b().owner() == 1 ) );
      Remote y = w.b();
      y.receive( t );
      HOLDS( !( w.a().owner() == 1 && y.owner() == 1 ) );
    }
  }
}

/* Every write the old end accepted is in the new owner's state: it took over at the old end's
   version, from the old end's image of it (and its own writes only go on top). */
CLAIM( the_new_owner_has_every_accepted_write )
{
  for ( const Run<Origin, Remote>& w : runs<Origin, Remote>() ) {
    HOLDS( w.b().owner() == 0 || ( w.b().took_at() == w.a().version() && w.b().taken() == w.a().image() ) );
  }
}

/* Nothing the network does next, a power cut then any term, takes the new owner's version back. */
CLAIM( nothing_takes_the_new_owner_back )
{
  for ( const Run<Origin, Remote>& w : runs<Origin, Remote>() ) {
    for ( const Strong::Term& t : w.known() ) {
      Remote y = w.b();
      y.receive( Strong::pub( 0 ) );
      y.receive( t );
      HOLDS( y.version() >= w.b().version() );
    }
  }
}

/* A process started at the new end, at any moment, reads every write accepted before it started
   (the knapsack among them): whatever the network hands it first, a read it takes is of the old
   end's version now, or newer. */
CLAIM( a_new_process_reads_what_was_written )
{
  for ( const Run<Origin, Remote>& w : runs<Origin, Remote>() ) {
    for ( const Strong::Term& t : w.known() ) {
      Remote y = w.b();
      y.act( Strong::pub( 0 ) );
      y.receive( t );
      HOLDS( y.answered() == 0 || y.read_version() >= w.a().version() );
    }
  }
}

/* And it works: a knapsack written, copied, handed over, read at the new end. */
CLAIM( a_knapsack_moves )
{
  Origin a;
  Remote b;
  a.act( Strong::pub( 7 ) );
  const Strong::Term c = a.receive( Strong::pub( 1 ) );
  const Strong::Term h = b.receive( c );
  a.receive( h );
  const Strong::Term o = a.receive( Strong::pub( 1 ) );
  b.receive( o );
  b.act( Strong::pub( 8 ) );
  HOLDS( b.owner() == 1 && a.owner() == 0 && b.answered() == 1 && b.read_version() == 3 );
}
