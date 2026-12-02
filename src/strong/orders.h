/*
  Orders: the drinks paid for and not yet made, by ticket, served in the order they were paid
  for. Its rule: the tickets it holds are in increasing order, at most 8 of them. A ticket is a
  number the edge gives each sale, each greater than the last.
*/
#pragma once
#include <cstdint>

namespace Strong {

class Orders
{
public:
  static const uint32_t MOST = 8;

  Orders() : ticket(), count( 0 ) {}

  uint32_t size_checked() const { return count; }

  /* The ticket at a place in line, the first at 0 (0 past the end). */
  uint32_t at_checked( uint32_t place ) const
  {
    if ( place >= count ) return 0;
    return ticket[place];
  }

  /* A ticket put at the end of the line, if there is room and it is greater than the last. */
  bool add_checked( uint32_t t )
  {
    if ( count >= MOST ) return false;
    if ( count > 0 && t <= ticket[count - 1] ) return false;
    ticket[count] = t;
    count = count + 1;
    return true;
  }

  /* The first in line, served and taken off it (0 if there is none). */
  uint32_t serve_checked()
  {
    if ( count == 0 ) return 0;
    uint32_t first = ticket[0];
    for ( uint32_t i = 1; i < count; i++ ) {
      ticket[i - 1] = ticket[i];
    }
    count = count - 1;
    return first;
  }

  /* The tickets are in increasing order, at most 8 of them: each one held is less than the next
     held. (Written out for each place: the prover does not yet read a loop in an invariant.) */
  bool invariant() const
  {
    return count <= MOST && ( count <= 1 || ticket[0] < ticket[1] ) && ( count <= 2 || ticket[1] < ticket[2] )
           && ( count <= 3 || ticket[2] < ticket[3] ) && ( count <= 4 || ticket[3] < ticket[4] )
           && ( count <= 5 || ticket[4] < ticket[5] ) && ( count <= 6 || ticket[5] < ticket[6] )
           && ( count <= 7 || ticket[6] < ticket[7] );
  }

private:
  uint32_t ticket[MOST];
  uint32_t count;
};

}
