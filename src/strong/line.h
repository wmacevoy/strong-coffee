/*
  Line: Orders with room for 64 (experiment/mathlib/README.md, collections). Its rule, said as a
  loop over neighbours: the tickets it holds are in increasing order, at most 64 of them.
*/
#pragma once
#include <cstdint>

namespace Strong {

class Line
{
public:
  static const uint32_t MOST = 64;

  Line() : ticket(), count( 0 ) {}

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

  /* At most 64, and each ticket held is less than the next held. */
  bool invariant() const
  {
    if ( !( count <= MOST ) ) return false;
    for ( uint32_t i = 1; i < count; i++ )
      if ( !( ticket[i - 1] < ticket[i] ) ) return false;
    return true;
  }

private:
  uint32_t ticket[MOST];
  uint32_t count;
};

}
