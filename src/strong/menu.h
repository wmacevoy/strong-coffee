/*
  Menu: two drinks' prices, kept while their column is migrated by expand and contract.
  (A play: branch play/migration, PLAY.md.)

  v1 keeps a price in cents; v2 keeps it in mills, tenths of a cent. The migration runs by
  phase, each step undoable:
    0  v1 only: the cents column.
    1  expanded: a mills column beside it, written with it; a price not yet in it is filled
       (backfilled) one drink at a time.
    2  switched: every price is in both; the v2 code reads mills.
    3  contracted: the cents column is dropped; the v1 code reads nothing.
  Its rule: while there are cents, a price in mills is exactly ten times its cents, so a v1
  reader and a v2 reader read every price the same.
*/
#pragma once
#include <cstdint>

namespace Strong {

class Menu
{
public:
  Menu() noexcept
  {
    phase = 0;
    cents[0] = 0;
    cents[1] = 0;
    mills[0] = 0;
    mills[1] = 0;
    filled[0] = 0;
    filled[1] = 0;
  }

  uint32_t getPhase() const noexcept { return phase; }

  /* A price as the v1 code reads it, in cents: 4294967295 if it cannot (no such drink, or
     the cents column is dropped). */
  uint32_t readOld( uint32_t drink ) const noexcept
  {
    if ( drink >= 2 ) return 4294967295u;
    if ( phase == 3 ) return 4294967295u;
    return cents[drink];
  }

  /* A price as the v2 code reads it, in mills: from the mills column where it is filled, from
     the cents where not yet ("read either"). 4294967295 for no such drink. */
  uint32_t readNew( uint32_t drink ) const noexcept
  {
    if ( drink >= 2 ) return 4294967295u;
    if ( filled[drink] == 1 ) return mills[drink];
    return cents[drink] * 10;
  }

  /* A price written by the v1 code, at most $1000; refused once the cents column is dropped. */
  bool writeOld( uint32_t drink, uint32_t price ) noexcept
  {
    if ( drink >= 2 ) return false;
    if ( price > 100000 ) return false;
    if ( phase == 3 ) return false;
    cents[drink] = price;
    if ( phase >= 1 ) {
      mills[drink] = price * 10;
      filled[drink] = 1;
    }
    return true;
  }

  /* A price written by the v2 code, in mills, at most $1000. While there are cents it writes
     them too, so it refuses a price the cents cannot hold (not a whole number of cents). */
  bool writeNew( uint32_t drink, uint32_t price ) noexcept
  {
    if ( drink >= 2 ) return false;
    if ( price > 1000000 ) return false;
    if ( phase == 3 ) {
      mills[drink] = price;
      return true;
    }
    if ( price % 10 != 0 ) return false;
    cents[drink] = price / 10;
    if ( phase >= 1 ) {
      mills[drink] = price;
      filled[drink] = 1;
    }
    return true;
  }

  /* The backfill of one drink: its mills from its cents, if not yet filled. */
  bool fill( uint32_t drink ) noexcept
  {
    if ( drink >= 2 ) return false;
    if ( phase != 1 ) return false;
    if ( filled[drink] == 1 ) return false;
    mills[drink] = cents[drink] * 10;
    filled[drink] = 1;
    return true;
  }

  /* 0 -> 1: the mills column added, empty. */
  bool expand() noexcept
  {
    if ( phase != 0 ) return false;
    phase = 1;
    return true;
  }

  /* 1 -> 0: the mills column dropped; the cents are still every price. */
  bool unexpand() noexcept
  {
    if ( phase != 1 ) return false;
    phase = 0;
    mills[0] = 0;
    mills[1] = 0;
    filled[0] = 0;
    filled[1] = 0;
    return true;
  }

  /* 1 -> 2: the v2 code reads mills; only once every price is filled. */
  bool switchReads() noexcept
  {
    if ( phase != 1 ) return false;
    if ( filled[0] != 1 ) return false;
    if ( filled[1] != 1 ) return false;
    phase = 2;
    return true;
  }

  /* 2 -> 1. */
  bool unswitchReads() noexcept
  {
    if ( phase != 2 ) return false;
    phase = 1;
    return true;
  }

  /* 2 -> 3: the cents column dropped. */
  bool contract() noexcept
  {
    if ( phase != 2 ) return false;
    phase = 3;
    cents[0] = 0;
    cents[1] = 0;
    return true;
  }

  /* 3 -> 2: the cents column again, from the mills; refused once a price is in mills that
     cents cannot hold. */
  bool uncontract() noexcept
  {
    if ( phase != 3 ) return false;
    if ( mills[0] % 10 != 0 ) return false;
    if ( mills[1] % 10 != 0 ) return false;
    cents[0] = mills[0] / 10;
    cents[1] = mills[1] / 10;
    phase = 2;
    return true;
  }

  /* The phase is one of the four; filled is 0 or 1. Before expand there are no mills. While
     there are cents, they are at most $1000 and a filled price in mills is ten times its
     cents; from the switch on, every price is filled. Once contracted, the cents are gone and a
     price is at most $1000 in mills. */
  bool invariant() const
  {
    return phase <= 3
      && filled[0] <= 1 && filled[1] <= 1
      && ( phase != 0 || ( filled[0] == 0 && filled[1] == 0 && mills[0] == 0 && mills[1] == 0 ) )
      && ( phase == 3 || ( cents[0] <= 100000 && cents[1] <= 100000 ) )
      && ( phase == 3 || filled[0] == 0 || mills[0] == cents[0] * 10 )
      && ( phase == 3 || filled[1] == 0 || mills[1] == cents[1] * 10 )
      && ( phase < 2 || ( filled[0] == 1 && filled[1] == 1 ) )
      && ( phase != 3 || ( cents[0] == 0 && cents[1] == 0 && mills[0] <= 1000000 && mills[1] <= 1000000 ) );
  }

private:
  uint32_t phase;
  uint32_t cents[2];
  uint32_t mills[2];
  uint32_t filled[2];
};

}
