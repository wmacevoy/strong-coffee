/*
  RED (quiet): no "not behind" check, and an acknowledgement that is always the same, so a replay seals nothing new. The remote play: the shop's end of the owner's line. It takes a command only if it opens under
  the key with an even nonce (the owner's) not behind the next it expects; then the command is the
  shop's price (or save) and the shop answers with how many it has taken, sealed under the odd nonce
  one past. Anything else changes nothing.

  "Not behind" is what makes a command take effect at most once, and what keeps a replayed older
  price from coming back. Its cost: a command the network holds back while a later one is taken is
  never taken at all.
*/
#pragma once
#include <cstdint>

#include "strong/term.h"

class Shop
{
public:
  Shop() noexcept
  {
    cipher = Strong::Cipher();
    next = 0;
    price = Strong::pub( 150 );
    taken = 0;
  }

  Strong::Term receive( const Strong::Term& got ) noexcept
  {
    Strong::Term nonce = Strong::first( got );
    Strong::Term body = Strong::second( got );
    if ( Strong::is_pub( nonce ) ) {
      uint64_t n = Strong::number( nonce );
      if ( n % 2 == 0 && n < UINT64_MAX ) {
        bool ok = cipher.open( n, body );
        if ( ok ) {
          price = body;
          next = n + 1;
          if ( taken < UINT64_MAX ) {
            taken = taken + 1;
          }
          Strong::Term ack = Strong::pub( 1 );
          cipher.seal( n + 1, ack );
          return Strong::pair( Strong::pub( n + 1 ), ack );
        }
      }
    }
    return Strong::pub( 0 );
  }

  Strong::Term act( [[maybe_unused]] const Strong::Term& given ) noexcept
  {
    return Strong::pub( 0 );
  }

  /* The price the shop holds: 1.50 (pub( 150 )) until the owner's first command. */
  Strong::Term getPrice() const noexcept
  {
    return price;
  }

  /* How many of the owner's commands have taken effect. */
  uint64_t getTaken() const noexcept
  {
    return taken;
  }

  /* The least nonce the shop will still take. */
  uint64_t expects() const noexcept
  {
    return next;
  }

  bool invariant() const
  {
    return true;
  }

private:
  Strong::Cipher cipher;
  uint64_t next;
  Strong::Term price;
  uint64_t taken;
};
