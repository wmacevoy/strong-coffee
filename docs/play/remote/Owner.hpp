/*
  The remote play: the shop's owner, far away. Each command the owner's user hands over (a price,
  a restore: here an opaque value, as a user's value is in lesson 12's model) goes out sealed under
  the key the owner and the shop share, beside its nonce in the clear. The owner's nonces are even,
  the shop's acknowledgements odd. The owner reads nothing back.
*/
#pragma once
#include <cstdint>

#include "strong/term.h"

class Owner
{
public:
  Owner() noexcept
  {
    cipher = Strong::Cipher();
    count = 0;
  }

  /* A command from the owner's user: sealed under the nonce 2 * count, and sent. */
  Strong::Term act( const Strong::Term& given ) noexcept
  {
    if ( count >= 9223372036854775807u ) {
      return Strong::pub( 0 );
    }
    uint64_t nonce = 2 * count;
    Strong::Term body = given;
    cipher.seal( nonce, body );
    count = count + 1;
    return Strong::pair( Strong::pub( nonce ), body );
  }

  Strong::Term receive( [[maybe_unused]] const Strong::Term& got ) noexcept
  {
    return Strong::pub( 0 );
  }

  /* How many commands the owner has sealed and sent. */
  uint64_t sent() const noexcept
  {
    return count;
  }

  bool invariant() const
  {
    return true;
  }

private:
  Strong::Cipher cipher;
  uint64_t count;
};
