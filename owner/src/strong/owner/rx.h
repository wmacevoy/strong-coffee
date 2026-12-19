/*
  The receiving end of the toy exchange: handed a datagram's nonce, it takes the datagram if the
  nonce is not behind the next it expects (and not LAST, so that its count stops rather than wrap).
  It says whether it took one by what it has taken, got(): the step says so, not the caller.
*/
#pragma once
#include <cstdint>

class Rx
{
public:
  static const uint32_t LAST = 4294967295u;

  explicit Rx( uint32_t k ) noexcept : key( k ), next( 1 ), count( 0 ) {}

  /* The key it opens under. */
  uint32_t keyed() const noexcept { return key; }

  /* The least nonce it will take next. */
  uint32_t expects() const noexcept { return next; }

  /* How many datagrams it has taken. */
  uint32_t got() const noexcept { return count; }

  /* A datagram of nonce n: taken (got() one more) if n is not behind expects(), else nothing. */
  void take( uint32_t n ) noexcept
  {
    if ( n >= next && n < LAST && count < LAST ) {
      next = n + 1;
      count = count + 1;
    }
  }

  /* Not copied (an end is never copied). Its assignment cannot be deleted too: the prover refuses an operator. */
  Rx( const Rx& ) = delete;

  bool invariant() const { return next >= 1; }

private:
  uint32_t key;
  uint32_t next;
  uint32_t count;
};
