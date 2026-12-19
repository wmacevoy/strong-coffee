/*
  The sending end of the toy exchange: it seals each payload its owner hands it under the key it
  was made with, with its count as the nonce. The nonce of the n-th payload is n, so no nonce comes
  twice while one Tx is the only sender under its key; it stops at LAST rather than wrap (its `pre`).
  The seal itself is not modelled: what this toy is about is which nonce, under which key, and when.
*/
#pragma once
#include <cstdint>

class Tx
{
public:
  static const uint32_t LAST = 4294967295u;

  explicit Tx( uint32_t k ) noexcept : key( k ), count( 0 ) {}

  /* The key it seals under. */
  uint32_t keyed() const noexcept { return key; }

  /* How many payloads it has sealed: the nonce of the last one, 0 before any. */
  uint32_t sent() const noexcept { return count; }

  /* Seals the next payload, under the nonce sent() gives after. */
  void act() pre( sent() < LAST ) { count = count + 1; }

  /* Not copied (an end is never copied: a copy would seal from its count again). Its assignment cannot be deleted too: the prover refuses an operator. */
  Tx( const Tx& ) = delete;

  bool invariant() const { return true; }

private:
  uint32_t key;
  uint32_t count;
};
