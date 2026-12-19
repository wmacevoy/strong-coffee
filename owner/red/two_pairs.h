/*
  RED: an owner that holds a second sending end under the same key, and replies by each in
  turn: each seals from nonce 1, so one nonce comes twice under the key. Expected: run small false
  (one_reply_to_each_datagram_taken: one datagram, two replies, both nonce 1), and its proof does
  not hold.
*/
/*
  The owner of an exchange's two ends: a Link holds a Tx and an Rx as parts, the key they share,
  and the receive buffer (the slot) a datagram's payload lands in. It is proved with the ends as
  its parts, seen through their laws alone, so that what is stated trust of a program that holds
  ends is a property of the Link, proved:

  - the ends are called in the order the exchange allows: a reply (Tx's act) only to a datagram Rx
    took, one each (the invariant, `tx.sent() <= taken`);
  - no end is copied: a part is never copied, assigned or handed on (the prover refuses it);
  - one pair of ends per key: the key is the Link's, both ends are made with it in the Link's
    constructor, and only the one Tx seals under it, so no nonce comes twice (the invariant, and
    claims/Link.claims.cpp);
  - a payload reaches the Link as a window lent for this call; the Link reads its slot only when
    the step says the datagram was taken in this call (Rx's got() moved), and else wipes it.
*/
#pragma once
#include <cstdint>
#include <cstring>

/* (the ends first: subarray.h ends with #undef pre, which a -Dpre(condition)= build of them needs) */
#include "strong/owner/rx.h"
#include "strong/owner/tx.h"
#include "strong/subarray.h"

class Link
{
public:
  static const uint64_t SLOT = 16;
  static const uint32_t LAST = 4294967295u;

  explicit Link( uint32_t k ) noexcept : key( k ), tx( k ), tx2( k ), rx( k ), taken( 0 ), turn( 0 ), slot() {}

  /* A datagram: its nonce, and its payload, lent for this call. 1 if Rx took it, and the payload
     is then what the slot holds; 0 if not, and the slot holds nothing. */
  uint32_t deliver( uint32_t n, Strong::subarray<const unsigned char*> payload ) noexcept
  {
    if ( payload.size() != SLOT || taken == LAST ) {
      memset( slot, 0, sizeof( slot ) );
      return 0;
    }
    payload.copy( slot, 0, SLOT );
    uint32_t before = rx.got();
    rx.take( n );
    if ( rx.got() != before ) {
      taken = taken + 1;
      return 1;
    }
    memset( slot, 0, sizeof( slot ) );
    return 0;
  }

  /* A reply to a datagram taken and not yet answered: the nonce it is sealed under, or 0 when
     nothing is owed a reply. */
  uint32_t reply() noexcept
  {
    if ( turn == 1 && tx2.sent() < taken && tx2.sent() < LAST ) {
      turn = 0;
      tx2.act();
      return tx2.sent();
    }
    if ( tx.sent() < taken ) {
      turn = 1;
      tx.act();
      return tx.sent();
    }
    return 0;
  }

  /* The i-th byte of the slot: of the payload last taken, or 0. */
  unsigned char at( uint64_t i ) const noexcept
  {
    if ( i < SLOT ) {
      return slot[i];
    }
    return 0;
  }

  /* The key the Link and both its ends hold. */
  uint32_t keyed() const noexcept { return key; }

  /* Not copied (an owner is never copied: a copy holds the same key and seals the same nonces). Its assignment cannot be deleted too: the prover refuses an operator. */
  Link( const Link& ) = delete;

  bool invariant() const { return tx.keyed() == key && tx.sent() <= taken && turn <= 1; }

private:
  uint32_t key;
  Tx tx;
  Tx tx2;
  Rx rx;
  uint32_t taken;
  uint32_t turn;
  unsigned char slot[16];
};
