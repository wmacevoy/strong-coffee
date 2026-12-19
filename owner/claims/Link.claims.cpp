/*
  What is claimed of Link, the owner of an exchange's two ends: each trust that a program holding
  ends states today, said as a property of the owner. Lean checks a proof of it
  (proofs/LinkClaimsProof.lean); each red owner of red/ fails one (red.sh).

  Each claim makes its Link in the innermost loop's body: a claim over every Link there is
  (`for ( Link l : all<Link>() )`) is what is meant, and today's prover writes it in Lean without
  the parts' types, which does not compile (OWNER.md, "What the prover needs", 1).
*/
#include <cstdint>
#include <vector>

#include "strong/owner/link.h"
#include "strong/subarray.h"

#include "forall.h"

/* The order: a new Link has taken nothing, so it replies nothing. */
CLAIM( a_new_link_replies_nothing )
{
  for ( uint32_t k : all<uint32_t>() ) {
    Link l( k );
    uint32_t r = l.reply();
    HOLDS( r == 0 );
  }
}

/* The order: one datagram taken, one reply; a second reply waits for a second datagram. */
CLAIM( one_reply_to_each_datagram_taken )
{
  for ( const std::vector<unsigned char>& b : every_bytes( 16 ) ) {
    Link l( 7 );
    uint32_t t = l.deliver( 1, Strong::subarray<const unsigned char*>( b.data(), b.size() ) );
    uint32_t a = l.reply();
    uint32_t c = l.reply();
    HOLDS( t == 1 && a == 1 && c == 0 );
  }
}

/* One pair of ends per key: two datagrams, of any nonces, each taken or not, and the two replies
   are under two nonces, the second above the first, or the second is none. */
CLAIM( a_nonce_never_comes_twice )
{
  for ( uint32_t n1 : all<uint32_t>() ) {
    for ( uint32_t n2 : all<uint32_t>() ) {
      for ( const std::vector<unsigned char>& b : every_bytes( 16 ) ) {
        Link l( 7 );
        uint32_t t1 = l.deliver( n1, Strong::subarray<const unsigned char*>( b.data(), b.size() ) );
        uint32_t t2 = l.deliver( n2, Strong::subarray<const unsigned char*>( b.data(), b.size() ) );
        uint32_t a = l.reply();
        uint32_t c = l.reply();
        HOLDS( t1 <= 1 && t2 <= 1 );
        HOLDS( c == 0 || a < c );
      }
    }
  }
}

/* One pair of ends per key, as a run: datagrams 1 and 2 taken, and the replies are sealed under
   nonces 1 and 2. */
CLAIM( two_replies_two_nonces )
{
  for ( const std::vector<unsigned char>& b : every_bytes( 16 ) ) {
    Link l( 7 );
    uint32_t t1 = l.deliver( 1, Strong::subarray<const unsigned char*>( b.data(), b.size() ) );
    uint32_t t2 = l.deliver( 2, Strong::subarray<const unsigned char*>( b.data(), b.size() ) );
    uint32_t a = l.reply();
    uint32_t c = l.reply();
    HOLDS( t1 == 1 && t2 == 1 );
    HOLDS( a == 1 && c == 2 );
  }
}

/* The slot: a datagram taken first (its payload in the slot), then one of any nonce. Refused, and
   nothing of either payload is readable; taken, and the slot is the payload lent in that call. */
CLAIM( the_slot_is_read_only_when_taken_in_this_call )
{
  for ( uint32_t n : all<uint32_t>() ) {
    for ( const std::vector<unsigned char>& b : every_bytes( 16 ) ) {
      Link l( 7 );
      uint32_t first = l.deliver( 1, Strong::subarray<const unsigned char*>( b.data(), b.size() ) );
      uint32_t took = l.deliver( n, Strong::subarray<const unsigned char*>( b.data(), b.size() ) );
      HOLDS( first == 1 );
      HOLDS( took == 1 || ( l.at( 0 ) == 0 && l.at( 1 ) == 0 && l.at( 2 ) == 0 && l.at( 3 ) == 0 &&
                    l.at( 4 ) == 0 && l.at( 5 ) == 0 && l.at( 6 ) == 0 && l.at( 7 ) == 0 &&
                    l.at( 8 ) == 0 && l.at( 9 ) == 0 && l.at( 10 ) == 0 && l.at( 11 ) == 0 &&
                    l.at( 12 ) == 0 && l.at( 13 ) == 0 && l.at( 14 ) == 0 && l.at( 15 ) == 0 ) );
      HOLDS( took == 0 || ( l.at( 0 ) == b[0] && l.at( 1 ) == b[1] && l.at( 2 ) == b[2] && l.at( 3 ) == b[3] &&
                    l.at( 4 ) == b[4] && l.at( 5 ) == b[5] && l.at( 6 ) == b[6] && l.at( 7 ) == b[7] &&
                    l.at( 8 ) == b[8] && l.at( 9 ) == b[9] && l.at( 10 ) == b[10] && l.at( 11 ) == b[11] &&
                    l.at( 12 ) == b[12] && l.at( 13 ) == b[13] && l.at( 14 ) == b[14] &&
                    l.at( 15 ) == b[15] ) );
    }
  }
}
