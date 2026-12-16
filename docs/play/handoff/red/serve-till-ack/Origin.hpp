/*
  Play (docs/play/2026-12-16-handoff.md): the old end. It owns the filesystem at first: every write
  is its to accept. It copies checkpoints to the remote until the remote holds its version, then
  hands ownership over, and from that step on it accepts nothing.

  Disk (each step is one atomic write of what it changes: a K4):
    fs, ver:  the filesystem (records, newest first, pair( record, older )) and its version, 1 when
              empty; one fs per ver, so a checkpoint of a version is one term.
    owns:     1 while it owns; 0 from the step it sends the handoff. The epoch, here one bit.
    replies:  how many reads it has answered: the nonce of the next answer.
  RAM: acked, the newest version the remote said it holds. A power cut forgets it, and it copies again.

  Nonces, so that no two terms are ever sealed under one: 6 v a checkpoint of version v, 6 v + 2 the
  handoff at v, 6 q + 4 its q-th answer to a read (all its own, even); the remote's are odd.

  The network holds the link, the power and the schedule: pub( 0 ) handed is a power cut, pub( 1 ) its
  next step of the copy (a checkpoint, or the handoff once the remote holds this version).
*/
#pragma once
#include <cstdint>

#include "strong/term.h"

class Origin
{
public:
  Origin() noexcept
  {
    cipher = Strong::Cipher();
    fs = Strong::pub( 0 );
    ver = 1;
    owns = 1;
    replies = 0;
    acked = 0;
  }

  /* A process here writes a record (a knapsack, say): accepted only while it owns. */
  Strong::Term act( const Strong::Term& given ) noexcept
  {
    if ( owns == 0 || ver >= 1000000 ) {
      return Strong::pub( 0 );
    }
    fs = Strong::pair( given, fs );
    ver = ver + 1;
    return Strong::pub( 0 );
  }

  Strong::Term receive( const Strong::Term& got ) noexcept
  {
    if ( Strong::is_pub( got ) ) {
      uint64_t n = Strong::number( got );
      if ( n == 0 ) {
        acked = 0;
        return Strong::pub( 0 );
      }
      if ( n != 1 ) {
        return Strong::pub( 0 );
      }
      if ( owns == 1 && acked != ver ) {
        Strong::Term image = Strong::pair( Strong::pub( ver ), fs );
        cipher.seal( 6 * ver, image );
        return Strong::pair( Strong::pub( 6 * ver ), image );
      }
      /* the remote holds this version: hand over, and stop, in one step; sent again as often as
         asked, the same term each time, from what is on the disk alone */
      /* RED: still owns until the remote says it took over */
      Strong::Term handoff = Strong::pub( ver );
      cipher.seal( 6 * ver + 2, handoff );
      return Strong::pair( Strong::pub( 6 * ver + 2 ), handoff );
    }
    Strong::Term nonce = Strong::first( got );
    Strong::Term body = Strong::second( got );
    if ( !Strong::is_pub( nonce ) ) {
      return Strong::pub( 0 );
    }
    uint64_t n = Strong::number( nonce );
    if ( n % 6 == 1 ) {
      /* the remote holds version n / 6 */
      bool ok = cipher.open( n, body );
      if ( ok && Strong::is_pub( body ) && Strong::number( body ) == n / 6 && n / 6 <= ver ) {
        acked = n / 6;
      }
      return Strong::pub( 0 );
    }
    if ( n % 6 == 5 ) {
      bool took = cipher.open( n, body );
      if ( took && Strong::is_pub( body ) && Strong::number( body ) == n / 6 && n / 6 == ver ) {
        owns = 0;
      }
      return Strong::pub( 0 );
    }
    if ( n % 6 == 3 && owns == 1 && replies < 1000000 ) {
      /* a read forwarded by the remote, request n / 6: answered with that number and the whole fs */
      bool ok = cipher.open( n, body );
      if ( ok && Strong::is_pub( body ) && Strong::number( body ) == n / 6 ) {
        Strong::Term answer = Strong::pair( Strong::pub( n / 6 ), Strong::pair( Strong::pub( ver ), fs ) );
        uint64_t m = 6 * replies + 4;
        replies = replies + 1;
        cipher.seal( m, answer );
        return Strong::pair( Strong::pub( m ), answer );
      }
    }
    return Strong::pub( 0 );
  }

  uint64_t owner() const noexcept
  {
    return owns;
  }

  uint64_t version() const noexcept
  {
    return ver;
  }

  /* What a checkpoint of now would carry. */
  Strong::Term image() const noexcept
  {
    return Strong::pair( Strong::pub( ver ), fs );
  }

  bool invariant() const
  {
    return owns <= 1 && ver >= 1 && ver <= 1000000 && replies <= 1000000 && acked <= ver;
  }

private:
  Strong::Cipher cipher;
  Strong::Term fs;
  uint64_t ver;
  uint64_t owns;
  uint64_t replies;
  uint64_t acked;
};
