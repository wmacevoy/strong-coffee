/*
  Play (docs/play/2026-12-16-checkpoint.md): the far end. It mounts the logger's checkpoints as
  they arrive, on a disk of its own whose every block write may be the last before the power goes.

  Disk, three blocks, each written whole by one call (a block write is atomic: a K4):
    slot0, slot1: a checkpoint's image each, as it came, pair( pub( nonce ), seal ), so that what
                  is mounted can always be opened again;
    cur:          which slot is mounted.
  RAM: phase, 1 when the slot not mounted holds a newer image, waiting to be switched to.

  Handed an image that opens, under an even nonce past the one mounted, it writes it to the slot not
  mounted (one write). Handed pub( 1 ), the disk's next write, it switches to that slot (one write).
  Handed pub( 0 ), the power is cut: RAM is gone, and the mounted slot is the one cur names.
  It sends nothing.
*/
#pragma once
#include <cstdint>

#include "strong/term.h"

class Mirror
{
public:
  Mirror() noexcept
  {
    cipher = Strong::Cipher();
    slot0 = Strong::pub( 0 );
    slot1 = Strong::pub( 0 );
    cur = 0;
    phase = 0;
    incoming = Strong::pub( 0 );
  }

  /* The image mounted: pub( 0 ) before any. */
  Strong::Term mounted() const noexcept
  {
    if ( cur == 0 ) {
      return slot0;
    }
    return slot1;
  }

  /* The nonce of the checkpoint mounted: 2 * its seq, 0 before any. */
  uint64_t seq() const noexcept
  {
    return Strong::number( Strong::first( mounted() ) );
  }

  Strong::Term receive( const Strong::Term& got ) noexcept
  {
    if ( Strong::is_pub( got ) ) {
      uint64_t n = Strong::number( got );
      if ( n == 0 ) {
        phase = 0;
      }
      if ( n == 1 && phase == 1 ) {
        if ( cur == 0 ) {
          slot0 = incoming;
        } else {
          slot1 = incoming;
        }
        phase = 0;
      }
      return Strong::pub( 0 );
    }
    Strong::Term nonce = Strong::first( got );
    Strong::Term body = Strong::second( got );
    if ( phase == 0 && Strong::is_pub( nonce ) ) {
      uint64_t n = Strong::number( nonce );
      if ( n % 2 == 0 && n > seq() ) {
        bool ok = cipher.open( n, body );
        if ( ok ) {
          /* RED: one slot, written in place, its nonce block first, then (the next write) its seal */
          incoming = got;
          if ( cur == 0 ) {
            slot0 = Strong::pair( nonce, Strong::second( slot0 ) );
          } else {
            slot1 = Strong::pair( nonce, Strong::second( slot1 ) );
          }
          phase = 1;
        }
      }
    }
    return Strong::pub( 0 );
  }

  Strong::Term act( [[maybe_unused]] const Strong::Term& given ) noexcept
  {
    return Strong::pub( 0 );
  }

  bool invariant() const
  {
    return cur <= 1 && phase <= 1;
  }

private:
  Strong::Cipher cipher;
  Strong::Term slot0;
  Strong::Term slot1;
  uint64_t cur;
  uint64_t phase;
  Strong::Term incoming;
};
