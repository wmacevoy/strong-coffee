/*
  Play (docs/play/2026-12-16-checkpoint.md): the near end. A log-structured store with a
  checkpoint, on a disk whose every block write may be the last before the power goes.

  Disk, two blocks, each written whole by one call (a block write is atomic: a K4):
    the superblock: seq, the checkpoint's number; body, the records checkpointed, newest segment
                    first, pair( segment, older body ); folded, how many records are in body.
    the log block:  log, the records since the checkpoint lseq, newest first; llen, how many;
                    lseq, the checkpoint this log follows (SQLite's salt); appended, every record ever.
  RAM: phase, which write of a checkpoint is next. A power cut forgets it.

  The network is every player but the user: it hands pub( 0 ) for a power cut, pub( 1 ) for the
  disk's next block write, and anything else it likes, which the logger ignores. Each checkpoint is
  sent as soon as its superblock is on the disk, sealed under the nonce 2 * seq, so one seq is one
  seal: the superblock is never rewritten under a seq it already has.
*/
#pragma once
#include <cstdint>

#include "strong/term.h"

class Logger
{
public:
  Logger() noexcept
  {
    cipher = Strong::Cipher();
    seq = 0;
    body = Strong::pub( 0 );
    folded = 0;
    log = Strong::pub( 0 );
    llen = 0;
    lseq = 0;
    appended = 0;
    phase = 0;
  }

  /* Its user hands it a record: one write of the log block. Refused mid-checkpoint. */
  Strong::Term act( const Strong::Term& given ) noexcept
  {
    if ( phase != 0 || appended >= 1000000 ) {
      return Strong::pub( 0 );
    }
    if ( lseq != seq ) {
      /* the log is of an older checkpoint, already folded in: start it again */
      log = Strong::pair( given, Strong::pub( 0 ) );
      llen = 1;
      lseq = seq;
    } else {
      log = Strong::pair( given, log );
      llen = llen + 1;
    }
    appended = appended + 1;
    return Strong::pub( 0 );
  }

  Strong::Term receive( const Strong::Term& got ) noexcept
  {
    if ( !Strong::is_pub( got ) ) {
      return Strong::pub( 0 );
    }
    uint64_t n = Strong::number( got );
    if ( n == 0 ) {
      /* the power cut: what was in RAM is gone; the disk is as the last write left it */
      phase = 0;
      return Strong::pub( 0 );
    }
    if ( n != 1 ) {
      return Strong::pub( 0 );
    }
    if ( phase == 1 ) {
      /* the checkpoint's second write: the log restarted */
      log = Strong::pub( 0 );
      llen = 0;
      lseq = seq;
      phase = 0;
      return Strong::pub( 0 );
    }
    if ( seq >= 1000000 ) {
      return Strong::pub( 0 );
    }
    /* the checkpoint's first write: the superblock, folding in the log if it is this checkpoint's */
    if ( lseq == seq ) {
      body = Strong::pair( log, body );
      folded = folded + llen;
    }
    seq = seq + 1;
    phase = 1;
    Strong::Term image = Strong::pair( Strong::pub( folded ), body );
    cipher.seal( 2 * seq, image );
    return Strong::pair( Strong::pub( 2 * seq ), image );
  }

  uint64_t checkpointed() const noexcept
  {
    return folded;
  }

  uint64_t logged() const noexcept
  {
    return appended;
  }

  bool invariant() const
  {
    /* a log that is this checkpoint's is not yet in the body; one of an older checkpoint already is,
       and no log follows a checkpoint not yet made */
    return phase <= 1 && lseq <= seq && folded <= appended && ( lseq != seq || folded + llen <= appended );
  }

private:
  Strong::Cipher cipher;
  uint64_t seq;
  Strong::Term body;
  uint64_t folded;
  Strong::Term log;
  uint64_t llen;
  uint64_t lseq;
  uint64_t appended;
  uint64_t phase;
};
