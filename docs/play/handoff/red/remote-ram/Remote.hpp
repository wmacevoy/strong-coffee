/*
  Play (docs/play/2026-12-16-handoff.md): the new end. It keeps the newest checkpoint the old end
  sent and says which version it holds; handed the handoff at the version it holds, it owns the
  filesystem from that checkpoint on. Until then a process started here reads by asking the old end.

  Disk (each step is one atomic write of what it changes: a K4):
    img, iver:  the newest checkpoint taken, as it came, pair( pub( v ), fs ), and its version v;
    owns:       1 from the step it took the handoff: the epoch, here one bit;
    fs, ver:    once it owns, the filesystem and its version, from img, then its own writes;
    base:       the version it took over at;
    req:        how many reads it has asked of the old end: the number of the newest.
  RAM, a process's: has, whether the read it asked has been answered; read, the version it read.

  Nonces: 6 v + 1 its word that it holds version v, 6 r + 3 its r-th read, 6 v + 5 its word that it
  took over at v (odd: the old end's are even).
*/
#pragma once
#include <cstdint>

#include "strong/term.h"

class Remote
{
public:
  Remote() noexcept
  {
    cipher = Strong::Cipher();
    img = Strong::pub( 0 );
    iver = 0;
    owns = 0;
    fs = Strong::pub( 0 );
    ver = 0;
    base = 0;
    req = 0;
    has = 0;
    read = 0;
  }

  /* A process starts here: if it owns, it writes its record and reads at once; if not, it asks the
     old end for a read. */
  Strong::Term act( const Strong::Term& given ) noexcept
  {
    if ( owns == 1 ) {
      if ( ver < 1000000 ) {
        fs = Strong::pair( given, fs );
        ver = ver + 1;
      }
      has = 1;
      read = ver;
      return Strong::pub( 0 );
    }
    if ( req >= 1000000 ) {
      return Strong::pub( 0 );
    }
    req = req + 1;
    has = 0;
    read = 0;
    Strong::Term ask = Strong::pub( req );
    cipher.seal( 6 * req + 3, ask );
    return Strong::pair( Strong::pub( 6 * req + 3 ), ask );
  }

  Strong::Term receive( const Strong::Term& got ) noexcept
  {
    if ( Strong::is_pub( got ) ) {
      if ( Strong::number( got ) == 0 ) {
        /* the power cut: the process and its read are gone; the disk is as it was */
        has = 0;
        read = 0;
        owns = 0; /* RED: the epoch in RAM: after a cut it forwards to the old end again */
      }
      return Strong::pub( 0 );
    }
    Strong::Term nonce = Strong::first( got );
    Strong::Term body = Strong::second( got );
    if ( !Strong::is_pub( nonce ) ) {
      return Strong::pub( 0 );
    }
    uint64_t n = Strong::number( nonce );
    uint64_t v = n / 6;
    if ( n % 6 == 0 && owns == 0 && v < 1000000 ) {
      /* a checkpoint of version v: kept if newer, and said held either way */
      bool ok = cipher.open( n, body );
      if ( ok && Strong::is_pub( Strong::first( body ) ) && Strong::number( Strong::first( body ) ) == v && v >= iver ) {
        img = body;
        iver = v;
        Strong::Term held = Strong::pub( v );
        cipher.seal( 6 * v + 1, held );
        return Strong::pair( Strong::pub( 6 * v + 1 ), held );
      }
      return Strong::pub( 0 );
    }
    if ( n % 6 == 2 && owns == 0 && iver > 0 && v == iver ) {
      /* the handoff at the version held: own from that checkpoint */
      bool ok = cipher.open( n, body );
      if ( ok && Strong::is_pub( body ) && Strong::number( body ) == v ) {
        owns = 1;
        fs = Strong::second( img );
        ver = iver;
        base = iver;
        Strong::Term took = Strong::pub( v );
        cipher.seal( 6 * v + 5, took );
        return Strong::pair( Strong::pub( 6 * v + 5 ), took );
      }
      return Strong::pub( 0 );
    }
    if ( n % 6 == 4 && owns == 0 && has == 0 && req > 0 ) {
      /* an answer to a read: taken only if it answers the newest asked */
      bool ok = cipher.open( n, body );
      if ( ok && Strong::is_pub( Strong::first( body ) ) && Strong::number( Strong::first( body ) ) == req ) {
        has = 1;
        Strong::Term image = Strong::second( body );
        uint64_t rv = Strong::number( Strong::first( image ) );
        read = rv;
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

  uint64_t took_at() const noexcept
  {
    return base;
  }

  /* The checkpoint it took over from (or holds, before). */
  Strong::Term taken() const noexcept
  {
    return img;
  }

  uint64_t answered() const noexcept
  {
    return has;
  }

  uint64_t read_version() const noexcept
  {
    return read;
  }

  bool invariant() const
  {
    return owns <= 1 && has <= 1 && iver < 1000000 && req <= 1000000 && ver <= 1000000
           && ( owns == 0 || ( base == iver && ver >= base ) );
  }

private:
  Strong::Cipher cipher;
  Strong::Term img;
  uint64_t iver;
  uint64_t owns;
  Strong::Term fs;
  uint64_t ver;
  uint64_t base;
  uint64_t req;
  uint64_t has;
  uint64_t read;
};
