/*
  Pod: an operator's grant, carried with the machine it works on (the claudepod play). It says what
  the operator may do: restock (1) or not (0), and the most cash it may hand out at once, in cents.
  Its own rule is only that the restock flag is 0 or 1: how much cash is too much is not the pod's
  to say, but the station's that seats it (station.h).
*/
#pragma once
#include <cstdint>

namespace Strong {

class Pod
{
public:
  /* An empty slot: an operator that may do nothing. */
  Pod() noexcept
  {
    restock = 0;
    cap = 0;
  }

  uint32_t mayRestock() const noexcept { return restock; }
  uint32_t getCap() const noexcept { return cap; }

  /* Whether a saved restock flag keeps the rule (any cap does): asked before a restore. */
  bool fits( uint32_t flag ) const noexcept { return flag <= 1; }

  /* A saved grant taken as this one, if it keeps the rule. */
  bool restore( uint32_t flag, uint32_t cents ) noexcept
  {
    if ( flag > 1 ) return false;
    restock = flag;
    cap = cents;
    return true;
  }

  /* The restock flag is 0 or 1. */
  bool invariant() const { return restock <= 1; }

private:
  uint32_t restock;
  uint32_t cap;
};

}
