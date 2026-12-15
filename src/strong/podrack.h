/*
  PodRack: the pods in the machine's four slots. Its rule: a slot holds at most 10.
*/
#pragma once
#include <cstdint>

namespace Strong {

class PodRack
{
public:
  PodRack() noexcept
  {
    count[0] = 10;
    count[1] = 10;
    count[2] = 10;
    count[3] = 10;
  }

  /* How many pods are in a slot (none, for a slot there is not). */
  uint32_t podsIn( uint32_t slot ) const noexcept
  {
    if ( slot >= 4 ) return 0;
    return count[slot];
  }

  /* One pod taken from a slot, to brew. */
  bool take( uint32_t slot ) noexcept
  {
    if ( slot >= 4 ) return false;
    if ( count[slot] == 0 ) return false;
    count[slot] = count[slot] - 1;
    return true;
  }

  /* Pods put in a slot, if they fit. */
  bool restock( uint32_t slot, uint32_t pods ) noexcept
  {
    if ( slot >= 4 ) return false;
    if ( pods > 10 - count[slot] ) return false;
    count[slot] = count[slot] + pods;
    return true;
  }

  /* Whether saved counts keep the rule: asked before a restore, which changes nothing. */
  bool fits( uint32_t p0, uint32_t p1, uint32_t p2, uint32_t p3 ) const noexcept
  {
    return p0 <= 10 && p1 <= 10 && p2 <= 10 && p3 <= 10;
  }

  /* Saved counts taken as the four slots', if every one keeps the rule. Forged ones are refused,
     and nothing changes. */
  bool restore( uint32_t p0, uint32_t p1, uint32_t p2, uint32_t p3 ) noexcept
  {
    if ( p0 > 10 || p1 > 10 || p2 > 10 || p3 > 10 ) return false;
    count[0] = p0;
    count[1] = p1;
    count[2] = p2;
    count[3] = p3;
    return true;
  }

  /* No slot holds more than 10. */
  bool invariant() const { return count[0] <= 10 && count[1] <= 10 && count[2] <= 10 && count[3] <= 10; }

private:
  uint32_t count[4];
};

}
