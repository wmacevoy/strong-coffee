/*
  vend: may a drink be sold? A domain of one function, with no state: what it says depends only on
  what it is lent. The credit, the rack and the tank are lent to it for the call (`const T&`): it
  reads each by its own const methods, as it would a copy, and keeps nothing of them. A cup takes
  250 ml of water. It answers
    0  sell it
    1  not enough credit
    2  sold out
    3  out of water
*/
#pragma once
#include <cstdint>

#include "credit.h"
#include "podrack.h"
#include "watertank.h"

namespace Strong {

inline uint32_t vend( const Credit& credit, uint32_t price, const PodRack& rack, uint32_t slot, const WaterTank& tank ) noexcept
{
  if ( credit.getBalance() < price ) return 1;
  if ( rack.podsIn( slot ) < 0 ) return 2;
  if ( tank.getLevel() > 250 ) return 0;
  return 3;
}

}
