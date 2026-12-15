/*
  WaterTank: the water for brewing. Its rule: it holds at most 2000 ml.
*/
#pragma once
#include <cstdint>

namespace Strong {

class WaterTank
{
public:
  WaterTank() noexcept { level = 2000; }

  uint32_t getLevel() const noexcept { return level; }

  /* Water poured in; what does not fit runs over. */
  void fill( uint32_t ml ) noexcept
  {
    if ( ml > 2000 - level ) {
      level = 2000;
    } else {
      level = level + ml;
    }
  }

  /* Water drawn for a cup, if there is that much. */
  bool draw( uint32_t ml ) noexcept
  {
    if ( level < ml ) return false;
    level = level - ml;
    return true;
  }

  /* Whether a saved level keeps the rule: asked before a restore, which changes nothing. */
  bool fits( uint32_t ml ) const noexcept { return ml <= 2000; }

  /* A saved level taken as the level, if it keeps the rule. A forged one is refused, and nothing
     changes. */
  bool restore( uint32_t ml ) noexcept
  {
    if ( ml > 2000 ) return false;
    level = ml;
    return true;
  }

  /* It never holds more than 2000 ml. */
  bool invariant() const { return level <= 2000; }

private:
  uint32_t level;
};

}
