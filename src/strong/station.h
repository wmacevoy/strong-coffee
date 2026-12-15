/*
  Station: a Machine with a slot for an operator's Pod (the claudepod play). The pod's grant
  travels with the machine: it is saved and restored with it, through the same ask every part,
  then change any. The station's own rule is what it allows a pod: a cap of at most 5.00, half of
  what the machine may owe. A pod that claims more is refused at the slot.
*/
#pragma once
#include <cstdint>

#include "machine.h"
#include "pod.h"

namespace Strong {

class Station
{
public:
  static const uint32_t ALLOWED = 500;  /* the most cash a pod may hand out at once, in cents */

  Station() noexcept : machine(), pod() {}

  /* A coin put in, as the machine takes it. (A call that changes a part cannot hand its answer
     on, so the answer is read back: taken if the credit moved.) */
  bool insert( uint32_t cents ) noexcept
  {
    uint32_t before = machine.getBalance();
    machine.insert( cents );
    return machine.getBalance() != before;
  }

  /* Pods put in, by a seated pod that may restock; otherwise refused. */
  bool restock( uint32_t slot, uint32_t pods ) noexcept
  {
    if ( pod.mayRestock() == 0 ) return false;
    if ( slot >= 4 ) return false;
    uint32_t before = machine.podsIn( slot );
    machine.restock( slot, pods );
    return pods == 0 || machine.podsIn( slot ) != before;
  }

  /* Everything owed, handed out by the operator: only if it is within the pod's cap; otherwise 0
     and nothing changes. */
  uint32_t refund() noexcept
  {
    if ( machine.getChange() > pod.getCap() ) return 0;
    if ( machine.getBalance() > pod.getCap() - machine.getChange() ) return 0;
    uint32_t all = machine.getBalance() + machine.getChange();
    machine.refund();
    return all;
  }

  /* A pod seated in the slot, if its grant keeps the pod's rule and the station allows its cap. */
  bool seat( uint32_t flag, uint32_t cents ) noexcept
  {
    if ( !pod.fits( flag ) ) return false;
    if ( cents > ALLOWED ) return false;
    pod.restore( flag, cents );
    return true;
  }

  /* A station saved: the machine's save, then the pod's grant. Taken only if all of it keeps
     every rule: the pod and the machine are each asked first, and only then is either changed. */
  bool restore( uint32_t balance, uint32_t p0, uint32_t p1, uint32_t p2, uint32_t p3, uint32_t level, uint32_t owed,
                uint32_t flag, uint32_t cents ) noexcept
  {
    if ( !pod.fits( flag ) ) return false;
    if ( cents > ALLOWED ) return false;
    if ( !machine.fits( balance, p0, p1, p2, p3, level, owed ) ) return false;
    machine.restore( balance, p0, p1, p2, p3, level, owed );
    pod.restore( flag, cents );
    return true;
  }

  uint32_t getBalance() const noexcept { return machine.getBalance(); }
  uint32_t getChange() const noexcept { return machine.getChange(); }
  uint32_t podsIn( uint32_t slot ) const noexcept { return machine.podsIn( slot ); }
  uint32_t mayRestock() const noexcept { return pod.mayRestock(); }
  uint32_t getCap() const noexcept { return pod.getCap(); }

  /* A seated pod never claims more than the station allows. */
  bool invariant() const { return pod.getCap() <= ALLOWED; }

private:
  Machine machine;
  Pod pod;
};

}
