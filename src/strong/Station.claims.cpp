/*
  What is claimed of Station (the claudepod play): a Machine with a slot for an operator's Pod.
  Each loop is over every 32-bit number; Lean checks a proof of it (Station.claims-proof.lean).
*/
#include <cstdint>

#include "src/strong/station.h"

#include "forall.h"

/* A pod is seated only if its grant keeps the pod's rule (restock 0 or 1) and its cap is at most
   what the station allows (5.00); a pod that claims more is refused, and the slot stays empty. */
CLAIM( a_pod_claiming_more_than_allowed_is_refused )
{
  for ( uint32_t r : all<uint32_t>() ) {
    for ( uint32_t cap : all<uint32_t>() ) {
      Strong::Station s;
      s.seat( r, cap );
      HOLDS( ( r <= 1 && cap <= 500 ) || ( s.getCap() == 0 && s.mayRestock() == 0 ) );
      HOLDS( r > 1 || cap > 500 || ( s.getCap() == cap && s.mayRestock() == r ) );
    }
  }
}

/* A station restored with a good machine save and a pod claiming more than allowed is refused,
   and the station it was handed to, a coin already in, is as it was. */
CLAIM( a_greedy_pod_is_refused_with_its_machine )
{
  for ( uint32_t coin : all<uint32_t>() ) {
    for ( uint32_t cap : all<uint32_t>() ) {
      Strong::Station was;
      was.insert( coin );
      Strong::Station s;
      s.insert( coin );
      s.restore( 0, 10, 10, 10, 10, 2000, 0, 1, cap );
      HOLDS( cap <= 500 || ( s.getBalance() == was.getBalance() && s.getCap() == 0 && s.mayRestock() == 0 ) );
      HOLDS( cap > 500 || ( s.getBalance() == 0 && s.getCap() == cap && s.mayRestock() == 1 ) );
    }
  }
}

/* A forged machine save (more water than the tank holds) seats no pod, however modest the pod. */
CLAIM( a_forged_machine_save_seats_no_pod )
{
  for ( uint32_t level : all<uint32_t>() ) {
    Strong::Station s;
    s.restore( 0, 10, 10, 10, 10, level, 0, 1, 500 );
    HOLDS( level <= 2000 || ( s.getCap() == 0 && s.mayRestock() == 0 ) );
  }
}

/* An operator hands out a coin's refund only if the coin is within its pod's cap. */
CLAIM( a_refund_is_within_the_pods_cap )
{
  for ( uint32_t cap : all<uint32_t>() ) {
    Strong::Station s;
    s.seat( 0, cap );
    s.insert( 100 );
    s.refund();
    HOLDS( cap < 100 || cap > 500 || s.getBalance() == 0 );
    HOLDS( ( cap >= 100 && cap <= 500 ) || s.getBalance() == 100 );
  }
}
