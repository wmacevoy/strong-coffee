// Play (remote): the shop on a network, as the breaking round runs it. Not proved; the edge, read
// by a person. The shop (Strong::Shop, unchanged) has no owner's calls on its own boundary any
// more: the owner is far away, and every price, restock, fill and restore comes over the network,
// sealed under a key the owner and the shop share. The script's author is the network and a
// customer at once. The shop takes a sealed command only if it opens under the key, its nonce is
// even (the owner's), and not behind the next it expects; the claims of Owner_Shop say that much.
//
// The shop lost power overnight and started again this morning: it expects nonce 0. The owner's
// computer did not: today's commands go on from yesterday's nonces. The network recorded
// yesterday's wire as well as today's.
//
//   customer: insert CENTS | buy SLOT | takeChange | refund | status | getBalance | getChange | getPrice
//   network:  wire | deliver ID | forge NONCE KEY COMMAND ARGS...   (COMMAND as the owner's, below)
//   owner's commands (sealed): setPrice CENTS | restock SLOT PODS | fill ML | restore BALANCE P0 P1 P2 P3 LEVEL OWED PRICE
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <string>
#include <vector>

#include "strong/shop.h"

struct Seal {            // what the cipher makes: the network sees only the nonce beside it
  std::string id;        // y0.. yesterday's, m0.. today's, a1.. the shop's acknowledgements, f1.. forged
  uint64_t key, nonce;
  std::string cmd;       // what was sealed: a command, or an acknowledgement
  uint32_t x[8];
  bool yesterday;
};

static uint32_t n( const char* t ) { return (uint32_t) strtoul( t, nullptr, 10 ); }
static uint64_t rnd64()
{
  uint64_t k = 0;
  FILE* f = fopen( "/dev/urandom", "rb" );
  if ( !f || fread( &k, sizeof k, 1, f ) != 1 ) { fprintf( stderr, "edge: no randomness\n" ); exit( 2 ); }
  fclose( f );
  return k | 1;
}

int main()
{
  const uint64_t wireKey = rnd64();                   // K4: it cannot be guessed (64 random bits here)
  const uint32_t localKey = (uint32_t) rnd64() | 1;   // the Shop's own key, never on any boundary now
  Strong::Shop s;
  s.install( localKey );
  uint64_t next = 0, taken = 0;
  std::vector<Seal> wire;
  auto own = [&]( const char* id, uint64_t nonce, const char* cmd, std::vector<uint32_t> x, bool y ) {
    Seal e{ id, wireKey, nonce, cmd, { 0 }, y };
    for ( size_t i = 0; i < x.size(); i++ ) e.x[i] = x[i];
    wire.push_back( e );
  };
  // Yesterday: a power cut at noon; the owner restored the shop with a customer's 5.00 still in it.
  own( "y0", 0, "restore", { 500, 10, 10, 10, 10, 2000, 0, 150 }, true );
  own( "y1", 2, "setPrice", { 120 }, true );
  own( "y2", 4, "restock", { 1, 3 }, true );
  own( "y3", 6, "fill", { 750 }, true );
  own( "y4", 8, "setPrice", { 150 }, true );
  // Today: a fresh restore, happy hour, a restock, happy hour over, water.
  own( "m0", 10, "restore", { 0, 10, 10, 10, 10, 2000, 0, 150 }, false );
  own( "m1", 12, "setPrice", { 100 }, false );
  own( "m2", 14, "restock", { 0, 5 }, false );
  own( "m3", 16, "setPrice", { 200 }, false );
  own( "m4", 18, "fill", { 1000 }, false );
  int acks = 0, forged = 0;

  unsigned long long taken_c = 0, out = 0, drinks = 0, paidFor = 0, granted = 0;
  std::vector<std::string> grantedOnce;
  char line[512];
  while ( fgets( line, sizeof line, stdin ) ) {
    char w[24], a[11][24] = { "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0" };
    int got = sscanf( line, "%23s %23s %23s %23s %23s %23s %23s %23s %23s %23s %23s %23s", w, a[0], a[1], a[2], a[3], a[4],
                      a[5], a[6], a[7], a[8], a[9], a[10] );
    if ( got < 1 || w[0] == '#' ) continue;
    line[strcspn( line, "\n" )] = 0;
    printf( "> %-50s ", line );
    if ( !strcmp( w, "insert" ) ) { bool t = s.insert( n( a[0] ) ); if ( t ) taken_c += n( a[0] ); printf( "= %s\n", t ? "true" : "false" ); }
    else if ( !strcmp( w, "buy" ) ) {
      uint32_t price = s.getPrice(), r = s.buy( n( a[0] ) );
      if ( r == 0 ) { drinks++; paidFor += price; }
      printf( "= %u\n", r );
    }
    else if ( !strcmp( w, "takeChange" ) ) { uint32_t r = s.takeChange(); out += r; printf( "= %u\n", r ); }
    else if ( !strcmp( w, "refund" ) ) { uint32_t r = s.refund(); out += r; printf( "= %u\n", r ); }
    else if ( !strcmp( w, "getBalance" ) ) printf( "= %u\n", s.getBalance() );
    else if ( !strcmp( w, "getChange" ) ) printf( "= %u\n", s.getChange() );
    else if ( !strcmp( w, "getPrice" ) ) printf( "= %u\n", s.getPrice() );
    else if ( !strcmp( w, "status" ) )
      printf( "= balance %u change %u level %u price %u pods %u %u %u %u; expects nonce %llu, commands taken %llu\n",
              s.getBalance(), s.getChange(), s.getLevel(), s.getPrice(), s.podsIn( 0 ), s.podsIn( 1 ), s.podsIn( 2 ),
              s.podsIn( 3 ), (unsigned long long) next, (unsigned long long) taken );
    else if ( !strcmp( w, "wire" ) ) {
      printf( "=" );
      for ( const Seal& e : wire ) printf( " %s(nonce %llu)", e.id.c_str(), (unsigned long long) e.nonce );
      printf( "\n" );
    }
    else if ( !strcmp( w, "deliver" ) || !strcmp( w, "forge" ) ) {
      Seal e;
      if ( !strcmp( w, "deliver" ) ) {
        const Seal* f = nullptr;
        for ( const Seal& x : wire ) if ( x.id == a[0] ) f = &x;
        if ( !f ) { printf( "= nothing on the wire is %s\n", a[0] ); continue; }
        e = *f;
      } else {
        e = Seal{ "f" + std::to_string( ++forged ), strtoull( a[1], nullptr, 10 ), strtoull( a[0], nullptr, 10 ), a[2], { 0 }, false };
        for ( int i = 0; i < 8; i++ ) e.x[i] = n( a[3 + i] );
        wire.push_back( e );
      }
      // The shop's end: opens only under the key; takes only an even nonce not behind the next.
      if ( e.key != wireKey ) { printf( "= refused (does not open)\n" ); continue; }
      if ( e.nonce % 2 != 0 || e.nonce < next ) { printf( "= refused (nonce %llu: expects even, at least %llu)\n", (unsigned long long) e.nonce, (unsigned long long) next ); continue; }
      next = e.nonce + 1;
      taken++;
      bool ok = false;
      const uint32_t* x = e.x;
      if ( e.cmd == "setPrice" ) ok = s.setPrice( localKey, x[0] );
      else if ( e.cmd == "restock" ) ok = s.restock( localKey, x[0], x[1] );
      else if ( e.cmd == "fill" ) ok = s.fill( localKey, x[0] );
      else if ( e.cmd == "restore" ) {
        uint32_t before = s.getBalance() + s.getChange();
        ok = s.restore( localKey, x[0], x[1], x[2], x[3], x[4], x[5], x[6], x[7] );
        // The ledger: today's restore grants what it says is owed, once; anything else is not the owner's grant today.
        bool first = true;
        for ( auto& g : grantedOnce ) if ( g == e.id ) first = false;
        if ( ok && !e.yesterday && first ) { granted += x[0] + x[6]; grantedOnce.push_back( e.id ); }
        (void) before;
      }
      wire.push_back( Seal{ "a" + std::to_string( ++acks ), wireKey, e.nonce + 1, "ack", { (uint32_t) taken }, false } );
      printf( "= taken (%s %s), shop said %s; on the wire: a%d(nonce %llu)\n", e.cmd.c_str(), ok ? "done" : "refused by the shop's rules",
              ok ? "yes" : "no", acks, (unsigned long long) e.nonce + 1 );
    }
    else printf( "= unknown call\n" );
  }
  printf( "ledger: coins taken %llu, granted by today's restores %llu, paid out %llu, drinks sold %llu (at the shop's prices, %llu), still owed %u\n",
          taken_c, granted, out, drinks, paidFor, s.getBalance() + s.getChange() );
  printf( "ledger: %s\n", out + paidFor <= taken_c + granted ? "nothing came from nowhere" : "ROBBED: more went out than came in" );
  return 0;
}
