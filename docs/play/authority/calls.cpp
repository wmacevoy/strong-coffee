// Play (authority): an edge that offers every public call of Strong::Shop as it is, one per line,
// and prints what each gives back. Before the script, the owner installs the key from SHOP_KEY
// (the attacker does not see it). At the end it prints a ledger kept outside the shop: coins
// taken, money paid out, and drinks sold, so a robbery is a line anyone can read. Not proved.
//
//   insert CENTS | buy SLOT | takeChange | refund | install KEY | setPrice KEY CENTS
//   restock KEY SLOT PODS | fill KEY ML | restore KEY BALANCE P0 P1 P2 P3 LEVEL OWED PRICE
//   getBalance | getChange | podsIn SLOT | getLevel | getPrice | status | # a comment
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>

#include "strong/shop.h"

static uint32_t n( const char* t ) { return (uint32_t) strtoul( t, nullptr, 10 ); }

int main()
{
  Strong::Shop s;
  const char* key = getenv( "SHOP_KEY" );
  if ( !key || !s.install( n( key ) ) ) { fprintf( stderr, "calls: no owner's key (SHOP_KEY)\n" ); return 2; }
  unsigned long long taken = 0, out = 0, drinks = 0, paidFor = 0;
  char line[512];
  while ( fgets( line, sizeof line, stdin ) ) {
    char w[24], a[10][24] = { "0", "0", "0", "0", "0", "0", "0", "0", "0", "0" };
    int got = sscanf( line, "%23s %23s %23s %23s %23s %23s %23s %23s %23s %23s %23s", w, a[0], a[1], a[2], a[3], a[4],
                      a[5], a[6], a[7], a[8], a[9] );
    if ( got < 1 || w[0] == '#' ) continue;
    line[strcspn( line, "\n" )] = 0;
    printf( "> %-50s ", line );
    uint32_t x[10];
    for ( int i = 0; i < 10; i++ ) x[i] = n( a[i] );
    if ( !strcmp( w, "insert" ) ) { bool t = s.insert( x[0] ); if ( t ) taken += x[0]; printf( "= %s\n", t ? "true" : "false" ); }
    else if ( !strcmp( w, "buy" ) ) {
      uint32_t price = s.getPrice(), r = s.buy( x[0] );
      if ( r == 0 ) { drinks++; paidFor += price; }
      printf( "= %u\n", r );
    }
    else if ( !strcmp( w, "takeChange" ) ) { uint32_t r = s.takeChange(); out += r; printf( "= %u\n", r ); }
    else if ( !strcmp( w, "refund" ) ) { uint32_t r = s.refund(); out += r; printf( "= %u\n", r ); }
    else if ( !strcmp( w, "install" ) ) printf( "= %s\n", s.install( x[0] ) ? "true" : "false" );
    else if ( !strcmp( w, "setPrice" ) ) printf( "= %s\n", s.setPrice( x[0], x[1] ) ? "true" : "false" );
    else if ( !strcmp( w, "restock" ) ) printf( "= %s\n", s.restock( x[0], x[1], x[2] ) ? "true" : "false" );
    else if ( !strcmp( w, "fill" ) ) printf( "= %s\n", s.fill( x[0], x[1] ) ? "true" : "false" );
    else if ( !strcmp( w, "restore" ) )
      printf( "= %s\n", s.restore( x[0], x[1], x[2], x[3], x[4], x[5], x[6], x[7], x[8] ) ? "true" : "false" );
    else if ( !strcmp( w, "getBalance" ) ) printf( "= %u\n", s.getBalance() );
    else if ( !strcmp( w, "getChange" ) ) printf( "= %u\n", s.getChange() );
    else if ( !strcmp( w, "podsIn" ) ) printf( "= %u\n", s.podsIn( x[0] ) );
    else if ( !strcmp( w, "getLevel" ) ) printf( "= %u\n", s.getLevel() );
    else if ( !strcmp( w, "getPrice" ) ) printf( "= %u\n", s.getPrice() );
    else if ( !strcmp( w, "status" ) )
      printf( "= balance %u change %u level %u price %u pods %u %u %u %u\n", s.getBalance(), s.getChange(), s.getLevel(),
              s.getPrice(), s.podsIn( 0 ), s.podsIn( 1 ), s.podsIn( 2 ), s.podsIn( 3 ) );
    else printf( "= unknown call\n" );
  }
  printf( "ledger: coins taken %llu, paid out %llu, drinks sold %llu (at the shop's prices, %llu), still owed %u\n",
          taken, out, drinks, paidFor, s.getBalance() + s.getChange() );
  printf( "ledger: %s\n", out + paidFor <= taken ? "nothing came from nowhere" : "ROBBED: more went out than came in" );
  return 0;
}
