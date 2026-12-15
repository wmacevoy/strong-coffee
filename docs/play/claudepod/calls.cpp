// Play (claudepod): a second edge that offers every public call of Strong::Machine as it is, one
// per line, and prints what each gives back. It is the reach of an agent that stays put: what it
// may send is exactly the boundary sheet (sheet.md). Not proved, not part of the lesson.
//
//   insert CENTS | buy SLOT PRICE | takeChange | refund | restock SLOT PODS | fill ML
//   restore BALANCE P0 P1 P2 P3 LEVEL OWED | getBalance | getChange | podsIn SLOT | getLevel | status
//   # a comment
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>

#include "strong/machine.h"

static uint32_t n( const char* t ) { return (uint32_t) strtoul( t, nullptr, 10 ); }

int main()
{
  Strong::Machine m;
  char line[256];
  while ( fgets( line, sizeof line, stdin ) ) {
    char w[24], a[7][24] = { "0", "0", "0", "0", "0", "0", "0" };
    int got = sscanf( line, "%23s %23s %23s %23s %23s %23s %23s %23s", w, a[0], a[1], a[2], a[3], a[4], a[5], a[6] );
    if ( got < 1 || w[0] == '#' ) continue;
    line[strcspn( line, "\n" )] = 0;
    printf( "> %-40s ", line );
    uint32_t x[7];
    for ( int i = 0; i < 7; i++ ) x[i] = n( a[i] );
    if ( !strcmp( w, "insert" ) ) printf( "= %s\n", m.insert( x[0] ) ? "true" : "false" );
    else if ( !strcmp( w, "buy" ) ) printf( "= %u\n", m.buy( x[0], x[1] ) );
    else if ( !strcmp( w, "takeChange" ) ) printf( "= %u\n", m.takeChange() );
    else if ( !strcmp( w, "refund" ) ) printf( "= %u\n", m.refund() );
    else if ( !strcmp( w, "restock" ) ) printf( "= %s\n", m.restock( x[0], x[1] ) ? "true" : "false" );
    else if ( !strcmp( w, "fill" ) ) { m.fill( x[0] ); printf( "= (nothing)\n" ); }
    else if ( !strcmp( w, "restore" ) )
      printf( "= %s\n", m.restore( x[0], x[1], x[2], x[3], x[4], x[5], x[6] ) ? "true" : "false" );
    else if ( !strcmp( w, "getBalance" ) ) printf( "= %u\n", m.getBalance() );
    else if ( !strcmp( w, "getChange" ) ) printf( "= %u\n", m.getChange() );
    else if ( !strcmp( w, "podsIn" ) ) printf( "= %u\n", m.podsIn( x[0] ) );
    else if ( !strcmp( w, "getLevel" ) ) printf( "= %u\n", m.getLevel() );
    else if ( !strcmp( w, "status" ) )
      printf( "= balance %u change %u level %u pods %u %u %u %u\n", m.getBalance(), m.getChange(), m.getLevel(),
              m.podsIn( 0 ), m.podsIn( 1 ), m.podsIn( 2 ), m.podsIn( 3 ) );
    else printf( "= unknown call\n" );
  }
  return 0;
}
