// tests/counterexamples.cpp: each error the proofs found, as the one input that shows it. A proof
// that does not go through says where to look; one input that breaks the rule says the code is
// wrong, not the proof. Each line prints "holds" or "FALSE", and the program fails if any is false.
// Every one of these is a sequence of calls a domain must take, from a state its invariant allows.

#include <cstdint>
#include <cstdio>

#include "strong/credit.h"
#include "strong/podrack.h"
#include "strong/vend.h"
#include "strong/watertank.h"

static int wrong = 0;

static void say( bool holds, const char* what )
{
  printf( "%-5s  %s\n", holds ? "holds" : "FALSE", what );
  if ( !holds ) wrong++;
}

int main()
{
  {
    Strong::Credit credit;
    credit.insert( 100 );
    credit.insert( 100 );
    Strong::PodRack rack;
    for ( int i = 0; i < 10; i++ ) rack.take( 0 );
    Strong::WaterTank tank;
    say( Strong::vend( credit, 150, rack, 0, tank ) != 0, "vend: a drink is not sold from an empty slot (paid, no pod, water)" );
    tank.draw( 1750 );
    say( Strong::vend( credit, 150, rack, 1, tank ) == 0, "vend: a drink is sold with exactly a cup of water left (250 ml)" );
  }
  {
    Strong::Credit credit;
    credit.insert( 3 );
    say( credit.getBalance() == 0, "Credit: a 3-cent coin is refused" );
  }
  {
    Strong::Credit credit;
    for ( int i = 0; i < 11; i++ ) credit.insert( 100 );
    say( credit.invariant(), "Credit: eleven dollar coins leave at most 1000 cents" );
  }
  {
    Strong::Credit credit;
    credit.insert( 100 );
    credit.pay( 50 );
    say( credit.getBalance() == 0, "Credit: once a price is paid, nothing is left to be given back again" );
  }
  {
    Strong::Credit credit;
    credit.pay( 1 );
    say( credit.invariant(), "Credit: a price more than the balance leaves at most 1000 cents" );
  }
  {
    Strong::PodRack rack;
    for ( int i = 0; i < 11; i++ ) rack.take( 0 );
    say( rack.invariant(), "PodRack: eleven pods taken from a slot of ten leave at most 10 in it" );
  }
  {
    Strong::PodRack rack;
    rack.restock( 0, 1 );
    say( rack.invariant(), "PodRack: a pod put in a full slot leaves at most 10 in it" );
  }
  {
    Strong::WaterTank tank;
    tank.fill( 4294967295u );
    say( tank.getLevel() == 2000, "WaterTank: a full tank, poured into, stays full (4294967295 ml)" );
  }
  if ( wrong ) printf( "counterexamples: %d rules broken\n", wrong );
  else printf( "counterexamples: none: every rule holds on these inputs\n" );
  return wrong ? 1 : 0;
}
