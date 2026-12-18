import MenuClaimsOwed

/-! The proof of what Menu.claims.cpp claims, as gen/MenuClaimsOwed.lean states it. A new menu
is walked through expand, the backfill, the switch and the contract; every step is of numbers
known, and the price written after is either taken or over $1000. -/

namespace MenuClaims
namespace Proof

/-- Everything owed. -/
theorem owed : MenuClaims.Owed where
  after_the_contract_the_v2_code_owns_the_price_loop1 := by
    intro a
    by_cases h : a > 1000000#32 <;>
      simp [Menu.new, Menu.raw, Menu.expand, Menu.fill, Menu.switchReads, Menu.contract,
        Menu.readOld, Menu.readNew, Menu.writeNew, Prooc.get, Prooc.set, h]

end Proof
end MenuClaims
