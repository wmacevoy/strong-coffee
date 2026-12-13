import vendClaimsOwed

/-! The proofs of what vend.claims.cpp claims, as gen/vendClaimsOwed.lean states it.
Trusted for nothing: checked against that statement and audited. vend is lent the credit, the
rack and the tank: `answer` says what it gives of any three, by what their own const methods give,
and each claim is that, of the objects the claim makes. -/

namespace vendClaims
namespace Proof

/-- What vend answers of any credit, rack and tank lent to it: by what each one's own const method
gives, as the C++ tests them in turn. -/
theorem answer (credit : Credit) (price : BitVec 32) (rack : PodRack) (slot : BitVec 32) (tank : WaterTank) :
    ∃ b p l, Credit.getBalance credit = some (credit, b) ∧ PodRack.podsIn rack slot = some (rack, p) ∧
      WaterTank.getLevel tank = some (tank, l) ∧
      vend.call vend.raw credit price rack slot tank =
        some (vend.raw, if b < price then 1#32 else if p = 0#32 then 2#32 else if l ≥ 250#32 then 0#32 else 3#32) := by
  by_cases hs : slot ≥ 4#32
  · refine ⟨credit.balance, 0#32, tank.level, by simp [Credit.getBalance], by simp [PodRack.podsIn, hs],
      by simp [WaterTank.getLevel], ?_⟩
    simp only [vend.call, Credit.getBalance, PodRack.podsIn, WaterTank.getLevel, hs]
    by_cases h1 : credit.balance < price <;> by_cases h3 : tank.level ≥ 250#32 <;> simp [h1, h3]
  · have h4 : slot.toNat < 4 := by bv_omega
    refine ⟨credit.balance, rack.count[slot.toNat], tank.level, by simp [Credit.getBalance],
      by simp [PodRack.podsIn, hs, Prooc.get_of_lt _ h4], by simp [WaterTank.getLevel], ?_⟩
    simp only [vend.call, Credit.getBalance, PodRack.podsIn, WaterTank.getLevel, hs, Prooc.get_of_lt _ h4]
    by_cases h1 : credit.balance < price <;> by_cases h2 : rack.count[slot.toNat] = 0#32 <;>
      by_cases h3 : tank.level ≥ 250#32 <;> simp [h1, h2, h3]

/-- A coin put in a credit gives some credit, whatever the coin. -/
theorem inserted (c : Credit) (coin : BitVec 32) : ∃ c' r, Credit.insert c coin = some (c', r) := by
  unfold Credit.insert
  simp only [pure]
  repeat' split
  all_goals exact ⟨_, _, rfl⟩

/-- Water drawn from a tank gives some tank, whatever is drawn. -/
theorem drawn (t : WaterTank) (ml : BitVec 32) : ∃ t' r, WaterTank.draw t ml = some (t', r) := by
  unfold WaterTank.draw
  simp only [pure]
  repeat' split
  all_goals exact ⟨_, _, rfl⟩

/-- Everything owed. -/
theorem owed : vendClaims.Owed where
  a_drink_is_sold_exactly_when_it_is_paid_for_and_can_be_made_loop4 := by
    intro coin ml price slot
    refine ⟨_, rfl, _, rfl, _, rfl, ?_⟩
    obtain ⟨c, r, hc⟩ := inserted _ coin
    obtain ⟨t, r', ht⟩ := drawn _ ml
    refine ⟨c, r, hc, t, r', ht, ?_⟩
    obtain ⟨b, p, l, hb, hp, hl, hv⟩ := answer c price _ slot t
    refine ⟨⟨_, b, p, l, hv, hb, hp, hl, ?_⟩, ⟨_, b, p, l, hv, hb, hp, hl, ?_⟩, trivial⟩
    · by_cases h1 : b < price <;> by_cases h2 : p = 0#32 <;> by_cases h3 : l ≥ 250#32 <;> simp [h1, h2, h3] <;> bv_omega
    · by_cases h1 : b < price <;> by_cases h2 : p = 0#32 <;> by_cases h3 : l ≥ 250#32 <;> simp [h1, h2, h3] <;> bv_omega
  a_full_machine_sells_whenever_the_credit_covers_the_price_loop3 := by
    intro coin price slot _ hs
    refine ⟨_, rfl, _, rfl, _, rfl, ?_⟩
    obtain ⟨c, r, hc⟩ := inserted _ coin
    refine ⟨c, r, hc, ?_⟩
    obtain ⟨b, p, l, hb, hp, hl, hv⟩ := answer c price _ slot _
    refine ⟨⟨_, b, hv, hb, ?_⟩, trivial⟩
    have hcases : slot = 0#32 ∨ slot = 1#32 ∨ slot = 2#32 ∨ slot = 3#32 := by bv_omega
    rcases hcases with rfl | rfl | rfl | rfl <;>
      simp [PodRack.podsIn, PodRack.raw, WaterTank.getLevel,
        Prooc.get_of_lt] at hp hl <;> subst hp hl <;> by_cases h1 : b < price <;> simp [h1]

end Proof
end vendClaims
