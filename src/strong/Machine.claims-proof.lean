import MachineProofOwed
import CreditClaims
import PodRackClaims
import WaterTankClaims

/-! The proof of what Machine.claims.cpp claims, as gen/MachineProofOwed.lean states it. Trusted
for nothing: checked against that statement and audited. Each part is used through its LAWS alone:
a new credit holds 0, a new rack 10 in each slot, a new tank 2000 ml; a coin is taken exactly when
it is one of the four and fits; taking a pod leaves one fewer, drawing a cup 250 ml less, and paying
a price the balance covers leaves 0. Nothing here unfolds a part. -/

namespace MachineProof
namespace Claims

theorem owed : MachineProof.Owed where
  a_full_machine_sells_exactly_when_the_credit_covers_the_price_loop3 := by
    intro coin price slot _ hs
    obtain ⟨c0, hc0, hci0, hcb0⟩ := Credit.Laws.new
    obtain ⟨r0, hr0, hri0, hrp0⟩ := PodRack.Laws.new
    obtain ⟨t0, ht0, hti0, htl0⟩ := WaterTank.Laws.new
    obtain ⟨c1, x1, hx1, hci1, hcb1⟩ := Credit.Laws.insert c0 coin 0#32 hci0 hcb0
    generalize hb1 : (if (coin = 5#32 ∨ coin = 10#32 ∨ coin = 25#32 ∨ coin = 100#32) ∧ coin ≤ 1000#32 - 0#32 then 0#32 + coin else 0#32) = b1 at hcb1
    have hb1le : b1 ≤ 1000#32 := Credit.Laws.balance_le c1 b1 hci1 hcb1
    have hslot : slot < 4#32 := by bv_omega
    have hp10 := hrp0 slot hslot
    obtain ⟨r1, y1, hy1, hri1, hrp1⟩ := PodRack.Laws.take r0 slot hri0
    obtain ⟨t1, z1, hz1, hti1, htl1⟩ := WaterTank.Laws.draw t0 250#32 2000#32 hti0 htl0
    have hp9 := hrp1 10#32 hp10 (by decide)
    have hl := htl1 (by decide)
    -- the machine after the coin: its credit holds b1, its rack and tank are new, no change owed
    have hm0 : Machine.new = some ⟨c0, r0, t0, 0#32⟩ := by simp [Machine.new, hc0, hr0, ht0]
    have hm1 : ∀ m0 : Machine, m0 = ⟨c0, r0, t0, 0#32⟩ → ∃ c r, Machine.insert_checked m0 coin = some (⟨c, r0, t0, 0#32⟩, r) ∧
        Credit.Inv c ∧ Credit.getBalance_checked c = some (c, b1) := by
      intro m0 e; subst e
      simp only [Machine.insert_checked, hcb0]
      by_cases big : coin > 1000#32 - 0#32 - 0#32
      · have : b1 = 0#32 := by
          rw [← hb1]; rw [if_neg]; intro ⟨_, h⟩; bv_omega
        subst this
        exact ⟨c0, 0#8, by simp [hx1, show 1000#32 < coin by bv_omega], hci0, hcb0⟩
      · exact ⟨c1, if b1 = 0#32 then 0#8 else 1#8, by simp [hx1, hcb1, show ¬ 1000#32 < coin by bv_omega], hci1, hcb1⟩
    obtain ⟨c, r, hins, hci, hcb⟩ := hm1 _ rfl
    obtain ⟨c2, w2, hw2, hci2, hcb2⟩ := Credit.Laws.pay c price b1 hci hcb
    simp only [hm0, hins, Machine.buy_checked, Machine.getBalance_checked, Machine.podsIn_checked, Machine.getLevel_checked,
      hcb, hp10, htl0]
    by_cases a : b1 < price
    · simp [hins, a, hcb, hp10, htl0]
    · have hpb : price ≤ b1 := by bv_omega
      simp [hins, a, hp10, htl0, hy1, hz1, hw2, hcb2, hpb, hp9, hl, hcb]

end Claims
end MachineProof
