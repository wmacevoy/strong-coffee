import MachineClaimsOwed
import CreditProof
import PodRackProof
import WaterTankProof

/-! The proof of what Machine.claims.cpp claims, as gen/MachineClaimsOwed.lean states it. Trusted
for nothing: checked against that statement and audited. Each part is used through its LAWS alone:
a new credit holds 0, a new rack 10 in each slot, a new tank 2000 ml; a coin is taken exactly when
it is one of the four and fits; taking a pod leaves one fewer, drawing a cup 250 ml less, and paying
a price the balance covers leaves 0. Nothing here unfolds a part. -/

namespace MachineClaims
namespace Proof

theorem owed : MachineClaims.Owed where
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
    have hm1 : ∀ m0 : Machine, m0 = ⟨c0, r0, t0, 0#32⟩ → ∃ c r, Machine.insert m0 coin = some (⟨c, r0, t0, 0#32⟩, r) ∧
        Credit.Inv c ∧ Credit.getBalance c = some (c, b1) := by
      intro m0 e; subst e
      simp only [Machine.insert, hcb0]
      by_cases big : coin > 1000#32 - 0#32 - 0#32
      · have : b1 = 0#32 := by
          rw [← hb1]; rw [if_neg]; intro ⟨_, h⟩; bv_omega
        subst this
        exact ⟨c0, 0#8, by simp [hx1, show 1000#32 < coin by bv_omega], hci0, hcb0⟩
      · exact ⟨c1, if b1 = 0#32 then 0#8 else 1#8, by simp [hx1, hcb1, show ¬ 1000#32 < coin by bv_omega], hci1, hcb1⟩
    obtain ⟨c, r, hins, hci, hcb⟩ := hm1 _ rfl
    obtain ⟨c2, w2, hw2, hci2, hcb2⟩ := Credit.Laws.pay c price b1 hci hcb
    simp only [hm0, hins, Machine.buy, Machine.getBalance, Machine.podsIn, Machine.getLevel,
      hcb, hp10, htl0]
    by_cases a : b1 < price
    · simp [hins, a, hcb, hp10, htl0]
    · have hpb : price ≤ b1 := by bv_omega
      simp [hins, a, hp10, htl0, hy1, hz1, hw2, hcb2, hpb, hp9, hl, hcb]

  a_save_that_keeps_every_rule_is_read_back_loop3 := by
    intro balance level pods
    obtain ⟨c0, hc0, hci0, hcb0⟩ := Credit.Laws.new
    obtain ⟨r0, hr0, hri0, hrp0⟩ := PodRack.Laws.new
    obtain ⟨t0, ht0, hti0, htl0⟩ := WaterTank.Laws.new
    have hm0 : Machine.new = some ⟨c0, r0, t0, 0#32⟩ := by simp [Machine.new, hc0, hr0, ht0]
    refine ⟨⟨c0, r0, t0, 0#32⟩, hm0, ?_⟩
    have fC := Credit.Laws.fits_is c0 balance
    have fR := PodRack.Laws.fits_is r0 10#32 pods 10#32 10#32
    have fT := WaterTank.Laws.fits_is t0 level
    by_cases good : balance ≤ 1000#32 ∧ pods ≤ 10#32 ∧ level ≤ 2000#32
    · obtain ⟨hC, hR, hT⟩ := good
      have hfC : Credit.fits c0 balance = some (c0, 1#8) := by rw [fC, ite_eq_left hC]
      have hfR : PodRack.fits r0 10#32 pods 10#32 10#32 = some (r0, 1#8) := by
        rw [fR, ite_eq_left ⟨by decide, hR, by decide, by decide⟩]
      have hfT : WaterTank.fits t0 level = some (t0, 1#8) := by rw [fT, ite_eq_left hT]
      obtain ⟨c1, y1, hc1, hci1, hcb1⟩ := Credit.Laws.restore c0 balance 1#8 hci0 hfC (by decide)
      obtain ⟨r1, y2, hr1, hri1, hp0, hp1, hp2, hp3⟩ :=
        PodRack.Laws.restore r0 10#32 pods 10#32 10#32 1#8 hri0 hfR (by decide)
      obtain ⟨t1, y3, ht1, hti1, htl1⟩ := WaterTank.Laws.restore t0 level 1#8 hti0 hfT (by decide)
      have hown : ¬ (0#32 > 1000#32 - balance) := by bv_omega
      have hres : Machine.restore ⟨c0, r0, t0, 0#32⟩ balance 10#32 pods 10#32 10#32 level 0#32
          = some (⟨c1, r1, t1, 0#32⟩, 1#8) := by
        simp [Machine.restore, hfC, hfR, hfT, hc1, hr1, ht1, hown]
      refine ⟨⟨c1, r1, t1, 0#32⟩, 1#8, hres, ⟨balance, 0#32, level, 10#32, pods, 10#32, 10#32,
        ?_, ?_, ?_, ?_, ?_, ?_, ?_, Or.inr (by simp)⟩, trivial⟩
      · simp [Machine.getBalance, hcb1]
      · simp [Machine.getChange]
      · simp [Machine.getLevel, htl1]
      · simp [Machine.podsIn, hp0]
      · simp [Machine.podsIn, hp1]
      · simp [Machine.podsIn, hp2]
      · simp [Machine.podsIn, hp3]
    · have hfail : Machine.restore ⟨c0, r0, t0, 0#32⟩ balance 10#32 pods 10#32 10#32 level 0#32
          = some (⟨c0, r0, t0, 0#32⟩, 0#8) := by
        by_cases hC : balance ≤ 1000#32 <;> by_cases hR : pods ≤ 10#32 <;>
          by_cases hT : level ≤ 2000#32 <;> simp_all [Machine.restore]
      refine ⟨⟨c0, r0, t0, 0#32⟩, 0#8, hfail, ⟨0#32, 0#32, 2000#32, 10#32, 10#32, 10#32, 10#32,
        ?_, ?_, ?_, ?_, ?_, ?_, ?_, Or.inl (by bv_omega)⟩, trivial⟩
      · simp [Machine.getBalance, hcb0]
      · simp [Machine.getChange]
      · simp [Machine.getLevel, htl0]
      · simp [Machine.podsIn, hrp0 0#32 (by decide)]
      · simp [Machine.podsIn, hrp0 1#32 (by decide)]
      · simp [Machine.podsIn, hrp0 2#32 (by decide)]
      · simp [Machine.podsIn, hrp0 3#32 (by decide)]
  a_forged_save_is_refused_and_changes_nothing_loop4 := by
    intro coin balance level pods
    obtain ⟨c0, hc0, hci0, hcb0⟩ := Credit.Laws.new
    obtain ⟨r0, hr0, hri0, hrp0⟩ := PodRack.Laws.new
    obtain ⟨t0, ht0, hti0, htl0⟩ := WaterTank.Laws.new
    obtain ⟨c1, x1, hx1, hci1, hcb1⟩ := Credit.Laws.insert c0 coin 0#32 hci0 hcb0
    generalize hb1 : (if (coin = 5#32 ∨ coin = 10#32 ∨ coin = 25#32 ∨ coin = 100#32) ∧ coin ≤ 1000#32 - 0#32 then 0#32 + coin else 0#32) = b1 at hcb1
    have hp10 := hrp0 1#32 (by decide)
    have hm0 : Machine.new = some ⟨c0, r0, t0, 0#32⟩ := by simp [Machine.new, hc0, hr0, ht0]
    have hm1 : ∀ m0 : Machine, m0 = ⟨c0, r0, t0, 0#32⟩ → ∃ c r, Machine.insert m0 coin = some (⟨c, r0, t0, 0#32⟩, r) ∧
        Credit.Inv c ∧ Credit.getBalance c = some (c, b1) := by
      intro m0 e; subst e
      simp only [Machine.insert, hcb0]
      by_cases big : coin > 1000#32 - 0#32 - 0#32
      · have : b1 = 0#32 := by
          rw [← hb1]; rw [if_neg]; intro ⟨_, h⟩; bv_omega
        subst this
        exact ⟨c0, 0#8, by simp [hx1, show 1000#32 < coin by bv_omega], hci0, hcb0⟩
      · exact ⟨c1, if b1 = 0#32 then 0#8 else 1#8, by simp [hx1, hcb1, show ¬ 1000#32 < coin by bv_omega], hci1, hcb1⟩
    obtain ⟨c, r, hins, hci, hcb⟩ := hm1 _ rfl
    -- the same machine is built twice, so its getters agree: each is read from the one value
    have hgb : Machine.getBalance ⟨c, r0, t0, 0#32⟩ = some (⟨c, r0, t0, 0#32⟩, b1) := by
      simp [Machine.getBalance, hcb]
    have hgc : Machine.getChange ⟨c, r0, t0, 0#32⟩ = some (⟨c, r0, t0, 0#32⟩, 0#32) := by
      simp [Machine.getChange]
    have hgl : Machine.getLevel ⟨c, r0, t0, 0#32⟩ = some (⟨c, r0, t0, 0#32⟩, 2000#32) := by
      simp [Machine.getLevel, htl0]
    have hgp : Machine.podsIn ⟨c, r0, t0, 0#32⟩ 1#32 = some (⟨c, r0, t0, 0#32⟩, 10#32) := by
      simp [Machine.podsIn, hp10]
    refine ⟨⟨c0, r0, t0, 0#32⟩, hm0, ⟨c, r0, t0, 0#32⟩, r, hins, ⟨c0, r0, t0, 0#32⟩, hm0, ⟨c, r0, t0, 0#32⟩, r, hins, ?_⟩
    by_cases h : (balance ≤ 1000#32 ∧ pods ≤ 10#32) ∧ level ≤ 2000#32
    · obtain ⟨⟨hb, hp⟩, hl⟩ := h
      -- a save that fits: each part takes its value through its laws, and the machine is restored
      have hf1 : Credit.fits c balance = some (c, 1#8) := by rw [Credit.Laws.fits_is]; simp [hb]
      obtain ⟨c2, y1, hcr, hci2, hcb2⟩ := Credit.Laws.restore c balance 1#8 hci hf1 (by decide)
      have hf2 : PodRack.fits r0 10#32 pods 10#32 10#32 = some (r0, 1#8) := by
        rw [PodRack.Laws.fits_is]; simp [hp]
      obtain ⟨r2, y2, hrr, hri2, hq0, hq1, hq2, hq3⟩ := PodRack.Laws.restore r0 10#32 pods 10#32 10#32 1#8 hri0 hf2 (by decide)
      have hf3 : WaterTank.fits t0 level = some (t0, 1#8) := by rw [WaterTank.Laws.fits_is]; simp [hl]
      obtain ⟨t2, y3, htr, hti2, htl2⟩ := WaterTank.Laws.restore t0 level 1#8 hti0 hf3 (by decide)
      have hres : Machine.restore ⟨c, r0, t0, 0#32⟩ balance 10#32 pods 10#32 10#32 level 0#32 = some (⟨c2, r2, t2, 0#32⟩, 1#8) := by
        have hn : ¬ (0#32 > 1000#32 - balance) := by bv_omega
        simp [Machine.restore, Credit.Laws.fits_is, PodRack.Laws.fits_is, WaterTank.Laws.fits_is, hb, hp, hl, hcr, hrr, htr, hn]
      refine ⟨⟨c2, r2, t2, 0#32⟩, 1#8, hres, ⟨⟨balance, b1, 0#32, 0#32, level, 2000#32, pods, 10#32,
        by simp [Machine.getBalance, hcb2], hgb, by simp [Machine.getChange], hgc,
        by simp [Machine.getLevel, htl2], hgl, by simp [Machine.podsIn, hq1], hgp, Or.inl ⟨⟨hb, hp⟩, hl⟩⟩, trivial⟩⟩
    · -- a forged save: some part does not fit, so restore returns the machine as it was
      have hres : Machine.restore ⟨c, r0, t0, 0#32⟩ balance 10#32 pods 10#32 10#32 level 0#32 = some (⟨c, r0, t0, 0#32⟩, 0#8) := by
        by_cases hb : balance ≤ 1000#32
        · by_cases hp : pods ≤ 10#32
          · have hl : ¬ level ≤ 2000#32 := fun hl => h ⟨⟨hb, hp⟩, hl⟩
            simp [Machine.restore, Credit.Laws.fits_is, PodRack.Laws.fits_is, WaterTank.Laws.fits_is, hb, hl]
          · simp [Machine.restore, Credit.Laws.fits_is, PodRack.Laws.fits_is, WaterTank.Laws.fits_is, hp]
        · simp [Machine.restore, Credit.Laws.fits_is, hb]
      refine ⟨⟨c, r0, t0, 0#32⟩, 0#8, hres, ⟨⟨b1, b1, 0#32, 0#32, 2000#32, 2000#32, 10#32, 10#32,
        hgb, hgb, hgc, hgc, hgl, hgl, hgp, hgp, Or.inr ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩⟩, trivial⟩⟩
  a_save_owing_more_than_10_is_refused_loop1 := by
    intro owed
    obtain ⟨c0, hc0, hci0, hcb0⟩ := Credit.Laws.new
    obtain ⟨r0, hr0, hri0, hrp0⟩ := PodRack.Laws.new
    obtain ⟨t0, ht0, hti0, htl0⟩ := WaterTank.Laws.new
    have hm0 : Machine.new = some ⟨c0, r0, t0, 0#32⟩ := by simp [Machine.new, hc0, hr0, ht0]
    have h500 : (500#32 ≤ 1000#32) := by decide
    have hfc : Credit.fits c0 500#32 = some (c0, 1#8) := by rw [Credit.Laws.fits_is]; simp [h500]
    have hpf : PodRack.fits r0 10#32 10#32 10#32 10#32 = some (r0, 1#8) := by
      rw [PodRack.Laws.fits_is]; simp
    have htf : WaterTank.fits t0 2000#32 = some (t0, 1#8) := by rw [WaterTank.Laws.fits_is]; simp
    obtain ⟨c1, y1, hcr1, -, hcb1⟩ := Credit.Laws.restore c0 500#32 1#8 hci0 hfc (by decide)
    obtain ⟨r1, y2, hrr1, -, -, -, -, -⟩ := PodRack.Laws.restore r0 10#32 10#32 10#32 10#32 1#8 hri0 hpf (by decide)
    obtain ⟨t1, y3, hrt1, -, -⟩ := WaterTank.Laws.restore t0 2000#32 1#8 hti0 htf (by decide)
    refine ⟨⟨c0, r0, t0, 0#32⟩, hm0, ⟨c0, r0, t0, 0#32⟩, hm0, ?_⟩
    by_cases ho : owed ≤ 500#32
    · have hres : Machine.restore ⟨c0, r0, t0, 0#32⟩ 500#32 10#32 10#32 10#32 10#32 2000#32 owed
          = some (⟨c1, r1, t1, owed⟩, 1#8) := by
        simp [Machine.restore, hfc, hpf, htf, hcr1, hrr1, hrt1, ho]
      refine ⟨⟨c1, r1, t1, owed⟩, 1#8, hres, ⟨owed, 500#32, by simp [Machine.getChange],
        by simp [Machine.getBalance, hcb1], Or.inr ⟨rfl, rfl⟩⟩, ⟨owed, 0#32, 500#32, 0#32,
        by simp [Machine.getChange], by simp [Machine.getChange], by simp [Machine.getBalance, hcb1],
        by simp [Machine.getBalance, hcb0], Or.inl ho⟩, trivial⟩
    · have hgt : owed > 500#32 := by bv_omega
      have hres : Machine.restore ⟨c0, r0, t0, 0#32⟩ 500#32 10#32 10#32 10#32 10#32 2000#32 owed
          = some (⟨c0, r0, t0, 0#32⟩, 0#8) := by
        simp [Machine.restore, hfc, hpf, htf, hgt]
      refine ⟨⟨c0, r0, t0, 0#32⟩, 0#8, hres, ⟨0#32, 0#32, by simp [Machine.getChange],
        by simp [Machine.getBalance, hcb0], Or.inl hgt⟩, ⟨0#32, 0#32, 0#32, 0#32,
        by simp [Machine.getChange], by simp [Machine.getChange], by simp [Machine.getBalance, hcb0],
        by simp [Machine.getBalance, hcb0], Or.inr ⟨rfl, rfl⟩⟩, trivial⟩

end Proof
end MachineClaims
