import ShopClaimsOwed
import ShopProof
import MachineProof

/-! The proof of what Shop.claims.cpp claims (the authority play). Each statement was proved by one
Haiku agent, alone; one is still LEFT (a_restore_without_the_key_changes_nothing_loop4). -/

namespace ShopClaims
namespace Proof

theorem a_drink_is_sold_only_at_the_shops_own_price_loop2 : ∀ (coin : BitVec 32) (slot : BitVec 32), 0#32 ≤ slot → slot ≤ 3#32 → (∃ paid1, Shop.new = some paid1 ∧ (∃ paid2 r3, Shop.insert paid1 (coin) = some (paid2, r3) ∧ (∃ s4, Shop.new = some s4 ∧ (∃ s5 r6, Shop.insert s4 (coin) = some (s5, r6) ∧ (∃ s7 r8, Shop.buy s5 (slot) = some (s7, r8) ∧ ((∃ r9, Shop.getPrice s7 = some (s7, r9) ∧ (r9 = 150#32)) ∧ ((∃ r10 r11 r12 r13, Shop.getBalance paid2 = some (paid2, r10) ∧ Shop.podsIn s7 (slot) = some (s7, r11) ∧ Shop.getLevel s7 = some (s7, r12) ∧ Shop.getBalance s7 = some (s7, r13) ∧ ((r10 < 150#32) ∨ (((r11 = 9#32) ∧ (r12 = 1750#32)) ∧ (r13 = 0#32)))) ∧ ((∃ r14 r15 r16 r17, Shop.getBalance paid2 = some (paid2, r14) ∧ Shop.podsIn s7 (slot) = some (s7, r15) ∧ Shop.getBalance s7 = some (s7, r16) ∧ Shop.getBalance paid2 = some (paid2, r17) ∧ ((r14 ≥ 150#32) ∨ ((r15 = 10#32) ∧ (r16 = r17)))) ∧ True)))))))) := by
  intro coin slot h1 h2
  have hs : slot = 0#32 ∨ slot = 1#32 ∨ slot = 2#32 ∨ slot = 3#32 := by bv_omega
  have hc : coin = 5#32 ∨ coin = 10#32 ∨ coin = 25#32 ∨ coin = 100#32 ∨ (coin ≠ 5#32 ∧ coin ≠ 10#32 ∧ coin ≠ 25#32 ∧ coin ≠ 100#32) := by bv_omega
  rcases hs with rfl | rfl | rfl | rfl <;>
  rcases hc with rfl | rfl | rfl | rfl | ⟨n5, n10, n25, n100⟩ <;>
  simp [Shop.new, Machine.new, Credit.new, PodRack.new, WaterTank.new, Shop.insert, Machine.insert, Credit.insert, Shop.buy, Machine.buy, Shop.getBalance, Machine.getBalance, Credit.getBalance, Shop.podsIn, Machine.podsIn, PodRack.podsIn, Shop.getLevel, Machine.getLevel, WaterTank.getLevel, Shop.getPrice, Prooc.get, Prooc.set, *]

theorem a_price_is_set_only_with_the_key_loop3 : ∀ (k : BitVec 32) (j : BitVec 32) (cents : BitVec 32), (∃ s1, Shop.new = some s1 ∧ (∃ s2 r3, Shop.install s1 (k) = some (s2, r3) ∧ (∃ s4 r5, Shop.setPrice s2 (j) (cents) = some (s4, r5) ∧ ((∃ r6, Shop.getPrice s4 = some (s4, r6) ∧ (((((k ≠ 0#32) ∧ (j = k)) ∧ (cents ≥ 1#32)) ∧ (cents ≤ 1000#32)) ∨ (r6 = 150#32))) ∧ ((∃ r7, Shop.getPrice s4 = some (s4, r7) ∧ (((((k = 0#32) ∨ (j ≠ k)) ∨ (cents = 0#32)) ∨ (cents > 1000#32)) ∨ (r7 = cents))) ∧ True))))) := by
  intro k j cents
  by_cases hk : k = 0#32
  · subst hk
    simp [Shop.new, Shop.install, Shop.setPrice, Shop.getPrice, Machine.new, Credit.new, PodRack.new, WaterTank.new, Prooc.set]
  · by_cases hj : j = k
    · subst hj
      by_cases hc : cents = 0#32
      · subst hc
        simp [Shop.new, Shop.install, Shop.setPrice, Shop.getPrice, Machine.new, Credit.new, PodRack.new, WaterTank.new, Prooc.set, hk]
      · by_cases hc2 : cents > 1000#32
        · simp [Shop.new, Shop.install, Shop.setPrice, Shop.getPrice, Machine.new, Credit.new, PodRack.new, WaterTank.new, Prooc.set, hk, hc, hc2]
        · simp [Shop.new, Shop.install, Shop.setPrice, Shop.getPrice, Machine.new, Credit.new, PodRack.new, WaterTank.new, Prooc.set, hk, hc, hc2]
          left
          exact ⟨by bv_omega, by bv_omega⟩
    · simp [Shop.new, Shop.install, Shop.setPrice, Shop.getPrice, Machine.new, Credit.new, PodRack.new, WaterTank.new, Prooc.set, hk, hj]


theorem a_restore_without_the_key_changes_nothing_loop4 : ∀ (k : BitVec 32) (j : BitVec 32) (coin : BitVec 32) (balance : BitVec 32), (∃ was1, Shop.new = some was1 ∧ (∃ was2 r3, Shop.install was1 (k) = some (was2, r3) ∧ (∃ was4 r5, Shop.insert was2 (coin) = some (was4, r5) ∧ (∃ s6, Shop.new = some s6 ∧ (∃ s7 r8, Shop.install s6 (k) = some (s7, r8) ∧ (∃ s9 r10, Shop.insert s7 (coin) = some (s9, r10) ∧ (∃ s11 r12, Shop.restore s9 (j) (balance) (10#32) (10#32) (10#32) (10#32) (2000#32) (0#32) (1#32) = some (s11, r12) ∧ ((∃ r13 r14 r15 r16, Shop.getBalance s11 = some (s11, r13) ∧ Shop.getBalance was4 = some (was4, r14) ∧ Shop.getChange s11 = some (s11, r15) ∧ Shop.getPrice s11 = some (s11, r16) ∧ (((k ≠ 0#32) ∧ (j = k)) ∨ (((r13 = r14) ∧ (r15 = 0#32)) ∧ (r16 = 150#32)))) ∧ ((∃ r17, Shop.getBalance s11 = some (s11, r17) ∧ (((k ≠ 0#32) ∧ (j = k)) ∨ (r17 ≤ coin))) ∧ ((∃ r18 r19, Shop.getBalance s11 = some (s11, r18) ∧ Shop.getPrice s11 = some (s11, r19) ∧ ((((k = 0#32) ∨ (j ≠ k)) ∨ (balance > 1000#32)) ∨ ((r18 = balance) ∧ (r19 = 1#32)))) ∧ True)))))))))) := by
  sorry  -- LEFT

theorem a_key_is_installed_once_loop2 : ∀ (k : BitVec 32) (j : BitVec 32), (∃ s1, Shop.new = some s1 ∧ (∃ s2 r3, Shop.install s1 (k) = some (s2, r3) ∧ (∃ s4 r5, Shop.install s2 (j) = some (s4, r5) ∧ (∃ s6 r7, Shop.setPrice s4 (j) (1#32) = some (s6, r7) ∧ ((∃ r8, Shop.getPrice s6 = some (s6, r8) ∧ (((k = 0#32) ∨ (j = k)) ∨ (r8 = 150#32))) ∧ True))))) := by
  intro k j
  obtain ⟨s1, h1⟩ := Option.isSome_iff_exists.mp Shop.Proof.new_safe
  have hs1 : s1.key = 0#32 ∧ s1.price = 150#32 := by
    rcases hmn : Machine.new with _ | m
    · simp [Shop.new, hmn] at h1
    · simp [Shop.new, hmn] at h1
      subst h1
      exact ⟨rfl, rfl⟩
  refine ⟨s1, h1, ?_⟩
  by_cases hk : k = 0#32
  · by_cases hj : j = 0#32
    · simp [hk, hj, Shop.install, Shop.setPrice, Shop.getPrice, hs1.1]
    · simp [hk, hj, Shop.install, Shop.setPrice, Shop.getPrice, hs1.1, hs1.2]
  · by_cases hj : j = k
    · simp [hj, hk, Shop.install, Shop.setPrice, Shop.getPrice, hs1.1, hs1.2]
    · simp [hj, hk, Shop.install, Shop.setPrice, Shop.getPrice, hs1.1, hs1.2]

theorem without_the_key_no_pods_or_water_go_in_loop2 : ∀ (k : BitVec 32) (j : BitVec 32), (∃ s1, Shop.new = some s1 ∧ (∃ s2 r3, Shop.install s1 (k) = some (s2, r3) ∧ (∃ s4 r5, Shop.insert s2 (100#32) = some (s4, r5) ∧ (∃ s6 r7, Shop.insert s4 (100#32) = some (s6, r7) ∧ (∃ s8 r9, Shop.buy s6 (0#32) = some (s8, r9) ∧ (∃ s10 r11, Shop.restock s8 (j) (0#32) (1#32) = some (s10, r11) ∧ (∃ s12 r13, Shop.fill s10 (j) (250#32) = some (s12, r13) ∧ ((∃ r14 r15, Shop.podsIn s12 (0#32) = some (s12, r14) ∧ Shop.getLevel s12 = some (s12, r15) ∧ (((k ≠ 0#32) ∧ (j = k)) ∨ ((r14 = 9#32) ∧ (r15 = 1750#32)))) ∧ True)))))))) := by
  intro k j
  by_cases hk : k = 0#32
  · subst hk
    simp [Shop.new, Machine.new, Credit.new, PodRack.new, WaterTank.new, Shop.install, Shop.insert, Shop.buy, Shop.restock, Shop.fill, Shop.podsIn, Shop.getLevel, Machine.insert, Machine.buy, Machine.podsIn, Machine.getLevel, Machine.fill, Credit.insert, Credit.pay, Credit.getBalance, WaterTank.fill, WaterTank.draw, WaterTank.getLevel, PodRack.podsIn, PodRack.take, PodRack.restock, Prooc.set, Prooc.get, Machine.getBalance, Machine.getChange, Machine.restock, Shop.getBalance]
  · by_cases hj : j = k
    · simp [Shop.new, Machine.new, Credit.new, PodRack.new, WaterTank.new, Shop.install, Shop.insert, Shop.buy, Shop.restock, Shop.fill, Shop.podsIn, Shop.getLevel, Machine.insert, Machine.buy, Machine.podsIn, Machine.getLevel, Machine.fill, Credit.insert, Credit.pay, Credit.getBalance, WaterTank.fill, WaterTank.draw, WaterTank.getLevel, PodRack.podsIn, PodRack.take, PodRack.restock, Prooc.set, Prooc.get, Machine.getBalance, Machine.getChange, Machine.restock, Shop.getBalance, hk, hj]
    · simp [Shop.new, Machine.new, Credit.new, PodRack.new, WaterTank.new, Shop.install, Shop.insert, Shop.buy, Shop.restock, Shop.fill, Shop.podsIn, Shop.getLevel, Machine.insert, Machine.buy, Machine.podsIn, Machine.getLevel, Machine.fill, Credit.insert, Credit.pay, Credit.getBalance, WaterTank.fill, WaterTank.draw, WaterTank.getLevel, PodRack.podsIn, PodRack.take, PodRack.restock, Prooc.set, Prooc.get, Machine.getBalance, Machine.getChange, Machine.restock, Shop.getBalance, hk, hj]

/-- Everything owed. -/
theorem owed : ShopClaims.Owed :=
  { a_drink_is_sold_only_at_the_shops_own_price_loop2 := a_drink_is_sold_only_at_the_shops_own_price_loop2, a_price_is_set_only_with_the_key_loop3 := a_price_is_set_only_with_the_key_loop3, a_restore_without_the_key_changes_nothing_loop4 := a_restore_without_the_key_changes_nothing_loop4, a_key_is_installed_once_loop2 := a_key_is_installed_once_loop2, without_the_key_no_pods_or_water_go_in_loop2 := without_the_key_no_pods_or_water_go_in_loop2 }

end Proof
end ShopClaims
