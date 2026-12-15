import StationClaimsOwed
import StationProof
import MachineProof
import PodProof

/-! The proof of what Station.claims.cpp claims (the claudepod play). Each statement was proved by one
Haiku agent, alone; they unfold the parts' models, so this is not sealed. -/

namespace StationClaims
namespace Proof

theorem a_pod_claiming_more_than_allowed_is_refused_loop2 : ∀ (r : BitVec 32) (cap : BitVec 32), (∃ s1, Station.new = some s1 ∧ (∃ s2 r3, Station.seat s1 (r) (cap) = some (s2, r3) ∧ ((∃ r4 r5, Station.getCap s2 = some (s2, r4) ∧ Station.mayRestock s2 = some (s2, r5) ∧ (((r ≤ 1#32) ∧ (cap ≤ 500#32)) ∨ ((r4 = 0#32) ∧ (r5 = 0#32)))) ∧ ((∃ r6 r7, Station.getCap s2 = some (s2, r6) ∧ Station.mayRestock s2 = some (s2, r7) ∧ (((r > 1#32) ∨ (cap > 500#32)) ∨ ((r6 = cap) ∧ (r7 = r)))) ∧ True)))) := by
  intro r cap
  obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp Machine.Proof.new_safe
  have hnew : Station.new = some ({ machine := m, pod := { restock := 0#32, cap := 0#32 } } : Station) := by
    simp [Station.new, Pod.new, hm]
  have k1 : r ≤ 1#32 ↔ ¬ (1#32 < r) := ⟨fun h => by bv_omega, fun h => by bv_omega⟩
  have k2 : cap ≤ 500#32 ↔ ¬ (500#32 < cap) := ⟨fun h => by bv_omega, fun h => by bv_omega⟩
  refine ⟨_, hnew, ?_⟩
  by_cases hr : 1#32 < r <;> by_cases hc : 500#32 < cap
  · refine ⟨{ machine := m, pod := { restock := 0#32, cap := 0#32 } }, 0#8, ?_, ?_⟩
    · simp [Station.seat, Pod.fits, Pod.restore, k1, k2, hr, hc]
    · simp [Station.getCap, Station.mayRestock, Pod.getCap, Pod.mayRestock, k1, k2, hr, hc]
  · refine ⟨{ machine := m, pod := { restock := 0#32, cap := 0#32 } }, 0#8, ?_, ?_⟩
    · simp [Station.seat, Pod.fits, Pod.restore, k1, k2, hr, hc]
    · simp [Station.getCap, Station.mayRestock, Pod.getCap, Pod.mayRestock, k1, k2, hr, hc]
  · refine ⟨{ machine := m, pod := { restock := 0#32, cap := 0#32 } }, 0#8, ?_, ?_⟩
    · simp [Station.seat, Pod.fits, Pod.restore, k1, k2, hr, hc]
    · simp [Station.getCap, Station.mayRestock, Pod.getCap, Pod.mayRestock, k1, k2, hr, hc]
  · refine ⟨{ machine := m, pod := { restock := r, cap := cap } }, 1#8, ?_, ?_⟩
    · simp [Station.seat, Pod.fits, Pod.restore, k1, k2, hr, hc]
    · simp [Station.getCap, Station.mayRestock, Pod.getCap, Pod.mayRestock, k1, k2, hr, hc]

theorem a_greedy_pod_is_refused_with_its_machine_loop2 : ∀ (coin : BitVec 32) (cap : BitVec 32), (∃ was1, Station.new = some was1 ∧ (∃ was2 r3, Station.insert was1 (coin) = some (was2, r3) ∧ (∃ s4, Station.new = some s4 ∧ (∃ s5 r6, Station.insert s4 (coin) = some (s5, r6) ∧ (∃ s7 r8, Station.restore s5 (0#32) (10#32) (10#32) (10#32) (10#32) (2000#32) (0#32) (1#32) (cap) = some (s7, r8) ∧ ((∃ r9 r10 r11 r12, Station.getBalance s7 = some (s7, r9) ∧ Station.getBalance was2 = some (was2, r10) ∧ Station.getCap s7 = some (s7, r11) ∧ Station.mayRestock s7 = some (s7, r12) ∧ ((cap ≤ 500#32) ∨ (((r9 = r10) ∧ (r11 = 0#32)) ∧ (r12 = 0#32)))) ∧ ((∃ r13 r14 r15, Station.getBalance s7 = some (s7, r13) ∧ Station.getCap s7 = some (s7, r14) ∧ Station.mayRestock s7 = some (s7, r15) ∧ ((cap > 500#32) ∨ (((r13 = 0#32) ∧ (r14 = cap)) ∧ (r15 = 1#32)))) ∧ True))))))) := by
  intro coin cap
  by_cases hc5 : coin = 5#32 <;> by_cases hc10 : coin = 10#32 <;> by_cases hc25 : coin = 25#32 <;> by_cases hc100 : coin = 100#32 <;> by_cases h1 : 1000#32 < coin <;> by_cases h3 : 500#32 < cap <;> (try (exfalso; bv_omega)) <;> simp [hc5, hc10, hc25, hc100, h1, h3, Station.new, Machine.new, Credit.new, PodRack.new, WaterTank.new, Pod.new, Station.insert, Machine.insert, Credit.insert, Station.restore, Machine.fits, Machine.restore, Credit.fits, Credit.restore, PodRack.fits, PodRack.restore, WaterTank.fits, WaterTank.restore, Pod.fits, Pod.restore, Station.getBalance, Machine.getBalance, Credit.getBalance, Station.getCap, Pod.getCap, Station.mayRestock, Pod.mayRestock, Machine.getChange, Prooc.set_of_lt, Prooc.get_of_lt] <;> bv_omega

theorem a_forged_machine_save_seats_no_pod_loop1 : ∀ (level : BitVec 32), (∃ s1, Station.new = some s1 ∧ (∃ s2 r3, Station.restore s1 (0#32) (10#32) (10#32) (10#32) (10#32) (level) (0#32) (1#32) (500#32) = some (s2, r3) ∧ ((∃ r4 r5, Station.getCap s2 = some (s2, r4) ∧ Station.mayRestock s2 = some (s2, r5) ∧ ((level ≤ 2000#32) ∨ ((r4 = 0#32) ∧ (r5 = 0#32)))) ∧ True))) := by
  intro level
  by_cases h : level ≤ 2000#32
  · have h' : ¬ (2000#32 < level) := by bv_omega
    simp [Station.new, Machine.new, Credit.new, PodRack.new, WaterTank.new, Pod.new, Station.restore, Machine.fits, Machine.restore, Credit.fits, Credit.restore, PodRack.fits, PodRack.restore, WaterTank.fits, WaterTank.restore, Pod.fits, Pod.restore, Station.getCap, Pod.getCap, Station.mayRestock, Pod.mayRestock, Prooc.set_of_lt, h, h']
  · simp [Station.new, Machine.new, Credit.new, PodRack.new, WaterTank.new, Pod.new, Station.restore, Machine.fits, Machine.restore, Credit.fits, Credit.restore, PodRack.fits, PodRack.restore, WaterTank.fits, WaterTank.restore, Pod.fits, Pod.restore, Station.getCap, Pod.getCap, Station.mayRestock, Pod.mayRestock, Prooc.set_of_lt, h]

theorem a_refund_is_within_the_pods_cap_loop1 : ∀ (cap : BitVec 32), (∃ s1, Station.new = some s1 ∧ (∃ s2 r3, Station.seat s1 (0#32) (cap) = some (s2, r3) ∧ (∃ s4 r5, Station.insert s2 (100#32) = some (s4, r5) ∧ (∃ s6 r7, Station.refund s4 = some (s6, r7) ∧ ((∃ r8, Station.getBalance s6 = some (s6, r8) ∧ (((cap < 100#32) ∨ (cap > 500#32)) ∨ (r8 = 0#32))) ∧ ((∃ r9, Station.getBalance s6 = some (s6, r9) ∧ (((cap ≥ 100#32) ∧ (cap ≤ 500#32)) ∨ (r9 = 100#32))) ∧ True)))))) := by
  intro cap
  simp [Station.new, Machine.new, Credit.new, PodRack.new, WaterTank.new, Pod.new, Station.seat, Pod.fits, Pod.restore, Station.insert, Machine.insert, Credit.insert, Station.refund, Machine.refund, Credit.refund, Machine.getChange, Machine.getBalance, Credit.getBalance, Station.getBalance, Pod.getCap, Prooc.set]
  by_cases h1 : 500#32 < cap <;> by_cases h2 : cap < 100#32 <;> simp [h1, h2] <;> bv_omega

theorem owed : StationClaims.Owed :=
  { a_pod_claiming_more_than_allowed_is_refused_loop2, a_greedy_pod_is_refused_with_its_machine_loop2, a_forged_machine_save_seats_no_pod_loop1, a_refund_is_within_the_pods_cap_loop1 }

end Proof
end StationClaims
