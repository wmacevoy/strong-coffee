import vendOwed

/-! What is owed of vend, a function: that it ends with no memory error, for every
argument. It has no state, so there is no invariant to keep. The credit, the rack and the tank are
lent to it (const&): it reads each by its own const methods, which commit no memory error. -/

namespace vend
namespace Proof

theorem new_safe : vend.new.isSome := by simp [vend.new]

theorem new_inv : ∀ (me : vend), vend.new = some me → Inv me := by
  intro me _; simp [Inv]

theorem call_safe : ∀ (me : vend) (credit : Credit) (price : BitVec 32) (rack : PodRack) (slot : BitVec 32)
    (tank : WaterTank), Inv me → Credit.Inv credit → PodRack.Inv rack → WaterTank.Inv tank →
    (vend.call me credit price rack slot tank).isSome := by
  intro me credit price rack slot tank _ _ _ _
  simp only [vend.call, Credit.getBalance, PodRack.podsIn, WaterTank.getLevel]
  by_cases hs : slot ≥ 4#32
  · simp [hs]; repeat' split
    all_goals simp
  · have : slot.toNat < 4 := by bv_omega
    simp [hs, Prooc.get_of_lt _ this]; repeat' split
    all_goals simp

/-- Everything owed. -/
theorem owed : vend.Owed := { new_safe, new_inv, call_safe }

end Proof
end vend
