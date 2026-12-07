import vendOwed

/-! What is owed of vend, a function: that it ends with no memory error, for every
argument. It has no state, so there is no invariant to keep. -/

namespace vend
namespace Proof

theorem new_safe : vend.new.isSome := by simp [vend.new]

theorem new_inv : ∀ (me : vend), vend.new = some me → Inv me := by
  intro me _; simp [Inv]

theorem call_safe : ∀ (me : vend) (credit price pods water : BitVec 32), Inv me →
    (vend.call me credit price pods water).isSome := by
  intro me credit price pods water _
  simp only [vend.call]
  repeat' split
  all_goals simp

/-- Everything owed. -/
theorem owed : vend.Owed := { new_safe, new_inv, call_safe }

end Proof
end vend
