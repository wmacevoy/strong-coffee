import RxClaimsOwed
import RxProof

/-! What claims/Rx.claims.cpp claims of Rx, proved (strong-coffee's owner toy). Trusted for nothing. -/

set_option maxHeartbeats 400000

namespace RxClaims
namespace Proof

theorem made_it_holds_its_key_and_has_taken_nothing_loop1 : ∀ (k : BitVec 32), (∃ r'1, Rx.new (k) = some r'1 ∧ ((∃ r'2, Rx.keyed r'1 = some (r'1, r'2) ∧ (r'2 = k)) ∧ ((∃ r'3, Rx.got r'1 = some (r'1, r'3) ∧ (r'3 = 0#32)) ∧ ((∃ r'4, Rx.expects r'1 = some (r'1, r'4) ∧ (r'4 = 1#32)) ∧ True)))) := by
  intros; simp_all [Rx.Inv, Rx.raw, Rx.new, Rx.keyed, Rx.expects, Rx.got, Rx.take, Prooc.get, Prooc.set, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind

theorem it_takes_one_then_two_loop1 : ∀ (k : BitVec 32), (∃ r'1, Rx.new (k) = some r'1 ∧ (∃ r'2, Rx.take r'1 (1#32) = some (r'2, ()) ∧ ((∃ r'3, Rx.got r'2 = some (r'2, r'3) ∧ (r'3 = 1#32)) ∧ (∃ r'4, Rx.take r'2 (2#32) = some (r'4, ()) ∧ ((∃ r'5, Rx.got r'4 = some (r'4, r'5) ∧ (r'5 = 2#32)) ∧ True))))) := by
  intro k
  refine ⟨_, rfl, _, rfl, ⟨_, rfl, ?_⟩, _, rfl, ⟨_, rfl, ?_⟩, trivial⟩ <;>
    simp [Rx.new, Rx.raw, Rx.take, Rx.take.block1, Rx.got] <;> decide

/-- Everything owed. -/
theorem owed : RxClaims.Owed :=
  { made_it_holds_its_key_and_has_taken_nothing_loop1, it_takes_one_then_two_loop1 }

end Proof
end RxClaims
