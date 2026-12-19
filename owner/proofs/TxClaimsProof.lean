import TxClaimsOwed
import TxProof

/-! What claims/Tx.claims.cpp claims of Tx, proved (strong-coffee's owner toy). Trusted for nothing. -/

set_option maxHeartbeats 400000

namespace TxClaims
namespace Proof

theorem made_it_holds_its_key_and_has_sealed_nothing_loop1 : ∀ (k : BitVec 32), (∃ t'1, Tx.new (k) = some t'1 ∧ ((∃ r'2, Tx.keyed t'1 = some (t'1, r'2) ∧ (r'2 = k)) ∧ ((∃ r'3, Tx.sent t'1 = some (t'1, r'3) ∧ (r'3 = 0#32)) ∧ True))) := by
  intros; simp_all [Tx.Inv, Tx.raw, Tx.new, Tx.keyed, Tx.sent, Tx.act_pre, Tx.act, Prooc.get, Prooc.set, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind

/-- Everything owed. -/
theorem owed : TxClaims.Owed :=
  { made_it_holds_its_key_and_has_sealed_nothing_loop1 }

end Proof
end TxClaims
