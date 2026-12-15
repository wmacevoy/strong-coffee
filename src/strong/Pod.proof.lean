import PodOwed

/-! The proofs about Pod: a DRAFT by draft.py. Nothing here is trusted, and nothing here says
what is owed: that is `Pod.Owed`, generated from the class. Each statement was tried by the
automatic proofs; a statement they did not close is `sorry`, marked LEFT, which the audit refuses. -/

set_option maxHeartbeats 400000

namespace Pod
namespace Proof

theorem new_safe : Pod.new.isSome := by
  intros; simp_all [Pod.Inv, Pod.raw, Pod.new, Pod.mayRestock, Pod.getCap, Pod.fits, Pod.restore, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind

theorem new_inv : ∀ (me : Pod), Pod.new = some me → Pod.Inv me := by
  intros; simp_all [Pod.Inv, Pod.raw, Pod.new, Pod.mayRestock, Pod.getCap, Pod.fits, Pod.restore, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

theorem mayRestock_safe : ∀ (me : Pod), Pod.Inv me → (Pod.mayRestock me).isSome := by
  intros; simp_all [Pod.Inv, Pod.raw, Pod.new, Pod.mayRestock, Pod.getCap, Pod.fits, Pod.restore, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind

theorem mayRestock_same : ∀ (me : Pod) (me' : Pod) (r : BitVec 32), Pod.mayRestock me = some (me', r) → me' = me := by
  intros; simp_all [Pod.Inv, Pod.raw, Pod.new, Pod.mayRestock, Pod.getCap, Pod.fits, Pod.restore, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

theorem getCap_safe : ∀ (me : Pod), Pod.Inv me → (Pod.getCap me).isSome := by
  intros; simp_all [Pod.Inv, Pod.raw, Pod.new, Pod.mayRestock, Pod.getCap, Pod.fits, Pod.restore, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind

theorem getCap_same : ∀ (me : Pod) (me' : Pod) (r : BitVec 32), Pod.getCap me = some (me', r) → me' = me := by
  intros; simp_all [Pod.Inv, Pod.raw, Pod.new, Pod.mayRestock, Pod.getCap, Pod.fits, Pod.restore, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

theorem fits_safe : ∀ (me : Pod) (flag : BitVec 32), Pod.Inv me → (Pod.fits me flag).isSome := by
  intros; simp_all [Pod.Inv, Pod.raw, Pod.new, Pod.mayRestock, Pod.getCap, Pod.fits, Pod.restore, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind

theorem fits_same : ∀ (me : Pod) (flag : BitVec 32) (me' : Pod) (r : BitVec 8), Pod.fits me flag = some (me', r) → me' = me := by
  intros; simp_all [Pod.Inv, Pod.raw, Pod.new, Pod.mayRestock, Pod.getCap, Pod.fits, Pod.restore, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

theorem restore_safe : ∀ (me : Pod) (flag : BitVec 32) (cents : BitVec 32), Pod.Inv me → (Pod.restore me flag cents).isSome := by
  intros; simp_all [Pod.Inv, Pod.raw, Pod.new, Pod.mayRestock, Pod.getCap, Pod.fits, Pod.restore, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind

theorem restore_inv : ∀ (me : Pod) (flag : BitVec 32) (cents : BitVec 32) (me' : Pod) (r : BitVec 8), Pod.Inv me → Pod.restore me flag cents = some (me', r) → Pod.Inv me' := by
  intros; simp_all [Pod.Inv, Pod.raw, Pod.new, Pod.mayRestock, Pod.getCap, Pod.fits, Pod.restore, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

/-- Everything owed. -/
theorem owed : Pod.Owed :=
  { new_safe, new_inv, mayRestock_safe, mayRestock_same, getCap_safe, getCap_same, fits_safe, fits_same, restore_safe, restore_inv }

end Proof
end Pod
