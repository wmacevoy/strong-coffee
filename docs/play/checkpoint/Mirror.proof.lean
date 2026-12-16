import MirrorOwed

/-! The proofs about Mirror: a DRAFT by draft.py. Nothing here is trusted, and nothing here says
what is owed: that is `Mirror.Owed`, generated from the class. Each statement was tried by the
automatic proofs; a statement they did not close is `sorry`, marked LEFT, which the audit refuses. -/

set_option maxHeartbeats 400000

namespace Mirror
namespace Proof

theorem new_safe : Mirror.new.isSome := by
  intros; simp_all [Mirror.Inv, Mirror.raw, Mirror.new, Mirror.mounted, Mirror.seq, Mirror.receive.block1, Mirror.receive.block4, Mirror.receive.block3, Mirror.receive.block2, Mirror.receive, Mirror.act, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind

theorem new_inv : ∀ (me : Mirror), Mirror.new = some me → Mirror.Inv me := by
  intros; simp_all [Mirror.Inv, Mirror.raw, Mirror.new, Mirror.mounted, Mirror.seq, Mirror.receive.block1, Mirror.receive.block4, Mirror.receive.block3, Mirror.receive.block2, Mirror.receive, Mirror.act, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

theorem mounted_safe : ∀ (me : Mirror), Mirror.Inv me → (Mirror.mounted me).isSome := by
  intros; simp_all [Mirror.Inv, Mirror.raw, Mirror.new, Mirror.mounted, Mirror.seq, Mirror.receive.block1, Mirror.receive.block4, Mirror.receive.block3, Mirror.receive.block2, Mirror.receive, Mirror.act, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind

theorem mounted_same : ∀ (me : Mirror) (me' : Mirror) (r : Network.Term), Mirror.mounted me = some (me', r) → me' = me := by
  intros; simp_all [Mirror.Inv, Mirror.raw, Mirror.new, Mirror.mounted, Mirror.seq, Mirror.receive.block1, Mirror.receive.block4, Mirror.receive.block3, Mirror.receive.block2, Mirror.receive, Mirror.act, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

theorem seq_safe : ∀ (me : Mirror), Mirror.Inv me → (Mirror.seq me).isSome := by
  intros; simp_all [Mirror.Inv, Mirror.raw, Mirror.new, Mirror.mounted, Mirror.seq, Mirror.receive.block1, Mirror.receive.block4, Mirror.receive.block3, Mirror.receive.block2, Mirror.receive, Mirror.act, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind

theorem seq_same : ∀ (me : Mirror) (me' : Mirror) (r : BitVec 64), Mirror.seq me = some (me', r) → me' = me := by
  intros; simp_all [Mirror.Inv, Mirror.raw, Mirror.new, Mirror.mounted, Mirror.seq, Mirror.receive.block1, Mirror.receive.block4, Mirror.receive.block3, Mirror.receive.block2, Mirror.receive, Mirror.act, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

theorem receive_safe : ∀ (me : Mirror) (got : Network.Term), Mirror.Inv me → (Mirror.receive me got).isSome := by
  intros; (try simp (disch := omega) [Mirror.Inv, Mirror.raw, Mirror.new, Mirror.mounted, Mirror.seq, Mirror.receive.block1, Mirror.receive.block4, Mirror.receive.block3, Mirror.receive.block2, Mirror.receive, Mirror.act, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.Bytes.read_of_lt] at *) <;> (try split) <;> (try split at *) <;> (try simp (disch := omega) [Mirror.Inv, Mirror.raw, Mirror.new, Mirror.mounted, Mirror.seq, Mirror.receive.block1, Mirror.receive.block4, Mirror.receive.block3, Mirror.receive.block2, Mirror.receive, Mirror.act, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.Bytes.read_of_lt] at *) <;> (try split) <;> (try split at *) <;> (try simp (disch := omega) [Mirror.Inv, Mirror.raw, Mirror.new, Mirror.mounted, Mirror.seq, Mirror.receive.block1, Mirror.receive.block4, Mirror.receive.block3, Mirror.receive.block2, Mirror.receive, Mirror.act, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.Bytes.read_of_lt] at *) <;> (try split) <;> (try split at *) <;> (try simp_all [Mirror.Inv, Mirror.raw, Mirror.new, Mirror.mounted, Mirror.seq, Mirror.receive.block1, Mirror.receive.block4, Mirror.receive.block3, Mirror.receive.block2, Mirror.receive, Mirror.act, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def]) <;> grind [Prooc.Bytes.size_toNat]

theorem receive_inv : ∀ (me : Mirror) (got : Network.Term) (me' : Mirror) (r : Network.Term), Mirror.Inv me → Mirror.receive me got = some (me', r) → Mirror.Inv me' := by
  intro me got me' r hinv h
  obtain ⟨hc, hp⟩ := hinv
  simp only [Mirror.receive, Mirror.receive.block1, Mirror.receive.block2, Mirror.receive.block3, Mirror.receive.block4, Mirror.seq, Mirror.mounted, bind, pure, Option.bind] at h
  repeat' split at *
  all_goals (simp_all [Mirror.Inv] <;> try grind)
  all_goals (try bv_omega)

theorem act_safe : ∀ (me : Mirror) («given» : Network.Term), Mirror.Inv me → (Mirror.act me «given»).isSome := by
  intros; simp_all [Mirror.Inv, Mirror.raw, Mirror.new, Mirror.mounted, Mirror.seq, Mirror.receive.block1, Mirror.receive.block4, Mirror.receive.block3, Mirror.receive.block2, Mirror.receive, Mirror.act, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind

theorem act_inv : ∀ (me : Mirror) («given» : Network.Term) (me' : Mirror) (r : Network.Term), Mirror.Inv me → Mirror.act me «given» = some (me', r) → Mirror.Inv me' := by
  intros; simp_all [Mirror.Inv, Mirror.raw, Mirror.new, Mirror.mounted, Mirror.seq, Mirror.receive.block1, Mirror.receive.block4, Mirror.receive.block3, Mirror.receive.block2, Mirror.receive, Mirror.act, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

/-- Everything owed. -/
theorem owed : Mirror.Owed :=
  { new_safe, new_inv, mounted_safe, mounted_same, seq_safe, seq_same, receive_safe, receive_inv, act_safe, act_inv }

end Proof
end Mirror
