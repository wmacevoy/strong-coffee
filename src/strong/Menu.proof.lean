import MenuOwed

/-! The proofs of what is owed of Menu. Drafted by draft.py, which closed all but the two
writes; those take the drink as 0 or 1 and each `if` in turn, as PodRack's do. -/

set_option maxHeartbeats 400000

namespace Menu
namespace Proof

theorem new_safe : Menu.new.isSome := by
  intros; simp_all [Menu.Inv, Menu.raw, Menu.new, Menu.getPhase, Menu.readOld, Menu.readNew, Menu.writeOld.block1, Menu.writeOld, Menu.writeNew.block1, Menu.writeNew, Menu.fill, Menu.expand, Menu.unexpand, Menu.switchReads, Menu.unswitchReads, Menu.contract, Menu.uncontract, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind

theorem new_inv : ∀ (me : Menu), Menu.new = some me → Menu.Inv me := by
  intros; simp_all [Menu.Inv, Menu.raw, Menu.new, Menu.getPhase, Menu.readOld, Menu.readNew, Menu.writeOld.block1, Menu.writeOld, Menu.writeNew.block1, Menu.writeNew, Menu.fill, Menu.expand, Menu.unexpand, Menu.switchReads, Menu.unswitchReads, Menu.contract, Menu.uncontract, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

theorem getPhase_safe : ∀ (me : Menu), Menu.Inv me → (Menu.getPhase me).isSome := by
  intros; simp_all [Menu.Inv, Menu.raw, Menu.new, Menu.getPhase, Menu.readOld, Menu.readNew, Menu.writeOld.block1, Menu.writeOld, Menu.writeNew.block1, Menu.writeNew, Menu.fill, Menu.expand, Menu.unexpand, Menu.switchReads, Menu.unswitchReads, Menu.contract, Menu.uncontract, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind

theorem getPhase_same : ∀ (me : Menu) (me' : Menu) (r : BitVec 32), Menu.getPhase me = some (me', r) → me' = me := by
  intros; simp_all [Menu.Inv, Menu.raw, Menu.new, Menu.getPhase, Menu.readOld, Menu.readNew, Menu.writeOld.block1, Menu.writeOld, Menu.writeNew.block1, Menu.writeNew, Menu.fill, Menu.expand, Menu.unexpand, Menu.switchReads, Menu.unswitchReads, Menu.contract, Menu.uncontract, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

theorem readOld_safe : ∀ (me : Menu) (drink : BitVec 32), Menu.Inv me → (Menu.readOld me drink).isSome := by
  intros; simp_all [Menu.Inv, Menu.raw, Menu.new, Menu.getPhase, Menu.readOld, Menu.readNew, Menu.writeOld.block1, Menu.writeOld, Menu.writeNew.block1, Menu.writeNew, Menu.fill, Menu.expand, Menu.unexpand, Menu.switchReads, Menu.unswitchReads, Menu.contract, Menu.uncontract, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind

theorem readOld_same : ∀ (me : Menu) (drink : BitVec 32) (me' : Menu) (r : BitVec 32), Menu.readOld me drink = some (me', r) → me' = me := by
  intros; simp_all [Menu.Inv, Menu.raw, Menu.new, Menu.getPhase, Menu.readOld, Menu.readNew, Menu.writeOld.block1, Menu.writeOld, Menu.writeNew.block1, Menu.writeNew, Menu.fill, Menu.expand, Menu.unexpand, Menu.switchReads, Menu.unswitchReads, Menu.contract, Menu.uncontract, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

theorem readNew_safe : ∀ (me : Menu) (drink : BitVec 32), Menu.Inv me → (Menu.readNew me drink).isSome := by
  intros; simp_all [Menu.Inv, Menu.raw, Menu.new, Menu.getPhase, Menu.readOld, Menu.readNew, Menu.writeOld.block1, Menu.writeOld, Menu.writeNew.block1, Menu.writeNew, Menu.fill, Menu.expand, Menu.unexpand, Menu.switchReads, Menu.unswitchReads, Menu.contract, Menu.uncontract, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind

theorem readNew_same : ∀ (me : Menu) (drink : BitVec 32) (me' : Menu) (r : BitVec 32), Menu.readNew me drink = some (me', r) → me' = me := by
  intros; simp_all [Menu.Inv, Menu.raw, Menu.new, Menu.getPhase, Menu.readOld, Menu.readNew, Menu.writeOld.block1, Menu.writeOld, Menu.writeNew.block1, Menu.writeNew, Menu.fill, Menu.expand, Menu.unexpand, Menu.switchReads, Menu.unswitchReads, Menu.contract, Menu.uncontract, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

theorem writeOld_safe : ∀ (me : Menu) (drink : BitVec 32) (price : BitVec 32), Menu.Inv me → (Menu.writeOld me drink price).isSome := by
  intros; simp_all [Menu.Inv, Menu.raw, Menu.new, Menu.getPhase, Menu.readOld, Menu.readNew, Menu.writeOld.block1, Menu.writeOld, Menu.writeNew.block1, Menu.writeNew, Menu.fill, Menu.expand, Menu.unexpand, Menu.switchReads, Menu.unswitchReads, Menu.contract, Menu.uncontract, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind

theorem writeOld_inv : ∀ (me : Menu) (drink : BitVec 32) (price : BitVec 32) (me' : Menu) (r : BitVec 8), Menu.Inv me → Menu.writeOld me drink price = some (me', r) → Menu.Inv me' := by
  intro me drink price me' r hinv h
  by_cases hd : drink ≥ 2#32
  · simp [Menu.writeOld, hd] at h; rw [← h.1]; exact hinv
  · have hk : drink = 0#32 ∨ drink = 1#32 := by bv_omega
    obtain ⟨phase, cents, mills, filled⟩ := me
    simp only [Menu.Inv] at hinv ⊢
    rcases hk with rfl | rfl <;>
    by_cases hp : price > 100000#32 <;> by_cases h3 : phase = 3#32 <;> by_cases h1 : phase ≥ 1#32 <;>
    simp [Menu.writeOld, Menu.writeOld.block1, Prooc.set, hp, h3, h1] at h <;>
    (try (rw [← h.1]; simp_all)) <;> (try (subst h; simp_all)) <;> bv_omega

theorem writeNew_safe : ∀ (me : Menu) (drink : BitVec 32) (price : BitVec 32), Menu.Inv me → (Menu.writeNew me drink price).isSome := by
  intros; simp_all [Menu.Inv, Menu.raw, Menu.new, Menu.getPhase, Menu.readOld, Menu.readNew, Menu.writeOld.block1, Menu.writeOld, Menu.writeNew.block1, Menu.writeNew, Menu.fill, Menu.expand, Menu.unexpand, Menu.switchReads, Menu.unswitchReads, Menu.contract, Menu.uncontract, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind

theorem writeNew_inv : ∀ (me : Menu) (drink : BitVec 32) (price : BitVec 32) (me' : Menu) (r : BitVec 8), Menu.Inv me → Menu.writeNew me drink price = some (me', r) → Menu.Inv me' := by
  intro me drink price me' r hinv h
  have hq : price ≤ 1000000#32 → price / 10#32 ≤ 100000#32 := by
    intro a; simp only [BitVec.le_def, BitVec.toNat_udiv] at *; simp at *; omega
  have hr : price % 10#32 = 0#32 → (price / 10#32) * 10#32 = price := by
    intro a; apply BitVec.eq_of_toNat_eq; have := congrArg BitVec.toNat a
    simp [BitVec.toNat_umod, BitVec.toNat_udiv, BitVec.toNat_mul] at *; omega
  by_cases hd : drink ≥ 2#32
  · simp [Menu.writeNew, hd] at h; rw [← h.1]; exact hinv
  · have hk : drink = 0#32 ∨ drink = 1#32 := by bv_omega
    obtain ⟨phase, cents, mills, filled⟩ := me
    simp only [Menu.Inv] at hinv ⊢
    rcases hk with rfl | rfl <;>
    by_cases hp : price > 1000000#32 <;> by_cases h3 : phase = 3#32 <;> by_cases hm : price % 10#32 ≠ 0#32 <;>
    by_cases h1 : phase ≥ 1#32 <;>
    simp [Menu.writeNew, Menu.writeNew.block1, Prooc.set, hp, h3, h1, hm] at h <;>
    (try (rw [← h.1]; simp_all)) <;> (try (subst h; simp_all)) <;>
    (generalize price / 10#32 = q at *; bv_omega)

theorem fill_safe : ∀ (me : Menu) (drink : BitVec 32), Menu.Inv me → (Menu.fill me drink).isSome := by
  intros; simp_all [Menu.Inv, Menu.raw, Menu.new, Menu.getPhase, Menu.readOld, Menu.readNew, Menu.writeOld.block1, Menu.writeOld, Menu.writeNew.block1, Menu.writeNew, Menu.fill, Menu.expand, Menu.unexpand, Menu.switchReads, Menu.unswitchReads, Menu.contract, Menu.uncontract, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind

theorem fill_inv : ∀ (me : Menu) (drink : BitVec 32) (me' : Menu) (r : BitVec 8), Menu.Inv me → Menu.fill me drink = some (me', r) → Menu.Inv me' := by
  intros; (try simp (disch := omega) [Menu.Inv, Menu.raw, Menu.new, Menu.getPhase, Menu.readOld, Menu.readNew, Menu.writeOld.block1, Menu.writeOld, Menu.writeNew.block1, Menu.writeNew, Menu.fill, Menu.expand, Menu.unexpand, Menu.switchReads, Menu.unswitchReads, Menu.contract, Menu.uncontract, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.sub, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn, Prooc.Bytes.read_of_lt] at *) <;> (try split) <;> (try split at *) <;> (try simp (disch := omega) [Menu.Inv, Menu.raw, Menu.new, Menu.getPhase, Menu.readOld, Menu.readNew, Menu.writeOld.block1, Menu.writeOld, Menu.writeNew.block1, Menu.writeNew, Menu.fill, Menu.expand, Menu.unexpand, Menu.switchReads, Menu.unswitchReads, Menu.contract, Menu.uncontract, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.sub, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn, Prooc.Bytes.read_of_lt] at *) <;> (try split) <;> (try split at *) <;> (try simp (disch := omega) [Menu.Inv, Menu.raw, Menu.new, Menu.getPhase, Menu.readOld, Menu.readNew, Menu.writeOld.block1, Menu.writeOld, Menu.writeNew.block1, Menu.writeNew, Menu.fill, Menu.expand, Menu.unexpand, Menu.switchReads, Menu.unswitchReads, Menu.contract, Menu.uncontract, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.sub, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn, Prooc.Bytes.read_of_lt] at *) <;> (try split) <;> (try split at *) <;> (try simp_all [Menu.Inv, Menu.raw, Menu.new, Menu.getPhase, Menu.readOld, Menu.readNew, Menu.writeOld.block1, Menu.writeOld, Menu.writeNew.block1, Menu.writeNew, Menu.fill, Menu.expand, Menu.unexpand, Menu.switchReads, Menu.unswitchReads, Menu.contract, Menu.uncontract, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.sub, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn]) <;> grind [Prooc.Bytes.size_toNat]

theorem expand_safe : ∀ (me : Menu), Menu.Inv me → (Menu.expand me).isSome := by
  intros; simp_all [Menu.Inv, Menu.raw, Menu.new, Menu.getPhase, Menu.readOld, Menu.readNew, Menu.writeOld.block1, Menu.writeOld, Menu.writeNew.block1, Menu.writeNew, Menu.fill, Menu.expand, Menu.unexpand, Menu.switchReads, Menu.unswitchReads, Menu.contract, Menu.uncontract, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind

theorem expand_inv : ∀ (me : Menu) (me' : Menu) (r : BitVec 8), Menu.Inv me → Menu.expand me = some (me', r) → Menu.Inv me' := by
  intros; simp_all [Menu.Inv, Menu.raw, Menu.new, Menu.getPhase, Menu.readOld, Menu.readNew, Menu.writeOld.block1, Menu.writeOld, Menu.writeNew.block1, Menu.writeNew, Menu.fill, Menu.expand, Menu.unexpand, Menu.switchReads, Menu.unswitchReads, Menu.contract, Menu.uncontract, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

theorem unexpand_safe : ∀ (me : Menu), Menu.Inv me → (Menu.unexpand me).isSome := by
  intros; simp_all [Menu.Inv, Menu.raw, Menu.new, Menu.getPhase, Menu.readOld, Menu.readNew, Menu.writeOld.block1, Menu.writeOld, Menu.writeNew.block1, Menu.writeNew, Menu.fill, Menu.expand, Menu.unexpand, Menu.switchReads, Menu.unswitchReads, Menu.contract, Menu.uncontract, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind

theorem unexpand_inv : ∀ (me : Menu) (me' : Menu) (r : BitVec 8), Menu.Inv me → Menu.unexpand me = some (me', r) → Menu.Inv me' := by
  intros; simp_all [Menu.Inv, Menu.raw, Menu.new, Menu.getPhase, Menu.readOld, Menu.readNew, Menu.writeOld.block1, Menu.writeOld, Menu.writeNew.block1, Menu.writeNew, Menu.fill, Menu.expand, Menu.unexpand, Menu.switchReads, Menu.unswitchReads, Menu.contract, Menu.uncontract, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

theorem switchReads_safe : ∀ (me : Menu), Menu.Inv me → (Menu.switchReads me).isSome := by
  intros; simp_all [Menu.Inv, Menu.raw, Menu.new, Menu.getPhase, Menu.readOld, Menu.readNew, Menu.writeOld.block1, Menu.writeOld, Menu.writeNew.block1, Menu.writeNew, Menu.fill, Menu.expand, Menu.unexpand, Menu.switchReads, Menu.unswitchReads, Menu.contract, Menu.uncontract, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind

theorem switchReads_inv : ∀ (me : Menu) (me' : Menu) (r : BitVec 8), Menu.Inv me → Menu.switchReads me = some (me', r) → Menu.Inv me' := by
  intros; (try simp (disch := omega) [Menu.Inv, Menu.raw, Menu.new, Menu.getPhase, Menu.readOld, Menu.readNew, Menu.writeOld.block1, Menu.writeOld, Menu.writeNew.block1, Menu.writeNew, Menu.fill, Menu.expand, Menu.unexpand, Menu.switchReads, Menu.unswitchReads, Menu.contract, Menu.uncontract, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.sub, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn, Prooc.Bytes.read_of_lt] at *) <;> (try split) <;> (try split at *) <;> (try simp (disch := omega) [Menu.Inv, Menu.raw, Menu.new, Menu.getPhase, Menu.readOld, Menu.readNew, Menu.writeOld.block1, Menu.writeOld, Menu.writeNew.block1, Menu.writeNew, Menu.fill, Menu.expand, Menu.unexpand, Menu.switchReads, Menu.unswitchReads, Menu.contract, Menu.uncontract, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.sub, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn, Prooc.Bytes.read_of_lt] at *) <;> (try split) <;> (try split at *) <;> (try simp (disch := omega) [Menu.Inv, Menu.raw, Menu.new, Menu.getPhase, Menu.readOld, Menu.readNew, Menu.writeOld.block1, Menu.writeOld, Menu.writeNew.block1, Menu.writeNew, Menu.fill, Menu.expand, Menu.unexpand, Menu.switchReads, Menu.unswitchReads, Menu.contract, Menu.uncontract, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.sub, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn, Prooc.Bytes.read_of_lt] at *) <;> (try split) <;> (try split at *) <;> (try simp_all [Menu.Inv, Menu.raw, Menu.new, Menu.getPhase, Menu.readOld, Menu.readNew, Menu.writeOld.block1, Menu.writeOld, Menu.writeNew.block1, Menu.writeNew, Menu.fill, Menu.expand, Menu.unexpand, Menu.switchReads, Menu.unswitchReads, Menu.contract, Menu.uncontract, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.sub, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn]) <;> grind [Prooc.Bytes.size_toNat]

theorem unswitchReads_safe : ∀ (me : Menu), Menu.Inv me → (Menu.unswitchReads me).isSome := by
  intros; simp_all [Menu.Inv, Menu.raw, Menu.new, Menu.getPhase, Menu.readOld, Menu.readNew, Menu.writeOld.block1, Menu.writeOld, Menu.writeNew.block1, Menu.writeNew, Menu.fill, Menu.expand, Menu.unexpand, Menu.switchReads, Menu.unswitchReads, Menu.contract, Menu.uncontract, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind

theorem unswitchReads_inv : ∀ (me : Menu) (me' : Menu) (r : BitVec 8), Menu.Inv me → Menu.unswitchReads me = some (me', r) → Menu.Inv me' := by
  intros; simp_all [Menu.Inv, Menu.raw, Menu.new, Menu.getPhase, Menu.readOld, Menu.readNew, Menu.writeOld.block1, Menu.writeOld, Menu.writeNew.block1, Menu.writeNew, Menu.fill, Menu.expand, Menu.unexpand, Menu.switchReads, Menu.unswitchReads, Menu.contract, Menu.uncontract, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

theorem contract_safe : ∀ (me : Menu), Menu.Inv me → (Menu.contract me).isSome := by
  intros; simp_all [Menu.Inv, Menu.raw, Menu.new, Menu.getPhase, Menu.readOld, Menu.readNew, Menu.writeOld.block1, Menu.writeOld, Menu.writeNew.block1, Menu.writeNew, Menu.fill, Menu.expand, Menu.unexpand, Menu.switchReads, Menu.unswitchReads, Menu.contract, Menu.uncontract, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind

theorem contract_inv : ∀ (me : Menu) (me' : Menu) (r : BitVec 8), Menu.Inv me → Menu.contract me = some (me', r) → Menu.Inv me' := by
  intros; simp_all [Menu.Inv, Menu.raw, Menu.new, Menu.getPhase, Menu.readOld, Menu.readNew, Menu.writeOld.block1, Menu.writeOld, Menu.writeNew.block1, Menu.writeNew, Menu.fill, Menu.expand, Menu.unexpand, Menu.switchReads, Menu.unswitchReads, Menu.contract, Menu.uncontract, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

theorem uncontract_safe : ∀ (me : Menu), Menu.Inv me → (Menu.uncontract me).isSome := by
  intros; simp_all [Menu.Inv, Menu.raw, Menu.new, Menu.getPhase, Menu.readOld, Menu.readNew, Menu.writeOld.block1, Menu.writeOld, Menu.writeNew.block1, Menu.writeNew, Menu.fill, Menu.expand, Menu.unexpand, Menu.switchReads, Menu.unswitchReads, Menu.contract, Menu.uncontract, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind

theorem uncontract_inv : ∀ (me : Menu) (me' : Menu) (r : BitVec 8), Menu.Inv me → Menu.uncontract me = some (me', r) → Menu.Inv me' := by
  intros; (try simp (disch := omega) [Menu.Inv, Menu.raw, Menu.new, Menu.getPhase, Menu.readOld, Menu.readNew, Menu.writeOld.block1, Menu.writeOld, Menu.writeNew.block1, Menu.writeNew, Menu.fill, Menu.expand, Menu.unexpand, Menu.switchReads, Menu.unswitchReads, Menu.contract, Menu.uncontract, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.sub, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn, Prooc.Bytes.read_of_lt] at *) <;> (try split) <;> (try split at *) <;> (try simp (disch := omega) [Menu.Inv, Menu.raw, Menu.new, Menu.getPhase, Menu.readOld, Menu.readNew, Menu.writeOld.block1, Menu.writeOld, Menu.writeNew.block1, Menu.writeNew, Menu.fill, Menu.expand, Menu.unexpand, Menu.switchReads, Menu.unswitchReads, Menu.contract, Menu.uncontract, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.sub, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn, Prooc.Bytes.read_of_lt] at *) <;> (try split) <;> (try split at *) <;> (try simp (disch := omega) [Menu.Inv, Menu.raw, Menu.new, Menu.getPhase, Menu.readOld, Menu.readNew, Menu.writeOld.block1, Menu.writeOld, Menu.writeNew.block1, Menu.writeNew, Menu.fill, Menu.expand, Menu.unexpand, Menu.switchReads, Menu.unswitchReads, Menu.contract, Menu.uncontract, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.sub, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn, Prooc.Bytes.read_of_lt] at *) <;> (try split) <;> (try split at *) <;> (try simp_all [Menu.Inv, Menu.raw, Menu.new, Menu.getPhase, Menu.readOld, Menu.readNew, Menu.writeOld.block1, Menu.writeOld, Menu.writeNew.block1, Menu.writeNew, Menu.fill, Menu.expand, Menu.unexpand, Menu.switchReads, Menu.unswitchReads, Menu.contract, Menu.uncontract, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.sub, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn]) <;> grind [Prooc.Bytes.size_toNat]

/-- Everything owed. -/
theorem owed : Menu.Owed :=
  { new_safe, new_inv, getPhase_safe, getPhase_same, readOld_safe, readOld_same, readNew_safe, readNew_same, writeOld_safe, writeOld_inv, writeNew_safe, writeNew_inv, fill_safe, fill_inv, expand_safe, expand_inv, unexpand_safe, unexpand_inv, switchReads_safe, switchReads_inv, unswitchReads_safe, unswitchReads_inv, contract_safe, contract_inv, uncontract_safe, uncontract_inv }

end Proof
namespace Laws
/-! THE LAWS of the migration, of every state that keeps the invariant, not only of one made
new (a C++ CLAIM speaks only of that). Each is a step of expand and contract and what it owes. -/

/-- A vector of two is its two elements. -/
theorem two {α} (v : Vector α 2) : v = #v[v[0], v[1]] := by
  ext i hi
  rcases i with _ | _ | i <;> simp
  omega

theorem set2 {α} (v : Vector α 2) (a b : α) (h0 h1) : (v.set 0 a h0).set 1 b h1 = #v[a, b] := by
  ext i hi
  rcases i with _ | _ | i <;> simp
  omega

/-- The v1 reader and the v2 reader read every price the same while there are cents. -/
theorem readers_agree (me : Menu) (d x y : BitVec 32) : Inv me → me.phase ≠ 3#32 → d < 2#32 →
    readOld me d = some (me, y) → readNew me d = some (me, x) → x = y * 10#32 := by
  intro hinv h3 hd ho hn
  obtain ⟨phase, cents, mills, filled⟩ := me
  have hk : d = 0#32 ∨ d = 1#32 := by bv_omega
  simp only [Inv] at hinv
  simp only at h3
  rcases hk with rfl | rfl <;>
  simp [readOld, readNew, Prooc.get, h3] at ho hn <;> subst ho <;>
  split at hn <;> simp at hn <;> subst hn <;> simp_all

/-- expand, undone, gives back the state before it. -/
theorem expand_undone (me me' : Menu) : Inv me → expand me = some (me', 1#8) →
    unexpand me' = some (me, 1#8) := by
  intro hinv h
  obtain ⟨phase, cents, mills, filled⟩ := me
  simp only [Inv] at hinv
  by_cases h0 : phase = 0#32
  · subst h0
    simp [expand] at h; subst h
    have f0 : filled[0] = 0#32 := by simp_all
    have f1 : filled[1] = 0#32 := by simp_all
    have m0 : mills[0] = 0#32 := by simp_all
    have m1 : mills[1] = 0#32 := by simp_all
    have hm : mills = #v[0#32, 0#32] := by rw [two mills, m0, m1]
    have hf : filled = #v[0#32, 0#32] := by rw [two filled, f0, f1]
    subst hm hf
    simp [unexpand, Prooc.set]
  · simp [expand, h0] at h <;> simp_all

/-- switchReads, undone, gives back the state before it. -/
theorem switch_undone (me me' : Menu) : switchReads me = some (me', 1#8) →
    unswitchReads me' = some (me, 1#8) := by
  intro h
  obtain ⟨phase, cents, mills, filled⟩ := me
  by_cases h1 : phase = 1#32
  · subst h1
    by_cases f0 : filled[0] = 1#32 <;> by_cases f1 : filled[1] = 1#32 <;>
      simp [switchReads, Prooc.get, f0, f1] at h <;> (try simp_all)
    subst h; simp [unswitchReads]
  · simp [switchReads, h1] at h <;> simp_all

/-- contract, undone, gives back the state before it: the cents come back from the mills. -/
theorem contract_undone (me me' : Menu) : Inv me → contract me = some (me', 1#8) →
    uncontract me' = some (me, 1#8) := by
  intro hinv h
  obtain ⟨phase, cents, mills, filled⟩ := me
  simp only [Inv] at hinv
  by_cases h2 : phase = 2#32
  · subst h2
    simp [contract, Prooc.set, set2] at h; subst h
    have c0 : cents[0] ≤ 100000#32 := by simp_all
    have c1 : cents[1] ≤ 100000#32 := by simp_all
    have e0 : mills[0] = cents[0] * 10#32 := by bv_omega
    have e1 : mills[1] = cents[1] * 10#32 := by bv_omega
    have r0 : mills[0] % 10#32 = 0#32 := by
      rw [e0]; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.le_def] at c0
      have hlt : cents[0].toNat * 10 < 4294967296 := by simp at c0; omega
      simp [BitVec.toNat_umod, BitVec.toNat_mul, Nat.mod_eq_of_lt hlt]
    have r1 : mills[1] % 10#32 = 0#32 := by
      rw [e1]; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.le_def] at c1
      have hlt : cents[1].toNat * 10 < 4294967296 := by simp at c1; omega
      simp [BitVec.toNat_umod, BitVec.toNat_mul, Nat.mod_eq_of_lt hlt]
    have q0 : mills[0] / 10#32 = cents[0] := by
      rw [e0]; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.le_def] at c0
      simp [BitVec.toNat_udiv, BitVec.toNat_mul] at *; omega
    have q1 : mills[1] / 10#32 = cents[1] := by
      rw [e1]; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.le_def] at c1
      simp [BitVec.toNat_udiv, BitVec.toNat_mul] at *; omega
    simp [uncontract, Prooc.get, Prooc.set, r0, r1, q0, q1]
    have := congrArg Vector.toArray (two cents); simpa using this.symm
  · simp [contract, h2] at h <;> simp_all

/-- A backfill done twice is the backfill done once. -/
theorem fill_twice (me me' : Menu) (d : BitVec 32) (x : BitVec 8) :
    fill me d = some (me', x) → fill me' d = some (me', 0#8) := by
  intro h
  obtain ⟨phase, cents, mills, filled⟩ := me
  by_cases hd : d ≥ 2#32
  · simp [fill, hd] at h; obtain ⟨rfl, rfl⟩ := h; simp [fill, hd]
  · have hk : d = 0#32 ∨ d = 1#32 := by bv_omega
    by_cases h1 : phase = 1#32
    · subst h1
      rcases hk with rfl | rfl <;> simp [fill, Prooc.get, Prooc.set] at h ⊢ <;> split at h <;> simp_all <;>
        (obtain ⟨rfl, rfl⟩ := h; simp_all)
    · simp [fill, hd, h1] at h; obtain ⟨rfl, rfl⟩ := h; simp [fill, hd, h1]

/-! What does not hold, each shown by one state. -/

/-- unexpand, redone, does not give back the state: the mills filled are lost (a reader cannot
tell, since they were ten times the cents). -/
theorem unexpand_redone_is_not_the_same : ∃ me me', Inv me ∧ unexpand me = some (me', 1#8) ∧
    expand me' ≠ some (me, 1#8) := by
  refine ⟨⟨1#32, #v[5#32, 0#32], #v[50#32, 0#32], #v[1#32, 0#32]⟩, ⟨0#32, #v[5#32, 0#32], #v[0#32, 0#32], #v[0#32, 0#32]⟩, ?_, ?_, ?_⟩
  · simp [Inv]
  · simp [unexpand, Prooc.set]
  · simp [expand]

/-- The contract stays undoable until the v2 code writes a price the cents cannot hold: then
uncontract refuses. The one-way door is that write, not the contract. -/
theorem the_door_closes_at_a_price_cents_cannot_hold : ∃ me me', Inv me ∧ me.phase = 3#32 ∧
    writeNew me 0#32 5#32 = some (me', 1#8) ∧ uncontract me' = some (me', 0#8) := by
  refine ⟨⟨3#32, #v[0#32, 0#32], #v[0#32, 0#32], #v[1#32, 1#32]⟩, ⟨3#32, #v[0#32, 0#32], #v[5#32, 0#32], #v[1#32, 1#32]⟩, ?_, rfl, ?_, ?_⟩
  · simp [Inv]
  · simp [writeNew, Prooc.set]
  · simp [uncontract, Prooc.get]

end Laws

end Menu
