import LinkOwed

/-! The proofs about Link: a DRAFT by draft.py. Nothing here is trusted, and nothing here says
what is owed: that is `Link.Owed`, generated from the class. Each statement was tried by the
automatic proofs; a statement they did not close is `sorry`, marked LEFT, which the audit refuses. -/

set_option maxHeartbeats 400000

namespace Link
namespace Proof

section
variable {Tx_S : Type} [Tx.ABI Tx_S] [laws_Tx : Tx.Laws Tx_S]
variable {Rx_S : Type} [Rx.ABI Rx_S] [laws_Rx : Rx.Laws Rx_S]
include laws_Tx laws_Rx

theorem new_safe : ∀ (k : BitVec 32), (Link.new (Tx_S := Tx_S) (Rx_S := Rx_S) k).isSome := by
  intro k
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp (Tx.Laws.new_safe (S := Tx_S) k)
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp (Rx.Laws.new_safe (S := Rx_S) k)
  simp [Link.new, ht, hr]

theorem new_inv : ∀ (k : BitVec 32) (me : (Link Tx_S Rx_S)), Link.new (Tx_S := Tx_S) (Rx_S := Rx_S) k = some me → Link.Inv (Tx_S := Tx_S) (Rx_S := Rx_S) me := by
  intro k me h
  obtain ⟨t, ht, ⟨kk, hk, hkk⟩, ⟨s0, hs, hs0⟩, -⟩ := Tx.Laws.made_it_holds_its_key_and_has_sealed_nothing_loop1 (S := Tx_S) k
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp (Rx.Laws.new_safe (S := Rx_S) k)
  have hti := Tx.Laws.new_inv (S := Tx_S) k t ht
  have hri := Rx.Laws.new_inv (S := Rx_S) k r hr
  simp [Link.new, Link.raw, ht, hr] at h
  subst h
  simp only [Link.Inv]
  refine ⟨hti, hri, ?_⟩
  simp [hk, hs, hkk, hs0]

theorem deliver_safe : ∀ (me : (Link Tx_S Rx_S)) (n : BitVec 32) (payload : Prooc.Bytes), Link.Inv (Tx_S := Tx_S) (Rx_S := Rx_S) me → (Link.deliver (Tx_S := Tx_S) (Rx_S := Rx_S) me n payload).isSome := by
  intro me n payload h
  obtain ⟨key, t, r, taken, slot⟩ := me
  simp only [Link.Inv] at h
  obtain ⟨ht, hr, hc⟩ := h
  simp only [Link.deliver]
  by_cases hb : (Prooc.Bytes.size payload ≠ 16#64 ∨ taken = 4294967295#32)
  · simp [hb]
  · have hsz : payload.bytes.size = 16 := by
      have := (Prooc.Bytes.size_eq payload 16#64).1 (by simp at hb; exact hb.1)
      simpa using this
    obtain ⟨⟨r1, g⟩, hG⟩ := Option.isSome_iff_exists.mp (Rx.Laws.got_safe (S := Rx_S) r hr)
    have e := Rx.Laws.got_same (S := Rx_S) r r1 g hG
    rw [e] at hG
    obtain ⟨⟨r2, u⟩, hT⟩ := Option.isSome_iff_exists.mp (Rx.Laws.take_safe (S := Rx_S) r n hr)
    have hr2 := Rx.Laws.take_inv (S := Rx_S) r n r2 u hr hT
    obtain ⟨⟨r3, g2⟩, hG2⟩ := Option.isSome_iff_exists.mp (Rx.Laws.got_safe (S := Rx_S) r2 hr2)
    have e := Rx.Laws.got_same (S := Rx_S) r2 r3 g2 hG2
    rw [e] at hG2
    simp [hb, Prooc.copyIn, hsz, hG, hT, hG2]
    split <;> simp

theorem deliver_inv : ∀ (me : (Link Tx_S Rx_S)) (n : BitVec 32) (payload : Prooc.Bytes) (me' : (Link Tx_S Rx_S)) (r : BitVec 32), Link.Inv (Tx_S := Tx_S) (Rx_S := Rx_S) me → Link.deliver (Tx_S := Tx_S) (Rx_S := Rx_S) me n payload = some (me', r) → Link.Inv (Tx_S := Tx_S) (Rx_S := Rx_S) me' := by
  intro me n payload me' rr h hop
  obtain ⟨key, t, r, taken, slot⟩ := me
  simp only [Link.Inv] at h
  obtain ⟨ht, hr, hc⟩ := h
  obtain ⟨⟨t1, s⟩, hS⟩ := Option.isSome_iff_exists.mp (Tx.Laws.sent_safe (S := Tx_S) t ht)
  have e := Tx.Laws.sent_same (S := Tx_S) t t1 s hS
  rw [e] at hS
  obtain ⟨⟨t1, kk⟩, hK⟩ := Option.isSome_iff_exists.mp (Tx.Laws.keyed_safe (S := Tx_S) t ht)
  have e := Tx.Laws.keyed_same (S := Tx_S) t t1 kk hK
  rw [e] at hK
  simp [hK, hS] at hc
  have hkk : kk = key := by
    by_cases hne : kk = key
    · exact hne
    · simp [hne] at hc
  have hle : s ≤ taken := by simpa [hkk] using hc
  simp only [Link.deliver] at hop
  by_cases hb : (Prooc.Bytes.size payload ≠ 16#64 ∨ taken = 4294967295#32)
  · simp [hb] at hop
    obtain ⟨rfl, -⟩ := hop
    simp only [Link.Inv]
    refine ⟨ht, hr, ?_⟩
    simp [hK, hS, hkk, hle]
  · have hsz : payload.bytes.size = 16 := by
      have := (Prooc.Bytes.size_eq payload 16#64).1 (by simp at hb; exact hb.1)
      simpa using this
    have hnm : taken ≠ 4294967295#32 := by simp at hb; exact hb.2
    obtain ⟨⟨r1, g⟩, hG⟩ := Option.isSome_iff_exists.mp (Rx.Laws.got_safe (S := Rx_S) r hr)
    have e := Rx.Laws.got_same (S := Rx_S) r r1 g hG
    rw [e] at hG
    obtain ⟨⟨r2, u⟩, hT⟩ := Option.isSome_iff_exists.mp (Rx.Laws.take_safe (S := Rx_S) r n hr)
    have hr2 := Rx.Laws.take_inv (S := Rx_S) r n r2 u hr hT
    obtain ⟨⟨r3, g2⟩, hG2⟩ := Option.isSome_iff_exists.mp (Rx.Laws.got_safe (S := Rx_S) r2 hr2)
    have e := Rx.Laws.got_same (S := Rx_S) r2 r3 g2 hG2
    rw [e] at hG2
    simp [hb, Prooc.copyIn, hsz, hG, hT, hG2] at hop
    split at hop
    · simp at hop
      obtain ⟨rfl, -⟩ := hop
      simp only [Link.Inv]
      refine ⟨ht, hr2, ?_⟩
      simp [hK, hS, hkk, hle] <;> bv_omega
    · simp at hop
      obtain ⟨rfl, -⟩ := hop
      simp only [Link.Inv]
      refine ⟨ht, hr2, ?_⟩
      simp [hK, hS, hkk, hle] <;> bv_omega

theorem reply_safe : ∀ (me : (Link Tx_S Rx_S)), Link.Inv (Tx_S := Tx_S) (Rx_S := Rx_S) me → (Link.reply (Tx_S := Tx_S) (Rx_S := Rx_S) me).isSome := by
  intro me h
  obtain ⟨key, t, r, taken, slot⟩ := me
  simp only [Link.Inv] at h
  obtain ⟨ht, hr, hc⟩ := h
  obtain ⟨⟨t1, s⟩, hS⟩ := Option.isSome_iff_exists.mp (Tx.Laws.sent_safe (S := Tx_S) t ht)
  have e := Tx.Laws.sent_same (S := Tx_S) t t1 s hS
  rw [e] at hS
  simp only [Link.reply]
  by_cases hlt : s < taken
  · have hp : Tx.ABI.act_pre (S := Tx_S) t := (Tx.Laws.act_pre_is (S := Tx_S) t ht).2 ⟨s, hS, by bv_omega⟩
    obtain ⟨⟨t2, u⟩, hA⟩ := Option.isSome_iff_exists.mp (Tx.Laws.act_safe (S := Tx_S) t ht hp)
    have ht2 := Tx.Laws.act_inv (S := Tx_S) t t2 u ht hp hA
    obtain ⟨⟨t3, s2⟩, hS2⟩ := Option.isSome_iff_exists.mp (Tx.Laws.sent_safe (S := Tx_S) t2 ht2)
    simp [hS, hlt, hA, hS2]
  · simp [hS, hlt]

theorem reply_inv : ∀ (me : (Link Tx_S Rx_S)) (me' : (Link Tx_S Rx_S)) (r : BitVec 32), Link.Inv (Tx_S := Tx_S) (Rx_S := Rx_S) me → Link.reply (Tx_S := Tx_S) (Rx_S := Rx_S) me = some (me', r) → Link.Inv (Tx_S := Tx_S) (Rx_S := Rx_S) me' := by
  intro me me' rr h hop
  obtain ⟨key, t, r, taken, slot⟩ := me
  simp only [Link.Inv] at h
  obtain ⟨ht, hr, hc⟩ := h
  obtain ⟨⟨t1, s⟩, hS⟩ := Option.isSome_iff_exists.mp (Tx.Laws.sent_safe (S := Tx_S) t ht)
  have e := Tx.Laws.sent_same (S := Tx_S) t t1 s hS
  rw [e] at hS
  obtain ⟨⟨t1, kk⟩, hK⟩ := Option.isSome_iff_exists.mp (Tx.Laws.keyed_safe (S := Tx_S) t ht)
  have e := Tx.Laws.keyed_same (S := Tx_S) t t1 kk hK
  rw [e] at hK
  simp [hK, hS] at hc
  have hkk : kk = key := by
    by_cases hne : kk = key
    · exact hne
    · simp [hne] at hc
  have hle : s ≤ taken := by simpa [hkk] using hc
  by_cases hlt : s < taken
  · have hp : Tx.ABI.act_pre (S := Tx_S) t := (Tx.Laws.act_pre_is (S := Tx_S) t ht).2 ⟨s, hS, by bv_omega⟩
    obtain ⟨⟨t2, u⟩, hA⟩ := Option.isSome_iff_exists.mp (Tx.Laws.act_safe (S := Tx_S) t ht hp)
    have ht2 := Tx.Laws.act_inv (S := Tx_S) t t2 u ht hp hA
    obtain ⟨g1, hg1, hg1'⟩ := Tx.Laws.after_act_keyed (S := Tx_S) t t2 u ht hp hA
    obtain ⟨g2, hg2, hg2'⟩ := Tx.Laws.after_act_sent (S := Tx_S) t t2 u ht hp hA
    rw [hK] at hg1; rw [hS] at hg2
    simp at hg1 hg2
    subst hg1; subst hg2
    simp [Link.reply, hS, hlt, hA, hg2'] at hop
    obtain ⟨rfl, -⟩ := hop
    simp only [Link.Inv]
    refine ⟨ht2, hr, ?_⟩
    simp [hg1', hg2', hkk]
    bv_omega
  · simp [Link.reply, hS, hlt] at hop
    obtain ⟨rfl, -⟩ := hop
    simp only [Link.Inv]
    refine ⟨ht, hr, ?_⟩
    simp [hK, hS, hkk, hle]

theorem at_safe : ∀ (me : (Link Tx_S Rx_S)) (i : BitVec 64), Link.Inv (Tx_S := Tx_S) (Rx_S := Rx_S) me → (Link.«at» (Tx_S := Tx_S) (Rx_S := Rx_S) me i).isSome := by
  intros; simp_all [Link.Inv, Link.raw, Link.new, Link.deliver, Link.reply, Link.«at», Link.keyed, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind

theorem at_same : ∀ (me : (Link Tx_S Rx_S)) (i : BitVec 64) (me' : (Link Tx_S Rx_S)) (r : BitVec 8), Link.«at» (Tx_S := Tx_S) (Rx_S := Rx_S) me i = some (me', r) → me' = me := by
  intros; simp_all [Link.Inv, Link.raw, Link.new, Link.deliver, Link.reply, Link.«at», Link.keyed, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

theorem keyed_safe : ∀ (me : (Link Tx_S Rx_S)), Link.Inv (Tx_S := Tx_S) (Rx_S := Rx_S) me → (Link.keyed (Tx_S := Tx_S) (Rx_S := Rx_S) me).isSome := by
  intros; simp_all [Link.Inv, Link.raw, Link.new, Link.deliver, Link.reply, Link.«at», Link.keyed, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind

theorem keyed_same : ∀ (me : (Link Tx_S Rx_S)) (me' : (Link Tx_S Rx_S)) (r : BitVec 32), Link.keyed (Tx_S := Tx_S) (Rx_S := Rx_S) me = some (me', r) → me' = me := by
  intros; simp_all [Link.Inv, Link.raw, Link.new, Link.deliver, Link.reply, Link.«at», Link.keyed, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

end

/-- Everything owed, of every implementation of what it uses that keeps its laws. -/
theorem owed : Link.Owed :=
  fun Tx_S _ _ Rx_S _ _ => { new_safe := new_safe (Tx_S := Tx_S) (Rx_S := Rx_S), new_inv := new_inv (Tx_S := Tx_S) (Rx_S := Rx_S), deliver_safe := deliver_safe (Tx_S := Tx_S) (Rx_S := Rx_S), deliver_inv := deliver_inv (Tx_S := Tx_S) (Rx_S := Rx_S), reply_safe := reply_safe (Tx_S := Tx_S) (Rx_S := Rx_S), reply_inv := reply_inv (Tx_S := Tx_S) (Rx_S := Rx_S), at_safe := at_safe (Tx_S := Tx_S) (Rx_S := Rx_S), at_same := at_same (Tx_S := Tx_S) (Rx_S := Rx_S), keyed_safe := keyed_safe (Tx_S := Tx_S) (Rx_S := Rx_S), keyed_same := keyed_same (Tx_S := Tx_S) (Rx_S := Rx_S) }

end Proof
end Link
