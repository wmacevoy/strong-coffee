import LinkClaimsOwed
import LinkProof

/-! What claims/Link.claims.cpp claims of Link, proved (strong-coffee's owner toy). Trusted for
nothing. Link's parts are seen through their laws alone (Tx.Laws, Rx.Laws), never their models: so
what is proved here holds of every Tx and Rx that keep those laws. First what Link's own steps do
(made, delivered, delivered_taken, replied), then each claim from them. -/

set_option maxHeartbeats 400000

namespace LinkClaims
namespace Proof

section
variable {Tx_S : Type} [Tx.ABI Tx_S] [laws_Tx : Tx.Laws Tx_S]
variable {Rx_S : Type} [Rx.ABI Rx_S] [laws_Rx : Rx.Laws Rx_S]
include laws_Tx laws_Rx

/-- A new Link: its two ends new, made with its key; nothing taken; the slot zeros. -/
theorem made (k : BitVec 32) : ∃ t r, Tx.ABI.new (S := Tx_S) k = some t ∧ Rx.ABI.new (S := Rx_S) k = some r ∧
    Link.new (Tx_S := Tx_S) (Rx_S := Rx_S) k = some { key := k, tx := t, rx := r, taken := 0#32, slot := Vector.replicate 16 0#8 } := by
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp (Tx.Laws.new_safe (S := Tx_S) k)
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp (Rx.Laws.new_safe (S := Rx_S) k)
  exact ⟨t, r, ht, hr, by simp [Link.new, Link.raw, ht, hr]⟩

/-- What a delivery does, whatever Rx decides: the Tx and the key as they were; and either nothing
taken and the slot wiped, or one more taken and the slot the payload lent in this call. -/
theorem delivered (l : Link Tx_S Rx_S) (n : BitVec 32) (b : Prooc.Bytes) (h : Link.Inv l) :
    ∃ l' x, Link.deliver l n b = some (l', x) ∧ Link.Inv l' ∧ l'.tx = l.tx ∧ l'.key = l.key ∧
      ((x = 0#32 ∧ l'.taken = l.taken ∧ l'.slot = Vector.replicate 16 0#8) ∨
       (x = 1#32 ∧ l'.taken = l.taken + 1#32 ∧ l'.slot = Prooc.copied l.slot 0 b 0 16)) := by
  obtain ⟨⟨l', x⟩, hd⟩ := Option.isSome_iff_exists.mp (Link.Proof.deliver_safe (Tx_S := Tx_S) (Rx_S := Rx_S) l n b h)
  have hi := Link.Proof.deliver_inv (Tx_S := Tx_S) (Rx_S := Rx_S) l n b l' x h hd
  refine ⟨l', x, hd, hi, ?_⟩
  obtain ⟨key, t, r, taken, slot⟩ := l
  have hr : Rx.ABI.Inv r := h.2.1
  simp only [Link.deliver] at hd
  by_cases hb : (Prooc.Bytes.size b ≠ 16#64 ∨ taken = 4294967295#32)
  · simp [hb] at hd
    obtain ⟨rfl, rfl⟩ := hd
    simp
  · have hsz : b.bytes.size = 16 := by
      have := (Prooc.Bytes.size_eq b 16#64).1 (by simp at hb; exact hb.1)
      simpa using this
    obtain ⟨⟨r1, g⟩, hG⟩ := Option.isSome_iff_exists.mp (Rx.Laws.got_safe (S := Rx_S) r hr)
    have e := Rx.Laws.got_same (S := Rx_S) r r1 g hG
    rw [e] at hG
    obtain ⟨⟨r2, u⟩, hT⟩ := Option.isSome_iff_exists.mp (Rx.Laws.take_safe (S := Rx_S) r n hr)
    have hr2 := Rx.Laws.take_inv (S := Rx_S) r n r2 u hr hT
    obtain ⟨⟨r3, g2⟩, hG2⟩ := Option.isSome_iff_exists.mp (Rx.Laws.got_safe (S := Rx_S) r2 hr2)
    have e := Rx.Laws.got_same (S := Rx_S) r2 r3 g2 hG2
    rw [e] at hG2
    simp [hb, Prooc.copyIn, hsz, hG, hT, hG2] at hd
    split at hd
    · simp at hd
      obtain ⟨rfl, rfl⟩ := hd
      simp
    · simp at hd
      obtain ⟨rfl, rfl⟩ := hd
      simp

/-- A delivery Rx takes (its got() moved in this call): one more taken, the slot the payload. -/
theorem delivered_taken (l : Link Tx_S Rx_S) (n : BitVec 32) (b : Prooc.Bytes) (r2 : Rx_S) (g g2 : BitVec 32)
    (hsz : Prooc.Bytes.size b = 16#64) (hm : l.taken ≠ 4294967295#32)
    (hG : Rx.ABI.got (S := Rx_S) l.rx = some (l.rx, g)) (hT : Rx.ABI.take (S := Rx_S) l.rx n = some (r2, ()))
    (hG2 : Rx.ABI.got (S := Rx_S) r2 = some (r2, g2)) (hne : g2 ≠ g) :
    Link.deliver l n b = some ({ l with rx := r2, taken := l.taken + 1#32, slot := Prooc.copied l.slot 0 b 0 16 }, 1#32) := by
  have hs : b.bytes.size = 16 := by simpa using (Prooc.Bytes.size_eq b 16#64).1 hsz
  simp [Link.deliver, hsz, hm, Prooc.copyIn, hs, hG, hT, hG2, hne]

/-- What a reply does: the Rx, the count taken, the key and the slot as they were; and either a
datagram taken is unanswered (sent() below taken), and the Tx seals one more, under sent() + 1, which
is what is given back; or none is, and nothing changes and 0 is given back. -/
theorem replied (l : Link Tx_S Rx_S) (h : Link.Inv l) :
    ∃ l' a s, Link.reply l = some (l', a) ∧ Link.Inv l' ∧ Tx.ABI.sent (S := Tx_S) l.tx = some (l.tx, s) ∧
      l'.taken = l.taken ∧ l'.key = l.key ∧
      ((s < l.taken ∧ a = s + 1#32 ∧ Tx.ABI.sent (S := Tx_S) l'.tx = some (l'.tx, s + 1#32)) ∨
       (¬ s < l.taken ∧ a = 0#32 ∧ l'.tx = l.tx)) := by
  obtain ⟨⟨l', a⟩, hp⟩ := Option.isSome_iff_exists.mp (Link.Proof.reply_safe (Tx_S := Tx_S) (Rx_S := Rx_S) l h)
  have hi := Link.Proof.reply_inv (Tx_S := Tx_S) (Rx_S := Rx_S) l l' a h hp
  obtain ⟨key, t, r, taken, slot⟩ := l
  have ht : Tx.ABI.Inv t := h.1
  obtain ⟨⟨t1, s⟩, hS⟩ := Option.isSome_iff_exists.mp (Tx.Laws.sent_safe (S := Tx_S) t ht)
  have e := Tx.Laws.sent_same (S := Tx_S) t t1 s hS
  rw [e] at hS
  refine ⟨l', a, s, hp, hi, hS, ?_⟩
  by_cases hlt : s < taken
  · have hpre : Tx.ABI.act_pre (S := Tx_S) t := (Tx.Laws.act_pre_is (S := Tx_S) t ht).2 ⟨s, hS, by bv_omega⟩
    obtain ⟨⟨t2, u⟩, hA⟩ := Option.isSome_iff_exists.mp (Tx.Laws.act_safe (S := Tx_S) t ht hpre)
    obtain ⟨g2, hg2, hg2'⟩ := Tx.Laws.after_act_sent (S := Tx_S) t t2 u ht hpre hA
    rw [hS] at hg2
    simp at hg2
    subst hg2
    simp [Link.reply, hS, hlt, hA, hg2'] at hp
    obtain ⟨rfl, rfl⟩ := hp
    simp [hlt, hg2']
  · simp [Link.reply, hS, hlt] at hp
    obtain ⟨rfl, rfl⟩ := hp
    simp [hlt]

theorem a_new_link_replies_nothing_loop1 : ∀ (k : BitVec 32), (∃ l'1, (Link.new (Tx_S := Tx_S) (Rx_S := Rx_S)) (k) = some l'1 ∧ (∃ l'2 r'3, (Link.reply (Tx_S := Tx_S) (Rx_S := Rx_S)) l'1 = some (l'2, r'3) ∧ ((r'3 = 0#32) ∧ True))) := by
  intro k
  obtain ⟨t, r, ht, hr, hl⟩ := made (Tx_S := Tx_S) (Rx_S := Rx_S) k
  have hi := Link.Proof.new_inv (Tx_S := Tx_S) (Rx_S := Rx_S) k _ hl
  obtain ⟨l', a, s, hp, -, hS, -, -, hc⟩ := replied _ hi
  refine ⟨_, hl, l', a, hp, ?_, trivial⟩
  rcases hc with ⟨hlt, -, -⟩ | ⟨-, ha, -⟩
  · simp at hlt
  · exact ha

/-- A new Tx has sealed nothing; a new Rx has taken nothing, then takes nonce 1, then nonce 2 (Rx's
laws, from its claims). -/
theorem tx_run (k : BitVec 32) (t : Tx_S) (ht : Tx.ABI.new (S := Tx_S) k = some t) :
    Tx.ABI.sent (S := Tx_S) t = some (t, 0#32) := by
  obtain ⟨t', h1, -, ⟨g, hg, hg0⟩, -⟩ := Tx.Laws.made_it_holds_its_key_and_has_sealed_nothing_loop1 (S := Tx_S) k
  rw [ht] at h1
  simp at h1
  subst h1
  subst hg0
  exact hg

theorem rx_run (k : BitVec 32) (r : Rx_S) (hr : Rx.ABI.new (S := Rx_S) k = some r) :
    Rx.ABI.got (S := Rx_S) r = some (r, 0#32) ∧ ∃ r2 r4, Rx.ABI.take (S := Rx_S) r 1#32 = some (r2, ()) ∧
      Rx.ABI.got (S := Rx_S) r2 = some (r2, 1#32) ∧ Rx.ABI.take (S := Rx_S) r2 2#32 = some (r4, ()) ∧
      Rx.ABI.got (S := Rx_S) r4 = some (r4, 2#32) := by
  obtain ⟨r', h1, -, ⟨g, hg, hg0⟩, -⟩ := Rx.Laws.made_it_holds_its_key_and_has_taken_nothing_loop1 (S := Rx_S) k
  obtain ⟨r'', h2, r2, hT, ⟨g1, hg1, hg1'⟩, r4, hT2, ⟨g2, hg2, hg2'⟩, -⟩ := Rx.Laws.it_takes_one_then_two_loop1 (S := Rx_S) k
  rw [hr] at h1 h2
  simp at h1 h2
  subst h1 h2 hg0 hg1' hg2'
  exact ⟨hg, r2, r4, hT, hg1, hT2, hg2⟩

theorem one_reply_to_each_datagram_taken_loop1 : ∀ (b : Prooc.Bytes), Prooc.Bytes.size b = 16#64 → (∃ l'1, (Link.new (Tx_S := Tx_S) (Rx_S := Rx_S)) (7#32) = some l'1 ∧ (∃ l'2 t'3, (Link.deliver (Tx_S := Tx_S) (Rx_S := Rx_S)) l'1 (1#32) (b) = some (l'2, t'3) ∧ (∃ l'4 a'5, (Link.reply (Tx_S := Tx_S) (Rx_S := Rx_S)) l'2 = some (l'4, a'5) ∧ (∃ l'6 c'7, (Link.reply (Tx_S := Tx_S) (Rx_S := Rx_S)) l'4 = some (l'6, c'7) ∧ ((((t'3 = 1#32) ∧ (a'5 = 1#32)) ∧ (c'7 = 0#32)) ∧ True))))) := by
  intro b hb
  obtain ⟨t, r, ht, hr, hl⟩ := made (Tx_S := Tx_S) (Rx_S := Rx_S) 7#32
  have hi := Link.Proof.new_inv (Tx_S := Tx_S) (Rx_S := Rx_S) 7#32 _ hl
  have hs0 := tx_run (Rx_S := Rx_S) 7#32 t ht
  obtain ⟨hg0, r2, r4, hT, hg1, -, -⟩ := rx_run (Tx_S := Tx_S) 7#32 r hr
  have hd := delivered_taken (Tx_S := Tx_S) (Rx_S := Rx_S) ({ key := 7#32, tx := t, rx := r, taken := 0#32, slot := Vector.replicate 16 0#8 } : Link Tx_S Rx_S) 1#32 b r2 0#32 1#32 hb (by simp) hg0 hT hg1 (by decide)
  have hi2 := Link.Proof.deliver_inv (Tx_S := Tx_S) (Rx_S := Rx_S) _ _ _ _ _ hi hd
  obtain ⟨l4, a, s, hp, hi4, hS, htk, -, hc⟩ := replied _ hi2
  obtain ⟨l6, c, s', hp2, -, hS', htk', -, hc'⟩ := replied _ hi4
  refine ⟨_, hl, _, _, hd, l4, a, hp, l6, c, hp2, ?_, trivial⟩
  simp only at hS htk
  rw [hs0] at hS
  simp at hS
  subst hS
  rcases hc with ⟨-, ha, hS4⟩ | ⟨hlt, -, -⟩
  · rw [hS4] at hS'
    simp at hS'
    subst hS'
    rcases hc' with ⟨hlt', -, -⟩ | ⟨-, hc0, -⟩
    · rw [htk] at hlt'
      simp at hlt'
    · exact ⟨⟨rfl, by rw [ha]; decide⟩, hc0⟩
  · simp at hlt

theorem two_replies_two_nonces_loop1 : ∀ (b : Prooc.Bytes), Prooc.Bytes.size b = 16#64 → (∃ l'1, (Link.new (Tx_S := Tx_S) (Rx_S := Rx_S)) (7#32) = some l'1 ∧ (∃ l'2 t1'3, (Link.deliver (Tx_S := Tx_S) (Rx_S := Rx_S)) l'1 (1#32) (b) = some (l'2, t1'3) ∧ (∃ l'4 t2'5, (Link.deliver (Tx_S := Tx_S) (Rx_S := Rx_S)) l'2 (2#32) (b) = some (l'4, t2'5) ∧ (∃ l'6 a'7, (Link.reply (Tx_S := Tx_S) (Rx_S := Rx_S)) l'4 = some (l'6, a'7) ∧ (∃ l'8 c'9, (Link.reply (Tx_S := Tx_S) (Rx_S := Rx_S)) l'6 = some (l'8, c'9) ∧ (((t1'3 = 1#32) ∧ (t2'5 = 1#32)) ∧ (((a'7 = 1#32) ∧ (c'9 = 2#32)) ∧ True))))))) := by
  intro b hb
  obtain ⟨t, r, ht, hr, hl⟩ := made (Tx_S := Tx_S) (Rx_S := Rx_S) 7#32
  have hi := Link.Proof.new_inv (Tx_S := Tx_S) (Rx_S := Rx_S) 7#32 _ hl
  have hs0 := tx_run (Rx_S := Rx_S) 7#32 t ht
  obtain ⟨hg0, r2, r4, hT, hg1, hT2, hg2⟩ := rx_run (Tx_S := Tx_S) 7#32 r hr
  have hd := delivered_taken (Tx_S := Tx_S) (Rx_S := Rx_S) ({ key := 7#32, tx := t, rx := r, taken := 0#32, slot := Vector.replicate 16 0#8 } : Link Tx_S Rx_S) 1#32 b r2 0#32 1#32 hb (by simp) hg0 hT hg1 (by decide)
  have hi2 := Link.Proof.deliver_inv (Tx_S := Tx_S) (Rx_S := Rx_S) _ _ _ _ _ hi hd
  have hd2 := delivered_taken (Tx_S := Tx_S) (Rx_S := Rx_S) ({ key := 7#32, tx := t, rx := r2, taken := 0#32 + 1#32, slot := Prooc.copied (Vector.replicate 16 0#8) 0 b 0 16 } : Link Tx_S Rx_S) 2#32 b r4 1#32 2#32 hb (by simp) hg1 hT2 hg2 (by decide)
  have hi3 := Link.Proof.deliver_inv (Tx_S := Tx_S) (Rx_S := Rx_S) _ _ _ _ _ hi2 hd2
  obtain ⟨l6, a, s, hp, hi6, hS, htk, -, hc⟩ := replied _ hi3
  obtain ⟨l8, c, s', hp2, -, hS', htk', -, hc'⟩ := replied _ hi6
  refine ⟨_, hl, _, _, hd, _, _, hd2, l6, a, hp, l8, c, hp2, ⟨rfl, rfl⟩, ?_, trivial⟩
  simp only at hS htk
  rw [hs0] at hS
  simp at hS
  subst hS
  rcases hc with ⟨-, ha, hS6⟩ | ⟨hlt, -, -⟩
  · rw [hS6] at hS'
    simp at hS'
    subst hS'
    rcases hc' with ⟨-, hc2, -⟩ | ⟨hlt', -, -⟩
    · exact ⟨by rw [ha]; decide, by rw [hc2]; decide⟩
    · rw [htk] at hlt'
      simp at hlt'
  · simp at hlt

theorem a_nonce_never_comes_twice_loop3 : ∀ (n1 : BitVec 32) (n2 : BitVec 32) (b : Prooc.Bytes), Prooc.Bytes.size b = 16#64 → (∃ l'1, (Link.new (Tx_S := Tx_S) (Rx_S := Rx_S)) (7#32) = some l'1 ∧ (∃ l'2 t1'3, (Link.deliver (Tx_S := Tx_S) (Rx_S := Rx_S)) l'1 (n1) (b) = some (l'2, t1'3) ∧ (∃ l'4 t2'5, (Link.deliver (Tx_S := Tx_S) (Rx_S := Rx_S)) l'2 (n2) (b) = some (l'4, t2'5) ∧ (∃ l'6 a'7, (Link.reply (Tx_S := Tx_S) (Rx_S := Rx_S)) l'4 = some (l'6, a'7) ∧ (∃ l'8 c'9, (Link.reply (Tx_S := Tx_S) (Rx_S := Rx_S)) l'6 = some (l'8, c'9) ∧ (((t1'3 ≤ 1#32) ∧ (t2'5 ≤ 1#32)) ∧ (((c'9 = 0#32) ∨ (a'7 < c'9)) ∧ True))))))) := by
  intro n1 n2 b hb
  obtain ⟨t, r, ht, hr, hl⟩ := made (Tx_S := Tx_S) (Rx_S := Rx_S) 7#32
  have hi := Link.Proof.new_inv (Tx_S := Tx_S) (Rx_S := Rx_S) 7#32 _ hl
  have hs0 := tx_run (Rx_S := Rx_S) 7#32 t ht
  obtain ⟨l2, x1, hd1, hi2, htx2, -, hc1⟩ := delivered _ n1 b hi
  obtain ⟨l4, x2, hd2, hi4, htx4, -, hc2⟩ := delivered _ n2 b hi2
  obtain ⟨l6, a, s, hp, hi6, hS, htk, -, hc⟩ := replied _ hi4
  obtain ⟨l8, c, s', hp2, -, hS', htk', -, hc'⟩ := replied _ hi6
  refine ⟨_, hl, l2, x1, hd1, l4, x2, hd2, l6, a, hp, l8, c, hp2, ⟨?_, ?_⟩, ?_, trivial⟩
  · rcases hc1 with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> decide
  · rcases hc2 with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> decide
  rw [htx4, htx2] at hS
  simp only at hS
  rw [hs0] at hS
  simp at hS
  subst hS
  rcases hc with ⟨hlt, ha, hS6⟩ | ⟨hlt, ha, htx6⟩
  · rw [hS6] at hS'
    simp at hS'
    subst hS'
    rcases hc' with ⟨-, hc2, -⟩ | ⟨-, hc0, -⟩
    · right
      rw [ha, hc2]
      decide
    · left
      exact hc0
  · rw [htx6] at hS'
    rw [htx4, htx2] at hS'
    simp only at hS'
    rw [hs0] at hS'
    simp at hS'
    subst hS'
    rcases hc' with ⟨hlt', -, -⟩ | ⟨-, hc0, -⟩
    · rw [htk] at hlt'
      exact absurd hlt' hlt
    · left; exact hc0

theorem the_slot_is_read_only_when_taken_in_this_call_loop2 : ∀ (n : BitVec 32) (b : Prooc.Bytes), Prooc.Bytes.size b = 16#64 → (∃ l'1, (Link.new (Tx_S := Tx_S) (Rx_S := Rx_S)) (7#32) = some l'1 ∧ (∃ l'2 first'3, (Link.deliver (Tx_S := Tx_S) (Rx_S := Rx_S)) l'1 (1#32) (b) = some (l'2, first'3) ∧ (∃ l'4 took'5, (Link.deliver (Tx_S := Tx_S) (Rx_S := Rx_S)) l'2 (n) (b) = some (l'4, took'5) ∧ ((first'3 = 1#32) ∧ ((∃ r'6 r'7 r'8 r'9 r'10 r'11 r'12 r'13 r'14 r'15 r'16 r'17 r'18 r'19 r'20 r'21, (Link.at (Tx_S := Tx_S) (Rx_S := Rx_S)) l'4 (0#64) = some (l'4, r'6) ∧ (Link.at (Tx_S := Tx_S) (Rx_S := Rx_S)) l'4 (1#64) = some (l'4, r'7) ∧ (Link.at (Tx_S := Tx_S) (Rx_S := Rx_S)) l'4 (2#64) = some (l'4, r'8) ∧ (Link.at (Tx_S := Tx_S) (Rx_S := Rx_S)) l'4 (3#64) = some (l'4, r'9) ∧ (Link.at (Tx_S := Tx_S) (Rx_S := Rx_S)) l'4 (4#64) = some (l'4, r'10) ∧ (Link.at (Tx_S := Tx_S) (Rx_S := Rx_S)) l'4 (5#64) = some (l'4, r'11) ∧ (Link.at (Tx_S := Tx_S) (Rx_S := Rx_S)) l'4 (6#64) = some (l'4, r'12) ∧ (Link.at (Tx_S := Tx_S) (Rx_S := Rx_S)) l'4 (7#64) = some (l'4, r'13) ∧ (Link.at (Tx_S := Tx_S) (Rx_S := Rx_S)) l'4 (8#64) = some (l'4, r'14) ∧ (Link.at (Tx_S := Tx_S) (Rx_S := Rx_S)) l'4 (9#64) = some (l'4, r'15) ∧ (Link.at (Tx_S := Tx_S) (Rx_S := Rx_S)) l'4 (10#64) = some (l'4, r'16) ∧ (Link.at (Tx_S := Tx_S) (Rx_S := Rx_S)) l'4 (11#64) = some (l'4, r'17) ∧ (Link.at (Tx_S := Tx_S) (Rx_S := Rx_S)) l'4 (12#64) = some (l'4, r'18) ∧ (Link.at (Tx_S := Tx_S) (Rx_S := Rx_S)) l'4 (13#64) = some (l'4, r'19) ∧ (Link.at (Tx_S := Tx_S) (Rx_S := Rx_S)) l'4 (14#64) = some (l'4, r'20) ∧ (Link.at (Tx_S := Tx_S) (Rx_S := Rx_S)) l'4 (15#64) = some (l'4, r'21) ∧ ((took'5 = 1#32) ∨ ((((((((((((((((r'6 = 0#8) ∧ (r'7 = 0#8)) ∧ (r'8 = 0#8)) ∧ (r'9 = 0#8)) ∧ (r'10 = 0#8)) ∧ (r'11 = 0#8)) ∧ (r'12 = 0#8)) ∧ (r'13 = 0#8)) ∧ (r'14 = 0#8)) ∧ (r'15 = 0#8)) ∧ (r'16 = 0#8)) ∧ (r'17 = 0#8)) ∧ (r'18 = 0#8)) ∧ (r'19 = 0#8)) ∧ (r'20 = 0#8)) ∧ (r'21 = 0#8)))) ∧ (((took'5 = 0#32) ∨ (∃ r'52 v'53, (Link.at (Tx_S := Tx_S) (Rx_S := Rx_S)) l'4 (0#64) = some (l'4, r'52) ∧ Prooc.Bytes.read b (0#64).toNat = some v'53 ∧ ((((((((((((((((r'52 = v'53) ∧ (∃ r'50 v'51, (Link.at (Tx_S := Tx_S) (Rx_S := Rx_S)) l'4 (1#64) = some (l'4, r'50) ∧ Prooc.Bytes.read b (1#64).toNat = some v'51 ∧ (r'50 = v'51))) ∧ (∃ r'48 v'49, (Link.at (Tx_S := Tx_S) (Rx_S := Rx_S)) l'4 (2#64) = some (l'4, r'48) ∧ Prooc.Bytes.read b (2#64).toNat = some v'49 ∧ (r'48 = v'49))) ∧ (∃ r'46 v'47, (Link.at (Tx_S := Tx_S) (Rx_S := Rx_S)) l'4 (3#64) = some (l'4, r'46) ∧ Prooc.Bytes.read b (3#64).toNat = some v'47 ∧ (r'46 = v'47))) ∧ (∃ r'44 v'45, (Link.at (Tx_S := Tx_S) (Rx_S := Rx_S)) l'4 (4#64) = some (l'4, r'44) ∧ Prooc.Bytes.read b (4#64).toNat = some v'45 ∧ (r'44 = v'45))) ∧ (∃ r'42 v'43, (Link.at (Tx_S := Tx_S) (Rx_S := Rx_S)) l'4 (5#64) = some (l'4, r'42) ∧ Prooc.Bytes.read b (5#64).toNat = some v'43 ∧ (r'42 = v'43))) ∧ (∃ r'40 v'41, (Link.at (Tx_S := Tx_S) (Rx_S := Rx_S)) l'4 (6#64) = some (l'4, r'40) ∧ Prooc.Bytes.read b (6#64).toNat = some v'41 ∧ (r'40 = v'41))) ∧ (∃ r'38 v'39, (Link.at (Tx_S := Tx_S) (Rx_S := Rx_S)) l'4 (7#64) = some (l'4, r'38) ∧ Prooc.Bytes.read b (7#64).toNat = some v'39 ∧ (r'38 = v'39))) ∧ (∃ r'36 v'37, (Link.at (Tx_S := Tx_S) (Rx_S := Rx_S)) l'4 (8#64) = some (l'4, r'36) ∧ Prooc.Bytes.read b (8#64).toNat = some v'37 ∧ (r'36 = v'37))) ∧ (∃ r'34 v'35, (Link.at (Tx_S := Tx_S) (Rx_S := Rx_S)) l'4 (9#64) = some (l'4, r'34) ∧ Prooc.Bytes.read b (9#64).toNat = some v'35 ∧ (r'34 = v'35))) ∧ (∃ r'32 v'33, (Link.at (Tx_S := Tx_S) (Rx_S := Rx_S)) l'4 (10#64) = some (l'4, r'32) ∧ Prooc.Bytes.read b (10#64).toNat = some v'33 ∧ (r'32 = v'33))) ∧ (∃ r'30 v'31, (Link.at (Tx_S := Tx_S) (Rx_S := Rx_S)) l'4 (11#64) = some (l'4, r'30) ∧ Prooc.Bytes.read b (11#64).toNat = some v'31 ∧ (r'30 = v'31))) ∧ (∃ r'28 v'29, (Link.at (Tx_S := Tx_S) (Rx_S := Rx_S)) l'4 (12#64) = some (l'4, r'28) ∧ Prooc.Bytes.read b (12#64).toNat = some v'29 ∧ (r'28 = v'29))) ∧ (∃ r'26 v'27, (Link.at (Tx_S := Tx_S) (Rx_S := Rx_S)) l'4 (13#64) = some (l'4, r'26) ∧ Prooc.Bytes.read b (13#64).toNat = some v'27 ∧ (r'26 = v'27))) ∧ (∃ r'24 v'25, (Link.at (Tx_S := Tx_S) (Rx_S := Rx_S)) l'4 (14#64) = some (l'4, r'24) ∧ Prooc.Bytes.read b (14#64).toNat = some v'25 ∧ (r'24 = v'25))) ∧ (∃ r'22 v'23, (Link.at (Tx_S := Tx_S) (Rx_S := Rx_S)) l'4 (15#64) = some (l'4, r'22) ∧ Prooc.Bytes.read b (15#64).toNat = some v'23 ∧ (r'22 = v'23))))) ∧ True)))))) := by
  intro n b hb
  obtain ⟨t, r, ht, hr, hl⟩ := made (Tx_S := Tx_S) (Rx_S := Rx_S) 7#32
  have hi := Link.Proof.new_inv (Tx_S := Tx_S) (Rx_S := Rx_S) 7#32 _ hl
  obtain ⟨hg0, r2, r4, hT, hg1, -, -⟩ := rx_run (Tx_S := Tx_S) 7#32 r hr
  have hd := delivered_taken (Tx_S := Tx_S) (Rx_S := Rx_S) ({ key := 7#32, tx := t, rx := r, taken := 0#32, slot := Vector.replicate 16 0#8 } : Link Tx_S Rx_S) 1#32 b r2 0#32 1#32 hb (by simp) hg0 hT hg1 (by decide)
  have hi2 := Link.Proof.deliver_inv (Tx_S := Tx_S) (Rx_S := Rx_S) _ _ _ _ _ hi hd
  obtain ⟨l4, x, hd2, -, -, -, hc⟩ := delivered _ n b hi2
  have hs : b.bytes.size = 16 := by simpa using (Prooc.Bytes.size_eq b 16#64).1 hb
  refine ⟨_, hl, _, _, hd, l4, x, hd2, rfl, ?_⟩
  rcases hc with ⟨rfl, -, hslot⟩ | ⟨rfl, -, hslot⟩
  · simp [Link.«at», Prooc.get, hslot]
  · simp [Link.«at», Prooc.get, hslot, Prooc.copied, Prooc.Bytes.read, hs, Prooc.Bytes.byte]

end

/-- Everything owed, of every Tx and Rx that keep their laws. -/
theorem owed : LinkClaims.Owed :=
  fun Tx_S _ _ Rx_S _ _ => { a_new_link_replies_nothing_loop1 := a_new_link_replies_nothing_loop1 (Tx_S := Tx_S) (Rx_S := Rx_S), one_reply_to_each_datagram_taken_loop1 := one_reply_to_each_datagram_taken_loop1 (Tx_S := Tx_S) (Rx_S := Rx_S), a_nonce_never_comes_twice_loop3 := a_nonce_never_comes_twice_loop3 (Tx_S := Tx_S) (Rx_S := Rx_S), two_replies_two_nonces_loop1 := two_replies_two_nonces_loop1 (Tx_S := Tx_S) (Rx_S := Rx_S), the_slot_is_read_only_when_taken_in_this_call_loop2 := the_slot_is_read_only_when_taken_in_this_call_loop2 (Tx_S := Tx_S) (Rx_S := Rx_S) }

end Proof
end LinkClaims
