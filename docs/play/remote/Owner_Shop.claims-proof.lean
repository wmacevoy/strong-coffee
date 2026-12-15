import Owner_ShopClaimsOwed
import NetworkFacts

/-! The proof of what claims/Owner_Shop.claims.cpp claims of the exchange: a DRAFT by draft.py. Nothing
here is trusted, and nothing here says what is owed: that is `Owner_ShopClaims.Owed`. Each statement was tried
by the automatic proofs; a statement they did not close is `sorry`, marked LEFT, which the audit refuses. -/

set_option maxHeartbeats 400000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Owner_ShopClaims
namespace Proof

/-- What every run sends: each term covered (no secret but under the key), and no nonce twice under
the key. Once this is proved, every claim that the network knows no secret follows by
`Network.Sent.unknown` (NetworkFacts.lean); a proof of it reasons about what the ends send, by
induction over `Network.Reach`, and never about `Network.Knows`. -/
theorem sent : Network.Sent Owner_Shop.owner Owner_Shop.shop 0 := by
  have leaf : ∀ {t : Network.Term} {n : Nat}, Network.Part t (.pub n) → t = .pub n := by
    intro t n h; cases h; rfl
  have leafS : ∀ {t : Network.Term} {n : Nat}, Network.Part t (.secret n) → t = .secret n := by
    intro t n h; cases h; rfl
  have partPair : ∀ {t a b : Network.Term}, Network.Part t (.pair a b) →
      t = .pair a b ∨ Network.Part t a ∨ Network.Part t b := by
    intro t a b h
    cases h with
    | self => exact Or.inl rfl
    | first h => exact Or.inr (Or.inl h)
    | second h => exact Or.inr (Or.inr h)
  have partSeal : ∀ {t k n p : Network.Term}, Network.Part t (.seal k n p) →
      t = .seal k n p ∨ Network.Part t k ∨ Network.Part t n ∨ Network.Part t p := by
    intro t k n p h
    cases h with
    | self => exact Or.inl rfl
    | key h => exact Or.inr (Or.inl h)
    | nonce h => exact Or.inr (Or.inr (Or.inl h))
    | plain h => exact Or.inr (Or.inr (Or.inr h))
  -- a seal under the key is the one seal of an Owner term, and of a Shop term
  have partA : ∀ (c i : Nat) {k n p : Network.Term},
      Network.Part (.seal k n p)
        (.pair (.pub (2 * c)) (.seal (.secret 0) (.pub (2 * c)) (.secret (i + 1)))) →
      k = .secret 0 ∧ n = .pub (2 * c) ∧ p = .secret (i + 1) := by
    intro c i k n p h
    rcases partPair h with h | h | h
    · cases h
    · cases leaf h
    · rcases partSeal h with h' | h' | h' | h'
      · exact Network.Term.seal.inj h'
      · cases leafS h'
      · cases leaf h'
      · cases leafS h'
  have partB : ∀ (m k : Nat) {kk n p : Network.Term},
      Network.Part (.seal kk n p) (.pair (.pub m) (.seal (.secret 0) (.pub m) (.pub k))) →
      kk = .secret 0 ∧ n = .pub m ∧ p = .pub k := by
    intro m k kk n p h
    rcases partPair h with h | h | h
    · cases h
    · cases leaf h
    · rcases partSeal h with h' | h' | h' | h'
      · exact Network.Term.seal.inj h'
      · cases leafS h'
      · cases leaf h'
      · cases leaf h'
  -- what each end's step gives, unfolded from the generated models (each as a wrapper of the End)
  have hAr : ∀ (s : Owner) (x : Nat) (t : Network.Term) (s' : Owner) (out : List Network.Term),
      Owner_Shop.owner.receive s x t = some (s', out) → s' = s ∧ out = [.pub 0] := by
    intro s x t s' out h
    simp [Owner_Shop.owner, Owner.receive, Network.Ops.pub] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, rfl⟩
  have hBr : ∀ (s : Shop) (x : Nat) (t : Network.Term) (s' : Shop) (out : List Network.Term),
      Owner_Shop.shop.receive s x t = some (s', out) →
      ∃ o, Shop.receive s t = some (s', o) ∧ out = [o] := by
    intro s x t s' out h
    cases hr : Shop.receive s t with
    | none => simp [Owner_Shop.shop, hr] at h
    | some p =>
      obtain ⟨s'', o⟩ := p
      simp [Owner_Shop.shop, hr] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨o, rfl, rfl⟩
  have hAa : ∀ (s : Owner) (i : Nat) (s' : Owner) (out : List Network.Term),
      Owner_Shop.owner.act s i = some (s', out) →
      ∃ o, Owner.act s (Network.given i) = some (s', o) ∧ out = [o] := by
    intro s i s' out h
    cases hr : Owner.act s (Network.given i) with
    | none => simp [Owner_Shop.owner, hr] at h
    | some p =>
      obtain ⟨s'', o⟩ := p
      simp [Owner_Shop.owner, hr] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨o, rfl, rfl⟩
  have hBa : ∀ (s : Shop) (i : Nat) (s' : Shop) (out : List Network.Term),
      Owner_Shop.shop.act s i = some (s', out) → s' = s ∧ out = [.pub 0] := by
    intro s i s' out h
    simp [Owner_Shop.shop, Shop.act, Network.Ops.pub] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, rfl⟩
  -- Owner's act: nothing (at the count's top) or one seal under the next even nonce
  have hAct : ∀ (s : Owner) (i : Nat) (s' : Owner) (o : Network.Term), s.cipher = .secret 0 →
      Owner.act s (Network.given i) = some (s', o) →
      s'.cipher = .secret 0 ∧ ((s' = s ∧ o = .pub 0) ∨
        (s.count.toNat < 9223372036854775807 ∧ s'.count.toNat = s.count.toNat + 1 ∧
          o = .pair (.pub (2 * s.count.toNat))
            (.seal (.secret 0) (.pub (2 * s.count.toNat)) (.secret (i + 1))))) := by
    intro s i s' o hc h
    unfold Owner.act at h
    by_cases hm : s.count ≥ 9223372036854775807#64
    · simp [hm] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨hc, Or.inl ⟨rfl, rfl⟩⟩
    · have hlt : s.count.toNat < 9223372036854775807 := by bv_omega
      have hn : (2#64 * s.count).toNat = 2 * s.count.toNat := by bv_omega
      have hc1 : (s.count + 1#64).toNat = s.count.toNat + 1 := by bv_omega
      simp [hm, hn, hc1, hc, Network.given, Network.Ops.pub, Network.Ops.pair,
        Network.Ops.«seal»] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨by simp [hc], Or.inr ⟨hlt, by simp [hc1], by simp [hc, hn]⟩⟩
  -- a BitVec's remainder by 2 is its Nat remainder (bv_omega does not see this on its own)
  have hpar : ∀ x : BitVec 64, x % 2#64 = 0#64 → x.toNat % 2 = 0 := by
    intro x hx
    have := congrArg BitVec.toNat hx
    simpa [BitVec.toNat_umod] using this
  -- Shop's receive: nothing, or (the nonce fresh and even) an ack under the next odd nonce
  have hB : ∀ (s : Shop) (t : Network.Term) (s' : Shop) (o : Network.Term), s.cipher = .secret 0 →
      Shop.receive s t = some (s', o) →
      s'.cipher = .secret 0 ∧ ((s' = s ∧ o = .pub 0) ∨
        ∃ n h : Nat, n % 2 = 0 ∧ s.next.toNat ≤ n ∧ s'.next.toNat = n + 1 ∧
          o = .pair (.pub (n + 1)) (.seal (.secret 0) (.pub (n + 1)) (.pub h))) := by
    intro s t s' o hc h
    unfold Shop.receive at h
    -- the nonce test is a `Bool.rec` on a `decide`, which `split` does not see: name its value first
    generalize hd : decide (Network.Ops.is_pub (Network.Ops.first t) = true) = d at h
    cases d <;> (try dsimp only at h) <;> repeat' split at h
    all_goals first
      | (simp at h
         obtain ⟨rfl, rfl⟩ := h
         exact ⟨hc, Or.inl ⟨rfl, rfl⟩⟩)
      | (simp at h
         obtain ⟨hs', rfl⟩ := h
         have hs1 : (Network.Ops.number (Network.Ops.first t) + 1#64).toNat =
             (Network.Ops.number (Network.Ops.first t)).toNat + 1 := by bv_omega
         refine ⟨?_, Or.inr ⟨(Network.Ops.number (Network.Ops.first t)).toNat,
           s'.taken.toNat, ?_, ?_, ?_, ?_⟩⟩
         · rw [← hs']; simp [hc]
         · have hp := hpar _ (And.left (And.left ‹(_ ∧ _) ∧ _›))
           exact hp
         · bv_omega
         · rw [← hs']; simp [hs1]
         · rw [← hs']; simp [hc, hs1, Network.Ops.pub, Network.Ops.pair, Network.Ops.«seal»])
  -- the invariant of a run: what the Owner terms and the Shop terms sent so far look like
  -- (P A B S: A is Owner's count, B is Shop's next, S is what was sent)
  have ext0 : ∀ (A B : Nat) (seen : List Network.Term),
      (∀ s ∈ seen, s = .pub 0 ∨
        (∃ c i, c < A ∧ s = .pair (.pub (2 * c)) (.seal (.secret 0) (.pub (2 * c)) (.secret (i + 1)))) ∨
        (∃ m h, m % 2 = 1 ∧ m ≤ B ∧ s = .pair (.pub m) (.seal (.secret 0) (.pub m) (.pub h)))) ∧
      (∀ s ∈ seen, ∀ s' ∈ seen, ∀ c i i', s = .pair (.pub (2 * c)) (.seal (.secret 0) (.pub (2 * c)) (.secret (i + 1))) →
        s' = .pair (.pub (2 * c)) (.seal (.secret 0) (.pub (2 * c)) (.secret (i' + 1))) → i = i') ∧
      (∀ s ∈ seen, ∀ s' ∈ seen, ∀ m h h', s = .pair (.pub m) (.seal (.secret 0) (.pub m) (.pub h)) →
        s' = .pair (.pub m) (.seal (.secret 0) (.pub m) (.pub h')) → h = h') →
      (∀ s ∈ (.pub 0 :: seen), s = .pub 0 ∨
        (∃ c i, c < A ∧ s = .pair (.pub (2 * c)) (.seal (.secret 0) (.pub (2 * c)) (.secret (i + 1)))) ∨
        (∃ m h, m % 2 = 1 ∧ m ≤ B ∧ s = .pair (.pub m) (.seal (.secret 0) (.pub m) (.pub h)))) ∧
      (∀ s ∈ (.pub 0 :: seen), ∀ s' ∈ (.pub 0 :: seen), ∀ c i i', s = .pair (.pub (2 * c)) (.seal (.secret 0) (.pub (2 * c)) (.secret (i + 1))) →
        s' = .pair (.pub (2 * c)) (.seal (.secret 0) (.pub (2 * c)) (.secret (i' + 1))) → i = i') ∧
      (∀ s ∈ (.pub 0 :: seen), ∀ s' ∈ (.pub 0 :: seen), ∀ m h h', s = .pair (.pub m) (.seal (.secret 0) (.pub m) (.pub h)) →
        s' = .pair (.pub m) (.seal (.secret 0) (.pub m) (.pub h')) → h = h') := by
    rintro A B seen ⟨I1, I2, I3⟩
    refine ⟨fun s hs => ?_, fun s hs s' hs' c i i' h1 h2 => ?_, fun s hs s' hs' m k k' h1 h2 => ?_⟩
    · rcases List.mem_cons.mp hs with rfl | hs
      · exact Or.inl rfl
      · exact I1 s hs
    · rcases List.mem_cons.mp hs with rfl | hs <;> rcases List.mem_cons.mp hs' with rfl | hs'
      · cases h1
      · cases h1
      · cases h2
      · exact I2 s hs s' hs' c i i' h1 h2
    · rcases List.mem_cons.mp hs with rfl | hs <;> rcases List.mem_cons.mp hs' with rfl | hs'
      · cases h1
      · cases h1
      · cases h2
      · exact I3 s hs s' hs' m k k' h1 h2
  -- one more Owner term, under the count that was the top before it
  have extA : ∀ (A B : Nat) (seen : List Network.Term) (i : Nat),
      (∀ s ∈ seen, s = .pub 0 ∨
        (∃ c i, c < A ∧ s = .pair (.pub (2 * c)) (.seal (.secret 0) (.pub (2 * c)) (.secret (i + 1)))) ∨
        (∃ m h, m % 2 = 1 ∧ m ≤ B ∧ s = .pair (.pub m) (.seal (.secret 0) (.pub m) (.pub h)))) ∧
      (∀ s ∈ seen, ∀ s' ∈ seen, ∀ c i i', s = .pair (.pub (2 * c)) (.seal (.secret 0) (.pub (2 * c)) (.secret (i + 1))) →
        s' = .pair (.pub (2 * c)) (.seal (.secret 0) (.pub (2 * c)) (.secret (i' + 1))) → i = i') ∧
      (∀ s ∈ seen, ∀ s' ∈ seen, ∀ m h h', s = .pair (.pub m) (.seal (.secret 0) (.pub m) (.pub h)) →
        s' = .pair (.pub m) (.seal (.secret 0) (.pub m) (.pub h')) → h = h') →
      (∀ s ∈ (.pair (.pub (2 * A)) (.seal (.secret 0) (.pub (2 * A)) (.secret (i + 1))) :: seen),
        s = .pub 0 ∨
        (∃ c j, c < A + 1 ∧ s = .pair (.pub (2 * c)) (.seal (.secret 0) (.pub (2 * c)) (.secret (j + 1)))) ∨
        (∃ m h, m % 2 = 1 ∧ m ≤ B ∧ s = .pair (.pub m) (.seal (.secret 0) (.pub m) (.pub h)))) ∧
      (∀ s ∈ (.pair (.pub (2 * A)) (.seal (.secret 0) (.pub (2 * A)) (.secret (i + 1))) :: seen),
        ∀ s' ∈ (.pair (.pub (2 * A)) (.seal (.secret 0) (.pub (2 * A)) (.secret (i + 1))) :: seen),
        ∀ c j j', s = .pair (.pub (2 * c)) (.seal (.secret 0) (.pub (2 * c)) (.secret (j + 1))) →
        s' = .pair (.pub (2 * c)) (.seal (.secret 0) (.pub (2 * c)) (.secret (j' + 1))) → j = j') ∧
      (∀ s ∈ (.pair (.pub (2 * A)) (.seal (.secret 0) (.pub (2 * A)) (.secret (i + 1))) :: seen),
        ∀ s' ∈ (.pair (.pub (2 * A)) (.seal (.secret 0) (.pub (2 * A)) (.secret (i + 1))) :: seen),
        ∀ m h h', s = .pair (.pub m) (.seal (.secret 0) (.pub m) (.pub h)) →
        s' = .pair (.pub m) (.seal (.secret 0) (.pub m) (.pub h')) → h = h') := by
    rintro A B seen i ⟨I1, I2, I3⟩
    refine ⟨fun s hs => ?_, fun s hs s' hs' c j j' h1 h2 => ?_, fun s hs s' hs' m k k' h1 h2 => ?_⟩
    · rcases List.mem_cons.mp hs with rfl | hs
      · exact Or.inr (Or.inl ⟨A, i, by omega, rfl⟩)
      · rcases I1 s hs with e | ⟨cc, jj, hc, e⟩ | ⟨mm, kk, hm, hm', e⟩
        · exact Or.inl e
        · exact Or.inr (Or.inl ⟨cc, jj, by omega, e⟩)
        · exact Or.inr (Or.inr ⟨mm, kk, hm, hm', e⟩)
    · rcases List.mem_cons.mp hs with rfl | hs <;> rcases List.mem_cons.mp hs' with rfl | hs'
      · simp at h1 h2 <;> omega
      · rcases I1 s' hs' with e | ⟨cc, jj, hc, e⟩ | ⟨mm, kk, hm, hm', e⟩ <;> subst e <;>
          simp at h1 h2 <;> omega
      · rcases I1 s hs with e | ⟨cc, jj, hc, e⟩ | ⟨mm, kk, hm, hm', e⟩ <;> subst e <;>
          simp at h1 h2 <;> omega
      · exact I2 s hs s' hs' c j j' h1 h2
    · rcases List.mem_cons.mp hs with rfl | hs <;> rcases List.mem_cons.mp hs' with rfl | hs'
      · simp at h1
      · simp at h1
      · simp at h2
      · exact I3 s hs s' hs' m k k' h1 h2
  -- one more Shop term, under the next odd nonce, which is above every nonce Shop has sent
  have extB : ∀ (A B : Nat) (seen : List Network.Term) (n k : Nat),
      (∀ s ∈ seen, s = .pub 0 ∨
        (∃ c i, c < A ∧ s = .pair (.pub (2 * c)) (.seal (.secret 0) (.pub (2 * c)) (.secret (i + 1)))) ∨
        (∃ m h, m % 2 = 1 ∧ m ≤ B ∧ s = .pair (.pub m) (.seal (.secret 0) (.pub m) (.pub h)))) ∧
      (∀ s ∈ seen, ∀ s' ∈ seen, ∀ c i i', s = .pair (.pub (2 * c)) (.seal (.secret 0) (.pub (2 * c)) (.secret (i + 1))) →
        s' = .pair (.pub (2 * c)) (.seal (.secret 0) (.pub (2 * c)) (.secret (i' + 1))) → i = i') ∧
      (∀ s ∈ seen, ∀ s' ∈ seen, ∀ m h h', s = .pair (.pub m) (.seal (.secret 0) (.pub m) (.pub h)) →
        s' = .pair (.pub m) (.seal (.secret 0) (.pub m) (.pub h')) → h = h') →
      n % 2 = 0 → B ≤ n →
      (∀ s ∈ (.pair (.pub (n + 1)) (.seal (.secret 0) (.pub (n + 1)) (.pub k)) :: seen), s = .pub 0 ∨
        (∃ c i, c < A ∧ s = .pair (.pub (2 * c)) (.seal (.secret 0) (.pub (2 * c)) (.secret (i + 1)))) ∨
        (∃ m h, m % 2 = 1 ∧ m ≤ n + 1 ∧ s = .pair (.pub m) (.seal (.secret 0) (.pub m) (.pub h)))) ∧
      (∀ s ∈ (.pair (.pub (n + 1)) (.seal (.secret 0) (.pub (n + 1)) (.pub k)) :: seen),
        ∀ s' ∈ (.pair (.pub (n + 1)) (.seal (.secret 0) (.pub (n + 1)) (.pub k)) :: seen),
        ∀ c i i', s = .pair (.pub (2 * c)) (.seal (.secret 0) (.pub (2 * c)) (.secret (i + 1))) →
        s' = .pair (.pub (2 * c)) (.seal (.secret 0) (.pub (2 * c)) (.secret (i' + 1))) → i = i') ∧
      (∀ s ∈ (.pair (.pub (n + 1)) (.seal (.secret 0) (.pub (n + 1)) (.pub k)) :: seen),
        ∀ s' ∈ (.pair (.pub (n + 1)) (.seal (.secret 0) (.pub (n + 1)) (.pub k)) :: seen),
        ∀ m h h', s = .pair (.pub m) (.seal (.secret 0) (.pub m) (.pub h)) →
        s' = .pair (.pub m) (.seal (.secret 0) (.pub m) (.pub h')) → h = h') := by
    rintro A B seen n k ⟨I1, I2, I3⟩ hn hB
    refine ⟨fun s hs => ?_, fun s hs s' hs' c j j' h1 h2 => ?_, fun s hs s' hs' m mk mk' h1 h2 => ?_⟩
    · rcases List.mem_cons.mp hs with rfl | hs
      · exact Or.inr (Or.inr ⟨n + 1, k, by omega, by omega, rfl⟩)
      · rcases I1 s hs with e | ⟨cc, jj, hc, e⟩ | ⟨mm, kk, hm, hm', e⟩
        · exact Or.inl e
        · exact Or.inr (Or.inl ⟨cc, jj, hc, e⟩)
        · exact Or.inr (Or.inr ⟨mm, kk, hm, by omega, e⟩)
    · rcases List.mem_cons.mp hs with rfl | hs <;> rcases List.mem_cons.mp hs' with rfl | hs'
      · simp at h1
      · simp at h1
      · simp at h2
      · exact I2 s hs s' hs' c j j' h1 h2
    · rcases List.mem_cons.mp hs with rfl | hs <;> rcases List.mem_cons.mp hs' with rfl | hs'
      · simp at h1 h2 <;> omega
      · rcases I1 s' hs' with e | ⟨cc, jj, hc, e⟩ | ⟨mm, kk, hm, hm', e⟩ <;> subst e <;>
          simp at h1 h2 <;> omega
      · rcases I1 s hs with e | ⟨cc, jj, hc, e⟩ | ⟨mm, kk, hm, hm', e⟩ <;> subst e <;>
          simp at h1 h2 <;> omega
      · exact I3 s hs s' hs' m mk mk' h1 h2
  -- the invariant of every world a run reaches
  have inv : ∀ w : Network.World Owner Shop, Network.Reach Owner_Shop.owner Owner_Shop.shop w →
      ((∀ s ∈ w.seen, s = .pub 0 ∨
        (∃ c i, c < w.a.count.toNat ∧ s = .pair (.pub (2 * c)) (.seal (.secret 0) (.pub (2 * c)) (.secret (i + 1)))) ∨
        (∃ m h, m % 2 = 1 ∧ m ≤ w.b.next.toNat ∧ s = .pair (.pub m) (.seal (.secret 0) (.pub m) (.pub h)))) ∧
      (∀ s ∈ w.seen, ∀ s' ∈ w.seen, ∀ c i i', s = .pair (.pub (2 * c)) (.seal (.secret 0) (.pub (2 * c)) (.secret (i + 1))) →
        s' = .pair (.pub (2 * c)) (.seal (.secret 0) (.pub (2 * c)) (.secret (i' + 1))) → i = i') ∧
      (∀ s ∈ w.seen, ∀ s' ∈ w.seen, ∀ m h h', s = .pair (.pub m) (.seal (.secret 0) (.pub m) (.pub h)) →
        s' = .pair (.pub m) (.seal (.secret 0) (.pub m) (.pub h')) → h = h')) ∧
      w.a.cipher = .secret 0 ∧ w.b.cipher = .secret 0 := by
    intro w hw
    induction hw with
    | start sa sb =>
      simp [Owner_Shop.owner, Owner.new, Owner.raw, Network.Ops.key] at sa
      simp [Owner_Shop.shop, Shop.new, Shop.raw, Network.Ops.key] at sb
      subst sa
      subst sb
      simp
    | @to_a w' t x a' out hr hk hrecv ih =>
      obtain ⟨hP, Ia, Ib⟩ := ih
      obtain ⟨rfl, rfl⟩ := hAr _ _ _ _ _ hrecv
      exact ⟨ext0 _ _ _ hP, Ia, Ib⟩
    | @to_b w' t x b' out hr hk hrecv ih =>
      obtain ⟨hP, Ia, Ib⟩ := ih
      obtain ⟨o, ho, rfl⟩ := hBr _ _ _ _ _ hrecv
      obtain ⟨Ib', hcase⟩ := hB _ _ _ _ Ib ho
      rcases hcase with ⟨rfl, rfl⟩ | ⟨n, k, hn, hle, hnext, rfl⟩
      · exact ⟨ext0 _ _ _ hP, Ia, Ib'⟩
      · have hP' := extB _ _ _ n k hP hn hle
        try dsimp only
        rw [hnext]
        exact ⟨hP', Ia, Ib'⟩
    | @a_acts w' i a' out hr hact ih =>
      obtain ⟨hP, Ia, Ib⟩ := ih
      obtain ⟨o, ho, rfl⟩ := hAa _ _ _ _ hact
      obtain ⟨Ia', hcase⟩ := hAct _ _ _ _ Ia ho
      rcases hcase with ⟨rfl, rfl⟩ | ⟨hlt, hcnt, rfl⟩
      · exact ⟨ext0 _ _ _ hP, Ia, Ib⟩
      · have hP' := extA _ _ _ i hP
        try dsimp only
        rw [hcnt]
        exact ⟨hP', Ia', Ib⟩
    | @b_acts w' i b' out hr hact ih =>
      obtain ⟨hP, Ia, Ib⟩ := ih
      obtain ⟨rfl, rfl⟩ := hBa _ _ _ _ hact
      exact ⟨ext0 _ _ _ hP, Ia, Ib⟩
  unfold Network.Sent
  intro w hw
  obtain ⟨⟨I1, I2, I3⟩, Ia, Ib⟩ := inv w hw
  constructor
  · intro s hs
    rcases I1 s hs with rfl | ⟨c, i, _, rfl⟩ | ⟨m, h, _, _, rfl⟩ <;> simp [Network.Covered]
  · unfold Network.SealedOnce
    intro n p q s s' hs hs' hp hq
    rcases I1 s hs with rfl | ⟨c, i, _, rfl⟩ | ⟨m, h, hm, _, rfl⟩
    · cases leaf hp
    · obtain ⟨-, hn, hp'⟩ := partA c i hp
      rcases I1 s' hs' with rfl | ⟨c', i', _, rfl⟩ | ⟨m', h', hm', _, rfl⟩
      · cases leaf hq
      · obtain ⟨-, hn', hq'⟩ := partA c' i' hq
        have hc : c = c' := by
          have := Network.Term.pub.inj (hn.symm.trans hn')
          omega
        subst hc
        have hi := I2 _ hs _ hs' c i i' rfl rfl
        subst hi
        rw [hp', hq']
      · obtain ⟨-, hn', hq'⟩ := partB m' h' hq
        exfalso
        have := Network.Term.pub.inj (hn.symm.trans hn')
        omega
    · obtain ⟨-, hn, hp'⟩ := partB m h hp
      rcases I1 s' hs' with rfl | ⟨c', i', _, rfl⟩ | ⟨m', h', hm', _, rfl⟩
      · cases leaf hq
      · obtain ⟨-, hn', hq'⟩ := partA c' i' hq
        exfalso
        have := Network.Term.pub.inj (hn.symm.trans hn')
        omega
      · obtain ⟨-, hn', hq'⟩ := partB m' h' hq
        have hm2 : m = m' := Network.Term.pub.inj (hn.symm.trans hn')
        subst hm2
        have hh := I3 _ hs _ hs' m h h' rfl rfl
        subst hh
        rw [hp', hq']


theorem accepts : Network.Accepts Owner_Shop.owner Owner_Shop.shop := by
  first | (refine Network.accepts_a_to_b (i := 0) (x := 0) rfl rfl rfl List.mem_cons_self rfl ?_; intro h; simp [Network.Ops.pub, Network.Ops.key, Network.Ops.pair, Network.Ops.first, Network.Ops.second, Network.Ops.is_pub, Network.Ops.number, Network.Ops.«seal», Network.Ops.opens, Network.Ops.opened, Network.Ops.opened_in, Network.given, Network.Codec.term, Network.Codec.handed, Network.Holds, Network.After, Owner_Shop.owner, Owner_Shop.shop, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.Bytes.byte] at h) | (refine Network.accepts_b_to_a (i := 0) (x := 0) rfl rfl rfl List.mem_cons_self rfl ?_; intro h; simp [Network.Ops.pub, Network.Ops.key, Network.Ops.pair, Network.Ops.first, Network.Ops.second, Network.Ops.is_pub, Network.Ops.number, Network.Ops.«seal», Network.Ops.opens, Network.Ops.opened, Network.Ops.opened_in, Network.given, Network.Codec.term, Network.Codec.handed, Network.Holds, Network.After, Owner_Shop.owner, Owner_Shop.shop, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.Bytes.byte] at h)

theorem the_key_is_never_on_the_wire : 
    ∀ «w» : Network.World Owner Shop, Network.Reach Owner_Shop.owner Owner_Shop.shop «w» →
      ¬ (Network.Knows «w».seen Network.Ops.key) ∧
      ∀ «t» ∈ «w».given_a,
      ¬ (Network.Knows «w».seen «t») := by
  first | (intro w h; have hu := fun t => Network.Sent.unknown sent h (t := t); have ga := Network.Reach.given_a h; have gb := Network.Reach.given_b h; have hc := (sent w h).1; have ho := (sent w h).2; simp only [Network.Ops.key] at *; grind) | (first | (intros; simp only [Owner.Inv, Owner.raw, Owner.new, Owner.act, Owner.receive, Owner.sent, Shop.Inv, Shop.raw, Shop.new, Shop.receive, Shop.act, Shop.getPrice, Shop.getTaken, Shop.expects, Owner_Shop.owner, Owner_Shop.shop, Network.Ops.pub, Network.Ops.key, Network.Ops.pair, Network.Ops.first, Network.Ops.second, Network.Ops.is_pub, Network.Ops.number, Network.Ops.«seal», Network.Ops.opens, Network.Ops.opened, Network.Ops.opened_in, Network.given, Network.Codec.term, Network.Codec.handed, Network.Holds, Network.After, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, bind, Option.bind, pure, Option.map] at *; repeat (first | split at * | split); all_goals (try simp_all [Owner.Inv, Owner.raw, Owner.new, Owner.act, Owner.receive, Owner.sent, Shop.Inv, Shop.raw, Shop.new, Shop.receive, Shop.act, Shop.getPrice, Shop.getTaken, Shop.expects, Owner_Shop.owner, Owner_Shop.shop, Network.Ops.pub, Network.Ops.key, Network.Ops.pair, Network.Ops.first, Network.Ops.second, Network.Ops.is_pub, Network.Ops.number, Network.Ops.«seal», Network.Ops.opens, Network.Ops.opened, Network.Ops.opened_in, Network.given, Network.Codec.term, Network.Codec.handed, Network.Holds, Network.After, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def]); all_goals grind) | (intros; simp_all [Owner.Inv, Owner.raw, Owner.new, Owner.act, Owner.receive, Owner.sent, Shop.Inv, Shop.raw, Shop.new, Shop.receive, Shop.act, Shop.getPrice, Shop.getTaken, Shop.expects, Owner_Shop.owner, Owner_Shop.shop, Network.Ops.pub, Network.Ops.key, Network.Ops.pair, Network.Ops.first, Network.Ops.second, Network.Ops.is_pub, Network.Ops.number, Network.Ops.«seal», Network.Ops.opens, Network.Ops.opened, Network.Ops.opened_in, Network.given, Network.Codec.term, Network.Codec.handed, Network.Holds, Network.After, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind))

theorem a_sealed_command_takes_effect_at_most_once : 
    ∀ «w» : Network.World Owner Shop, Network.Reach Owner_Shop.owner Owner_Shop.shop «w» →
      Network.Holds (((Shop.«getTaken» «w».b).map (·.2)) >>= fun «·1» => (((Owner.«sent» «w».a).map (·.2)) >>= fun «·2» => some ((«·1» ≤ «·2»)))) ∧
      ∀ «t» ∈ «w».handed_b,
      let «s» := «w».b;
      Network.After (Shop.«receive» «s» «t») fun («s», _) =>
      Network.Holds ((((Shop.«getTaken» «s»).map (·.2)) >>= fun «·3» => (((Shop.«getTaken» «w».b).map (·.2)) >>= fun «·4» => some ((«·3» = «·4»)))) >>= fun «·7» => ((((Shop.«getPrice» «s»).map (·.2)) >>= fun «·5» => (((Shop.«getPrice» «w».b).map (·.2)) >>= fun «·6» => some ((«·5» = «·6»)))) >>= fun «·8» => some ((«·7» ∧ «·8»)))) := by
  -- A shop term that is not accepted leaves the shop as it was.
  have hnoop : ∀ (s : Shop) (t : Network.Term), s.cipher = Network.Ops.key →
      ¬ (Network.Ops.is_pub (Network.Ops.first t) = true ∧
        (Network.Ops.number (Network.Ops.first t) % 2#64 = 0#64 ∧ s.next ≤ Network.Ops.number (Network.Ops.first t)) ∧
        Network.Ops.number (Network.Ops.first t) < -1#64 ∧
        Network.Ops.opens Network.Ops.key (Network.Ops.pub (Network.Ops.number (Network.Ops.first t))) (Network.Ops.second t) = true) →
      Shop.receive s t = some (s, Network.Ops.pub 0#64) := by
    intro s t hc hA
    simp only [Shop.receive, hc]
    repeat' split
    all_goals first | rfl | (exfalso; simp_all; done) | (exfalso; grind) | (exfalso; bv_omega)
  -- What an accepted shop term does: the next nonce is its nonce plus one, the count goes up by at most one.
  have hacc : ∀ (s : Shop) (t : Network.Term) (x : Shop) (o : Network.Term), s.cipher = Network.Ops.key →
      (Network.Ops.is_pub (Network.Ops.first t) = true ∧
        (Network.Ops.number (Network.Ops.first t) % 2#64 = 0#64 ∧ s.next ≤ Network.Ops.number (Network.Ops.first t)) ∧
        Network.Ops.number (Network.Ops.first t) < -1#64 ∧
        Network.Ops.opens Network.Ops.key (Network.Ops.pub (Network.Ops.number (Network.Ops.first t))) (Network.Ops.second t) = true) →
      Shop.receive s t = some (x, o) →
      o = .pair (.pub (Network.Ops.number (Network.Ops.first t) + 1#64).toNat)
            (.seal Network.Ops.key (.pub (Network.Ops.number (Network.Ops.first t) + 1#64).toNat) (.pub x.taken.toNat)) ∧
      x.next = Network.Ops.number (Network.Ops.first t) + 1#64 ∧
      x.taken.toNat ≤ s.taken.toNat + 1 ∧ s.taken.toNat ≤ x.taken.toNat ∧ x.cipher = Network.Ops.key := by
    intro s t x o hc hA hs
    simp only [Shop.receive, hc] at hs
    repeat' split at hs
    all_goals first
      | (exfalso; simp_all; done)
      | (exfalso; grind)
      | (obtain ⟨rfl, rfl⟩ := hs
         exact ⟨rfl, rfl, by bv_omega, by bv_omega, rfl⟩)
  -- The ends' receive and act, unfolded: the model's result, and the network's pair of it.
  have hdlS : ∀ (s : Shop) (x : Nat) (t : Network.Term) (b3 : Shop) (o3 : List Network.Term),
      Owner_Shop.shop.receive s x t = some (b3, o3) → ∃ o, Shop.receive s t = some (b3, o) ∧ o3 = [o] := by
    intro s x t b3 o3 h
    simp only [Owner_Shop.shop] at h
    revert h
    cases hs : Shop.receive s t with
    | none => intro h; simp at h
    | some r =>
      obtain ⟨b4, o4⟩ := r
      intro h
      simp at h
      obtain ⟨rfl, rfl⟩ := h
      first | exact ⟨o4, rfl, rfl⟩ | exact ⟨o4, hs, rfl⟩
  have hdlO : ∀ (s : Owner) (i : Nat) (a' : Owner) (out : List Network.Term),
      Owner_Shop.owner.act s i = some (a', out) → ∃ o, Owner.act s (Network.given i) = some (a', o) ∧ out = [o] := by
    intro s i a' out h
    simp only [Owner_Shop.owner] at h
    revert h
    cases hs : Owner.act s (Network.given i) with
    | none => intro h; simp at h
    | some r =>
      obtain ⟨a4, o4⟩ := r
      intro h
      simp at h
      obtain ⟨rfl, rfl⟩ := h
      first | exact ⟨o4, rfl, rfl⟩ | exact ⟨o4, hs, rfl⟩
  -- The invariant of every reachable world.
  have inv : ∀ w : Network.World Owner Shop, Network.Reach Owner_Shop.owner Owner_Shop.shop w →
      w.a.cipher = Network.Ops.key ∧ w.b.cipher = Network.Ops.key ∧
      2 * w.b.taken.toNat ≤ w.b.next.toNat + 1 ∧
      w.b.next.toNat ≤ 2 * w.a.count.toNat ∧
      (∀ s ∈ w.seen, ∀ (m : Nat) (p : Network.Term), Network.Part (.seal Network.Ops.key (.pub m) p) s →
        m % 2 = 0 → m / 2 < w.a.count.toNat) ∧
      (∀ t ∈ w.handed_b, ¬ (Network.Ops.is_pub (Network.Ops.first t) = true ∧
        (Network.Ops.number (Network.Ops.first t) % 2#64 = 0#64 ∧ w.b.next ≤ Network.Ops.number (Network.Ops.first t)) ∧
        Network.Ops.number (Network.Ops.first t) < -1#64 ∧
        Network.Ops.opens Network.Ops.key (Network.Ops.pub (Network.Ops.number (Network.Ops.first t))) (Network.Ops.second t) = true)) := by
    intro w h
    induction h with
    | start sa sb =>
      simp [Owner_Shop.owner, Owner.new, Owner.raw, Owner_Shop.shop, Shop.new, Shop.raw] at sa sb
      subst sa
      subst sb
      simp
    | @to_a w t x a' out hw hk hr ih =>
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ih
      simp [Owner_Shop.owner, Owner.receive] at hr
      obtain ⟨rfl, rfl⟩ := hr
      refine ⟨h1, h2, h3, h4, ?_, h6⟩
      intro s hs m p hp hm
      simp only [List.singleton_append, List.mem_cons] at hs
      rcases hs with rfl | hs
      · cases hp
      · exact h5 s hs m p hp hm
    | @to_b w t x b3 o3 hw hk hr ih =>
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ih
      obtain ⟨o, hs, rfl⟩ := hdlS w.b x t b3 o3 hr
      dsimp only
      by_cases hA : (Network.Ops.is_pub (Network.Ops.first t) = true ∧
        (Network.Ops.number (Network.Ops.first t) % 2#64 = 0#64 ∧ w.b.next ≤ Network.Ops.number (Network.Ops.first t)) ∧
        Network.Ops.number (Network.Ops.first t) < -1#64 ∧
        Network.Ops.opens Network.Ops.key (Network.Ops.pub (Network.Ops.number (Network.Ops.first t))) (Network.Ops.second t) = true)
      · obtain ⟨ho, hxn, ht1, ht2, hxc⟩ := hacc w.b t b3 o h2 hA hs
        subst ho
        obtain ⟨hpub, ⟨hpar0, hge⟩, hlt, hop⟩ := hA
        -- Nat facts: the nonce's successor, its parity, and the shop's next nonce against it.
        have hN1 : (Network.Ops.number (Network.Ops.first t) + 1#64).toNat = (Network.Ops.number (Network.Ops.first t)).toNat + 1 := by
          bv_omega
        have hpN : (Network.Ops.number (Network.Ops.first t)).toNat % 2 = 0 := by bv_omega
        have hNle : w.b.next.toNat ≤ (Network.Ops.number (Network.Ops.first t)).toNat := by bv_omega
        have hodd : (Network.Ops.number (Network.Ops.first t) + 1#64).toNat % 2 = 1 := by
          rw [hN1]; omega
        -- The accepted nonce was sealed by the owner: the network knows no key, so the seal was sent.
        have hsec : ∃ p, Network.Knows w.seen (.seal Network.Ops.key (.pub (Network.Ops.number (Network.Ops.first t)).toNat) p) := by
          cases t with
          | pub n => simp [Network.Ops.second, Network.Ops.opens] at hop
          | secret n => simp [Network.Ops.first, Network.Ops.is_pub] at hpub
          | «seal» k n q => simp [Network.Ops.first, Network.Ops.is_pub] at hpub
          | pair a b =>
            cases a with
            | pub n' =>
              cases b with
              | «seal» k' n'' p' =>
                simp [Network.Ops.first, Network.Ops.second, Network.Ops.opens, Network.Ops.key, Network.Ops.number] at hop ⊢
                obtain ⟨rfl, rfl⟩ := hop
                exact ⟨p', Network.Knows.snd hk⟩
              | _ => simp [Network.Ops.second, Network.Ops.opens] at hop
            | _ => simp [Network.Ops.first, Network.Ops.is_pub] at hpub
        obtain ⟨p, hkp⟩ := hsec
        obtain ⟨s0, hs0, hpart⟩ := Network.known_sealed (sent w hw).1 (sent w hw).2 hkp
        have hbd := h5 s0 hs0 _ p hpart hpN
        have hN : (Network.Ops.number (Network.Ops.first t)).toNat < 2 * w.a.count.toNat := by omega
        refine ⟨h1, hxc, ?_, ?_, ?_, ?_⟩
        · rw [hxn, hN1]; omega
        · rw [hxn, hN1]; omega
        · intro s hs' m p hp hm
          simp only [List.singleton_append, List.mem_cons] at hs'
          rcases hs' with rfl | hs'
          · cases hp with
            | first h => cases h
            | second h =>
              cases h with
              | self => omega
              | key h => cases h
              | nonce h => cases h
              | plain h => cases h
          · exact h5 s hs' m p hp hm
        · intro t' ht'
          rcases List.mem_cons.mp ht' with h | ht'
          · rw [h]
            intro hh
            have hh2 := hh.2.1.2
            rw [hxn, BitVec.le_def, hN1] at hh2
            omega
          · intro hh
            have hh2 := hh.2.1.2
            rw [hxn, BitVec.le_def, hN1] at hh2
            exact h6 t' ht' ⟨hh.1, ⟨hh.2.1.1, by rw [BitVec.le_def]; omega⟩, hh.2.2.1, hh.2.2.2⟩
      · have hsn : Shop.receive w.b t = some (w.b, Network.Ops.pub 0#64) := hnoop w.b t h2 hA
        rw [hsn] at hs
        simp only [Option.some.injEq, Prod.mk.injEq] at hs
        obtain ⟨rfl, rfl⟩ := hs
        refine ⟨h1, h2, h3, h4, ?_, ?_⟩
        · intro s hs' m p hp hm
          simp only [List.singleton_append, List.mem_cons] at hs'
          rcases hs' with rfl | hs'
          · cases hp
          · exact h5 s hs' m p hp hm
        · intro t' ht'
          rcases List.mem_cons.mp ht' with h | ht'
          · rw [h]; exact hA
          · exact h6 t' ht'
    | @a_acts w i a' out hw ha ih =>
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ih
      obtain ⟨o, hs, rfl⟩ := hdlO w.a i a' out ha
      unfold Owner.act at hs
      dsimp only at hs
      split at hs
      · simp at hs
        obtain ⟨rfl, rfl⟩ := hs
        refine ⟨h1, h2, h3, h4, ?_, h6⟩
        intro s hs' m p hp hm
        simp only [List.singleton_append, List.mem_cons] at hs'
        rcases hs' with rfl | hs'
        · cases hp
        · exact h5 s hs' m p hp hm
      · simp [h1] at hs
        obtain ⟨rfl, rfl⟩ := hs
        have hc1 : (w.a.count + 1#64).toNat = w.a.count.toNat + 1 := by bv_omega
        have hc2 : (2#64 * w.a.count).toNat = 2 * w.a.count.toNat := by bv_omega
        refine ⟨rfl, h2, h3, ?_, ?_, h6⟩
        · dsimp only
          rw [hc1]
          omega
        · intro s hs' m p hp hm
          simp only [List.singleton_append, List.mem_cons] at hs'
          rcases hs' with rfl | hs'
          · cases hp with
            | first h => cases h
            | second h =>
              cases h with
              | self => dsimp only; rw [hc2, hc1]; omega
              | key h => cases h
              | nonce h => cases h
              | plain h => cases h
          · have := h5 s hs' m p hp hm
            rw [hc1]
            omega
    | @b_acts w i b' out hw ha ih =>
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ih
      simp [Owner_Shop.shop, Shop.act] at ha
      obtain ⟨rfl, rfl⟩ := ha
      refine ⟨h1, h2, h3, h4, ?_, h6⟩
      intro s hs' m p hp hm
      simp only [List.singleton_append, List.mem_cons] at hs'
      rcases hs' with rfl | hs'
      · cases hp
      · exact h5 s hs' m p hp hm
  intro w hw
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := inv w hw
  refine ⟨?_, ?_⟩
  · simp [Network.Holds, Network.After, Shop.getTaken, Owner.sent]
    bv_omega
  · intro t ht
    simp [hnoop w.b t h2 (h6 t ht), Network.After, Network.Holds, Shop.getTaken, Shop.getPrice]

theorem the_price_is_one_the_owner_sent : 
    ∀ «w» : Network.World Owner Shop, Network.Reach Owner_Shop.owner Owner_Shop.shop «w» →
      Network.Holds ((((Shop.«getPrice» «w».b).map (·.2)) >>= fun «·1» => some ((«·1» = (Network.Ops.pub (150#64))))) >>= fun «·3» => ((((Shop.«getPrice» «w».b).map (·.2)) >>= fun «·2» => some ((«·2» ∈ «w».given_a))) >>= fun «·4» => some ((«·3» ∨ «·4»)))) := by
  -- parts of a term, by the constructor they come from
  have partPub : ∀ {t : Network.Term} {m : Nat}, Network.Part t (.pub m) → t = .pub m := by
    intro t m h
    cases h <;> rfl
  have partSecret : ∀ {t : Network.Term} {m : Nat}, Network.Part t (.secret m) → t = .secret m := by
    intro t m h
    cases h <;> rfl
  have partPair : ∀ {t a b : Network.Term}, Network.Part t (.pair a b) →
      t = .pair a b ∨ Network.Part t a ∨ Network.Part t b := by
    intro t a b h
    cases h with
    | self => exact Or.inl rfl
    | first h => exact Or.inr (Or.inl h)
    | second h => exact Or.inr (Or.inr h)
  have partSeal : ∀ {t k n p : Network.Term}, Network.Part t (.«seal» k n p) →
      t = .«seal» k n p ∨ Network.Part t k ∨ Network.Part t n ∨ Network.Part t p := by
    intro t k n p h
    cases h with
    | self => exact Or.inl rfl
    | key h => exact Or.inr (Or.inl h)
    | nonce h => exact Or.inr (Or.inr (Or.inl h))
    | plain h => exact Or.inr (Or.inr (Or.inr h))
  -- the one seal under the key that the term `pair (pub m) (seal key (pub m) q)` has
  have onT : ∀ (m : Nat) (q nn p : Network.Term),
      (∀ {x : Network.Term}, Network.Part x q → x = q) →
      (∀ k n p, q ≠ .«seal» k n p) →
      Network.Part (.«seal» (.secret 0) nn p) (.pair (.pub m) (.«seal» (.secret 0) (.pub m) q)) →
      nn = .pub m ∧ p = q := by
    intro m q nn p hq1 hq2 h
    rcases partPair h with h | h | h
    · cases h
    · exact absurd (partPub h) (by intro e; cases e)
    · rcases partSeal h with h | h | h | h
      · obtain ⟨_, e1, e2⟩ := Network.Term.«seal».inj h
        exact ⟨e1, e2⟩
      · exact absurd (partSecret h) (by intro e; cases e)
      · exact absurd (partPub h) (by intro e; cases e)
      · exact absurd (hq1 h).symm (hq2 _ _ _)
  -- adding one such term keeps the seals under the key sealed once, if no old seal has its nonce
  have newSeal : ∀ (seen : List Network.Term) (m : Nat) (q : Network.Term),
      (∀ {x : Network.Term}, Network.Part x q → x = q) →
      (∀ k n p, q ≠ .«seal» k n p) →
      Network.SealedOnce seen (.secret 0) →
      (∀ s ∈ seen, ∀ m' p, Network.Part (.«seal» (.secret 0) (.pub m') p) s → m' ≠ m) →
      Network.SealedOnce (.pair (.pub m) (.«seal» (.secret 0) (.pub m) q) :: seen) (.secret 0) := by
    intro seen m q hq1 hq2 ho hne nn p p' s s' hs hs' hp hp'
    rcases List.mem_cons.1 hs with rfl | hs <;> rcases List.mem_cons.1 hs' with rfl | hs'
    · exact (onT m q nn p hq1 hq2 hp).2.trans (onT m q nn p' hq1 hq2 hp').2.symm
    · obtain ⟨rfl, -⟩ := onT m q nn p hq1 hq2 hp
      exact (hne s' hs' m p' hp' rfl).elim
    · obtain ⟨rfl, -⟩ := onT m q nn p' hq1 hq2 hp'
      exact (hne s hs m p hp rfl).elim
    · exact ho nn p p' s s' hs hs' hp hp'
  -- a send of one `pub 0` changes no state
  have sendPub : ∀ (seen : List Network.Term) (A : Owner) (B : Shop) (GA GA' : List Network.Term),
      (∀ x ∈ GA, x ∈ GA') →
      (∀ s ∈ seen, Network.Covered 0 s) → Network.SealedOnce seen (.secret 0) →
      (∀ s ∈ seen, ∀ m p, Network.Part (.«seal» (.secret 0) (.pub m) p) s →
        (m % 2 = 0 ∧ m < 2 * A.count.toNat ∧ ∃ i, p = Network.given i ∧ Network.given i ∈ GA) ∨
        (m % 2 = 1 ∧ m ≤ B.next.toNat ∧ ∃ x, p = .pub x)) →
      A.count.toNat < 9223372036854775808 → A.cipher = .secret 0 → B.cipher = .secret 0 →
      (B.price = Network.Ops.pub (150#64) ∨ B.price ∈ GA) →
      (∀ s ∈ Network.Term.pub 0 :: seen, Network.Covered 0 s) ∧
      Network.SealedOnce (Network.Term.pub 0 :: seen) (.secret 0) ∧
      (∀ s ∈ Network.Term.pub 0 :: seen, ∀ m p, Network.Part (.«seal» (.secret 0) (.pub m) p) s →
        (m % 2 = 0 ∧ m < 2 * A.count.toNat ∧ ∃ i, p = Network.given i ∧ Network.given i ∈ GA') ∨
        (m % 2 = 1 ∧ m ≤ B.next.toNat ∧ ∃ x, p = .pub x)) ∧
      A.count.toNat < 9223372036854775808 ∧ A.cipher = .secret 0 ∧ B.cipher = .secret 0 ∧
      (B.price = Network.Ops.pub (150#64) ∨ B.price ∈ GA') := by
    intro seen A B GA GA' hsub hc ho hS hcnt hcA hcB hpr
    refine ⟨?_, ?_, ?_, hcnt, hcA, hcB, ?_⟩
    · intro s hs
      rcases List.mem_cons.1 hs with rfl | hs
      · simp [Network.Covered]
      · exact hc s hs
    · intro n p q s s' hs hs' hp hq
      rcases List.mem_cons.1 hs with rfl | hs
      · exact absurd (partPub hp) (by intro e; cases e)
      rcases List.mem_cons.1 hs' with rfl | hs'
      · exact absurd (partPub hq) (by intro e; cases e)
      exact ho n p q s s' hs hs' hp hq
    · intro s hs m p hp
      rcases List.mem_cons.1 hs with rfl | hs
      · exact absurd (partPub hp) (by intro e; cases e)
      rcases hS s hs m p hp with ⟨h1, h2, i, e, mem⟩ | ⟨h1, h2, h3⟩
      · exact Or.inl ⟨h1, h2, i, e, hsub _ mem⟩
      · exact Or.inr ⟨h1, h2, h3⟩
    · rcases hpr with h | h
      · exact Or.inl h
      · exact Or.inr (hsub _ h)
  -- what the owner's method gives back
  have ownAct : ∀ (me : Owner) (g : Network.Term) (me' : Owner) (o : Network.Term),
      Owner.act me g = some (me', o) →
      (me' = me ∧ o = .pub 0 ∧ 9223372036854775807 ≤ me.count.toNat) ∨
      (me.count.toNat < 9223372036854775807 ∧ me'.count.toNat = me.count.toNat + 1 ∧
        me'.cipher = me.cipher ∧
        o = .pair (.pub (2#64 * me.count).toNat) (.«seal» me.cipher (.pub (2#64 * me.count).toNat) g)) := by
    intro me g me' o h
    by_cases hc : me.count ≥ 9223372036854775807#64
    · left
      simp [Owner.act, hc] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨rfl, rfl, by bv_omega⟩
    · right
      simp [Owner.act, hc] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨by bv_omega, by show (me.count + 1#64).toNat = me.count.toNat + 1; bv_omega, rfl, rfl⟩
  -- what the shop's method gives back, when it takes a term
  have recv : ∀ (me : Shop) (got : Network.Term) (me' : Shop) (o : Network.Term),
      Shop.receive me got = some (me', o) →
      (me' = me ∧ o = .pub 0) ∨
      (∃ (n : BitVec 64) (k p : Network.Term), n.toNat % 2 = 0 ∧ me.next ≤ n ∧ n < -1#64 ∧
        Network.Ops.second got = .«seal» k (.pub n.toNat) p ∧ k = me.cipher ∧ me'.price = p ∧
        me'.next = n + 1#64 ∧ me'.cipher = me.cipher ∧
        o = .pair (.pub (n + 1#64).toNat) (.«seal» me.cipher (.pub (n + 1#64).toNat) (.pub me'.taken.toNat))) := by
    clear partPub partSecret partPair partSeal onT newSeal sendPub ownAct
    intro me got me' o h
    unfold Shop.receive at h
    dsimp only at h
    generalize hA : Network.Ops.first got = A at h
    generalize hB : Network.Ops.second got = B at h ⊢
    by_cases hP : Network.Ops.is_pub A = true
    rotate_left
    · rw [if_neg hP] at h
      left
      simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
      exact ⟨h.1.symm, h.2.symm⟩
    rw [if_pos hP] at h
    by_cases hN : (Network.Ops.number A % 2#64 = 0#64 ∧ Network.Ops.number A ≥ me.next) ∧
        Network.Ops.number A < -1#64
    rotate_left
    · rw [if_neg hN] at h
      left
      simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
      exact ⟨h.1.symm, h.2.symm⟩
    rw [if_pos hN] at h
    by_cases hO : Network.Ops.opens me.cipher (Network.Ops.pub (Network.Ops.number A)) B = true
    rotate_left
    · rw [if_neg hO, if_neg (show ¬ ((0#8 : BitVec 8) ≠ 0#8) by decide)] at h
      left
      simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
      exact ⟨h.1.symm, h.2.symm⟩
    rw [if_pos hO, if_pos (show (1#8 : BitVec 8) ≠ 0#8 by decide)] at h
    have hn2 : (Network.Ops.number A).toNat % 2 = 0 := by
      have h1 := hN.1.1
      bv_omega
    have key : B = .«seal» me.cipher (.pub (Network.Ops.number A).toNat)
        (Network.Ops.opened_in me.cipher (Network.Ops.pub (Network.Ops.number A)) B) := by
      cases B with
      | pub k => simp [Network.Ops.opens] at hO
      | secret k => simp [Network.Ops.opens] at hO
      | pair a b => simp [Network.Ops.opens] at hO
      | «seal» k' n' p' =>
        simp only [Network.Ops.opens, Bool.and_eq_true, beq_iff_eq] at hO
        obtain ⟨rfl, rfl⟩ := hO
        simp [Network.Ops.opened_in, Network.Ops.opens, Network.Ops.opened, Network.Ops.pub]
    right
    by_cases hT : me.taken < -1#64
    · rw [if_pos hT] at h
      simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨_, _, _, hn2, hN.1.2, hN.2, key, rfl, rfl, rfl, rfl, rfl⟩
    · rw [if_neg hT] at h
      simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨_, _, _, hn2, hN.1.2, hN.2, key, rfl, rfl, rfl, rfl, rfl⟩
  -- THE INVARIANT, over every world reached
  have inv : ∀ w : Network.World Owner Shop, Network.Reach Owner_Shop.owner Owner_Shop.shop w →
      (∀ s ∈ w.seen, Network.Covered 0 s) ∧ Network.SealedOnce w.seen (.secret 0) ∧
      (∀ s ∈ w.seen, ∀ m p, Network.Part (.«seal» (.secret 0) (.pub m) p) s →
        (m % 2 = 0 ∧ m < 2 * w.a.count.toNat ∧ ∃ i, p = Network.given i ∧ Network.given i ∈ w.given_a) ∨
        (m % 2 = 1 ∧ m ≤ w.b.next.toNat ∧ ∃ x, p = .pub x)) ∧
      w.a.count.toNat < 9223372036854775808 ∧ w.a.cipher = .secret 0 ∧ w.b.cipher = .secret 0 ∧
      (w.b.price = Network.Ops.pub (150#64) ∨ w.b.price ∈ w.given_a) := by
    intro w h
    induction h with
    | start ha hb =>
      simp [Owner_Shop.owner, Owner_Shop.shop, Owner.new, Owner.raw, Shop.new, Shop.raw,
        Network.Ops.key] at ha hb
      subst ha hb
      refine ⟨fun s hs => by simp at hs, fun n p q s s' hs => by simp at hs,
        fun s hs => by simp at hs, by simp, by simp, by simp, Or.inl (by simp)⟩
    | @to_a w t x a' out hw ht hr ih =>
      obtain ⟨hc, ho, hS, hcnt, hcA, hcB, hpr⟩ := ih
      simp [Owner_Shop.owner, Owner.receive] at hr
      obtain ⟨rfl, rfl⟩ := hr
      exact sendPub w.seen w.a w.b w.given_a w.given_a (fun x hx => hx) hc ho hS hcnt hcA hcB hpr
    | @to_b w t x b' out hw ht hr ih =>
      obtain ⟨hc, ho, hS, hcnt, hcA, hcB, hpr⟩ := ih
      have hsnd : Network.Knows w.seen (Network.Ops.second t) := by
        cases t with
        | pub k => exact ht
        | secret k => exact ht
        | pair a b => exact Network.Knows.snd ht
        | «seal» k n p => exact ht
      rcases hsr : Shop.receive w.b t with _ | ⟨b0, o0⟩
      · simp [Owner_Shop.shop, hsr] at hr
      · have hr' : b0 = b' ∧ [o0] = out := by simpa [Owner_Shop.shop, hsr] using hr
        obtain ⟨rfl, rfl⟩ := hr'
        rcases recv w.b t b0 o0 hsr with ⟨rfl, rfl⟩ | ⟨n, k, p, hn2, hle, hlt, hsec, hk, hp, hnx, hcph, ho0⟩
        · exact sendPub w.seen w.a w.b w.given_a w.given_a (fun x hx => hx) hc ho hS hcnt hcA hcB hpr
        · have hodd : (n + 1#64).toNat = n.toNat + 1 := by bv_omega
          have hle' : w.b.next.toNat ≤ n.toNat := BitVec.le_def.1 hle
          have hT : o0 = .pair (.pub (n + 1#64).toNat)
              (.«seal» (.secret 0) (.pub (n + 1#64).toNat) (.pub b0.taken.toNat)) := by
            rw [ho0, hcB]
          subst hT
          have hsk : k = .secret 0 := hk.trans hcB
          subst hsk
          have hK : Network.Knows w.seen (.«seal» (.secret 0) (.pub n.toNat) p) := by
            rw [← hsec]; exact hsnd
          obtain ⟨s0, hs0, hpart⟩ := Network.known_sealed hc ho hK
          have hpsec := hS s0 hs0 n.toNat p hpart
          simp only [List.singleton_append]
          refine ⟨?_, ?_, ?_, hcnt, hcA, hcph.trans hcB, ?_⟩
          · intro s hs
            simp only [List.mem_cons] at hs
            rcases hs with rfl | hs
            · simp [Network.Covered]
            · exact hc s hs
          · exact newSeal w.seen (n + 1#64).toNat (.pub b0.taken.toNat) (fun h => partPub h)
              (fun k n p h => by cases h) ho
              (fun s hs m' p hp => by
                rcases hS s hs m' p hp with ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩ <;> omega)
          · intro s hs m' p hp
            simp only [List.mem_cons] at hs
            rcases hs with rfl | hs
            · obtain ⟨e1, e2⟩ := onT (n + 1#64).toNat (.pub b0.taken.toNat) (.pub m') p
                (fun h => partPub h) (fun k n p h => by cases h) hp
              have e3 : m' = (n + 1#64).toNat := Network.Term.pub.inj e1
              subst e2
              exact Or.inr ⟨by omega, by rw [hnx]; omega, b0.taken.toNat, rfl⟩
            · rcases hS s hs m' p hp with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
              · exact Or.inl ⟨h1, h2, h3⟩
              · exact Or.inr ⟨h1, by rw [hnx]; omega, h3⟩
          · rcases hpsec with ⟨-, -, i, e, mem⟩ | ⟨h1, -, -⟩
            · exact Or.inr (by rw [hp, e]; exact mem)
            · exact absurd hn2 (by omega)
    | @a_acts w i a' out hw hr ih =>
      obtain ⟨hc, ho, hS, hcnt, hcA, hcB, hpr⟩ := ih
      rcases hsa : Owner.act w.a (Network.given i) with _ | ⟨me', o0⟩
      · simp [Owner_Shop.owner, hsa] at hr
      · have hr' : me' = a' ∧ [o0] = out := by simpa [Owner_Shop.owner, hsa] using hr
        obtain ⟨rfl, rfl⟩ := hr'
        rcases ownAct w.a (Network.given i) me' o0 hsa with ⟨rfl, rfl, -⟩ | ⟨hlt, hcnt', hcA', rfl⟩
        · exact sendPub w.seen w.a w.b w.given_a (Network.given i :: w.given_a)
            (fun x hx => List.mem_cons_of_mem _ hx) hc ho hS hcnt hcA hcB hpr
        · have hM : (2#64 * w.a.count).toNat = 2 * w.a.count.toNat := by bv_omega
          simp only [List.singleton_append]
          rw [hcA]
          refine ⟨?_, ?_, ?_, by omega, hcA'.trans hcA, hcB, ?_⟩
          · intro s hs
            simp only [List.singleton_append, List.mem_cons] at hs
            rcases hs with rfl | hs
            · simp [Network.Covered]
            · exact hc s hs
          · exact newSeal w.seen (2#64 * w.a.count).toNat (Network.given i) (fun h => partSecret h)
              (fun k n p h => by simp [Network.given] at h) ho
              (fun s hs m' p hp => by
                rcases hS s hs m' p hp with ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩ <;> omega)
          · intro s hs m' p hp
            simp only [List.singleton_append, List.mem_cons] at hs
            rcases hs with rfl | hs
            · obtain ⟨e1, e2⟩ := onT (2#64 * w.a.count).toNat (Network.given i) (.pub m') p
                (fun h => partSecret h) (fun k n p h => by simp [Network.given] at h) hp
              have e3 : m' = (2#64 * w.a.count).toNat := Network.Term.pub.inj e1
              subst e2
              exact Or.inl ⟨by omega, by omega, i, rfl, by simp⟩
            · rcases hS s hs m' p hp with ⟨h1, h2, j, e, mem⟩ | ⟨h1, h2, h3⟩
              · exact Or.inl ⟨h1, by omega, j, e, List.mem_cons_of_mem _ mem⟩
              · exact Or.inr ⟨h1, h2, h3⟩
          · rcases hpr with h | h
            · exact Or.inl h
            · exact Or.inr (List.mem_cons_of_mem _ h)
    | @b_acts w i b' out hw hr ih =>
      obtain ⟨hc, ho, hS, hcnt, hcA, hcB, hpr⟩ := ih
      have hr' : w.b = b' ∧ [Network.Ops.pub 0#64] = out := by
        simpa [Owner_Shop.shop, Shop.act] using hr
      obtain ⟨rfl, rfl⟩ := hr'
      exact sendPub w.seen w.a w.b w.given_a w.given_a (fun x hx => hx) hc ho hS hcnt hcA hcB hpr
  intro w hw
  obtain ⟨-, -, -, -, -, -, hpr⟩ := inv w hw
  simpa [Shop.getPrice, Network.Holds, Network.After] using hpr

theorem no_term_moves_the_shop_back : 
    ∀ «w» : Network.World Owner Shop, Network.Reach Owner_Shop.owner Owner_Shop.shop «w» →
      ∀ «t» : Network.Term, Network.Knows «w».seen «t» →
      let «s» := «w».b;
      Network.After (Shop.«receive» «s» «t») fun («s», _) =>
      Network.Holds (((((Shop.«getPrice» «s»).map (·.2)) >>= fun «·1» => (((Shop.«getPrice» «w».b).map (·.2)) >>= fun «·2» => some ((«·1» = «·2»)))) >>= fun «·5» => ((((Shop.«getTaken» «s»).map (·.2)) >>= fun «·3» => (((Shop.«getTaken» «w».b).map (·.2)) >>= fun «·4» => some ((«·3» = «·4»)))) >>= fun «·6» => some ((«·5» ∧ «·6»)))) >>= fun «·9» => ((((Shop.«expects» «s»).map (·.2)) >>= fun «·7» => (((Shop.«expects» «w».b).map (·.2)) >>= fun «·8» => some ((«·7» > «·8»)))) >>= fun «·10» => some ((«·9» ∨ «·10»)))) := by
  -- Every step of receive either leaves the state as it was, or takes a nonce above `next`
  -- (and then `next` grows): so the price and the count are kept, or `expects` grows.
  have key : ∀ (s : Shop) (t : Network.Term) (s2 : Shop) (out : Network.Term),
      Shop.receive s t = some (s2, out) →
      (s2.price = s.price ∧ s2.taken = s.taken) ∨ s.next < s2.next := by
    intro s t s2 out h
    simp only [Shop.receive, bind, Option.bind, pure, Pure.pure, Option.some.injEq, Prod.mk.injEq] at h
    repeat (first | split at h | simp only [bind, Option.bind, pure, Pure.pure, Option.some.injEq, Prod.mk.injEq] at h)
    all_goals (try obtain ⟨rfl, -⟩ := h)
    all_goals first
      | (left; simp; done)
      | (right; bv_omega)
  have live : ∀ (s : Shop) (t : Network.Term), Shop.receive s t ≠ none := by
    intro s t h
    simp only [Shop.receive, bind, Option.bind, pure, Pure.pure] at h
    repeat (first | split at h | simp only [bind, Option.bind, pure, Pure.pure] at h)
    all_goals simp at h
  intro w _ t _
  dsimp only
  cases hr : Shop.receive w.b t with
  | none => exact absurd hr (live _ _)
  | some p =>
    obtain ⟨s2, out⟩ := p
    have hk := key _ _ _ _ hr
    simp only [Network.After, Network.Holds, Shop.getPrice, Shop.getTaken, Shop.expects, Option.map, bind, Option.bind, pure, Pure.pure]
    rcases hk with ⟨h1, h2⟩ | h
    · simp [h1, h2]
    · simp [h]

/-- Everything owed. -/
theorem owed : Owner_ShopClaims.Owed where
  «an honest run accepts» := accepts
  «the_key_is_never_on_the_wire» := the_key_is_never_on_the_wire
  «a_sealed_command_takes_effect_at_most_once» := a_sealed_command_takes_effect_at_most_once
  «the_price_is_one_the_owner_sent» := the_price_is_one_the_owner_sent
  «no_term_moves_the_shop_back» := no_term_moves_the_shop_back

end Proof
end Owner_ShopClaims
