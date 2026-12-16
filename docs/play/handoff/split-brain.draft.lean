import Origin_RemoteClaimsOwed
import NetworkFacts

/-! The proof of what claims/Origin_Remote.claims.cpp claims of the exchange: a DRAFT by draft.py. Nothing
here is trusted, and nothing here says what is owed: that is `Origin_RemoteClaims.Owed`. Each statement was tried
by the automatic proofs; a statement they did not close is `sorry`, marked LEFT, which the audit refuses. -/

set_option maxHeartbeats 400000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Origin_RemoteClaims
namespace Proof

/-- What every run sends: each term covered (no secret but under the key), and no nonce twice under
the key. Once this is proved, every claim that the network knows no secret follows by
`Network.Sent.unknown` (NetworkFacts.lean); a proof of it reasons about what the ends send, by
induction over `Network.Reach`, and never about `Network.Knows`. -/
theorem sent : Network.Sent Origin_Remote.origin Origin_Remote.remote 0 := by
  sorry  -- LEFT: the automatic proof did not close it (draft.py); a person or an agent proves it

theorem accepts : Network.Accepts Origin_Remote.origin Origin_Remote.remote := by
  sorry  -- LEFT: the automatic proof did not close it (draft.py); a person or an agent proves it

theorem the_network_never_learns_the_records : 
    ∀ «w» : Network.World Origin Remote, Network.Reach Origin_Remote.origin Origin_Remote.remote «w» →
      ¬ (Network.Knows «w».seen Network.Ops.key) ∧
      ∀ «t» ∈ «w».given_a,
      ¬ (Network.Knows «w».seen «t») := by
  first | (intro w h; have hu := fun t => Network.Sent.unknown sent h (t := t); have ga := Network.Reach.given_a h; have gb := Network.Reach.given_b h; have hc := (sent w h).1; have ho := (sent w h).2; simp only [Network.Ops.key] at *; grind) | (first | (intros; simp only [Origin.Inv, Origin.raw, Origin.new, Origin.act, Origin.receive, Origin.owner, Origin.version, Origin.image, Remote.Inv, Remote.raw, Remote.new, Remote.act.block1, Remote.act, Remote.receive.block1, Remote.receive.block3, Remote.receive.block2, Remote.receive, Remote.owner, Remote.version, Remote.took_at, Remote.taken, Remote.answered, Remote.read_version, Origin_Remote.origin, Origin_Remote.remote, Network.Ops.pub, Network.Ops.key, Network.Ops.pair, Network.Ops.first, Network.Ops.second, Network.Ops.is_pub, Network.Ops.number, Network.Ops.«seal», Network.Ops.opens, Network.Ops.opened, Network.Ops.opened_in, Network.given, Network.Codec.term, Network.Codec.handed, Network.Holds, Network.After, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, bind, Option.bind, pure, Option.map] at *; repeat (first | split at * | split); all_goals (try simp_all [Origin.Inv, Origin.raw, Origin.new, Origin.act, Origin.receive, Origin.owner, Origin.version, Origin.image, Remote.Inv, Remote.raw, Remote.new, Remote.act.block1, Remote.act, Remote.receive.block1, Remote.receive.block3, Remote.receive.block2, Remote.receive, Remote.owner, Remote.version, Remote.took_at, Remote.taken, Remote.answered, Remote.read_version, Origin_Remote.origin, Origin_Remote.remote, Network.Ops.pub, Network.Ops.key, Network.Ops.pair, Network.Ops.first, Network.Ops.second, Network.Ops.is_pub, Network.Ops.number, Network.Ops.«seal», Network.Ops.opens, Network.Ops.opened, Network.Ops.opened_in, Network.given, Network.Codec.term, Network.Codec.handed, Network.Holds, Network.After, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def]); all_goals grind) | (intros; simp_all [Origin.Inv, Origin.raw, Origin.new, Origin.act, Origin.receive, Origin.owner, Origin.version, Origin.image, Remote.Inv, Remote.raw, Remote.new, Remote.act.block1, Remote.act, Remote.receive.block1, Remote.receive.block3, Remote.receive.block2, Remote.receive, Remote.owner, Remote.version, Remote.took_at, Remote.taken, Remote.answered, Remote.read_version, Origin_Remote.origin, Origin_Remote.remote, Network.Ops.pub, Network.Ops.key, Network.Ops.pair, Network.Ops.first, Network.Ops.second, Network.Ops.is_pub, Network.Ops.number, Network.Ops.«seal», Network.Ops.opens, Network.Ops.opened, Network.Ops.opened_in, Network.given, Network.Codec.term, Network.Codec.handed, Network.Holds, Network.After, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind))

theorem at_most_one_end_owns : 
    ∀ «w» : Network.World Origin Remote, Network.Reach Origin_Remote.origin Origin_Remote.remote «w» →
      Network.Holds (((((Origin.«owner» «w».a).map (·.2)) >>= fun «·1» => some ((«·1» = (1#64)))) >>= fun «·3» => ((((Remote.«owner» «w».b).map (·.2)) >>= fun «·2» => some ((«·2» = (1#64)))) >>= fun «·4» => some ((«·3» ∧ «·4»)))) >>= fun «·5» => some (¬ «·5»)) := by
  have hg : ∀ i : Nat, ∀ x y z, ¬ Network.Part (.seal x y z) (Network.given i) := by
    intro i x y z h
    unfold Network.given at h
    cases h

  -- Origin's receive, one step: its owns only falls (1 to 0). What it sends sealed under the key at a
  -- nonce 2 mod 6 is its handoff, which sets owns to 0; its other seals are at nonces 0 and 4 mod 6.
  have hRo : ∀ (s s' : Origin) (t o : Network.Term),
      (∀ x y z, ¬ Network.Part (.seal x y z) s.fs) → Origin.receive s t = some (s', o) →
      s'.cipher = s.cipher ∧ s'.fs = s.fs ∧ s'.ver = s.ver ∧ (s'.owns = 0#64 ∨ s'.owns = s.owns) ∧
      (s.cipher = Network.Ops.key → s.ver ≤ 1000000#64 → ∀ (m : BitVec 64) (p : Network.Term),
        Network.Part (.seal Network.Ops.key (Network.Ops.pub m) p) o → m % 6#64 = 2#64 → s'.owns = 0#64) := by
    intro s s' t o hf h
    obtain ⟨c, f, v, ow, rp, ac⟩ := s
    unfold Origin.receive at h
    simp only [bind, Option.bind, pure, Option.map, Option.some.injEq, Prod.mk.injEq] at h
    repeat (split at h)
    all_goals first
      | (simp only [Option.some.injEq, Prod.mk.injEq] at h
         obtain ⟨h1, h2⟩ := h
         subst h1 h2
         repeat' apply And.intro
         all_goals intros
         all_goals (try (cases ‹Network.Part _ _›))
         all_goals (try (first | exact hf _ _ _ ‹_› | exact hg _ _ _ ‹_›))
         all_goals (try simp_all [Network.Ops.pub, Network.Ops.seal, Network.Ops.pair, Network.Ops.first, Network.Ops.second, Network.Ops.is_pub, Network.Ops.number, Network.Ops.opens, Network.Ops.opened_in, Network.Ops.key, Network.Ops.sealable, Network.Ops.pub])
         all_goals (try bv_omega))
      | simp at h

  -- Origin's act: cipher, owns and fs are as before (fs gains a pair of the given secret, no seal),
  -- ver grows by one only below the cap, and it sends `pub 0`.
  have hAo : ∀ (s s' : Origin) (g o : Network.Term),
      (∀ x y z, ¬ Network.Part (.seal x y z) g) → (∀ x y z, ¬ Network.Part (.seal x y z) s.fs) →
      Origin.act s g = some (s', o) →
      s'.cipher = s.cipher ∧ s'.owns = s.owns ∧ (s.ver ≤ 1000000#64 → s'.ver ≤ 1000000#64) ∧
      (∀ x y z, ¬ Network.Part (.seal x y z) s'.fs) ∧ o = Network.Ops.pub 0#64 := by
    intro s s' g o hg hf h
    obtain ⟨c, f, v, ow, rp, ac⟩ := s
    unfold Origin.act at h
    simp only [bind, Option.bind, pure, Option.map, Option.some.injEq, Prod.mk.injEq] at h
    repeat (split at h)
    all_goals first
      | (simp only [Option.some.injEq, Prod.mk.injEq] at h
         obtain ⟨h1, h2⟩ := h
         subst h1 h2
         repeat' apply And.intro
         all_goals intros
         all_goals (try (cases ‹Network.Part _ _›))
         all_goals (try (first | exact hf _ _ _ ‹_› | exact hg _ _ _ ‹_›))
         all_goals (try simp_all [Network.Ops.pub, Network.Ops.seal, Network.Ops.pair, Network.Ops.first, Network.Ops.second, Network.Ops.is_pub, Network.Ops.number, Network.Ops.opens, Network.Ops.opened_in, Network.Ops.key, Network.Ops.sealable, Network.Ops.pub])
         all_goals (try bv_omega))
      | simp at h

  -- Remote's receive, one step, from a state whose cipher is the key and whose iver is below the cap:
  -- what it sends has no seal at a nonce 2 mod 6 (its seals are at 1, 3 and 5 mod 6); iver stays
  -- below the cap; and it takes ownership only on a term that holds a seal under the key at nonce 2 mod 6.
  have hRs : ∀ (s s' : Remote) (t o : Network.Term), s.cipher = Network.Ops.key → s.iver < 1000000#64 →
      Remote.receive s t = some (s', o) →
      s'.cipher = s.cipher ∧ s'.iver < 1000000#64 ∧
      (∀ (m : BitVec 64) (p : Network.Term),
        Network.Part (.seal Network.Ops.key (Network.Ops.pub m) p) o → m % 6#64 = 2#64 → False) ∧
      (s'.owns = 1#64 → s.owns = 1#64 ∨ ∃ (k : Nat) (p : Network.Term),
        t = .pair (.pub k) (.seal Network.Ops.key (Network.Ops.pub (BitVec.ofNat 64 k)) p) ∧
        BitVec.ofNat 64 k % 6#64 = 2#64) := by
    intro s s' t o hc hi h
    obtain ⟨c, img, iv, ow, f, vr, bs, rq, hs, rd⟩ := s
    unfold Remote.receive at h
    simp only [bind, Option.bind, pure, Option.map, Option.some.injEq, Prod.mk.injEq] at h
    repeat (split at h)
    all_goals first
      | (simp only [Option.some.injEq, Prod.mk.injEq] at h
         obtain ⟨h1, h2⟩ := h
         subst h1 h2
         repeat' apply And.intro
         all_goals intros
         all_goals (try (cases ‹Network.Part _ _›))
         all_goals (try (first | exact hf _ _ _ ‹_› | exact hg _ _ _ ‹_›))
         all_goals (try simp_all [Network.Ops.pub, Network.Ops.seal, Network.Ops.pair, Network.Ops.first, Network.Ops.second, Network.Ops.is_pub, Network.Ops.number, Network.Ops.opens, Network.Ops.opened_in, Network.Ops.key, Network.Ops.sealable, Network.Ops.pub])
         all_goals (try bv_omega))
      | simp at h

  -- Remote's act: it sends only its ask, a seal at a nonce 3 mod 6, or `pub 0`.
  have hRa : ∀ (s s' : Remote) (g o : Network.Term), s.cipher = Network.Ops.key →
      Remote.act s g = some (s', o) →
      s'.cipher = s.cipher ∧ s'.owns = s.owns ∧ s'.iver = s.iver ∧
      (∀ (m : BitVec 64) (p : Network.Term),
        Network.Part (.seal Network.Ops.key (Network.Ops.pub m) p) o → m % 6#64 = 2#64 → False) := by
    intro s s' g o hc h
    obtain ⟨c, img, iv, ow, f, vr, bs, rq, hs, rd⟩ := s
    unfold Remote.act at h
    simp only [bind, Option.bind, pure, Option.map, Option.some.injEq, Prod.mk.injEq] at h
    repeat (split at h)
    all_goals first
      | (simp only [Option.some.injEq, Prod.mk.injEq] at h
         obtain ⟨h1, h2⟩ := h
         subst h1 h2
         repeat' apply And.intro
         all_goals intros
         all_goals (try (cases ‹Network.Part _ _›))
         all_goals (try (first | exact hf _ _ _ ‹_› | exact hg _ _ _ ‹_›))
         all_goals (try simp_all [Network.Ops.pub, Network.Ops.seal, Network.Ops.pair, Network.Ops.first, Network.Ops.second, Network.Ops.is_pub, Network.Ops.number, Network.Ops.opens, Network.Ops.opened_in, Network.Ops.key, Network.Ops.sealable, Network.Ops.pub])
         all_goals (try bv_omega))
      | simp at h

  -- The invariant of every world reached, by induction over the run.
  have inv : ∀ w : Network.World Origin Remote, Network.Reach Origin_Remote.origin Origin_Remote.remote w →
      (w.a.cipher = Network.Ops.key ∧ w.b.cipher = Network.Ops.key) ∧ w.a.ver ≤ 1000000#64 ∧
      w.b.iver < 1000000#64 ∧ (∀ x y z, ¬ Network.Part (.seal x y z) w.a.fs) ∧
      (∀ s ∈ w.seen, ∀ (m : BitVec 64) (p : Network.Term),
        Network.Part (.seal Network.Ops.key (Network.Ops.pub m) p) s → m % 6#64 = 2#64 → w.a.owns = 0#64) ∧
      (w.b.owns = 1#64 → ∃ s ∈ w.seen, ∃ (m : BitVec 64) (p : Network.Term),
        Network.Part (.seal Network.Ops.key (Network.Ops.pub m) p) s ∧ m % 6#64 = 2#64) := by
    intro w hw
    induction hw with
    | @start a b ha hb =>
      have ha' : Origin.new = some a := ha
      have hb' : Remote.new = some b := hb
      unfold Origin.new at ha'
      unfold Remote.new at hb'
      simp [Origin.raw, Remote.raw] at ha' hb'
      subst ha' hb'
      refine ⟨⟨rfl, rfl⟩, by decide, by decide, ?_, ?_, ?_⟩
      · intro x y z h; cases h
      · intro s hs; simp at hs
      · intro hb; simp at hb
    | @to_a w t x a' out hw k hr ih =>
      obtain ⟨⟨hca, hcb⟩, hv, hiv, hf, hA, hB⟩ := ih
      cases hx : Origin.receive w.a t with
      | none => simp [Origin_Remote.origin, hx] at hr
      | some r =>
        obtain ⟨a2, o⟩ := r
        simp only [Origin_Remote.origin, hx, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hr
        obtain ⟨rfl, rfl⟩ := hr
        obtain ⟨m1, m2, m3, m4, m5⟩ := hRo w.a _ t o hf hx
        dsimp only
        refine ⟨⟨by rw [m1]; exact hca, hcb⟩, by rw [m3]; exact hv, hiv, ?_, ?_, ?_⟩
        · intro x y z hp
          rw [m2] at hp
          exact hf x y z hp
        · intro s hs m p hp hm
          rcases List.mem_append.mp hs with hs | hs
          · rw [List.mem_singleton] at hs
            rw [hs] at hp
            exact m5 hca hv m p hp hm
          · rcases m4 with h4 | h4
            · exact h4
            · rw [h4]; exact hA s hs m p hp hm
        · intro hb
          obtain ⟨s, hs, m, p, hp, hm⟩ := hB hb
          exact ⟨s, List.mem_append_right _ hs, m, p, hp, hm⟩
    | @to_b w t x b' out hw k hr ih =>
      obtain ⟨⟨hca, hcb⟩, hv, hiv, hf, hA, hB⟩ := ih
      obtain ⟨hc', ho⟩ := sent w hw
      cases hx : Remote.receive w.b t with
      | none => simp [Origin_Remote.remote, hx] at hr
      | some r =>
        obtain ⟨b2, o⟩ := r
        simp only [Origin_Remote.remote, hx, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hr
        obtain ⟨rfl, rfl⟩ := hr
        obtain ⟨q1, q2, q3, q4⟩ := hRs w.b _ t o hcb hiv hx
        dsimp only
        refine ⟨⟨hca, by rw [q1]; exact hcb⟩, hv, q2, hf, ?_, ?_⟩
        · intro s hs m p hp hm
          rcases List.mem_append.mp hs with hs | hs
          · rw [List.mem_singleton] at hs
            rw [hs] at hp
            exact (q3 m p hp hm).elim
          · exact hA s hs m p hp hm
        · intro hb
          rcases q4 hb with h1 | ⟨k0, p0, ht, hc0⟩
          · obtain ⟨s, hs, m, p, hp, hm⟩ := hB h1
            exact ⟨s, List.mem_append_right _ hs, m, p, hp, hm⟩
          · subst ht
            have ks := Network.Knows.snd k
            obtain ⟨s, hs, hp⟩ := Network.known_sealed hc' ho ks
            exact ⟨s, List.mem_append_right _ hs, BitVec.ofNat 64 k0, p0, hp, hc0⟩
    | @a_acts w i a' out hw hr ih =>
      obtain ⟨⟨hca, hcb⟩, hv, hiv, hf, hA, hB⟩ := ih
      cases hx : Origin.act w.a (Network.given i) with
      | none => simp [Origin_Remote.origin, hx] at hr
      | some r =>
        obtain ⟨a2, o⟩ := r
        simp only [Origin_Remote.origin, hx, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hr
        obtain ⟨rfl, rfl⟩ := hr
        obtain ⟨n1, n2, n3, n4, n5⟩ := hAo w.a _ (Network.given i) o (hg i) hf hx
        dsimp only
        refine ⟨⟨by rw [n1]; exact hca, hcb⟩, n3 hv, hiv, n4, ?_, ?_⟩
        · intro s hs m p hp hm
          rcases List.mem_append.mp hs with hs | hs
          · rw [List.mem_singleton] at hs
            rw [hs, n5] at hp
            cases hp
          · rw [n2]; exact hA s hs m p hp hm
        · intro hb
          obtain ⟨s, hs, m, p, hp, hm⟩ := hB hb
          exact ⟨s, List.mem_append_right _ hs, m, p, hp, hm⟩
    | @b_acts w i b' out hw hr ih =>
      obtain ⟨⟨hca, hcb⟩, hv, hiv, hf, hA, hB⟩ := ih
      cases hx : Remote.act w.b (Network.given i) with
      | none => simp [Origin_Remote.remote, hx] at hr
      | some r =>
        obtain ⟨b2, o⟩ := r
        simp only [Origin_Remote.remote, hx, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hr
        obtain ⟨rfl, rfl⟩ := hr
        obtain ⟨q1, q2, q3, q4⟩ := hRa w.b _ (Network.given i) o hcb hx
        dsimp only
        refine ⟨⟨hca, by rw [q1]; exact hcb⟩, hv, by rw [q3]; exact hiv, hf, ?_, ?_⟩
        · intro s hs m p hp hm
          rcases List.mem_append.mp hs with hs | hs
          · rw [List.mem_singleton] at hs
            rw [hs] at hp
            exact (q4 m p hp hm).elim
          · exact hA s hs m p hp hm
        · intro hb
          rw [q2] at hb
          obtain ⟨s, hs, m, p, hp, hm⟩ := hB hb
          exact ⟨s, List.mem_append_right _ hs, m, p, hp, hm⟩

  intro w h
  obtain ⟨_, _, _, _, hA, hB⟩ := inv w h
  simp only [Origin.owner, Remote.owner, Network.Holds, Network.After, Option.map, bind, Option.bind,
    pure, Option.some.injEq]
  intro hh
  obtain ⟨h1, h2⟩ := hh
  obtain ⟨s, hs, m, p, hp, hm⟩ := hB h2
  have h0 := hA s hs m p hp hm
  rw [h0] at h1
  exact absurd h1 (by decide)

theorem at_most_one_end_owns_a_step_on : 
    ∀ «w» : Network.World Origin Remote, Network.Reach Origin_Remote.origin Origin_Remote.remote «w» →
      ∀ «t» : Network.Term, Network.Knows «w».seen «t» →
      let «x» := «w».a;
      Network.After (Origin.«receive» «x» «t») fun («x», _) =>
      Network.Holds (((((Origin.«owner» «x»).map (·.2)) >>= fun «·1» => some ((«·1» = (1#64)))) >>= fun «·3» => ((((Remote.«owner» «w».b).map (·.2)) >>= fun «·2» => some ((«·2» = (1#64)))) >>= fun «·4» => some ((«·3» ∧ «·4»)))) >>= fun «·5» => some (¬ «·5»)) ∧
      let «y» := «w».b;
      Network.After (Remote.«receive» «y» «t») fun («y», _) =>
      Network.Holds (((((Origin.«owner» «w».a).map (·.2)) >>= fun «·6» => some ((«·6» = (1#64)))) >>= fun «·8» => ((((Remote.«owner» «y»).map (·.2)) >>= fun «·7» => some ((«·7» = (1#64)))) >>= fun «·9» => some ((«·8» ∧ «·9»)))) >>= fun «·10» => some (¬ «·10»)) := by
  sorry  -- LEFT: the automatic proof did not close it (draft.py); a person or an agent proves it

theorem the_new_owner_has_every_accepted_write : 
    ∀ «w» : Network.World Origin Remote, Network.Reach Origin_Remote.origin Origin_Remote.remote «w» →
      Network.Holds ((((Remote.«owner» «w».b).map (·.2)) >>= fun «·1» => some ((«·1» = (0#64)))) >>= fun «·8» => (((((Remote.«took_at» «w».b).map (·.2)) >>= fun «·2» => (((Origin.«version» «w».a).map (·.2)) >>= fun «·3» => some ((«·2» = «·3»)))) >>= fun «·6» => ((((Remote.«taken» «w».b).map (·.2)) >>= fun «·4» => (((Origin.«image» «w».a).map (·.2)) >>= fun «·5» => some ((«·4» = «·5»)))) >>= fun «·7» => some ((«·6» ∧ «·7»)))) >>= fun «·9» => some ((«·8» ∨ «·9»)))) := by
  sorry  -- LEFT: the automatic proof did not close it (draft.py); a person or an agent proves it

theorem nothing_takes_the_new_owner_back : 
    ∀ «w» : Network.World Origin Remote, Network.Reach Origin_Remote.origin Origin_Remote.remote «w» →
      ∀ «t» : Network.Term, Network.Knows «w».seen «t» →
      let «y» := «w».b;
      Network.After (Remote.«receive» «y» (Network.Ops.pub (0#64))) fun («y», _) =>
      Network.After (Remote.«receive» «y» «t») fun («y», _) =>
      Network.Holds (((Remote.«version» «y»).map (·.2)) >>= fun «·1» => (((Remote.«version» «w».b).map (·.2)) >>= fun «·2» => some ((«·1» ≥ «·2»)))) := by
  sorry  -- LEFT: the automatic proof did not close it (draft.py); a person or an agent proves it

theorem a_new_process_reads_what_was_written : 
    ∀ «w» : Network.World Origin Remote, Network.Reach Origin_Remote.origin Origin_Remote.remote «w» →
      ∀ «t» : Network.Term, Network.Knows «w».seen «t» →
      let «y» := «w».b;
      Network.After (Remote.«act» «y» (Network.Ops.pub (0#64))) fun («y», _) =>
      Network.After (Remote.«receive» «y» «t») fun («y», _) =>
      Network.Holds ((((Remote.«answered» «y»).map (·.2)) >>= fun «·1» => some ((«·1» = (0#64)))) >>= fun «·4» => ((((Remote.«read_version» «y»).map (·.2)) >>= fun «·2» => (((Origin.«version» «w».a).map (·.2)) >>= fun «·3» => some ((«·2» ≥ «·3»)))) >>= fun «·5» => some ((«·4» ∨ «·5»)))) := by
  sorry  -- LEFT: the automatic proof did not close it (draft.py); a person or an agent proves it

theorem a_knapsack_moves : 
    Network.After Origin.new fun «a» =>
      Network.After Remote.new fun «b» =>
      Network.After (Origin.«act» «a» (Network.Ops.pub (7#64))) fun («a», _) =>
      Network.After (Origin.«receive» «a» (Network.Ops.pub (1#64))) fun («a», «c») =>
      Network.After (Remote.«receive» «b» «c») fun («b», «h») =>
      Network.After (Origin.«receive» «a» «h») fun («a», _) =>
      Network.After (Origin.«receive» «a» (Network.Ops.pub (1#64))) fun («a», «o») =>
      Network.After (Remote.«receive» «b» «o») fun («b», _) =>
      Network.After (Remote.«act» «b» (Network.Ops.pub (8#64))) fun («b», _) =>
      Network.Holds ((((((Remote.«owner» «b»).map (·.2)) >>= fun «·1» => some ((«·1» = (1#64)))) >>= fun «·3» => ((((Origin.«owner» «a»).map (·.2)) >>= fun «·2» => some ((«·2» = (0#64)))) >>= fun «·4» => some ((«·3» ∧ «·4»)))) >>= fun «·6» => ((((Remote.«answered» «b»).map (·.2)) >>= fun «·5» => some ((«·5» = (1#64)))) >>= fun «·7» => some ((«·6» ∧ «·7»)))) >>= fun «·9» => ((((Remote.«read_version» «b»).map (·.2)) >>= fun «·8» => some ((«·8» = (3#64)))) >>= fun «·10» => some ((«·9» ∧ «·10»)))) := by
  sorry  -- LEFT: the automatic proof did not close it (draft.py); a person or an agent proves it

/-- Everything owed. -/
theorem owed : Origin_RemoteClaims.Owed where
  «an honest run accepts» := accepts
  «the_network_never_learns_the_records» := the_network_never_learns_the_records
  «at_most_one_end_owns» := at_most_one_end_owns
  «at_most_one_end_owns_a_step_on» := at_most_one_end_owns_a_step_on
  «the_new_owner_has_every_accepted_write» := the_new_owner_has_every_accepted_write
  «nothing_takes_the_new_owner_back» := nothing_takes_the_new_owner_back
  «a_new_process_reads_what_was_written» := a_new_process_reads_what_was_written
  «a_knapsack_moves» := a_knapsack_moves

end Proof
end Origin_RemoteClaims
