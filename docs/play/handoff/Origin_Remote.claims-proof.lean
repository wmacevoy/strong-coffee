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

theorem accepts : Network.Accepts Origin_Remote.origin Origin_Remote.remote :=
  Network.accepts_b_to_a (i := 0) (x := 0) (sa := rfl) (sb := rfl) (hact := rfl)
    (ht := List.mem_singleton_self _) (hr := rfl)
    (hne := fun h => by have := congrArg Origin.replies h; simp at this)

theorem the_network_never_learns_the_records : 
    ∀ «w» : Network.World Origin Remote, Network.Reach Origin_Remote.origin Origin_Remote.remote «w» →
      ¬ (Network.Knows «w».seen Network.Ops.key) ∧
      ∀ «t» ∈ «w».given_a,
      ¬ (Network.Knows «w».seen «t») := by
  first | (intro w h; have hu := fun t => Network.Sent.unknown sent h (t := t); have ga := Network.Reach.given_a h; have gb := Network.Reach.given_b h; have hc := (sent w h).1; have ho := (sent w h).2; simp only [Network.Ops.key] at *; grind) | (first | (intros; simp only [Origin.Inv, Origin.raw, Origin.new, Origin.act, Origin.receive, Origin.owner, Origin.version, Origin.image, Remote.Inv, Remote.raw, Remote.new, Remote.act.block1, Remote.act, Remote.receive.block1, Remote.receive.block3, Remote.receive.block2, Remote.receive, Remote.owner, Remote.version, Remote.took_at, Remote.taken, Remote.answered, Remote.read_version, Origin_Remote.origin, Origin_Remote.remote, Network.Ops.pub, Network.Ops.key, Network.Ops.pair, Network.Ops.first, Network.Ops.second, Network.Ops.is_pub, Network.Ops.number, Network.Ops.«seal», Network.Ops.opens, Network.Ops.opened, Network.Ops.opened_in, Network.given, Network.Codec.term, Network.Codec.handed, Network.Holds, Network.After, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, bind, Option.bind, pure, Option.map] at *; repeat (first | split at * | split); all_goals (try simp_all [Origin.Inv, Origin.raw, Origin.new, Origin.act, Origin.receive, Origin.owner, Origin.version, Origin.image, Remote.Inv, Remote.raw, Remote.new, Remote.act.block1, Remote.act, Remote.receive.block1, Remote.receive.block3, Remote.receive.block2, Remote.receive, Remote.owner, Remote.version, Remote.took_at, Remote.taken, Remote.answered, Remote.read_version, Origin_Remote.origin, Origin_Remote.remote, Network.Ops.pub, Network.Ops.key, Network.Ops.pair, Network.Ops.first, Network.Ops.second, Network.Ops.is_pub, Network.Ops.number, Network.Ops.«seal», Network.Ops.opens, Network.Ops.opened, Network.Ops.opened_in, Network.given, Network.Codec.term, Network.Codec.handed, Network.Holds, Network.After, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def]); all_goals grind) | (intros; simp_all [Origin.Inv, Origin.raw, Origin.new, Origin.act, Origin.receive, Origin.owner, Origin.version, Origin.image, Remote.Inv, Remote.raw, Remote.new, Remote.act.block1, Remote.act, Remote.receive.block1, Remote.receive.block3, Remote.receive.block2, Remote.receive, Remote.owner, Remote.version, Remote.took_at, Remote.taken, Remote.answered, Remote.read_version, Origin_Remote.origin, Origin_Remote.remote, Network.Ops.pub, Network.Ops.key, Network.Ops.pair, Network.Ops.first, Network.Ops.second, Network.Ops.is_pub, Network.Ops.number, Network.Ops.«seal», Network.Ops.opens, Network.Ops.opened, Network.Ops.opened_in, Network.given, Network.Codec.term, Network.Codec.handed, Network.Holds, Network.After, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind))

theorem at_most_one_end_owns : 
    ∀ «w» : Network.World Origin Remote, Network.Reach Origin_Remote.origin Origin_Remote.remote «w» →
      Network.Holds (((((Origin.«owner» «w».a).map (·.2)) >>= fun «·1» => some ((«·1» = (1#64)))) >>= fun «·3» => ((((Remote.«owner» «w».b).map (·.2)) >>= fun «·2» => some ((«·2» = (1#64)))) >>= fun «·4» => some ((«·3» ∧ «·4»)))) >>= fun «·5» => some (¬ «·5»)) := by
  sorry  -- LEFT: the automatic proof did not close it (draft.py); a person or an agent proves it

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
