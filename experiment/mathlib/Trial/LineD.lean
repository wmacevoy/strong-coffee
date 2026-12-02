import Spike.LineModel
/-! Given: the view and its lemmas, proved. -/
/-! A collection's laws, by a view: what Line holds, as a list, and each method said by what it does
to that list. Core Lean only (`List.Pairwise` and its lemmas are in core). -/
set_option maxHeartbeats 400000
namespace Line

/-- What the line holds, first in line first. -/
def view (o : Line) : List (BitVec 32) := o.ticket.toList.take o.count.toNat

theorem length_view (o : Line) (h : o.count ≤ 64#32) : (view o).length = o.count.toNat := by
  simp [view]; bv_omega

theorem getElem_view (o : Line) (k : Nat) (hk : k < (view o).length) :
    (view o)[k] = o.ticket[k]'(by simp [view] at hk; omega) := by
  simp [view]

/-- Neighbours in order, so every pair in order. -/
theorem chain (f : Nat → BitVec 32) (n : Nat) (h : ∀ i, i + 1 < n → f i < f (i + 1)) :
    ∀ i j, i < j → j < n → f i < f j := by
  intro i j hij hj
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases e : i = j
    · subst e; exact h i hj
    · exact BitVec.lt_trans (ih (by omega) (by omega)) (h j hj)

/-- THE BRIDGE: the invariant, a loop over neighbours, is the list's being in order. -/
theorem inv_iff (o : Line) : Inv o ↔ o.count ≤ 64#32 ∧ (view o).Pairwise (· < ·) := by
  constructor
  · rintro ⟨hc, hn⟩
    refine ⟨hc, ?_⟩
    have hl := length_view o hc
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    rw [getElem_view, getElem_view]
    have := chain (fun k => o.ticket[k]?.getD 0#32) o.count.toNat
      (fun k hk => by
        have h1 : k + 1 < 64 := by bv_omega
        simp [h1, show k < 64 by omega]; exact hn k h1 hk) i j hij (by omega)
    have h1 : i < 64 := by bv_omega
    have h2 : j < 64 := by bv_omega
    simpa [h1, h2] using this
  · rintro ⟨hc, hp⟩
    refine ⟨hc, fun i h64 hi => ?_⟩
    have hl := length_view o hc
    rw [List.pairwise_iff_getElem] at hp
    have := hp i (i + 1) (by omega) (by omega) (by omega)
    rwa [getElem_view, getElem_view] at this

namespace Laws

theorem sorted (o : Line) : Inv o → (view o).Pairwise (· < ·) := fun h => ((inv_iff o).1 h).2

/-- T4: adding is refused and nothing changes, or accepted and the ticket goes at the end; either way
the line stays in order. -/
theorem t4_add (o : Line) (t : BitVec 32) (o' : Line) (r : BitVec 8) : Inv o → add_checked o t = some (o', r) →
    Inv o' ∧ ((r = 1#8 ∧ view o' = view o ++ [t]) ∨ (r = 0#8 ∧ o' = o)) := by
  sorry

/-- T5: serving gives the first in line, and the rest are the line. -/
theorem t5_serve (o : Line) (x : BitVec 32) (rest : List (BitVec 32)) : Inv o → view o = x :: rest →
    ∃ fuel o', serve_checked fuel o = some (o', x) ∧ Inv o' ∧ view o' = rest := by
  sorry

end Laws
end Line
