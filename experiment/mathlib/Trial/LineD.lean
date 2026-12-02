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

theorem round_done (fuel : Nat) (me : Line) (first i : BitVec 32) (hi : ¬ i < me.count) :
    serve_checked.round1 fuel me first i = some (.done (me, i)) := by
  simp [serve_checked.round1, hi]

theorem round_next (fuel : Nat) (me : Line) (first i : BitVec 32) (hi : i < me.count)
    (hc : me.count ≤ 64#32) (h1 : 1 ≤ i.toNat) :
    serve_checked.round1 fuel me first i = some (.next ({ me with
      ticket := me.ticket.set (i - 1#32).toNat (me.ticket[i.toNat]'(by bv_omega)) (by bv_omega) }, i + 1#32)) := by
  have a : (i - 1#32).toNat < 64 := by bv_omega
  have b : i.toNat < 64 := by bv_omega
  simp only [serve_checked.round1, hi, not_true_eq_false, ↓reduceIte, Prooc.get_of_lt _ b, Prooc.set_of_lt _ _ a]
  simp

/-- The loop shifts positions 1 .. count-1 down by one; `i` is the next position to move. -/
theorem loop1_done (o0 : Vector (BitVec 32) 64) (fuel : Nat) (first : BitVec 32) (left : Nat) :
    ∀ (me : Line) (i : BitVec 32), 1 ≤ i.toNat → i.toNat ≤ me.count.toNat →
      me.count.toNat - i.toNat < left → me.count ≤ 64#32 →
      (∀ j (h : j + 1 < 64), j + 1 < i.toNat → me.ticket[j] = o0[j + 1]) →
      (∀ j (h : j < 64), i.toNat ≤ j + 1 → me.ticket[j] = o0[j]) →
      ∃ me', serve_checked.loop1 fuel left me first i = some (.done (me', me.count)) ∧
        me'.count = me.count ∧ ∀ j (h : j + 1 < 64), j + 1 < me.count.toNat → me'.ticket[j] = o0[j + 1] := by
  induction left with
  | zero =>
    intro me i h1 h2 h3 h4 h5 h6
    exact absurd h3 (Nat.not_lt_zero _)
  | succ left ih =>
    intro me i h1 h2 h3 h4 h5 h6
    by_cases hi : i < me.count
    · have b : i.toNat < 64 := by bv_omega
      have a : (i - 1#32).toNat < 64 := by bv_omega
      have hlt' : i.toNat < me.count.toNat := by bv_omega
      have e1 : (i + 1#32).toNat = i.toNat + 1 := by bv_omega
      have e2 : (i - 1#32).toNat = i.toNat - 1 := by bv_omega
      have hr := round_next fuel me first i hi h4 h1
      obtain ⟨me', hm, hcnt, hsh⟩ := ih { me with ticket := me.ticket.set (i - 1#32).toNat (me.ticket[i.toNat]'b) a } (i + 1#32)
        (by show 1 ≤ (i + 1#32).toNat; omega)
        (by show (i + 1#32).toNat ≤ me.count.toNat; omega)
        (by show me.count.toNat - (i + 1#32).toNat < left; omega)
        (by show me.count ≤ 64#32; exact h4)
        (fun j hj hlt => by
          simp only [Vector.getElem_set]
          by_cases hh : (i - 1#32).toNat = j
          · have k1 := h6 i.toNat b (by omega)
            simp only [hh, ↓reduceIte]
            rw [k1]
            congr 1
            omega
          · simp only [hh, ↓reduceIte]
            exact h5 j hj (by omega))
        (fun j hj hge => by
          simp only [Vector.getElem_set]
          by_cases hh : (i - 1#32).toNat = j
          · exact absurd hge (by omega)
          · simp only [hh, ↓reduceIte]
            exact h6 j hj (by omega))
      refine ⟨me', ?_, hcnt, hsh⟩
      simp only [serve_checked.loop1, hr, Option.bind_some]
      exact hm
    · have hieq : i = me.count := by bv_omega
      subst hieq
      refine ⟨me, ?_, rfl, fun j hj hlt => h5 j hj hlt⟩
      simp [serve_checked.loop1, round_done fuel me first me.count hi]

theorem push_get_lt (o : Line) (t : BitVec 32) (hc : o.count ≤ 64#32) (n : Nat) (hn : n < o.count.toNat)
    (h2 : n < (view o ++ [t]).length) (h64 : n < 64) : (view o ++ [t])[n] = o.ticket[n]'h64 := by
  simp [List.getElem_append_left, length_view o hc, hn, getElem_view]

theorem push_get_last (o : Line) (t : BitVec 32) (hc : o.count ≤ 64#32)
    (h2 : o.count.toNat < (view o ++ [t]).length) : (view o ++ [t])[o.count.toNat]'h2 = t := by
  simp [length_view o hc]

theorem set_get_lt (o : Line) (t : BitVec 32) (hlt2 : o.count.toNat < 64) (n : Nat) (h : n < 64)
    (hne : n ≠ o.count.toNat) :
    ({ ticket := o.ticket.set o.count.toNat t hlt2, count := o.count + 1#32 } : Line).ticket[n]'h
      = o.ticket[n]'h := by
  simp [Vector.getElem_set, hne, Ne.symm hne]

theorem view_push (o : Line) (t : BitVec 32) (h : o.count < 64#32) :
    view { ticket := o.ticket.set o.count.toNat t (by bv_omega), count := o.count + 1#32 } = view o ++ [t] := by
  have hc : o.count ≤ 64#32 := by bv_omega
  have hlt2 : o.count.toNat < 64 := by bv_omega
  have hn : (o.count + 1#32).toNat = o.count.toNat + 1 := by bv_omega
  have L1 : (view { ticket := o.ticket.set o.count.toNat t (by bv_omega), count := o.count + 1#32 }).length
      = (o.count + 1#32).toNat := length_view _ (show o.count + 1#32 ≤ 64#32 by bv_omega)
  apply List.ext_getElem
  · rw [L1, List.length_append, length_view o hc]
    simp only [List.length_singleton]
    omega
  · intro n h1 h2
    have h1' : n < o.count.toNat + 1 := by
      have := h1
      rw [L1] at this
      omega
    rw [getElem_view _ n h1]
    rcases Nat.lt_or_ge n o.count.toNat with hlt' | hge
    · rw [push_get_lt o t hc n hlt' h2 (by omega)]  -- n < 64 from hlt2
      exact set_get_lt o t hlt2 n (by omega) (by omega)
    · have hnc : n = o.count.toNat := by omega
      subst hnc
      rw [push_get_last o t hc h2]
      simp [Vector.getElem_set]

theorem push_sorted (o : Line) (t : BitVec 32) (hp : (view o).Pairwise (· < ·))
    (hl : ∀ k (hk : k < (view o).length), (view o)[k] < t) : (view o ++ [t]).Pairwise (· < ·) := by
  refine List.pairwise_append.2 ⟨hp, List.pairwise_singleton _ _, ?_⟩
  intro a ha b hb
  rw [List.mem_singleton] at hb
  subst hb
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 ha
  exact hl k hk

theorem last_lt (o : Line) (t : BitVec 32) (hc : o.count ≤ 64#32) (hp : (view o).Pairwise (· < ·))
    (hpos : o.count > 0#32) (hle : ¬ t ≤ o.ticket[(o.count - 1#32).toNat]'(by bv_omega)) :
    ∀ k (hk : k < (view o).length), (view o)[k] < t := by
  intro k hk
  have hp1 : 0 < o.count.toNat := BitVec.lt_def.1 hpos
  have hL : (o.count - 1#32).toNat = o.count.toNat - 1 := by bv_omega
  have hlen : (view o).length = o.count.toNat := length_view o hc
  have hi1 : o.count.toNat - 1 < (view o).length := by omega
  have hlast : (view o)[o.count.toNat - 1]'hi1 < t := by
    rw [getElem_view]
    have hle' := hle
    simp only [hL] at hle'
    exact BitVec.not_le.mp hle'
  have hk' : k < o.count.toNat := by omega
  rcases Nat.lt_or_ge k (o.count.toNat - 1) with hlt | hge
  · exact BitVec.lt_trans (List.pairwise_iff_getElem.1 hp k (o.count.toNat - 1) hk hi1 hlt) hlast
  · have hkeq : k = o.count.toNat - 1 := by omega
    subst hkeq
    exact hlast

/-- T4: adding is refused and nothing changes, or accepted and the ticket goes at the end; either way
the line stays in order. -/
theorem t4_add (o : Line) (t : BitVec 32) (o' : Line) (r : BitVec 8) : Inv o → add_checked o t = some (o', r) →
    Inv o' ∧ ((r = 1#8 ∧ view o' = view o ++ [t]) ∨ (r = 0#8 ∧ o' = o)) := by
  intro hi hadd
  obtain ⟨hc, hp⟩ := (inv_iff o).1 hi
  by_cases hfull : o.count ≥ 64#32
  · have hf : add_checked o t = some (o, 0#8) := by simp [add_checked, hfull]
    rw [hf] at hadd
    simp only [Option.some.injEq, Prod.mk.injEq] at hadd
    obtain ⟨rfl, rfl⟩ := hadd
    exact ⟨hi, Or.inr ⟨rfl, rfl⟩⟩
  have hlt : o.count < 64#32 := by bv_omega
  have hlt2 : o.count.toNat < 64 := by bv_omega
  by_cases hpos : o.count > 0#32
  · have hi1 : (o.count - 1#32).toNat < 64 := by bv_omega
    have hg : Prooc.get o.ticket (o.count - 1#32).toNat = some (o.ticket[(o.count - 1#32).toNat]'hi1) :=
      Prooc.get_of_lt _ hi1
    simp only [add_checked, hfull, hpos, hg, Option.bind_some, pure_bind, ↓reduceIte] at hadd
    generalize hv : o.ticket[(o.count - 1#32).toNat]'hi1 = v at hadd
    by_cases hle : t ≤ v
    · simp [hle] at hadd
      obtain ⟨rfl, rfl⟩ := hadd
      exact ⟨hi, Or.inr ⟨rfl, rfl⟩⟩
    · have hle'' : ¬ t ≤ o.ticket[(o.count - 1#32).toNat]'hi1 := by rw [hv]; exact hle
      simp [hle, Prooc.set_of_lt o.ticket t hlt2] at hadd
      obtain ⟨rfl, rfl⟩ := hadd
      have hl := last_lt o t hc hp hpos hle''
      refine ⟨(inv_iff _).2 ⟨show o.count + 1#32 ≤ 64#32 by bv_omega, ?_⟩, Or.inl ⟨rfl, view_push o t hlt⟩⟩
      rw [view_push o t hlt]
      exact push_sorted o t hp hl
  · simp [add_checked, hfull, hpos, Prooc.set_of_lt o.ticket t hlt2] at hadd
    obtain ⟨rfl, rfl⟩ := hadd
    have h0 : o.count.toNat = 0 := by bv_omega
    have hl : ∀ k (hk : k < (view o).length), (view o)[k] < t := by
      intro k hk
      exact absurd hk (by rw [length_view o hc]; omega)
    refine ⟨(inv_iff _).2 ⟨show o.count + 1#32 ≤ 64#32 by bv_omega, ?_⟩, Or.inl ⟨rfl, view_push o t hlt⟩⟩
    rw [view_push o t hlt]
    exact push_sorted o t hp hl

/-- T5: serving gives the first in line, and the rest are the line. -/
theorem t5_serve (o : Line) (x : BitVec 32) (rest : List (BitVec 32)) : Inv o → view o = x :: rest →
    ∃ fuel o', serve_checked fuel o = some (o', x) ∧ Inv o' ∧ view o' = rest := by
  intro hi hv
  obtain ⟨hc, hp⟩ := (inv_iff o).1 hi
  have hc' : o.count.toNat ≤ 64 := by bv_omega
  have hlen := length_view o hc
  rw [hv] at hlen
  simp only [List.length_cons] at hlen
  have hpos : o.count ≠ 0#32 := by bv_omega
  have e1 : (1#32).toNat = 1 := by decide
  have h0 : 0 < (view o).length := by rw [length_view o hc]; omega
  have hx : o.ticket[0]'(by omega) = x := by
    have e := getElem_view o 0 h0
    simp only [hv, List.getElem_cons_zero] at e
    exact e.symm
  rw [hv] at hp
  obtain ⟨me', hm, hcnt, hsh⟩ := loop1_done o.ticket o.count.toNat (o.ticket[0]'(by omega)) o.count.toNat o (1#32)
    (by omega) (by omega) (by omega) hc (fun j h hj => absurd hj (by omega)) (fun j h _ => rfl)
  have hb : me'.count - 1#32 ≤ 64#32 := by bv_omega
  have hview : view { me' with count := me'.count - 1#32 } = rest := by
    have L : (view { me' with count := me'.count - 1#32 }).length = (me'.count - 1#32).toNat :=
      length_view _ hb
    have e2 : (me'.count - 1#32).toNat = rest.length := by bv_omega
    apply List.ext_getElem
    · rw [L, e2]
    · intro n h1 h2
      have e3 := getElem_view _ n h1
      have hn1 : n + 1 < o.count.toNat := by omega
      have e4 := hsh n (by omega) hn1
      have e5 := getElem_view o (n + 1) (by rw [length_view o hc]; omega)
      simp only [hv, List.getElem_cons_succ] at e5
      rw [e3]
      exact e4.trans e5.symm
  have hinv : Inv { me' with count := me'.count - 1#32 } :=
    (inv_iff _).2 ⟨hb, by rw [hview]; exact (List.pairwise_cons.1 hp).2⟩
  refine ⟨o.count.toNat, { me' with count := me'.count - 1#32 }, ?_, hinv, hview⟩
  simp only [serve_checked, hpos, Prooc.get_of_lt o.ticket (show (0:Nat) < 64 by decide),
    Option.bind_eq_bind, Option.bind_some, ↓reduceIte, hm]
  simp [hx]

end Laws
end Line
