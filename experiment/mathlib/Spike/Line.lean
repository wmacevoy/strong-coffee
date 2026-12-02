import Spike.LineModel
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

/-- THE SORTED CLAIM, as a collection says it. -/
theorem sorted (o : Line) : Inv o → (view o).Pairwise (· < ·) := fun h => ((inv_iff o).1 h).2

theorem size (o : Line) (n : BitVec 32) : Inv o → size_checked o = some (o, n) → n.toNat = (view o).length := by
  intro h e; simp [size_checked] at e; subst e; rw [length_view o h.1]

theorem at_ (o : Line) (i : BitVec 32) (hi : i.toNat < (view o).length) : Inv o →
    at_checked o i = some (o, (view o)[i.toNat]) := by
  intro h
  have hc := h.1
  have hl := length_view o hc
  have h64 : i.toNat < 64 := by bv_omega
  simp [at_checked, show ¬ i ≥ o.count by bv_omega, Prooc.get_of_lt _ h64, getElem_view]

/-- Below the last of an ordered line, everything in it is below the last. -/
theorem lt_of_last (l : List (BitVec 32)) (hp : l.Pairwise (· < ·)) (hl : 0 < l.length) (t : BitVec 32)
    (ht : l[l.length - 1] < t) : ∀ x ∈ l, x < t := by
  intro x hx
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
  by_cases e : k = l.length - 1
  · subst e; exact ht
  · exact BitVec.lt_trans (List.pairwise_iff_getElem.1 hp k (l.length - 1) hk (by omega) (by omega)) ht

theorem view_add (tk : Vector (BitVec 32) 64) (c t : BitVec 32) (h : c.toNat < 64) :
    view ⟨tk.set c.toNat t h, c + 1#32⟩ = view ⟨tk, c⟩ ++ [t] := by
  have hc1 : (c + 1#32).toNat = c.toNat + 1 := by bv_omega
  apply List.ext_getElem
  · simp [view, hc1]; omega
  · intro k h1 h2
    simp only [view, hc1, List.getElem_take, Vector.getElem_toList]
    by_cases e : k = c.toNat
    · subst e; rw [List.getElem_append_right (by simp; omega)]; simp
    · have hk : k < c.toNat := by simp [view, hc1] at h1; omega
      rw [List.getElem_append_left (by simp [view]; omega)]
      simp [view, Vector.getElem_set, Ne.symm e]

/-- Adding: refused, and nothing changes; or accepted, and the ticket is put at the end. Either way
the line stays in order. -/
theorem add (o : Line) (t : BitVec 32) (o' : Line) (r : BitVec 8) : Inv o → add_checked o t = some (o', r) →
    Inv o' ∧ ((r = 1#8 ∧ view o' = view o ++ [t]) ∨ (r = 0#8 ∧ o' = o)) := by
  intro hv h
  obtain ⟨tk, c⟩ := o
  have hc : c ≤ 64#32 := hv.1
  have hv' := (inv_iff _).1 hv
  have hl := length_view ⟨tk, c⟩ hc
  simp only [add_checked] at h
  by_cases full : c ≥ 64#32
  · simp [full] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨hv, Or.inr ⟨rfl, rfl⟩⟩
  have h64 : c.toNat < 64 := by bv_omega
  -- accepted: the ticket at the end, and it is above everything in line
  have accept : (∀ x ∈ view ⟨tk, c⟩, x < t) → o' = ⟨tk.set c.toNat t h64, c + 1#32⟩ → r = 1#8 →
      Inv o' ∧ ((r = 1#8 ∧ view o' = view ⟨tk, c⟩ ++ [t]) ∨ (r = 0#8 ∧ o' = ⟨tk, c⟩)) := by
    intro above ho hr; subst ho hr
    refine ⟨(inv_iff _).2 ⟨by bv_omega, ?_⟩, Or.inl ⟨rfl, view_add tk c t h64⟩⟩
    rw [view_add tk c t h64, List.pairwise_append]
    exact ⟨hv'.2, by simp, fun x hx y hy => by simp at hy; subst hy; exact above x hx⟩
  by_cases z : c > 0#32
  · have hi : (c - 1#32).toNat < 64 := by bv_omega
    have hg := Prooc.get_of_lt tk hi
    simp only [hg] at h
    simp [full, z, Prooc.set_of_lt _ _ h64] at h
    have e : (4294967295 + c.toNat) % 4294967296 = (c - 1#32).toNat := by bv_omega
    split at h
    · simp at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨hv, Or.inr ⟨rfl, rfl⟩⟩
    · rename_i low
      simp only [e] at low
      simp at h
      refine accept ?_ h.1.symm h.2.symm
      apply lt_of_last _ hv'.2 (by bv_omega)
      have : (view ⟨tk, c⟩).length - 1 = (c - 1#32).toNat := by bv_omega
      simp only [this, getElem_view]; bv_omega
  · simp [full, z, Prooc.set_of_lt _ _ h64] at h
    refine accept ?_ h.1.symm h.2.symm
    intro x hx; have := List.length_pos_of_mem hx; bv_omega

/-- THE LOOP of serve, by induction on the rounds left: from place `i` on, each ticket is moved
down one place, and those before `i` are left as they were. -/
theorem shift (fuel left : Nat) (first : BitVec 32) : ∀ (me : Line) (i : BitVec 32), me.count ≤ 64#32 →
    1 ≤ i.toNat → i.toNat ≤ me.count.toNat → me.count.toNat - i.toNat < left →
    ∃ me', serve_checked.loop1 fuel left me first i = some (.done (me', me.count)) ∧ me'.count = me.count ∧
      ∀ k (h : k + 1 < 64), k + 1 < me.count.toNat →
        me'.ticket[k] = if k + 1 < i.toNat then me.ticket[k] else me.ticket[k + 1] := by
  induction left with
  | zero => intros; omega
  | succ left ih =>
    intro me i hc h1 hi hl
    by_cases e : i = me.count
    · subst e
      refine ⟨me, ?_, rfl, fun k h hk => by simp [hk]⟩
      simp [serve_checked.loop1, serve_checked.round1]
    · have hlt : i.toNat < me.count.toNat := by bv_omega
      have h64 : i.toNat < 64 := by bv_omega
      have hm : (i - 1#32).toNat < 64 := by bv_omega
      let me1 : Line := { me with ticket := me.ticket.set (i - 1#32).toNat me.ticket[i.toNat] hm }
      have e1 : me1.count = me.count := rfl
      obtain ⟨me', hloop, hcnt, hel⟩ := ih me1 (i + 1#32) (by rw [e1]; exact hc) (by bv_omega)
        (by rw [e1]; bv_omega) (by rw [e1]; bv_omega)
      rw [e1] at hloop hcnt hel
      refine ⟨me', ?_, hcnt, ?_⟩
      · have hr : serve_checked.round1 fuel me first i = some (.next (me1, i + 1#32)) := by
          simp only [serve_checked.round1, Prooc.get_of_lt _ h64, Prooc.set_of_lt _ _ hm]
          simp [show i < me.count by bv_omega, me1]
        simp only [serve_checked.loop1, hr, Option.bind_eq_bind, Option.bind_some]; exact hloop
      · intro k h hk
        rw [hel k h hk]
        have hi1 : (i + 1#32).toNat = i.toNat + 1 := by bv_omega
        have hm1 : (i - 1#32).toNat = i.toNat - 1 := by bv_omega
        simp only [me1, hi1, hm1, Vector.getElem_set]
        by_cases a : k + 1 < i.toNat
        · simp [a, show k + 1 < i.toNat + 1 by omega, show i.toNat - 1 ≠ k by omega]
        · by_cases b : k + 1 = i.toNat
          · simp [a, show k + 1 < i.toNat + 1 by omega, show i.toNat - 1 = k by omega]; congr 1; omega
          · simp [a, show ¬ k + 1 < i.toNat + 1 by omega, show i.toNat - 1 ≠ k + 1 by omega]

/-- Serving: the first in line is given, and the rest are the line. -/
theorem serve (o : Line) (x : BitVec 32) (rest : List (BitVec 32)) : Inv o → view o = x :: rest →
    ∃ fuel o', serve_checked fuel o = some (o', x) ∧ Inv o' ∧ view o' = rest := by
  intro hv hx
  have hc : o.count ≤ 64#32 := hv.1
  have hv' := (inv_iff o).1 hv
  have hl := length_view o hc
  have hlen : (view o).length = rest.length + 1 := by rw [hx]; simp
  have hpos : 0 < o.count.toNat := by omega
  obtain ⟨me', hloop, hcnt, hel⟩ := shift 64 64 o.ticket[0] o 1#32 hc (by simp) (by bv_omega) (by bv_omega)
  have hx0 : o.ticket[0] = x := by
    have := getElem_view o 0 (by omega); simp only [hx] at this; simpa using this.symm
  rw [hx0] at hloop
  refine ⟨64, { me' with count := o.count - 1#32 }, ?_, ?_⟩
  · simp only [serve_checked, Prooc.get_of_lt _ (show 0 < 64 by omega), hx0]
    simp [show o.count ≠ 0#32 by bv_omega, hloop, hcnt]
  have hview : view { me' with count := o.count - 1#32 } = rest := by
    apply List.ext_getElem
    · simp [view]; bv_omega
    · intro k h1 h2
      have hk : k + 1 < o.count.toNat := by simp [view] at h1; bv_omega
      simp only [view, List.getElem_take, Vector.getElem_toList]
      rw [hel k (by bv_omega) hk]
      simp only [show ¬ k + 1 < (1#32).toNat by simp]
      have := getElem_view o (k + 1) (by omega)
      simp only [hx, List.getElem_cons_succ] at this
      exact this.symm
  refine ⟨(inv_iff _).2 ⟨by simp; bv_omega, ?_⟩, hview⟩
  rw [hview]; have p := hv'.2; rw [hx] at p; exact (List.pairwise_cons.1 p).2

end Laws
end Line

/-! A user, from the laws alone: the ticket served is less than every ticket left. -/
theorem Line.served_first_is_least (o : Line) (x : BitVec 32) (rest : List (BitVec 32))
    (hv : Line.Inv o) (hx : Line.view o = x :: rest) :
    ∃ fuel o', Line.serve_checked fuel o = some (o', x) ∧ ∀ y ∈ Line.view o', x < y := by
  obtain ⟨fuel, o', hs, -, hview⟩ := Line.Laws.serve o x rest hv hx
  have p := Line.Laws.sorted o hv
  rw [hx] at p
  exact ⟨fuel, o', hs, by rw [hview]; exact (List.pairwise_cons.1 p).1⟩

#print axioms Line.served_first_is_least
#print axioms Line.Laws.add
