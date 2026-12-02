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

theorem round_step (fuel : Nat) (m : Line) (first i : BitVec 32) (hi1 : 1 ≤ i.toNat) (hi : i < m.count)
    (hc : m.count ≤ 64#32) :
    serve_checked.round1 fuel m first i = some (.next ({ m with ticket := m.ticket.set (i - 1#32).toNat (m.ticket[i.toNat]'(by bv_omega)) (by bv_omega) }, i + 1#32)) := by
  have hi64 : i.toNat < 64 := by bv_omega
  have hj : (i - 1#32).toNat < 64 := by bv_omega
  simp only [serve_checked.round1, hi, not_true_eq_false, if_false]
  rw [Prooc.get_of_lt m.ticket hi64]
  simp only [Prooc.set_of_lt m.ticket _ hj]
  rfl

theorem accept_view (o : Line) (t : BitVec 32) (hl : o.count.toNat < 64) (hc : o.count ≤ 64#32) :
    view { ticket := o.ticket.set o.count.toNat t hl, count := o.count + 1#32 } = view o ++ [t] := by
  have hc' : o.count + 1#32 ≤ 64#32 := by bv_omega
  have hc1 : (o.count + 1#32).toNat = o.count.toNat + 1 := by bv_omega
  apply List.ext_getElem
  · rw [length_view _ hc', List.length_append, length_view o hc]
    simp only [List.length_singleton]
    exact hc1
  · intro k h1 h2
    rw [length_view _ hc'] at h1
    have h1' : k < o.count.toNat + 1 := by rw [← hc1]; exact h1
    rcases Nat.lt_or_ge k o.count.toNat with hk | hk
    · have hkl : k < (view o).length := by rw [length_view o hc]; exact hk
      rw [List.getElem_append_left hkl, getElem_view]
      simp [Vector.getElem_set, show o.count.toNat ≠ k by omega]
      exact (getElem_view o k hkl).symm
    · have heq : k = o.count.toNat := by omega
      rw [getElem_view]
      have hlen := length_view o hc
      simp [Vector.getElem_set, heq, List.getElem_append_right, hlen]

theorem accept_inv (o : Line) (t : BitVec 32) (hI : Inv o) (hl : o.count.toNat < 64)
    (hlast : ∀ k (hk : k < 64), k + 1 = o.count.toNat → o.ticket[k] < t) :
    Inv { ticket := o.ticket.set o.count.toNat t hl, count := o.count + 1#32 } := by
  obtain ⟨hc, hs⟩ := hI
  have hc1 : (o.count + 1#32).toNat = o.count.toNat + 1 := by bv_omega
  refine ⟨by bv_omega, ?_⟩
  intro i hi hi1
  dsimp only at hi1 ⊢
  rw [hc1] at hi1
  rcases Nat.lt_or_ge (i + 1) o.count.toNat with h1 | h1
  · have hne1 : i ≠ o.count.toNat := by omega
    have hne2 : i + 1 ≠ o.count.toNat := by omega
    simp [Vector.getElem_set, hne1.symm, hne2.symm, hs i hi h1]
  · have heq : i + 1 = o.count.toNat := by omega
    have hne1 : i ≠ o.count.toNat := by omega
    have hlt := hlast i (by omega) heq
    simp [Vector.getElem_set, hne1.symm, heq, hlt]

theorem sorted (o : Line) : Inv o → (view o).Pairwise (· < ·) := fun h => ((inv_iff o).1 h).2

/-- T4: adding is refused and nothing changes, or accepted and the ticket goes at the end; either way
the line stays in order. -/
theorem t4_add (o : Line) (t : BitVec 32) (o' : Line) (r : BitVec 8) : Inv o → add_checked o t = some (o', r) →
    Inv o' ∧ ((r = 1#8 ∧ view o' = view o ++ [t]) ∨ (r = 0#8 ∧ o' = o)) := by
  intro hI h
  unfold add_checked at h
  simp only at h
  split at h
  · rename_i hge
    simp at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨hI, Or.inr ⟨rfl, rfl⟩⟩
  · rename_i hlt
    have hl : o.count.toNat < 64 := by bv_omega
    by_cases hpos : o.count > 0#32
    · have hg : (o.count - 1#32).toNat < 64 := by bv_omega
      rw [Prooc.get_of_lt o.ticket hg] at h
      simp [hpos] at h
      split at h
      · simp at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨hI, Or.inr ⟨rfl, rfl⟩⟩
      · rename_i hnt
        have hlast : ∀ k (hk : k < 64), k + 1 = o.count.toNat → o.ticket[k] < t := by
          intro k hk hk1
          have e : k = (o.count - 1#32).toNat := by bv_omega
          subst e
          simpa using hnt
        rw [Prooc.set_of_lt o.ticket t hl] at h
        simp at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨accept_inv o t hI hl hlast, Or.inl ⟨rfl, accept_view o t hl hI.1⟩⟩
    · simp [hpos] at h
      rw [Prooc.set_of_lt o.ticket t hl] at h
      simp at h
      obtain ⟨rfl, rfl⟩ := h
      have hlast : ∀ k (hk : k < 64), k + 1 = o.count.toNat → o.ticket[k] < t := by
        intro k hk hk1
        exfalso
        bv_omega
      exact ⟨accept_inv o t hI hl hlast, Or.inl ⟨rfl, accept_view o t hl hI.1⟩⟩

theorem round_done (fuel : Nat) (m : Line) (first i : BitVec 32) (hi : ¬ i < m.count) :
    serve_checked.round1 fuel m first i = some (.done (m, i)) := by
  unfold serve_checked.round1
  rw [if_pos hi]
  rfl

theorem loop_done (orig : Vector (BitVec 32) 64) (c : BitVec 32) (fuel : Nat) : ∀ (left : Nat)
    (m : Line) (first i : BitVec 32), m.count = c → 1 ≤ i.toNat → i.toNat ≤ c.toNat →
    c.toNat - i.toNat < left → c ≤ 64#32 →
    (∀ j (hj : j + 1 < 64), j + 1 < i.toNat → m.ticket[j] = orig[j + 1]) →
    (∀ j (hj : j < 64), i.toNat ≤ j + 1 → m.ticket[j] = orig[j]) →
    ∃ m', serve_checked.loop1 fuel left m first i = some (.done (m', c)) ∧ m'.count = c ∧
      ∀ j (hj : j + 1 < 64), j + 1 < c.toNat → m'.ticket[j] = orig[j + 1] := by
  intro left
  induction left with
  | zero => intro m first i _ _ _ hlt; omega
  | succ n ih =>
    intro m first i hm hi1 hic hlt hc h1 h2
    by_cases hi : i < c
    · have hlt' : i.toNat < c.toNat := by bv_omega
      have hi64 : i.toNat < 64 := by bv_omega
      have hj : (i - 1#32).toNat < 64 := by bv_omega
      have e1 : (i - 1#32).toNat = i.toNat - 1 := by bv_omega
      have hsucc : (i + 1#32).toNat = i.toNat + 1 := by bv_omega
      have hstep := round_step fuel m first i hi1 (by rw [hm]; exact hi) (by rw [hm]; exact hc)
      have hloop : serve_checked.loop1 fuel (n + 1) m first i =
          serve_checked.loop1 fuel n { m with ticket := m.ticket.set (i - 1#32).toNat (m.ticket[i.toNat]'hi64) hj } first (i + 1#32) := by
        simp only [serve_checked.loop1]
        rw [hstep]
        rfl
      have hcur := h2 i.toNat hi64 (by omega)
      obtain ⟨m', hm', hcount', hfin⟩ := ih { m with ticket := m.ticket.set (i - 1#32).toNat (m.ticket[i.toNat]'hi64) hj } first (i + 1#32)
        (by simp [hm]) (by omega) (by omega) (by omega) hc
        (by
          intro j hj' hjl
          rw [hsucc] at hjl
          by_cases hk : j + 1 = i.toNat
          · have e : j = (i - 1#32).toNat := by omega
            subst e
            simp only [Vector.getElem_set, eq_self_iff_true, ↓reduceIte, hk, hcur]
          · have hne : (i - 1#32).toNat ≠ j := by omega
            simp only [Vector.getElem_set, hne, ↓reduceIte, h1 j hj' (by omega)])
        (by
          intro j hj' hjl
          rw [hsucc] at hjl
          have hne : (i - 1#32).toNat ≠ j := by omega
          simp only [Vector.getElem_set, hne, ↓reduceIte, h2 j hj' (by omega)])
      exact ⟨m', by rw [hloop]; exact hm', hcount', hfin⟩
    · have hic' : i = c := by bv_omega
      have hcn : i.toNat = c.toNat := by rw [hic']
      have hd := round_done fuel m first i (by rw [hm]; exact hi)
      have hl : serve_checked.loop1 fuel (n + 1) m first i = some (.done (m, i)) := by
        unfold serve_checked.loop1
        rw [hd]
        rfl
      refine ⟨m, by rw [hl, hic'], hm, fun j hj hjc => h1 j hj (by omega)⟩

/-- T5: serving gives the first in line, and the rest are the line. -/
theorem t5_serve (o : Line) (x : BitVec 32) (rest : List (BitVec 32)) : Inv o → view o = x :: rest →
    ∃ fuel o', serve_checked fuel o = some (o', x) ∧ Inv o' ∧ view o' = rest := by
  intro hI hv
  obtain ⟨hc, hs⟩ := hI
  have hlen := length_view o hc
  have hlen' : o.count.toNat = rest.length + 1 := by rw [← hlen, hv]; simp
  have hc64 : o.count.toNat ≤ 64 := by bv_omega
  have hne0 : ¬ o.count = 0#32 := by intro h0; rw [h0] at hlen'; simp at hlen'
  have hx : o.ticket[0] = x := by
    have h5 := getElem_view o 0 (by rw [hv]; simp)
    simp [hv] at h5
    first | exact h5.symm | exact h5
  obtain ⟨m', hm', hcount', hfin⟩ := loop_done o.ticket o.count 64 64 o (o.ticket[0]) 1#32 rfl
    (by simp) (by simp; omega) (by simp; omega) hc64
    (fun j hj hlt => by simp at hlt <;> omega)
    (fun j hj _ => rfl)
  have hser : serve_checked 64 o = some ({ m' with count := m'.count - 1#32 }, o.ticket[0]) := by
    simp [serve_checked, hne0, Prooc.get_of_lt o.ticket (show 0 < 64 by decide), hm']
  have hle : m'.count - 1#32 ≤ 64#32 := by bv_omega
  have e : (m'.count - 1#32).toNat = o.count.toNat - 1 := by bv_omega
  refine ⟨64, { m' with count := m'.count - 1#32 }, by rw [hser, hx], ⟨hle, ?_⟩, ?_⟩
  · intro i hi hi1
    dsimp only at hi1 ⊢
    rw [e] at hi1
    have h3 := hfin i (by omega) (by omega)
    have h4 := hfin (i + 1) (by omega) (by omega)
    rw [h3, h4]
    exact hs (i + 1) (by omega) (by omega)
  · apply List.ext_getElem
    · rw [length_view _ hle]
      dsimp only
      rw [e]
      omega
    · intro k h1 h2
      rw [length_view _ hle] at h1
      dsimp only at h1
      rw [e] at h1
      rw [getElem_view]
      have h5 := getElem_view o (k + 1) (by rw [hv]; simp only [List.length_cons]; omega)
      simp [hv] at h5
      rw [h5]
      have h6 := hfin k (by omega) (by omega)
      exact h6


end Laws
end Line
