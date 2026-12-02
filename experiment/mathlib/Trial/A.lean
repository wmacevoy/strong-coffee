import Spike.OrdersModel
set_option maxHeartbeats 400000
namespace Orders

/-- T1, the sorted law: of any two places in line, the earlier holds the smaller ticket. -/
theorem t1_sorted (o : Orders) (i j a b n : BitVec 32) : Inv o → Orders.size_checked o = some (o, n) →
    Orders.at_checked o i = some (o, a) → Orders.at_checked o j = some (o, b) → i < j → j < n → a < b := by
  intro hI hs ha hb hij hjn
  have hs0 : some (o, o.count) = some (o, n) := hs
  have hn : o.count = n := (Prod.mk.inj (Option.some.inj hs0)).2
  subst hn
  unfold Orders.Inv at hI
  have ni : ¬ (i ≥ o.count) := by bv_omega
  have nj : ¬ (j ≥ o.count) := by bv_omega
  have pi : i.toNat < 8 := by bv_omega
  have pj : j.toNat < 8 := by bv_omega
  have hpq : i.toNat < j.toNat := by bv_omega
  have hqc : j.toNat < o.count.toNat := by bv_omega
  simp [Orders.at_checked, ni, nj] at ha hb
  have ha' : Prooc.get o.ticket i.toNat = some a := by
    rw [Prooc.get_of_lt _ pi] at ha ⊢; simpa using ha
  have hb' : Prooc.get o.ticket j.toNat = some b := by
    rw [Prooc.get_of_lt _ pj] at hb ⊢; simpa using hb
  have ha2 : o.ticket[i.toNat] = a := Option.some.inj ((Prooc.get_of_lt o.ticket pi).symm.trans ha')
  have hb2 : o.ticket[j.toNat] = b := Option.some.inj ((Prooc.get_of_lt o.ticket pj).symm.trans hb')
  subst ha2 hb2
  clear ha hb ha' hb' hs hs0 ni nj
  generalize i.toNat = p at *
  generalize j.toNat = q at *
  have hp8 : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 := by omega
  have hq8 : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 6 ∨ q = 7 := by omega
  rcases hp8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hq8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> bv_omega

/-- T2: adding a ticket keeps the invariant. -/
theorem t2_add_inv (me : Orders) (t : BitVec 32) (me' : Orders) (r : BitVec 8) :
    Orders.Inv me → Orders.add_checked me t = some (me', r) → Orders.Inv me' := by
  intro hI h
  unfold Orders.Inv at hI
  unfold Orders.add_checked at h
  simp only at h
  by_cases hc : me.count ≥ 8#32
  · simp [hc] at h
    obtain ⟨rfl, -⟩ := h
    unfold Orders.Inv
    exact hI
  · have hc8 : me.count ≤ 8#32 := hI.1.1.1.1.1.1.1
    have hlt : me.count.toNat < 8 := by bv_omega
    rw [if_neg hc] at h
    by_cases hz : me.count > 0
    · have hz' : 0#32 < me.count := hz
      obtain ⟨k, hk⟩ : ∃ k, k = (me.count - 1#32).toNat := ⟨_, rfl⟩
      have hkb : k < 8 := by bv_omega
      rw [← hk] at h
      have hget : Prooc.get me.ticket k = some (me.ticket[k]'hkb) := Prooc.get_of_lt _ hkb
      have hset : Prooc.set me.ticket me.count.toNat t = some (me.ticket.set me.count.toNat t hlt) := Prooc.set_of_lt _ _ hlt
      simp [hz', hget, hset] at h
      split at h
      · obtain ⟨rfl, -⟩ := h
        exact hI
      · rename_i hle
        try simp only [decide_eq_true_eq] at hle
        have hlt2 : me.ticket[k]'hkb < t := by bv_omega
        have hprev : ∀ j (hj : j < 8), me.count.toNat ≠ j + 1 ∨ me.ticket[j] < t := by
          intro j hj
          by_cases hcj : me.count.toNat = j + 1
          · right
            have e : j = k := by bv_omega
            subst e
            exact hlt2
          · left
            exact hcj
        have p0 := hprev 0 (by decide)
        have p1 := hprev 1 (by decide)
        have p2 := hprev 2 (by decide)
        have p3 := hprev 3 (by decide)
        have p4 := hprev 4 (by decide)
        have p5 := hprev 5 (by decide)
        have p6 := hprev 6 (by decide)
        obtain ⟨⟨⟨⟨⟨⟨⟨hA, hB0⟩, hB1⟩, hB2⟩, hB3⟩, hB4⟩, hB5⟩, hB6⟩ := hI
        obtain ⟨rfl, -⟩ := h
        unfold Orders.Inv
        dsimp only
        refine ⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
        · clear hB0 hB1 hB2 hB3 hB4 hB5 hB6 p0 p1 p2 p3 p4 p5 p6
          bv_omega
        · clear hB1 hB2 hB3 hB4 hB5 hB6 p1 p2 p3 p4 p5 p6
          try simp only [Vector.getElem_set]
          repeat' split
          all_goals bv_omega
        · clear hB0 hB2 hB3 hB4 hB5 hB6 p0 p2 p3 p4 p5 p6
          try simp only [Vector.getElem_set]
          repeat' split
          all_goals bv_omega
        · clear hB0 hB1 hB3 hB4 hB5 hB6 p0 p1 p3 p4 p5 p6
          try simp only [Vector.getElem_set]
          repeat' split
          all_goals bv_omega
        · clear hB0 hB1 hB2 hB4 hB5 hB6 p0 p1 p2 p4 p5 p6
          try simp only [Vector.getElem_set]
          repeat' split
          all_goals bv_omega
        · clear hB0 hB1 hB2 hB3 hB5 hB6 p0 p1 p2 p3 p5 p6
          try simp only [Vector.getElem_set]
          repeat' split
          all_goals bv_omega
        · clear hB0 hB1 hB2 hB3 hB4 hB6 p0 p1 p2 p3 p4 p6
          try simp only [Vector.getElem_set]
          repeat' split
          all_goals bv_omega
        · clear hB0 hB1 hB2 hB3 hB4 hB5 p0 p1 p2 p3 p4 p5
          try simp only [Vector.getElem_set]
          repeat' split
          all_goals bv_omega
    · have hz0 : ¬ (0#32 < me.count) := hz
      simp [hz0, Prooc.set_of_lt _ _ hlt] at h
      obtain ⟨rfl, -⟩ := h
      unfold Orders.Inv
      dsimp only
      clear hI
      refine ⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
      all_goals (try simp only [Vector.getElem_set])
      all_goals (repeat' split)
      all_goals bv_omega

/-- T3: serving the first in line ends, with enough fuel, and keeps the invariant. -/
theorem t3_serve_ends (me : Orders) : Orders.Inv me →
    ∃ (fuel : Nat) (me' : Orders) (r : BitVec 32), Orders.serve_checked fuel me = some (me', r) ∧ Orders.Inv me' := by
  intro hI
  have hI' := hI
  unfold Orders.Inv at hI'
  obtain ⟨⟨⟨⟨⟨⟨⟨hc8, hB0⟩, hB1⟩, hB2⟩, hB3⟩, hB4⟩, hB5⟩, hB6⟩ := hI'
  have loop : ∀ (left : Nat) (m : Orders) (first i : BitVec 32), m.count = me.count →
      1#32 ≤ i → i ≤ me.count → me.count.toNat + 1 - i.toNat ≤ left →
      (∀ k (hk : k < 8) (j : Nat) (hj : j < 8), j = k + 1 → k + 1 < i.toNat → m.ticket[k] = me.ticket[j]) →
      (∀ k (hk : k < 8), i.toNat ≤ k + 1 → m.ticket[k] = me.ticket[k]) →
      ∃ m' : Orders, Orders.serve_checked.loop1 8 left m first i = some (Prooc.Step.done (m', me.count)) ∧
        m'.count = me.count ∧
        (∀ k (hk : k < 8) (j : Nat) (hj : j < 8), j = k + 1 → k + 1 < me.count.toNat → m'.ticket[k] = me.ticket[j]) ∧
        (∀ k (hk : k < 8), me.count.toNat ≤ k + 1 → m'.ticket[k] = me.ticket[k]) := by
    intro left
    induction left with
    | zero =>
      intro m first i _ hi1 hic hfuel _ _
      exfalso
      bv_omega
    | succ left ih =>
      intro m first i hmc hi1 hic hfuel hP1 hP2
      by_cases hlt : i < me.count
      · have hi8 : i.toNat < 8 := by bv_omega
        have hj8 : (i.toNat - 1) < 8 := by bv_omega
        have hlt' : i < m.count := by rw [hmc]; exact hlt
        have hget : Prooc.get m.ticket i.toNat = some (m.ticket[i.toNat]'hi8) := Prooc.get_of_lt _ hi8
        have hset : Prooc.set m.ticket (i.toNat - 1) (m.ticket[i.toNat]'hi8) = some (m.ticket.set (i.toNat - 1) (m.ticket[i.toNat]'hi8) hj8) := Prooc.set_of_lt _ _ hj8
        have hr : Orders.serve_checked.round1 8 m first i = some (Prooc.Step.next ({ m with ticket := m.ticket.set (i.toNat - 1) (m.ticket[i.toNat]'hi8) hj8 }, i + 1#32)) := by
          have hjj : (i - 1#32).toNat = i.toNat - 1 := by bv_omega
          unfold Orders.serve_checked.round1
          dsimp only
          rw [hjj]
          simp [hlt', hget, hset]
        have hstep : Orders.serve_checked.loop1 8 (left + 1) m first i = Orders.serve_checked.loop1 8 left { m with ticket := m.ticket.set (i.toNat - 1) (m.ticket[i.toNat]'hi8) hj8 } first (i + 1#32) := by
          simp [Orders.serve_checked.loop1, hr]
        have hmc' : ({ m with ticket := m.ticket.set (i.toNat - 1) (m.ticket[i.toNat]'hi8) hj8 } : Orders).count = me.count := hmc
        have hP1' : ∀ k (hk : k < 8) (j : Nat) (hj : j < 8), j = k + 1 → k + 1 < (i + 1#32).toNat → ({ m with ticket := m.ticket.set (i.toNat - 1) (m.ticket[i.toNat]'hi8) hj8 } : Orders).ticket[k] = me.ticket[j] := by
          intro k hk j hj hjk hk2
          simp only [Vector.getElem_set]
          split
          · have e : j = i.toNat := by bv_omega
            subst e
            exact hP2 i.toNat hi8 (by omega)
          · exact hP1 k hk j hj hjk (by bv_omega)
        have hP2' : ∀ k (hk : k < 8), (i + 1#32).toNat ≤ k + 1 → ({ m with ticket := m.ticket.set (i.toNat - 1) (m.ticket[i.toNat]'hi8) hj8 } : Orders).ticket[k] = me.ticket[k] := by
          intro k hk hk2
          simp only [Vector.getElem_set]
          split
          · exfalso
            bv_omega
          · exact hP2 k hk (by bv_omega)
        obtain ⟨m', hm', hc', hA', hB'⟩ := ih { m with ticket := m.ticket.set (i.toNat - 1) (m.ticket[i.toNat]'hi8) hj8 } first (i + 1#32) hmc' (by bv_omega) (by bv_omega) (by bv_omega) hP1' hP2'
        exact ⟨m', by rw [hstep]; exact hm', hc', hA', hB'⟩
      · have hie : i = me.count := by bv_omega
        have hnlt : ¬ (i < m.count) := by rw [hmc]; exact hlt
        refine ⟨m, ?_, hmc, ?_, ?_⟩
        · have hr : Orders.serve_checked.round1 8 m first i = some (Prooc.Step.done (m, i)) := by
            simp [Orders.serve_checked.round1, hnlt]
          simp [Orders.serve_checked.loop1, hr]
          all_goals simp [hie]
        · intro k hk j hj hjk hk2
          exact hP1 k hk j hj hjk (by rw [hie]; exact hk2)
        · intro k hk hk2
          exact hP2 k hk (by rw [hie]; exact hk2)
  by_cases hz : me.count = 0#32
  · refine ⟨8, me, 0#32, ?_, hI⟩
    unfold Orders.serve_checked
    simp [hz]
  · have hfirst : Prooc.get me.ticket 0 = some (me.ticket[0]'(by decide)) := Prooc.get_of_lt _ (by decide)
    obtain ⟨m', hm', hc', hA', hB'⟩ := loop 8 me (me.ticket[0]'(by decide)) 1#32 rfl (by bv_omega) (by bv_omega) (by bv_omega)
      (by intro k hk j hj hjk h; exfalso; bv_omega) (fun _ _ _ => rfl)
    refine ⟨8, { m' with count := m'.count - 1#32 }, (me.ticket[0]'(by decide)), ?_, ?_⟩
    · unfold Orders.serve_checked
      simp [hz, hfirst, hm', hc']
    · unfold Orders.Inv
      dsimp only
      rw [hc']
      refine ⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
      · bv_omega
      · by_cases h1 : me.count.toNat ≤ 2
        · bv_omega
        · have e1 := hA' 0 (by decide) 1 (by decide) rfl (by bv_omega)
          have e2 := hA' 1 (by decide) 2 (by decide) rfl (by bv_omega)
          bv_omega
      · by_cases h1 : me.count.toNat ≤ 3
        · bv_omega
        · have e1 := hA' 1 (by decide) 2 (by decide) rfl (by bv_omega)
          have e2 := hA' 2 (by decide) 3 (by decide) rfl (by bv_omega)
          bv_omega
      · by_cases h1 : me.count.toNat ≤ 4
        · bv_omega
        · have e1 := hA' 2 (by decide) 3 (by decide) rfl (by bv_omega)
          have e2 := hA' 3 (by decide) 4 (by decide) rfl (by bv_omega)
          bv_omega
      · by_cases h1 : me.count.toNat ≤ 5
        · bv_omega
        · have e1 := hA' 3 (by decide) 4 (by decide) rfl (by bv_omega)
          have e2 := hA' 4 (by decide) 5 (by decide) rfl (by bv_omega)
          bv_omega
      · by_cases h1 : me.count.toNat ≤ 6
        · bv_omega
        · have e1 := hA' 4 (by decide) 5 (by decide) rfl (by bv_omega)
          have e2 := hA' 5 (by decide) 6 (by decide) rfl (by bv_omega)
          bv_omega
      · by_cases h1 : me.count.toNat ≤ 7
        · bv_omega
        · have e1 := hA' 5 (by decide) 6 (by decide) rfl (by bv_omega)
          have e2 := hA' 6 (by decide) 7 (by decide) rfl (by bv_omega)
          bv_omega
      · bv_omega

end Orders
