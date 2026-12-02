/-! A USER of Orders, from its laws alone: the ticket served is less than every ticket left in
line. Built by experiment/build.sh with Orders' bodies sealed. -/

theorem served_first_is_least (o : Orders) (n : BitVec 32) (hv : Orders.Inv o)
    (hn : Orders.size_checked o = some (o, n)) (hp : 0#32 < n) :
    ∃ fuel o' r, Orders.serve_checked fuel o = some (o', r) ∧
      ∀ i a, i < n - 1#32 → Orders.at_checked o' i = some (o', a) → r < a := by
  obtain ⟨fuel, o', r, hs, -, h0, -, hmove⟩ := Orders.Laws.serve o n hv hn hp
  refine ⟨fuel, o', r, hs, ?_⟩
  intro i a hi ha
  obtain ⟨b, hb⟩ := Orders.Laws.at_ o (i + 1#32) hv
  have := hmove i b hi hb
  rw [this] at ha; cases ha
  exact Orders.Laws.sorted o 0#32 (i + 1#32) r a n hv hn h0 hb (by bv_omega) (by bv_omega)

/-! And a user cannot reach inside: Lean refuses to unfold a sealed method. -/
example (o : Orders) : Orders.serve_checked 8 o = Orders.serve_checked 8 o := by
  fail_if_success simp only [Orders.serve_checked]
  rfl
