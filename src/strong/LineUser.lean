/-! A USER of Line, from its laws alone: the ticket served is less than every ticket left in
line. tools/sealed.sh builds it with Line's bodies sealed: it sees `Line.Laws`, never the code. -/

theorem served_first_is_least (o : Line) (x : BitVec 32) (rest : List (BitVec 32))
    (hv : Line.Inv o) (hx : Line.view_ticket o = x :: rest) :
    ∃ fuel o', Line.serve_checked fuel o = some (o', x) ∧ ∀ y ∈ Line.view_ticket o', x < y := by
  obtain ⟨fuel, o', hs, -, hrest⟩ := Line.Laws.serve o x rest hv hx
  have p := Line.Laws.sorted o hv
  rw [hx] at p
  exact ⟨fuel, o', hs, by rw [hrest]; exact (List.pairwise_cons.1 p).1⟩

/-! And a user cannot reach inside: Lean refuses to unfold a sealed method. -/
example (o : Line) : Line.serve_checked 64 o = Line.serve_checked 64 o := by
  fail_if_success simp only [Line.serve_checked]
  rfl
