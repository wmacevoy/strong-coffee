/-! The primitives: the only ways a generated model touches memory, and how a loop says what
happened. Written by hand, once. A read or a write outside an array or a view is `none`: a memory
error, which a class's safety theorems say never happens. -/
namespace Prooc

def get (v : Vector α n) (i : Nat) : Option α := v[i]?

def set (v : Vector α n) (i : Nat) (x : α) : Option (Vector α n) :=
  if h : i < n then some (v.set i x h) else none

/-- Inside the array, a read is the element. -/
theorem get_of_lt (v : Vector α n) (h : i < n) : get v i = some v[i] := by
  simp [get, h]

/-- Inside the array, a write is the array with that element changed. -/
theorem set_of_lt (v : Vector α n) (x : α) (h : i < n) : set v i x = some (v.set i x h) := by
  simp [set, h]

/-- A shift by an amount known only when it runs. In C++ a shift by the width or more is undefined,
so here it is `none`, as a read outside an array is. -/
def shl (x : BitVec w) (n : Nat) : Option (BitVec w) := if n < w then some (x <<< n) else none

def shr (x : BitVec w) (n : Nat) : Option (BitVec w) := if n < w then some (x >>> n) else none

/-- Below the width, a shift is the shift. -/
theorem shl_of_lt (x : BitVec w) (h : n < w) : shl x n = some (x <<< n) := by simp [shl, h]

theorem shr_of_lt (x : BitVec w) (h : n < w) : shr x n = some (x >>> n) := by simp [shr, h]

/-- A division by a number known only when it runs. In C++ a division by zero is undefined, so
here it is `none`. -/
def div (x y : BitVec w) : Option (BitVec w) := if y = 0 then none else some (x / y)

def mod (x y : BitVec w) : Option (BitVec w) := if y = 0 then none else some (x % y)

/-- The byte view (model/Bytes.hpp): bytes that are someone else's, read only. No object in C++ is
2^63 bytes or more, so its size fits the 64 bits `size()` gives. -/
structure Bytes where
  bytes : Array (BitVec 8)
  small : bytes.size < 2 ^ 63

namespace Bytes

def size (b : Bytes) : BitVec 64 := BitVec.ofNat 64 b.bytes.size

def read (b : Bytes) (i : Nat) : Option (BitVec 8) := b.bytes[i]?

/-- `size()` is the number of bytes: nothing is lost in 64 bits. -/
theorem size_toNat (b : Bytes) : b.size.toNat = b.bytes.size := by
  have := b.small
  simp [size]
  omega

/-- For claims: byte `i` of the view, and 0 outside it. (`read` is what the model uses: it fails outside.) -/
def byte (b : Bytes) (i : Nat) : BitVec 8 := b.bytes.getD i 0

/-- Inside the view, a read is the byte. -/
theorem read_of_lt (b : Bytes) (h : i < b.bytes.size) : b.read i = some (b.byte i) := by
  simp [Bytes.read, Bytes.byte, h]

/-- For the comparison with the C++ only: a view of the bytes a line of hex names. -/
def ofHex (s : String) : Bytes :=
  let digit (c : Char) : Nat :=
    if c.isDigit then c.toNat - '0'.toNat else if 'a' ≤ c ∧ c ≤ 'f' then c.toNat - 'a'.toNat + 10 else 0
  let rec pairs : List Char → List (BitVec 8)
    | a :: b :: rest => BitVec.ofNat 8 (digit a * 16 + digit b) :: pairs rest
    | _ => []
  let a := (pairs s.toList).toArray
  if h : a.size < 2 ^ 63 then ⟨a, h⟩ else ⟨#[], by decide⟩

end Bytes

/-- What a round of a loop says: go round again, the loop is done, or the method returns. -/
inductive Step (σ ρ : Type) where
  | next : σ → Step σ ρ
  | done : σ → Step σ ρ
  | ret : ρ → Step σ ρ

/-- For proofs about a loop: it is done (it did not run out of rounds, commit a memory error, or
return), and what it hands back satisfies `P`. -/
def DoneWith (r : Option (Step σ ρ)) (P : σ → Prop) : Prop := ∃ s, r = some (.done s) ∧ P s

@[simp] theorem doneWith_done (s : σ) (P : σ → Prop) : DoneWith (ρ := ρ) (some (.done s)) P ↔ P s := by
  simp [DoneWith]

theorem DoneWith.some (h : DoneWith r P) : ∃ s, r = some (Step.done s) ∧ P s := h

/-- For proofs: there is a result (no memory error, and the rounds were enough), and it satisfies `P`. -/
def Ok (r : Option α) (P : α → Prop) : Prop := ∃ s, r = some s ∧ P s

@[simp] theorem ok_some (s : α) (P : α → Prop) : Ok (some s) P ↔ P s := by
  simp [Ok]

theorem Ok.isSome (h : Ok r P) : r.isSome := by
  obtain ⟨s, rfl, _⟩ := h; rfl

/-- What follows a step that is known to have a result. -/
theorem ok_bind {r : Option β} {f : β → Option α} {Q : β → Prop} {P : α → Prop}
    (h : Ok r Q) (hf : ∀ s, Q s → Ok (f s) P) : Ok (r.bind f) P := by
  obtain ⟨s, rfl, hq⟩ := h
  simpa using hf s hq

/-- What follows a loop that is known to be done. -/
theorem ok_bind_done {r : Option (Step σ ρ)} {f : Step σ ρ → Option α} {Q : σ → Prop} {P : α → Prop}
    (h : DoneWith r Q) (hf : ∀ s, Q s → Ok (f (.done s)) P) : Ok (r.bind f) P := by
  obtain ⟨s, rfl, hq⟩ := h
  simpa using hf s hq

/-! A COLLECTION: an array whose first `c` elements are what it holds. Its view is that, as a list;
`Sorted r` is what the invariant's loop over neighbours says (`for ( i = 1; i < c; i++ ) if
( !( a[i - 1] < a[i] ) ) return false;`); and THE BRIDGE: for an order that is transitive, the
neighbours in order are the whole list in order, so what is proved of a collection is said of its
view by the lemmas of `List`. -/

/-- What an array holds, its first `c` elements, in order. -/
def view (v : Vector α n) (c : Nat) : List α := v.toList.take c

/-- Each element held is in order `r` with the next held. -/
def Sorted (r : α → α → Prop) (v : Vector α n) (c : Nat) : Prop :=
  ∀ i (h : i + 1 < n), i + 1 < c → r v[i] v[i + 1]

instance {α : Type} {n : Nat} {r : α → α → Prop} [DecidableRel r] (v : Vector α n) (c : Nat) : Decidable (Sorted r v c) :=
  decidable_of_iff (∀ i : Fin n, ∀ h : i.val + 1 < n, i.val + 1 < c → r v[i] v[i.val + 1])
    ⟨fun H i h hc => H ⟨i, by omega⟩ h hc, fun H i h hc => H i.val h hc⟩

theorem length_view (v : Vector α n) (h : c ≤ n) : (view v c).length = c := by
  simp [view]; omega

theorem getElem_view (v : Vector α n) (k : Nat) (hk : k < (view v c).length) :
    (view v c)[k] = v[k]'(by simp [view] at hk; omega) := by
  simp [view]

/-- THE BRIDGE: neighbours in order, so every pair in order. -/
theorem sorted_iff {α : Type} {n c : Nat} {r : α → α → Prop} (trans : ∀ a b d, r a b → r b d → r a d) (v : Vector α n) (h : c ≤ n) :
    Sorted r v c ↔ (view v c).Pairwise r := by
  have hl := length_view v h
  constructor
  · intro H
    have key : ∀ j (hj : j < c) i (hi : i < j), r (v[i]'(by omega)) (v[j]'(by omega)) := by
      intro j
      induction j with
      | zero => intro _ i hi; omega
      | succ j ih =>
        intro hj i hi
        by_cases e : i = j
        · subst e; exact H i (by omega) hj
        · exact trans _ _ _ (ih (by omega) i (by omega)) (H j (by omega) hj)
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    rw [getElem_view, getElem_view]
    exact key j (by omega) i hij
  · intro H i hn hc
    rw [List.pairwise_iff_getElem] at H
    have := H i (i + 1) (by omega) (by omega) (by omega)
    rwa [getElem_view, getElem_view] at this

end Prooc
