import MachineOwed
import CreditProof
import PodRackProof
import WaterTankProof

/-! The proofs of what is owed of Machine, which has-a a Credit, a PodRack and a WaterTank: no
method commits a memory error, and each keeps the invariant, that the machine owes at most 10.00
at once (the credit and the change together).

Each part was proved alone. Here the machine is proved from what each part's methods do: that a
part's method commits no memory error, and keeps the part's own invariant, is had from the part's
proof; what is the machine's own is the rule that spans the credit and the change. The rack and
the tank are used only through their proofs. -/

namespace Machine
namespace Proof

/-- The invariant, as plain arithmetic: each part's own, and the credit and the change together
at most 1000 cents. -/
theorem inv_iff (me : Machine) :
    Inv me ↔ Credit.Inv me.credit ∧ PodRack.Inv me.rack ∧ WaterTank.Inv me.tank ∧
      me.change ≤ 1000#32 - me.credit.balance := by
  simp [Inv, Credit.getBalance]

/-! What each part's methods do, from the part's own proof. -/

theorem podsIn (r : PodRack) (s : BitVec 32) (h : PodRack.Inv r) :
    ∃ x, PodRack.podsIn r s = some (r, x) := by
  obtain ⟨⟨r', x⟩, e⟩ := Option.isSome_iff_exists.mp (PodRack.Proof.podsIn_safe r s h)
  have := PodRack.Proof.podsIn_same r s r' x e
  subst this; exact ⟨x, e⟩

theorem take (r : PodRack) (s : BitVec 32) (h : PodRack.Inv r) :
    ∃ r' x, PodRack.take r s = some (r', x) ∧ PodRack.Inv r' := by
  obtain ⟨⟨r', x⟩, e⟩ := Option.isSome_iff_exists.mp (PodRack.Proof.take_safe r s h)
  exact ⟨r', x, e, PodRack.Proof.take_inv r s r' x h e⟩

theorem restock (r : PodRack) (s n : BitVec 32) (h : PodRack.Inv r) :
    ∃ r' x, PodRack.restock r s n = some (r', x) ∧ PodRack.Inv r' := by
  obtain ⟨⟨r', x⟩, e⟩ := Option.isSome_iff_exists.mp (PodRack.Proof.restock_safe r s n h)
  exact ⟨r', x, e, PodRack.Proof.restock_inv r s n r' x h e⟩

theorem draw (t : WaterTank) (ml : BitVec 32) (h : WaterTank.Inv t) :
    ∃ t' x, WaterTank.draw t ml = some (t', x) ∧ WaterTank.Inv t' := by
  obtain ⟨⟨t', x⟩, e⟩ := Option.isSome_iff_exists.mp (WaterTank.Proof.draw_safe t ml h)
  exact ⟨t', x, e, WaterTank.Proof.draw_inv t ml t' x h e⟩

theorem fill (t : WaterTank) (ml : BitVec 32) (h : WaterTank.Inv t) :
    ∃ t', WaterTank.fill t ml = some (t', ()) ∧ WaterTank.Inv t' := by
  obtain ⟨⟨t', u⟩, e⟩ := Option.isSome_iff_exists.mp (WaterTank.Proof.fill_safe t ml h)
  exact ⟨t', e, WaterTank.Proof.fill_inv t ml t' u h e⟩

/-! The machine's methods. -/

theorem new_safe : Machine.new.isSome := by
  simp [Machine.new, Credit.new, PodRack.new, WaterTank.new, Prooc.set_of_lt]

theorem new_inv : ∀ (me : Machine), Machine.new = some me → Inv me := by
  intro me h
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp PodRack.Proof.new_safe
  have hri := PodRack.Proof.new_inv r hr
  simp [Machine.new, Credit.new, WaterTank.new, hr] at h
  subst h
  rw [inv_iff]
  exact ⟨by simp [Credit.Inv], hri, by simp [WaterTank.Inv], by simp⟩

theorem insert_safe : ∀ (me : Machine) (cents : BitVec 32), Inv me → (Machine.insert me cents).isSome := by
  intro me cents _
  simp only [Machine.insert, Credit.getBalance, Credit.insert]
  by_cases a : cents > 1000#32 - me.credit.balance - me.change
  · simp [a]
  by_cases b : ((cents ≠ 5#32 ∧ cents ≠ 10#32) ∧ cents ≠ 25#32) ∧ cents ≠ 100#32
  · simp [a, b]
  by_cases c : cents > 1000#32 - me.credit.balance
  · simp [a, b, c]
  simp [a, b, c]

theorem insert_inv : ∀ (me : Machine) (cents : BitVec 32) (me' : Machine) (r : BitVec 8),
    Inv me → Machine.insert me cents = some (me', r) → Inv me' := by
  intro me cents me' r hi h
  rw [inv_iff] at hi ⊢
  obtain ⟨hc, hr, ht, ho⟩ := hi
  simp only [Credit.Inv] at hc
  simp only [Machine.insert, Credit.getBalance, Credit.insert] at h
  by_cases a : cents > 1000#32 - me.credit.balance - me.change
  · simp [a] at h; obtain ⟨rfl, -⟩ := h; exact ⟨hc, hr, ht, ho⟩
  by_cases b : ((cents ≠ 5#32 ∧ cents ≠ 10#32) ∧ cents ≠ 25#32) ∧ cents ≠ 100#32
  · simp [a, b] at h; obtain ⟨rfl, -⟩ := h; exact ⟨hc, hr, ht, ho⟩
  by_cases c : cents > 1000#32 - me.credit.balance
  · simp [a, b, c] at h; obtain ⟨rfl, -⟩ := h; exact ⟨hc, hr, ht, ho⟩
  simp [a, b, c] at h
  obtain ⟨rfl, -⟩ := h
  simp only [Credit.Inv]
  exact ⟨by bv_omega, hr, ht, by bv_omega⟩

theorem buy_safe : ∀ (me : Machine) (slot : BitVec 32) (price : BitVec 32), Inv me → (Machine.buy me slot price).isSome := by
  intro me slot price hi
  rw [inv_iff] at hi
  obtain ⟨-, hr, ht, -⟩ := hi
  obtain ⟨n, hn⟩ := podsIn me.rack slot hr
  obtain ⟨r', x, hx, -⟩ := take me.rack slot hr
  obtain ⟨t', y, hy, -⟩ := draw me.tank 250#32 ht
  simp only [Machine.buy, Credit.getBalance, WaterTank.getLevel, Credit.pay, hn]
  by_cases a : me.credit.balance < price
  · simp [a]
  by_cases b : n = 0#32
  · simp [a, b]
  by_cases c : me.tank.level < 250#32
  · simp [a, b, c]
  simp [a, b, c, hx, hy]

theorem buy_inv : ∀ (me : Machine) (slot : BitVec 32) (price : BitVec 32) (me' : Machine) (r : BitVec 32),
    Inv me → Machine.buy me slot price = some (me', r) → Inv me' := by
  intro me slot price me' r hi h
  rw [inv_iff] at hi ⊢
  obtain ⟨hc, hr, ht, ho⟩ := hi
  simp only [Credit.Inv] at hc
  obtain ⟨n, hn⟩ := podsIn me.rack slot hr
  obtain ⟨r', x, hx, hr'⟩ := take me.rack slot hr
  obtain ⟨t', y, hy, ht'⟩ := draw me.tank 250#32 ht
  simp only [Machine.buy, Credit.getBalance, WaterTank.getLevel, Credit.pay, hn] at h
  by_cases a : me.credit.balance < price
  · simp [a] at h; obtain ⟨rfl, -⟩ := h; exact ⟨hc, hr, ht, ho⟩
  by_cases b : n = 0#32
  · simp [a, b] at h; obtain ⟨rfl, -⟩ := h; exact ⟨hc, hr, ht, ho⟩
  by_cases c : me.tank.level < 250#32
  · simp [a, b, c] at h; obtain ⟨rfl, -⟩ := h; exact ⟨hc, hr, ht, ho⟩
  simp [a, b, c, hx, hy] at h
  obtain ⟨rfl, -⟩ := h
  simp only [Credit.Inv]
  exact ⟨by bv_omega, hr', ht', by bv_omega⟩

theorem takeChange_safe : ∀ (me : Machine), Inv me → (Machine.takeChange me).isSome := by
  intro me _; simp [Machine.takeChange]

theorem takeChange_inv : ∀ (me : Machine) (me' : Machine) (r : BitVec 32),
    Inv me → Machine.takeChange me = some (me', r) → Inv me' := by
  intro me me' r hi h
  rw [inv_iff] at hi ⊢
  simp [Machine.takeChange] at h
  obtain ⟨rfl, -⟩ := h
  exact ⟨hi.1, hi.2.1, hi.2.2.1, by bv_omega⟩

theorem refund_safe : ∀ (me : Machine), Inv me → (Machine.refund me).isSome := by
  intro me _; simp [Machine.refund, Credit.getBalance, Credit.refund]

theorem refund_inv : ∀ (me : Machine) (me' : Machine) (r : BitVec 32),
    Inv me → Machine.refund me = some (me', r) → Inv me' := by
  intro me me' r hi h
  rw [inv_iff] at hi ⊢
  simp [Machine.refund, Credit.getBalance, Credit.refund] at h
  obtain ⟨rfl, -⟩ := h
  exact ⟨by simp [Credit.Inv], hi.2.1, hi.2.2.1, by simp⟩

theorem restock_safe : ∀ (me : Machine) (slot : BitVec 32) (pods : BitVec 32), Inv me → (Machine.restock me slot pods).isSome := by
  intro me slot pods hi
  rw [inv_iff] at hi
  obtain ⟨-, hr, -, -⟩ := hi
  obtain ⟨n, hn⟩ := podsIn me.rack slot hr
  obtain ⟨r', x, hx, hr'⟩ := restock me.rack slot pods hr
  obtain ⟨m, hm⟩ := podsIn r' slot hr'
  simp only [Machine.restock]
  by_cases a : slot ≥ 4#32
  · simp [a]
  simp [a, hn, hx, hm]
  split <;> simp

theorem restock_inv : ∀ (me : Machine) (slot : BitVec 32) (pods : BitVec 32) (me' : Machine) (r : BitVec 8),
    Inv me → Machine.restock me slot pods = some (me', r) → Inv me' := by
  intro me slot pods me' r hi h
  rw [inv_iff] at hi ⊢
  obtain ⟨hc, hr, ht, ho⟩ := hi
  obtain ⟨n, hn⟩ := podsIn me.rack slot hr
  obtain ⟨r', x, hx, hr'⟩ := restock me.rack slot pods hr
  obtain ⟨m, hm⟩ := podsIn r' slot hr'
  simp only [Machine.restock] at h
  by_cases a : slot ≥ 4#32
  · simp [a] at h; obtain ⟨rfl, -⟩ := h; exact ⟨hc, hr, ht, ho⟩
  simp [a, hn, hx, hm] at h
  split at h <;> (simp at h; obtain ⟨rfl, -⟩ := h; exact ⟨hc, hr', ht, ho⟩)

theorem fill_safe : ∀ (me : Machine) (ml : BitVec 32), Inv me → (Machine.fill me ml).isSome := by
  intro me ml hi
  rw [inv_iff] at hi
  obtain ⟨t', ht, -⟩ := fill me.tank ml hi.2.2.1
  simp [Machine.fill, ht]

theorem fill_inv : ∀ (me : Machine) (ml : BitVec 32) (me' : Machine) (r : Unit),
    Inv me → Machine.fill me ml = some (me', r) → Inv me' := by
  intro me ml me' r hi h
  rw [inv_iff] at hi ⊢
  obtain ⟨t', ht, ht'⟩ := fill me.tank ml hi.2.2.1
  simp [Machine.fill, ht] at h
  obtain ⟨rfl, -⟩ := h
  exact ⟨hi.1, hi.2.1, ht', hi.2.2.2⟩

theorem getBalance_safe : ∀ (me : Machine), Inv me → (Machine.getBalance me).isSome := by
  intro me _; simp [Machine.getBalance, Credit.getBalance]

theorem getBalance_same : ∀ (me : Machine) (me' : Machine) (r : BitVec 32), Machine.getBalance me = some (me', r) → me' = me := by
  intro me me' r h; simp [Machine.getBalance, Credit.getBalance] at h; exact h.1.symm

theorem podsIn_safe : ∀ (me : Machine) (slot : BitVec 32), Inv me → (Machine.podsIn me slot).isSome := by
  intro me slot hi
  rw [inv_iff] at hi
  obtain ⟨n, hn⟩ := podsIn me.rack slot hi.2.1
  simp [Machine.podsIn, hn]

theorem podsIn_same : ∀ (me : Machine) (slot : BitVec 32) (me' : Machine) (r : BitVec 32), Machine.podsIn me slot = some (me', r) → me' = me := by
  intro me slot me' r h
  simp only [Machine.podsIn] at h
  cases e : PodRack.podsIn me.rack slot with
  | none => simp [e] at h
  | some p => simp [e] at h; exact h.1.symm

theorem getLevel_safe : ∀ (me : Machine), Inv me → (Machine.getLevel me).isSome := by
  intro me _; simp [Machine.getLevel, WaterTank.getLevel]

theorem getLevel_same : ∀ (me : Machine) (me' : Machine) (r : BitVec 32), Machine.getLevel me = some (me', r) → me' = me := by
  intro me me' r h; simp [Machine.getLevel, WaterTank.getLevel] at h; exact h.1.symm

/-- Everything owed. -/
theorem owed : Machine.Owed :=
  { new_safe, new_inv, insert_safe, insert_inv, buy_safe, buy_inv,
    takeChange_safe, takeChange_inv, refund_safe, refund_inv,
    restock_safe, restock_inv, fill_safe, fill_inv,
    getBalance_safe, getBalance_same, podsIn_safe, podsIn_same,
    getLevel_safe, getLevel_same }

end Proof
end Machine
