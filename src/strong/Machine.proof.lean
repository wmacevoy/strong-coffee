import MachineOwed
import CreditClaims
import PodRackClaims
import WaterTankClaims

/-! The proofs of what is owed of Machine, which has a Credit, a PodRack and a WaterTank: no
method commits a memory error, and each keeps the invariant, that the machine owes at most 10.00
at once (the credit and the change together).

Each part is used through its LAWS alone (Credit.Laws, PodRack.Laws, WaterTank.Laws): what its
methods give back, over every value that keeps its invariant. Nothing here unfolds a part's method
or its invariant; experiment/build.sh builds this file with every part's body sealed, and Lean
refuses any proof that reaches inside. -/

namespace Machine
namespace Claims

theorem inv_iff (me : Machine) (b : BitVec 32) (hb : Credit.getBalance_checked me.credit = some (me.credit, b)) :
    Inv me ↔ Credit.Inv me.credit ∧ PodRack.Inv me.rack ∧ WaterTank.Inv me.tank ∧ me.change ≤ 1000#32 - b := by
  simp [Inv, hb]

theorem new_safe : Machine.new.isSome := by
  obtain ⟨c, hc, -⟩ := Credit.Laws.new
  obtain ⟨r, hr, -⟩ := PodRack.Laws.new
  obtain ⟨t, ht, -⟩ := WaterTank.Laws.new
  simp [Machine.new, hc, hr, ht]

theorem new_inv : ∀ (me : Machine), Machine.new = some me → Inv me := by
  intro me h
  obtain ⟨c, hc, hci, hcb⟩ := Credit.Laws.new
  obtain ⟨r, hr, hri, -⟩ := PodRack.Laws.new
  obtain ⟨t, ht, hti, -⟩ := WaterTank.Laws.new
  simp [Machine.new, hc, hr, ht] at h
  subst h
  rw [inv_iff _ 0#32 hcb]
  exact ⟨hci, hri, hti, by simp⟩

theorem insert_checked_safe : ∀ (me : Machine) (cents : BitVec 32), Inv me → (Machine.insert_checked me cents).isSome := by
  intro me cents hi
  obtain ⟨b, hb⟩ := Credit.Laws.balance me.credit
  rw [inv_iff me b hb] at hi
  obtain ⟨c', x, hx, -, hb'⟩ := Credit.Laws.insert me.credit cents b hi.1 hb
  simp only [Machine.insert_checked, hb]
  by_cases a : cents > 1000#32 - b - me.change
  · simp [a]
  · simp [a, hx, hb']

theorem insert_checked_inv : ∀ (me : Machine) (cents : BitVec 32) (me' : Machine) (r : BitVec 8),
    Inv me → Machine.insert_checked me cents = some (me', r) → Inv me' := by
  intro me cents me' r hi h
  obtain ⟨b, hb⟩ := Credit.Laws.balance me.credit
  have hi0 := hi
  rw [inv_iff me b hb] at hi
  obtain ⟨hc, hr, ht, ho⟩ := hi
  have hle := Credit.Laws.balance_le me.credit b hc hb
  obtain ⟨c', x, hx, hc', hb'⟩ := Credit.Laws.insert me.credit cents b hc hb
  simp only [Machine.insert_checked, hb] at h
  by_cases a : cents > 1000#32 - b - me.change
  · simp [a] at h; obtain ⟨rfl, -⟩ := h; exact hi0
  · simp [a, hx, hb'] at h
    obtain ⟨rfl, -⟩ := h
    rw [inv_iff _ _ hb']
    refine ⟨hc', hr, ht, ?_⟩
    split <;> bv_omega

theorem buy_checked_safe : ∀ (me : Machine) (slot : BitVec 32) (price : BitVec 32), Inv me → (Machine.buy_checked me slot price).isSome := by
  intro me slot price hi
  obtain ⟨b, hb⟩ := Credit.Laws.balance me.credit
  rw [inv_iff me b hb] at hi
  obtain ⟨hc, hr, ht, -⟩ := hi
  obtain ⟨n, hn⟩ := PodRack.Laws.pods me.rack slot
  obtain ⟨l, hl⟩ := WaterTank.Laws.level me.tank
  obtain ⟨r', x, hx, -⟩ := PodRack.Laws.take me.rack slot hr
  obtain ⟨t', y, hy, -⟩ := WaterTank.Laws.draw me.tank 250#32 l ht hl
  obtain ⟨c', z, hz, -⟩ := Credit.Laws.pay me.credit price b hc hb
  simp only [Machine.buy_checked, hb, hn, hl]
  by_cases a : b < price
  · simp [a]
  by_cases d : n = 0#32
  · simp [a, d]
  by_cases e : l < 250#32
  · simp [a, d, e]
  simp [a, d, e, hx, hy, hz]

theorem buy_checked_inv : ∀ (me : Machine) (slot : BitVec 32) (price : BitVec 32) (me' : Machine) (r : BitVec 32),
    Inv me → Machine.buy_checked me slot price = some (me', r) → Inv me' := by
  intro me slot price me' r hi h
  obtain ⟨b, hb⟩ := Credit.Laws.balance me.credit
  have hi0 := hi
  rw [inv_iff me b hb] at hi
  obtain ⟨hc, hr, ht, ho⟩ := hi
  have hle := Credit.Laws.balance_le me.credit b hc hb
  obtain ⟨n, hn⟩ := PodRack.Laws.pods me.rack slot
  obtain ⟨l, hl⟩ := WaterTank.Laws.level me.tank
  obtain ⟨r', x, hx, hr', -⟩ := PodRack.Laws.take me.rack slot hr
  obtain ⟨t', y, hy, ht', -⟩ := WaterTank.Laws.draw me.tank 250#32 l ht hl
  obtain ⟨c', z, hz, hc', hb'⟩ := Credit.Laws.pay me.credit price b hc hb
  simp only [Machine.buy_checked, hb, hn, hl] at h
  by_cases a : b < price
  · simp [a] at h; obtain ⟨rfl, -⟩ := h; exact hi0
  by_cases d : n = 0#32
  · simp [a, d] at h; obtain ⟨rfl, -⟩ := h; exact hi0
  by_cases e : l < 250#32
  · simp [a, d, e] at h; obtain ⟨rfl, -⟩ := h; exact hi0
  simp [a, d, e, hx, hy, hz] at h
  obtain ⟨rfl, -⟩ := h
  have hp : price ≤ b := by bv_omega
  rw [inv_iff _ 0#32 (by simpa [hp] using hb')]
  exact ⟨hc', hr', ht', by bv_omega⟩

theorem takeChange_checked_safe : ∀ (me : Machine), Inv me → (Machine.takeChange_checked me).isSome := by
  intro me _; simp [Machine.takeChange_checked]

theorem takeChange_checked_inv : ∀ (me : Machine) (me' : Machine) (r : BitVec 32),
    Inv me → Machine.takeChange_checked me = some (me', r) → Inv me' := by
  intro me me' r hi h
  obtain ⟨b, hb⟩ := Credit.Laws.balance me.credit
  simp [Machine.takeChange_checked] at h
  obtain ⟨rfl, -⟩ := h
  rw [inv_iff me b hb] at hi
  exact (inv_iff ⟨me.credit, me.rack, me.tank, 0#32⟩ b hb).mpr ⟨hi.1, hi.2.1, hi.2.2.1, by bv_omega⟩

theorem refund_checked_safe : ∀ (me : Machine), Inv me → (Machine.refund_checked me).isSome := by
  intro me hi
  obtain ⟨b, hb⟩ := Credit.Laws.balance me.credit
  rw [inv_iff me b hb] at hi
  obtain ⟨c', x, hx, -⟩ := Credit.Laws.refund me.credit hi.1
  simp [Machine.refund_checked, hb, hx]

theorem refund_checked_inv : ∀ (me : Machine) (me' : Machine) (r : BitVec 32),
    Inv me → Machine.refund_checked me = some (me', r) → Inv me' := by
  intro me me' r hi h
  obtain ⟨b, hb⟩ := Credit.Laws.balance me.credit
  rw [inv_iff me b hb] at hi
  obtain ⟨c', x, hx, hc', hb'⟩ := Credit.Laws.refund me.credit hi.1
  simp [Machine.refund_checked, hb, hx] at h
  obtain ⟨rfl, -⟩ := h
  rw [inv_iff _ 0#32 hb']
  exact ⟨hc', hi.2.1, hi.2.2.1, by simp⟩

theorem restock_checked_safe : ∀ (me : Machine) (slot : BitVec 32) (pods : BitVec 32), Inv me → (Machine.restock_checked me slot pods).isSome := by
  intro me slot pods hi
  obtain ⟨b, hb⟩ := Credit.Laws.balance me.credit
  rw [inv_iff me b hb] at hi
  obtain ⟨n, hn⟩ := PodRack.Laws.pods me.rack slot
  obtain ⟨r', x, hx, -⟩ := PodRack.Laws.restock me.rack slot pods hi.2.1
  obtain ⟨m, hm⟩ := PodRack.Laws.pods r' slot
  simp only [Machine.restock_checked]
  by_cases a : slot ≥ 4#32
  · simp [a]
  simp [a, hn, hx, hm]
  split <;> simp

theorem restock_checked_inv : ∀ (me : Machine) (slot : BitVec 32) (pods : BitVec 32) (me' : Machine) (r : BitVec 8),
    Inv me → Machine.restock_checked me slot pods = some (me', r) → Inv me' := by
  intro me slot pods me' r hi h
  obtain ⟨b, hb⟩ := Credit.Laws.balance me.credit
  have hi0 := hi
  rw [inv_iff me b hb] at hi
  obtain ⟨hc, hr, ht, ho⟩ := hi
  obtain ⟨n, hn⟩ := PodRack.Laws.pods me.rack slot
  obtain ⟨r', x, hx, hr'⟩ := PodRack.Laws.restock me.rack slot pods hr
  obtain ⟨m, hm⟩ := PodRack.Laws.pods r' slot
  simp only [Machine.restock_checked] at h
  by_cases a : slot ≥ 4#32
  · simp [a] at h; obtain ⟨rfl, -⟩ := h; exact hi0
  simp [a, hn, hx, hm] at h
  rw [inv_iff me b hb] at hi0
  split at h <;> (simp at h; obtain ⟨rfl, -⟩ := h; exact (inv_iff ⟨me.credit, r', me.tank, me.change⟩ b hb).mpr ⟨hc, hr', ht, ho⟩)

theorem fill_checked_safe : ∀ (me : Machine) (ml : BitVec 32), Inv me → (Machine.fill_checked me ml).isSome := by
  intro me ml hi
  obtain ⟨b, hb⟩ := Credit.Laws.balance me.credit
  rw [inv_iff me b hb] at hi
  obtain ⟨t', ht, -⟩ := WaterTank.Laws.fill me.tank ml hi.2.2.1
  simp [Machine.fill_checked, ht]

theorem fill_checked_inv : ∀ (me : Machine) (ml : BitVec 32) (me' : Machine) (r : Unit),
    Inv me → Machine.fill_checked me ml = some (me', r) → Inv me' := by
  intro me ml me' r hi h
  obtain ⟨b, hb⟩ := Credit.Laws.balance me.credit
  rw [inv_iff me b hb] at hi
  obtain ⟨t', ht, ht'⟩ := WaterTank.Laws.fill me.tank ml hi.2.2.1
  simp [Machine.fill_checked, ht] at h
  obtain ⟨rfl, -⟩ := h
  exact (inv_iff ⟨me.credit, me.rack, t', me.change⟩ b hb).mpr ⟨hi.1, hi.2.1, ht', hi.2.2.2⟩

theorem getBalance_checked_safe : ∀ (me : Machine), Inv me → (Machine.getBalance_checked me).isSome := by
  intro me _
  obtain ⟨b, hb⟩ := Credit.Laws.balance me.credit
  simp [Machine.getBalance_checked, hb]

theorem getBalance_checked_same : ∀ (me : Machine) (me' : Machine) (r : BitVec 32), Machine.getBalance_checked me = some (me', r) → me' = me := by
  intro me me' r h
  obtain ⟨b, hb⟩ := Credit.Laws.balance me.credit
  simp [Machine.getBalance_checked, hb] at h; exact h.1.symm

theorem podsIn_checked_safe : ∀ (me : Machine) (slot : BitVec 32), Inv me → (Machine.podsIn_checked me slot).isSome := by
  intro me slot _
  obtain ⟨n, hn⟩ := PodRack.Laws.pods me.rack slot
  simp [Machine.podsIn_checked, hn]

theorem podsIn_checked_same : ∀ (me : Machine) (slot : BitVec 32) (me' : Machine) (r : BitVec 32), Machine.podsIn_checked me slot = some (me', r) → me' = me := by
  intro me slot me' r h
  obtain ⟨n, hn⟩ := PodRack.Laws.pods me.rack slot
  simp [Machine.podsIn_checked, hn] at h; exact h.1.symm

theorem getLevel_checked_safe : ∀ (me : Machine), Inv me → (Machine.getLevel_checked me).isSome := by
  intro me _
  obtain ⟨l, hl⟩ := WaterTank.Laws.level me.tank
  simp [Machine.getLevel_checked, hl]

theorem getLevel_checked_same : ∀ (me : Machine) (me' : Machine) (r : BitVec 32), Machine.getLevel_checked me = some (me', r) → me' = me := by
  intro me me' r h
  obtain ⟨l, hl⟩ := WaterTank.Laws.level me.tank
  simp [Machine.getLevel_checked, hl] at h; exact h.1.symm

theorem owed : Machine.Owed :=
  { new_safe, new_inv, insert_checked_safe, insert_checked_inv, buy_checked_safe, buy_checked_inv,
    takeChange_checked_safe, takeChange_checked_inv, refund_checked_safe, refund_checked_inv,
    restock_checked_safe, restock_checked_inv, fill_checked_safe, fill_checked_inv,
    getBalance_checked_safe, getBalance_checked_same, podsIn_checked_safe, podsIn_checked_same,
    getLevel_checked_safe, getLevel_checked_same }

end Claims
end Machine
