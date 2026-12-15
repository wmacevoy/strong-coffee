import MachineOwed
import CreditProof
import PodRackProof
import WaterTankProof

/-! The proofs of what is owed of Machine, which has a Credit, a PodRack and a WaterTank: no
method commits a memory error, and each keeps the invariant, that the machine owes at most 10.00
at once (the credit and the change together).

Each part is used through its LAWS alone (Credit.Laws, PodRack.Laws, WaterTank.Laws): what its
methods give back, over every value that keeps its invariant. Nothing here unfolds a part's method
or its invariant; tools/sealed.sh builds this file with every part's body sealed, and Lean
refuses any proof that reaches inside. -/

namespace Machine
namespace Proof

theorem inv_iff (me : Machine) (b : BitVec 32) (hb : Credit.getBalance me.credit = some (me.credit, b)) :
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

theorem insert_safe : ∀ (me : Machine) (cents : BitVec 32), Inv me → (Machine.insert me cents).isSome := by
  intro me cents hi
  obtain ⟨b, hb⟩ := Credit.Laws.balance me.credit
  rw [inv_iff me b hb] at hi
  obtain ⟨c', x, hx, -, hb'⟩ := Credit.Laws.insert me.credit cents b hi.1 hb
  simp only [Machine.insert, hb]
  by_cases a : cents > 1000#32 - b - me.change
  · simp [a]
  · simp [a, hx, hb']

theorem insert_inv : ∀ (me : Machine) (cents : BitVec 32) (me' : Machine) (r : BitVec 8),
    Inv me → Machine.insert me cents = some (me', r) → Inv me' := by
  intro me cents me' r hi h
  obtain ⟨b, hb⟩ := Credit.Laws.balance me.credit
  have hi0 := hi
  rw [inv_iff me b hb] at hi
  obtain ⟨hc, hr, ht, ho⟩ := hi
  have hle := Credit.Laws.balance_le me.credit b hc hb
  obtain ⟨c', x, hx, hc', hb'⟩ := Credit.Laws.insert me.credit cents b hc hb
  simp only [Machine.insert, hb] at h
  by_cases a : cents > 1000#32 - b - me.change
  · simp [a] at h; obtain ⟨rfl, -⟩ := h; exact hi0
  · simp [a, hx, hb'] at h
    obtain ⟨rfl, -⟩ := h
    rw [inv_iff _ _ hb']
    refine ⟨hc', hr, ht, ?_⟩
    split <;> bv_omega

theorem buy_safe : ∀ (me : Machine) (slot : BitVec 32) (price : BitVec 32), Inv me → (Machine.buy me slot price).isSome := by
  intro me slot price hi
  obtain ⟨b, hb⟩ := Credit.Laws.balance me.credit
  rw [inv_iff me b hb] at hi
  obtain ⟨hc, hr, ht, -⟩ := hi
  obtain ⟨n, hn⟩ := PodRack.Laws.pods me.rack slot
  obtain ⟨l, hl⟩ := WaterTank.Laws.level me.tank
  obtain ⟨r', x, hx, -⟩ := PodRack.Laws.take me.rack slot hr
  obtain ⟨t', y, hy, -⟩ := WaterTank.Laws.draw me.tank 250#32 l ht hl
  obtain ⟨c', z, hz, -⟩ := Credit.Laws.pay me.credit price b hc hb
  simp only [Machine.buy, hb, hn, hl]
  by_cases a : b < price
  · simp [a]
  by_cases d : n = 0#32
  · simp [a, d]
  by_cases e : l < 250#32
  · simp [a, d, e]
  simp [a, d, e, hx, hy, hz]

theorem buy_inv : ∀ (me : Machine) (slot : BitVec 32) (price : BitVec 32) (me' : Machine) (r : BitVec 32),
    Inv me → Machine.buy me slot price = some (me', r) → Inv me' := by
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
  simp only [Machine.buy, hb, hn, hl] at h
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

theorem takeChange_safe : ∀ (me : Machine), Inv me → (Machine.takeChange me).isSome := by
  intro me _; simp [Machine.takeChange]

theorem takeChange_inv : ∀ (me : Machine) (me' : Machine) (r : BitVec 32),
    Inv me → Machine.takeChange me = some (me', r) → Inv me' := by
  intro me me' r hi h
  obtain ⟨b, hb⟩ := Credit.Laws.balance me.credit
  simp [Machine.takeChange] at h
  obtain ⟨rfl, -⟩ := h
  rw [inv_iff me b hb] at hi
  exact (inv_iff ⟨me.credit, me.rack, me.tank, 0#32⟩ b hb).mpr ⟨hi.1, hi.2.1, hi.2.2.1, by bv_omega⟩

theorem refund_safe : ∀ (me : Machine), Inv me → (Machine.refund me).isSome := by
  intro me hi
  obtain ⟨b, hb⟩ := Credit.Laws.balance me.credit
  rw [inv_iff me b hb] at hi
  obtain ⟨c', x, hx, -⟩ := Credit.Laws.refund me.credit hi.1
  simp [Machine.refund, hb, hx]

theorem refund_inv : ∀ (me : Machine) (me' : Machine) (r : BitVec 32),
    Inv me → Machine.refund me = some (me', r) → Inv me' := by
  intro me me' r hi h
  obtain ⟨b, hb⟩ := Credit.Laws.balance me.credit
  rw [inv_iff me b hb] at hi
  obtain ⟨c', x, hx, hc', hb'⟩ := Credit.Laws.refund me.credit hi.1
  simp [Machine.refund, hb, hx] at h
  obtain ⟨rfl, -⟩ := h
  rw [inv_iff _ 0#32 hb']
  exact ⟨hc', hi.2.1, hi.2.2.1, by simp⟩

theorem restock_safe : ∀ (me : Machine) (slot : BitVec 32) (pods : BitVec 32), Inv me → (Machine.restock me slot pods).isSome := by
  intro me slot pods hi
  obtain ⟨b, hb⟩ := Credit.Laws.balance me.credit
  rw [inv_iff me b hb] at hi
  obtain ⟨n, hn⟩ := PodRack.Laws.pods me.rack slot
  obtain ⟨r', x, hx, -⟩ := PodRack.Laws.restock me.rack slot pods hi.2.1
  obtain ⟨m, hm⟩ := PodRack.Laws.pods r' slot
  simp only [Machine.restock]
  by_cases a : slot ≥ 4#32
  · simp [a]
  simp [a, hn, hx, hm]
  split <;> simp

theorem restock_inv : ∀ (me : Machine) (slot : BitVec 32) (pods : BitVec 32) (me' : Machine) (r : BitVec 8),
    Inv me → Machine.restock me slot pods = some (me', r) → Inv me' := by
  intro me slot pods me' r hi h
  obtain ⟨b, hb⟩ := Credit.Laws.balance me.credit
  have hi0 := hi
  rw [inv_iff me b hb] at hi
  obtain ⟨hc, hr, ht, ho⟩ := hi
  obtain ⟨n, hn⟩ := PodRack.Laws.pods me.rack slot
  obtain ⟨r', x, hx, hr'⟩ := PodRack.Laws.restock me.rack slot pods hr
  obtain ⟨m, hm⟩ := PodRack.Laws.pods r' slot
  simp only [Machine.restock] at h
  by_cases a : slot ≥ 4#32
  · simp [a] at h; obtain ⟨rfl, -⟩ := h; exact hi0
  simp [a, hn, hx, hm] at h
  rw [inv_iff me b hb] at hi0
  split at h <;> (simp at h; obtain ⟨rfl, -⟩ := h; exact (inv_iff ⟨me.credit, r', me.tank, me.change⟩ b hb).mpr ⟨hc, hr', ht, ho⟩)

theorem fill_safe : ∀ (me : Machine) (ml : BitVec 32), Inv me → (Machine.fill me ml).isSome := by
  intro me ml hi
  obtain ⟨b, hb⟩ := Credit.Laws.balance me.credit
  rw [inv_iff me b hb] at hi
  obtain ⟨t', ht, -⟩ := WaterTank.Laws.fill me.tank ml hi.2.2.1
  simp [Machine.fill, ht]

theorem fill_inv : ∀ (me : Machine) (ml : BitVec 32) (me' : Machine) (r : Unit),
    Inv me → Machine.fill me ml = some (me', r) → Inv me' := by
  intro me ml me' r hi h
  obtain ⟨b, hb⟩ := Credit.Laws.balance me.credit
  rw [inv_iff me b hb] at hi
  obtain ⟨t', ht, ht'⟩ := WaterTank.Laws.fill me.tank ml hi.2.2.1
  simp [Machine.fill, ht] at h
  obtain ⟨rfl, -⟩ := h
  exact (inv_iff ⟨me.credit, me.rack, t', me.change⟩ b hb).mpr ⟨hi.1, hi.2.1, ht', hi.2.2.2⟩

theorem getBalance_safe : ∀ (me : Machine), Inv me → (Machine.getBalance me).isSome := by
  intro me _
  obtain ⟨b, hb⟩ := Credit.Laws.balance me.credit
  simp [Machine.getBalance, hb]

theorem getBalance_same : ∀ (me : Machine) (me' : Machine) (r : BitVec 32), Machine.getBalance me = some (me', r) → me' = me := by
  intro me me' r h
  obtain ⟨b, hb⟩ := Credit.Laws.balance me.credit
  simp [Machine.getBalance, hb] at h; exact h.1.symm

theorem podsIn_safe : ∀ (me : Machine) (slot : BitVec 32), Inv me → (Machine.podsIn me slot).isSome := by
  intro me slot _
  obtain ⟨n, hn⟩ := PodRack.Laws.pods me.rack slot
  simp [Machine.podsIn, hn]

theorem podsIn_same : ∀ (me : Machine) (slot : BitVec 32) (me' : Machine) (r : BitVec 32), Machine.podsIn me slot = some (me', r) → me' = me := by
  intro me slot me' r h
  obtain ⟨n, hn⟩ := PodRack.Laws.pods me.rack slot
  simp [Machine.podsIn, hn] at h; exact h.1.symm

theorem getLevel_safe : ∀ (me : Machine), Inv me → (Machine.getLevel me).isSome := by
  intro me _
  obtain ⟨l, hl⟩ := WaterTank.Laws.level me.tank
  simp [Machine.getLevel, hl]

theorem getLevel_same : ∀ (me : Machine) (me' : Machine) (r : BitVec 32), Machine.getLevel me = some (me', r) → me' = me := by
  intro me me' r h
  obtain ⟨l, hl⟩ := WaterTank.Laws.level me.tank
  simp [Machine.getLevel, hl] at h; exact h.1.symm

theorem restore_safe : ∀ (me : Machine) (balance : BitVec 32) (p0 : BitVec 32) (p1 : BitVec 32) (p2 : BitVec 32) (p3 : BitVec 32) (level : BitVec 32) (owed : BitVec 32), Inv me → (Machine.restore me balance p0 p1 p2 p3 level owed).isSome := by
  intro me balance p0 p1 p2 p3 level owed hi
  obtain ⟨b, hb⟩ := Credit.Laws.balance me.credit
  rw [inv_iff me b hb] at hi
  obtain ⟨hc, hr, ht, -⟩ := hi
  simp only [Machine.restore, Credit.Laws.fits_is, PodRack.Laws.fits_is, WaterTank.Laws.fits_is]
  by_cases f1 : balance ≤ 1000#32
  · by_cases f2 : p0 ≤ 10#32 ∧ p1 ≤ 10#32 ∧ p2 ≤ 10#32 ∧ p3 ≤ 10#32
    · by_cases f3 : level ≤ 2000#32
      · obtain ⟨c', y, hy, -⟩ := Credit.Laws.restore me.credit balance 1#8 hc
          (by rw [Credit.Laws.fits_is]; simp [f1]) (by decide)
        obtain ⟨r', z, hz, -⟩ := PodRack.Laws.restore me.rack p0 p1 p2 p3 1#8 hr
          (by rw [PodRack.Laws.fits_is]; simp [f2]) (by decide)
        obtain ⟨t', w, hw, -⟩ := WaterTank.Laws.restore me.tank level 1#8 ht
          (by rw [WaterTank.Laws.fits_is]; simp [f3]) (by decide)
        by_cases f4 : 1000#32 - balance < owed
        · simp [f1, f2, f3, f4]
        · simp [f1, f2, f3, f4, hy, hz, hw]
      · simp [f1, f2, f3]
    · simp [f1, f2]
  · simp [f1]

theorem restore_inv : ∀ (me : Machine) (balance : BitVec 32) (p0 : BitVec 32) (p1 : BitVec 32) (p2 : BitVec 32) (p3 : BitVec 32) (level : BitVec 32) (owed : BitVec 32) (me' : Machine) (r : BitVec 8),
    Inv me → Machine.restore me balance p0 p1 p2 p3 level owed = some (me', r) → Inv me' := by
  intro me balance p0 p1 p2 p3 level owed me' r hi h
  obtain ⟨b, hb⟩ := Credit.Laws.balance me.credit
  have hi' := (inv_iff me b hb).mp hi
  have hfc := Credit.Laws.fits_is me.credit balance
  have hfr := PodRack.Laws.fits_is me.rack p0 p1 p2 p3
  have hft := WaterTank.Laws.fits_is me.tank level
  by_cases c1 : balance ≤ 1000#32
  · by_cases c2 : p0 ≤ 10#32 ∧ p1 ≤ 10#32 ∧ p2 ≤ 10#32 ∧ p3 ≤ 10#32
    · by_cases c3 : level ≤ 2000#32
      · by_cases c4 : owed ≤ 1000#32 - balance
        · obtain ⟨c', y1, hc, hci, hcb⟩ :=
            Credit.Laws.restore me.credit balance 1#8 hi'.1 (by simp [hfc, c1]) (by decide)
          obtain ⟨r', y2, hr, hri, -⟩ :=
            PodRack.Laws.restore me.rack p0 p1 p2 p3 1#8 hi'.2.1 (by simp [hfr, c2]) (by decide)
          obtain ⟨t', y3, ht, hti, -⟩ :=
            WaterTank.Laws.restore me.tank level 1#8 hi'.2.2.1 (by simp [hft, c3]) (by decide)
          have c4' : ¬ (1000#32 - balance < owed) := by bv_omega
          simp [Machine.restore, hfc, hfr, hft, c1, c2, c3, c4', hc, hr, ht] at h
          obtain ⟨hm, -⟩ := h
          subst hm
          exact (inv_iff _ balance hcb).mpr ⟨hci, hri, hti, c4⟩
        · have c4' : 1000#32 - balance < owed := by bv_omega
          simp [Machine.restore, hfc, hfr, hft, c1, c2, c3, c4'] at h
          obtain ⟨hm, -⟩ := h
          subst hm
          exact hi
      · simp [Machine.restore, hfc, hfr, hft, c1, c2, c3] at h
        obtain ⟨hm, -⟩ := h
        subst hm
        exact hi
    · simp [Machine.restore, hfc, hfr, c1, c2] at h
      obtain ⟨hm, -⟩ := h
      subst hm
      exact hi
  · simp [Machine.restore, hfc, c1] at h
    obtain ⟨hm, -⟩ := h
    subst hm
    exact hi

theorem getChange_safe : ∀ (me : Machine), Inv me → (Machine.getChange me).isSome := by
  intro me _; simp [Machine.getChange]

theorem getChange_same : ∀ (me : Machine) (me' : Machine) (r : BitVec 32), Machine.getChange me = some (me', r) → me' = me := by
  intro me me' r h
  simp [Machine.getChange] at h; exact h.1.symm

-- fits (the claudepod play): drafted, by unfolding the parts (so not sealed)
theorem fits_safe : ∀ (me : Machine) (balance : BitVec 32) (p0 : BitVec 32) (p1 : BitVec 32) (p2 : BitVec 32) (p3 : BitVec 32) (level : BitVec 32) (owed : BitVec 32), Machine.Inv me → (Machine.fits me balance p0 p1 p2 p3 level owed).isSome := by
  intros; simp_all [Machine.Inv, Machine.raw, Machine.new, Machine.insert, Machine.buy, Machine.takeChange, Machine.refund, Machine.restock, Machine.fill, Machine.restore, Machine.fits, Machine.getChange, Machine.getBalance, Machine.podsIn, Machine.getLevel, Credit.Inv, Credit.raw, Credit.new, Credit.insert, Credit.getBalance, Credit.pay, Credit.refund, Credit.fits, Credit.restore, PodRack.Inv, PodRack.raw, PodRack.new, PodRack.podsIn, PodRack.take, PodRack.restock, PodRack.fits, PodRack.restore, WaterTank.Inv, WaterTank.raw, WaterTank.new, WaterTank.getLevel, WaterTank.fill, WaterTank.draw, WaterTank.fits, WaterTank.restore, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind

theorem fits_same : ∀ (me : Machine) (balance : BitVec 32) (p0 : BitVec 32) (p1 : BitVec 32) (p2 : BitVec 32) (p3 : BitVec 32) (level : BitVec 32) (owed : BitVec 32) (me' : Machine) (r : BitVec 8), Machine.fits me balance p0 p1 p2 p3 level owed = some (me', r) → me' = me := by
  intros; simp_all [Machine.Inv, Machine.raw, Machine.new, Machine.insert, Machine.buy, Machine.takeChange, Machine.refund, Machine.restock, Machine.fill, Machine.restore, Machine.fits, Machine.getChange, Machine.getBalance, Machine.podsIn, Machine.getLevel, Credit.Inv, Credit.raw, Credit.new, Credit.insert, Credit.getBalance, Credit.pay, Credit.refund, Credit.fits, Credit.restore, PodRack.Inv, PodRack.raw, PodRack.new, PodRack.podsIn, PodRack.take, PodRack.restock, PodRack.fits, PodRack.restore, WaterTank.Inv, WaterTank.raw, WaterTank.new, WaterTank.getLevel, WaterTank.fill, WaterTank.draw, WaterTank.fits, WaterTank.restore, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind
theorem owed : Machine.Owed :=
  { new_safe, new_inv, insert_safe, insert_inv, buy_safe, buy_inv,
    takeChange_safe, takeChange_inv, refund_safe, refund_inv,
    restock_safe, restock_inv, fill_safe, fill_inv,
    getBalance_safe, getBalance_same, podsIn_safe, podsIn_same,
    getLevel_safe, getLevel_same,
    restore_safe, restore_inv, fits_safe, fits_same, getChange_safe, getChange_same }

end Proof

/-! THE LAWS of Machine's save and restore: a machine moved mid-use. Its save is what getBalance,
podsIn (0 to 3), getLevel and getChange give back. -/
namespace Laws

/-- A save of any machine that keeps its rules, handed to any machine that keeps its rules, is
taken, and read back as it was written. -/
theorem round_trip (m n : Machine) (b p0 p1 p2 p3 l c : BitVec 32) : Inv m → Inv n →
    Machine.getBalance m = some (m, b) →
    Machine.podsIn m 0#32 = some (m, p0) → Machine.podsIn m 1#32 = some (m, p1) →
    Machine.podsIn m 2#32 = some (m, p2) → Machine.podsIn m 3#32 = some (m, p3) →
    Machine.getLevel m = some (m, l) → Machine.getChange m = some (m, c) →
    ∃ n' x, Machine.restore n b p0 p1 p2 p3 l c = some (n', x) ∧ x ≠ 0#8 ∧ Inv n' ∧
      Machine.getBalance n' = some (n', b) ∧
      Machine.podsIn n' 0#32 = some (n', p0) ∧ Machine.podsIn n' 1#32 = some (n', p1) ∧
      Machine.podsIn n' 2#32 = some (n', p2) ∧ Machine.podsIn n' 3#32 = some (n', p3) ∧
      Machine.getLevel n' = some (n', l) ∧ Machine.getChange n' = some (n', c) := by
  intro hm hn hb hp0 hp1 hp2 hp3 hl hc
  -- what the save says of each value, read off the machine's own getters
  have sv : ∀ (x : Machine) (v w : BitVec 32),
      (some (x, v) : Option (Machine × BitVec 32)) = some (x, w) → v = w :=
    fun x v w h => congrArg Prod.snd (Option.some.inj h)
  obtain ⟨b0, hb0⟩ := Credit.Laws.balance m.credit
  have kb : Machine.getBalance m = some (m, b0) := by simp [Machine.getBalance, hb0]
  have hbb : b0 = b := sv m b0 b (kb.symm.trans hb)
  rw [hbb] at hb0
  obtain ⟨hcm, hrm, htm, hom⟩ := (Proof.inv_iff m b hb0).mp hm
  have kc : Machine.getChange m = some (m, m.change) := by simp [Machine.getChange]
  have hcc : c = m.change := sv m c m.change (hc.symm.trans kc)
  obtain ⟨q0, hq0⟩ := PodRack.Laws.pods m.rack 0#32
  have kp0 : Machine.podsIn m 0#32 = some (m, q0) := by simp [Machine.podsIn, hq0]
  have e0 : p0 = q0 := sv m p0 q0 (hp0.symm.trans kp0)
  have r0 : PodRack.podsIn m.rack 0#32 = some (m.rack, p0) := by rw [e0]; exact hq0
  obtain ⟨q1, hq1⟩ := PodRack.Laws.pods m.rack 1#32
  have kp1 : Machine.podsIn m 1#32 = some (m, q1) := by simp [Machine.podsIn, hq1]
  have e1 : p1 = q1 := sv m p1 q1 (hp1.symm.trans kp1)
  have r1 : PodRack.podsIn m.rack 1#32 = some (m.rack, p1) := by rw [e1]; exact hq1
  obtain ⟨q2, hq2⟩ := PodRack.Laws.pods m.rack 2#32
  have kp2 : Machine.podsIn m 2#32 = some (m, q2) := by simp [Machine.podsIn, hq2]
  have e2 : p2 = q2 := sv m p2 q2 (hp2.symm.trans kp2)
  have r2 : PodRack.podsIn m.rack 2#32 = some (m.rack, p2) := by rw [e2]; exact hq2
  obtain ⟨q3, hq3⟩ := PodRack.Laws.pods m.rack 3#32
  have kp3 : Machine.podsIn m 3#32 = some (m, q3) := by simp [Machine.podsIn, hq3]
  have e3 : p3 = q3 := sv m p3 q3 (hp3.symm.trans kp3)
  have r3 : PodRack.podsIn m.rack 3#32 = some (m.rack, p3) := by rw [e3]; exact hq3
  obtain ⟨l0, hl0⟩ := WaterTank.Laws.level m.tank
  have kl : Machine.getLevel m = some (m, l0) := by simp [Machine.getLevel, hl0]
  have el : l = l0 := sv m l l0 (hl.symm.trans kl)
  have tl : WaterTank.getLevel m.tank = some (m.tank, l) := by rw [el]; exact hl0
  -- each save fits any part, so the restore asks and takes
  obtain ⟨x1, hx1, hx1ne⟩ := Credit.Laws.fits_saved m.credit n.credit b hcm hb0
  obtain ⟨x2, hx2, hx2ne⟩ := PodRack.Laws.fits_saved m.rack n.rack p0 p1 p2 p3 hrm r0 r1 r2 r3
  obtain ⟨x3, hx3, hx3ne⟩ := WaterTank.Laws.fits_saved m.tank n.tank l htm tl
  obtain ⟨bn, hbn⟩ := Credit.Laws.balance n.credit
  obtain ⟨hnc, hnr, hnt, -⟩ := (Proof.inv_iff n bn hbn).mp hn
  obtain ⟨c', y1, hcr, hci, hcg⟩ := Credit.Laws.restore n.credit b x1 hnc hx1 hx1ne
  obtain ⟨r', y2, hrr, hri, hr0, hr1, hr2, hr3⟩ :=
    PodRack.Laws.restore n.rack p0 p1 p2 p3 x2 hnr hx2 hx2ne
  obtain ⟨t', y3, htr, hti, htl⟩ := WaterTank.Laws.restore n.tank l x3 hnt hx3 hx3ne
  have hcle : c ≤ 1000#32 - b := by rw [hcc]; exact hom
  have hnot : ¬ (1000#32 - b < c) := by bv_omega
  refine ⟨⟨c', r', t', c⟩, 1#8, ?_, by decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Machine.restore, hx1, hx2, hx3, hcr, hrr, htr, hx1ne, hx2ne, hx3ne, hnot]
  · exact (Proof.inv_iff ⟨c', r', t', c⟩ b hcg).mpr ⟨hci, hri, hti, hcle⟩
  · simp [Machine.getBalance, hcg]
  · simp [Machine.podsIn, hr0]
  · simp [Machine.podsIn, hr1]
  · simp [Machine.podsIn, hr2]
  · simp [Machine.podsIn, hr3]
  · simp [Machine.getLevel, htl]
  · simp [Machine.getChange]

/-- A restore refused changes nothing, whatever the save. -/
theorem refused (n n' : Machine) (b p0 p1 p2 p3 l c : BitVec 32) :
    Machine.restore n b p0 p1 p2 p3 l c = some (n', 0#8) → n' = n := by
  intro h
  unfold Machine.restore at h
  cases hf : Credit.fits n.credit b <;> cases hp : PodRack.fits n.rack p0 p1 p2 p3 <;>
    cases ht : WaterTank.fits n.tank l <;> simp [hf, hp, ht] at h
  all_goals (repeat' split at h)
  all_goals (cases hc : Credit.restore n.credit b <;> cases hq : PodRack.restore n.rack p0 p1 p2 p3 <;>
    cases hw : WaterTank.restore n.tank l <;> simp_all)

end Laws

end Machine
