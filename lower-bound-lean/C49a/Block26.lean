module

public import C49a.Gluing
public import C49a.CoreMasks
import Mathlib.Tactic.IntervalCases

/-!
# The 26-point block

A set consists of a six-point core and two ten-point pendants.
`baseFamily` is G. Du's family of 105,476 sets. The ten members of
`extraFamily` each have one full and one empty pendant.
-/

@[expose] public section

namespace C49aSunflower.Block26

open C49aSunflower.Gluing C49aSunflower.CoreMasks

/-! ### Bitmask-to-`Finset` Bridge -/

/-- Convert a natural-number bitmask `m` to a subset of `Fin n`. -/
def natToFinset (n : ℕ) (m : Nat) : Finset (Fin n) :=
  Finset.univ.filter (fun i : Fin n => m.testBit i.val)

@[simp]
theorem mem_natToFinset {n : ℕ} {m : Nat} {i : Fin n} :
    i ∈ natToFinset n m ↔ m.testBit i.val = true := by
  simp [natToFinset]

theorem natToFinset_inter (n : ℕ) (a b : Nat) :
    natToFinset n (a &&& b) = natToFinset n a ∩ natToFinset n b := by
  ext i
  simp [Nat.testBit_and]

theorem natToFinset_inj {n : ℕ} {a b : Nat} (ha : a < 2 ^ n) (hb : b < 2 ^ n)
    (heq : natToFinset n a = natToFinset n b) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < n
  · have hmem := Finset.ext_iff.mp heq ⟨k, hk⟩
    simp only [mem_natToFinset] at hmem
    cases h1 : a.testBit k <;> cases h2 : b.testBit k <;> simp_all
  · have hge : n ≤ k := Nat.le_of_not_lt hk
    have hpow : 2 ^ n ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hge
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le ha hpow),
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hb hpow)]

theorem natToFinset_subset_iff {n : ℕ} {a b : Nat} (ha : a < 2 ^ n) :
    natToFinset n a ⊆ natToFinset n b ↔ subMask a b = true := by
  rw [subMask_eq_true_iff]
  constructor
  · intro hsub k hta
    by_cases hk : k < n
    · exact mem_natToFinset.mp (hsub (mem_natToFinset.mpr hta : (⟨k, hk⟩ : Fin n) ∈ _))
    · have hge : n ≤ k := Nat.le_of_not_lt hk
      have hpow : 2 ^ n ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hge
      rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le ha hpow)] at hta
      exact Bool.noConfusion hta
  · intro h i hi
    exact mem_natToFinset.mpr (h i.val (mem_natToFinset.mp hi))

theorem natToFinset_isInterEq_iff {n : ℕ} {a b c : Nat}
    (ha : a < 2 ^ n) (hb : b < 2 ^ n) :
    IsInterEq (natToFinset n a) (natToFinset n b) (natToFinset n c) ↔
      flowerMask a b c = true := by
  unfold IsInterEq flowerMask
  rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq]
  have hab : a &&& b < 2 ^ n := lt_of_le_of_lt Nat.and_le_left ha
  have hac : a &&& c < 2 ^ n := lt_of_le_of_lt Nat.and_le_left ha
  have hbc : b &&& c < 2 ^ n := lt_of_le_of_lt Nat.and_le_left hb
  constructor
  · rintro ⟨h1, h2⟩
    rw [← natToFinset_inter, ← natToFinset_inter] at h1 h2
    exact ⟨natToFinset_inj hab hac h1, natToFinset_inj hab hbc h2⟩
  · rintro ⟨h1, h2⟩
    rw [← natToFinset_inter, ← natToFinset_inter, ← natToFinset_inter]
    exact ⟨congrArg (natToFinset n) h1, congrArg (natToFinset n) h2⟩

theorem disjSum_inj {α β : Type*} [DecidableEq α] [DecidableEq β]
    {A₁ A₂ : Finset α} {B₁ B₂ : Finset β}
    (h : A₁.disjSum B₁ = A₂.disjSum B₂) : A₁ = A₂ ∧ B₁ = B₂ := by
  constructor
  · ext x; have hx := Finset.ext_iff.mp h (Sum.inl x); simpa using hx
  · ext y; have hy := Finset.ext_iff.mp h (Sum.inr y); simpa using hy

theorem disjSum_subset_iff {α β : Type*} [DecidableEq α] [DecidableEq β]
    {A₁ A₂ : Finset α} {B₁ B₂ : Finset β} :
    A₁.disjSum B₁ ⊆ A₂.disjSum B₂ ↔ A₁ ⊆ A₂ ∧ B₁ ⊆ B₂ := by
  constructor
  · intro h
    refine ⟨fun x hx => Finset.inl_mem_disjSum.mp (h (Finset.inl_mem_disjSum.mpr hx)),
            fun y hy => Finset.inr_mem_disjSum.mp (h (Finset.inr_mem_disjSum.mpr hy))⟩
  · rintro ⟨hA, hB⟩ z hz
    cases z with
    | inl x => exact Finset.inl_mem_disjSum.mpr (hA (Finset.inl_mem_disjSum.mp hz))
    | inr y => exact Finset.inr_mem_disjSum.mpr (hB (Finset.inr_mem_disjSum.mp hz))

theorem disjSum_inter {α β : Type*} [DecidableEq α] [DecidableEq β]
    (A₁ A₂ : Finset α) (B₁ B₂ : Finset β) :
    A₁.disjSum B₁ ∩ A₂.disjSum B₂ = (A₁ ∩ A₂).disjSum (B₁ ∩ B₂) := by
  ext z; cases z <;> simp

theorem disjSum_isInterEq_iff {α β : Type*} [DecidableEq α] [DecidableEq β]
    {A₁ A₂ A₃ : Finset α} {B₁ B₂ B₃ : Finset β} :
    IsInterEq (A₁.disjSum B₁) (A₂.disjSum B₂) (A₃.disjSum B₃) ↔
      IsInterEq A₁ A₂ A₃ ∧ IsInterEq B₁ B₂ B₃ := by
  unfold IsInterEq
  simp only [disjSum_inter]
  constructor
  · rintro ⟨h1, h2⟩
    have ⟨hA1, hB1⟩ := disjSum_inj h1
    have ⟨hA2, hB2⟩ := disjSum_inj h2
    exact ⟨⟨hA1, hA2⟩, ⟨hB1, hB2⟩⟩
  · rintro ⟨⟨hA1, hA2⟩, ⟨hB1, hB2⟩⟩
    exact ⟨by rw [hA1, hB1], by rw [hA2, hB2]⟩

/-! ### `26`-Point Ground Domain and Set Encoding -/

/-- The `26`-point block ground set: `6` core bits plus two disjoint `10`-point `H` pendants. -/
abbrev Block26Dom : Type := Fin 6 ⊕ (Fin 10 ⊕ Fin 10)

/-- Left port of the `26`-point block (bit `0` of `Fin 6`, corresponding to bit `2` of `X`). -/
def leftPort26 : Block26Dom := Sum.inl 0

/-- Right port of the `26`-point block (bit `1` of `Fin 6`, corresponding to bit `3` of `X`). -/
def rightPort26 : Block26Dom := Sum.inl 1

theorem leftPort26_ne_rightPort26 : leftPort26 ≠ rightPort26 := by decide

theorem card_block26Dom : Fintype.card Block26Dom = 26 := by
  simp [Block26Dom]

/-- Realize `(c, h1, h2)` (`6`-bit core, two `10`-bit pendant projections) in `Block26Dom`. -/
def mkSet26 (c h1 h2 : Nat) : Finset Block26Dom :=
  (natToFinset 6 c).disjSum ((natToFinset 10 h1).disjSum (natToFinset 10 h2))

theorem mkSet26_leftPort_mem (x h1 h2 : Nat) :
    leftPort26 ∈ mkSet26 (x >>> 2) h1 h2 ↔ x.testBit 2 = true := by
  simp [leftPort26, mkSet26]

theorem mkSet26_rightPort_mem (x h1 h2 : Nat) :
    rightPort26 ∈ mkSet26 (x >>> 2) h1 h2 ↔ x.testBit 3 = true := by
  simp [rightPort26, mkSet26, Nat.testBit_shiftRight]

theorem mkSet26_inj {c₁ c₂ a₁ a₂ b₁ b₂ : Nat}
    (hc₁ : c₁ < 64) (hc₂ : c₂ < 64)
    (ha₁ : a₁ < 1024) (ha₂ : a₂ < 1024)
    (hb₁ : b₁ < 1024) (hb₂ : b₂ < 1024)
    (heq : mkSet26 c₁ a₁ b₁ = mkSet26 c₂ a₂ b₂) :
    c₁ = c₂ ∧ a₁ = a₂ ∧ b₁ = b₂ := by
  unfold mkSet26 at heq
  have ⟨hc, hab⟩ := disjSum_inj heq
  have ⟨ha, hb⟩ := disjSum_inj hab
  exact ⟨natToFinset_inj (n := 6) hc₁ hc₂ hc,
         natToFinset_inj (n := 10) ha₁ ha₂ ha,
         natToFinset_inj (n := 10) hb₁ hb₂ hb⟩

theorem mkSet26_subset_iff {c₁ c₂ a₁ a₂ b₁ b₂ : Nat}
    (hc₁ : c₁ < 64) (ha₁ : a₁ < 1024) (hb₁ : b₁ < 1024) :
    mkSet26 c₁ a₁ b₁ ⊆ mkSet26 c₂ a₂ b₂ ↔
      subMask c₁ c₂ = true ∧ subMask a₁ a₂ = true ∧ subMask b₁ b₂ = true := by
  unfold mkSet26
  rw [disjSum_subset_iff, disjSum_subset_iff,
      natToFinset_subset_iff (n := 6) hc₁,
      natToFinset_subset_iff (n := 10) ha₁,
      natToFinset_subset_iff (n := 10) hb₁]

theorem mkSet26_isInterEq_iff {c₁ c₂ c₃ a₁ a₂ a₃ b₁ b₂ b₃ : Nat}
    (hc₁ : c₁ < 64) (hc₂ : c₂ < 64)
    (ha₁ : a₁ < 1024) (ha₂ : a₂ < 1024)
    (hb₁ : b₁ < 1024) (hb₂ : b₂ < 1024) :
    IsInterEq (mkSet26 c₁ a₁ b₁) (mkSet26 c₂ a₂ b₂) (mkSet26 c₃ a₃ b₃) ↔
      flowerMask c₁ c₂ c₃ = true ∧ flowerMask a₁ a₂ a₃ = true ∧ flowerMask b₁ b₂ b₃ = true := by
  unfold mkSet26
  rw [disjSum_isInterEq_iff, disjSum_isInterEq_iff,
      natToFinset_isInterEq_iff (n := 6) hc₁ hc₂,
      natToFinset_isInterEq_iff (n := 10) ha₁ ha₂,
      natToFinset_isInterEq_iff (n := 10) hb₁ hb₂]

/-! ### Bit-Level Lifting Lemmas for `H`, `X`, `E₁`, `E₂` -/

noncomputable def opaqueWrap {α : Type*} (a : α) : α :=
  Classical.choose (⟨a, rfl⟩ : ∃ x, x = a)

theorem opaqueWrap_eq {α : Type*} (a : α) : opaqueWrap a = a :=
  Classical.choose_spec (⟨a, rfl⟩ : ∃ x, x = a)

/-- Opaque `Finset` views of `XList`, `E1List`, `E2List` preventing WHNF enumeration of `105,486` sets. -/
noncomputable def XFin : Finset Nat := opaqueWrap XList.toFinset
noncomputable def E1Fin : Finset Nat := opaqueWrap E1List.toFinset
noncomputable def E2Fin : Finset Nat := opaqueWrap E2List.toFinset

private theorem XFin_eq : XFin = XList.toFinset := opaqueWrap_eq _
private theorem E1Fin_eq : E1Fin = E1List.toFinset := opaqueWrap_eq _
private theorem E2Fin_eq : E2Fin = E2List.toFinset := opaqueWrap_eq _

private theorem mem_XFin {x : Nat} : x ∈ XFin ↔ x ∈ XList := by rw [XFin_eq, List.mem_toFinset]
private theorem mem_E1Fin {x : Nat} : x ∈ E1Fin ↔ x ∈ E1List := by rw [E1Fin_eq, List.mem_toFinset]
private theorem mem_E2Fin {x : Nat} : x ∈ E2Fin ↔ x ∈ E2List := by rw [E2Fin_eq, List.mem_toFinset]

/-- The subset of `11`-bit `H` masks compatible with opposite pendant bit `b` (`m.testBit 0 = !b`). -/
noncomputable def HMasks (b : Bool) : Finset Nat :=
  opaqueWrap (HList.filter (fun m => m.testBit 0 == !b)).toFinset

theorem mem_HMasks {b : Bool} {m : Nat} :
    m ∈ HMasks b ↔ m ∈ HList ∧ m.testBit 0 = !b := by
  simp [HMasks, opaqueWrap_eq]

theorem HMasks_card (b : Bool) : (HMasks b).card = hCount b := by
  rw [HMasks, opaqueWrap_eq]
  rw [List.toFinset_card_of_nodup (H_nodup.filter _)]
  cases b
  · change (HList.filter (fun m => m.testBit 0 == true)).length = 75
    have h := cert_H1_len
    simpa [H1List] using h
  · change (HList.filter (fun m => m.testBit 0 == false)).length = 46
    have h := cert_H0_len
    simpa [H0List] using h

private theorem shift1_lt_1024 {m : Nat} (hm : m ∈ HList) : m >>> 1 < 1024 := by
  have hlt := H_lt hm
  rw [Nat.shiftRight_eq_div_pow]
  omega

private theorem shift2_lt_64 {x : Nat} (hx : x < 256) : x >>> 2 < 64 := by
  rw [Nat.shiftRight_eq_div_pow]
  omega

private theorem shift1_ne_zero {m : Nat} (hm : m ∈ HList) : m >>> 1 ≠ 0 := by
  have hi := H_inter hm hm
  intro h0
  rw [h0] at hi
  exact hi rfl

private theorem subMask_shift1_lift {m₁ m₂ : Nat}
    (h1 : subMask (m₁ >>> 1) (m₂ >>> 1) = true)
    (h0 : m₁.testBit 0 = true → m₂.testBit 0 = true) :
    subMask m₁ m₂ = true := by
  rw [subMask_eq_true_iff] at h1 ⊢
  intro k hk
  cases k with
  | zero => exact h0 hk
  | succ k' =>
    have h' := h1 k'
    simp only [Nat.testBit_shiftRight] at h'
    have hsum : 1 + k' = k' + 1 := Nat.add_comm 1 k'
    rw [hsum] at h'
    exact h' hk

private theorem H_opp_sub_bit {b₁ b₂ : Bool} {m₁ m₂ : Nat}
    (hm₁ : m₁ ∈ HMasks b₁) (hm₂ : m₂ ∈ HMasks b₂)
    (hsub : subMask (m₁ >>> 1) (m₂ >>> 1) = true) :
    (b₁ = true → b₂ = true) ∧ (b₁ = b₂ → m₁ = m₂) := by
  obtain ⟨hH₁, hb₁⟩ := mem_HMasks.mp hm₁
  obtain ⟨hH₂, hb₂⟩ := mem_HMasks.mp hm₂
  constructor
  · intro hb1t
    cases hb2 : b₂
    · have h0 : m₁.testBit 0 = true → m₂.testBit 0 = true := by
        rw [hb₁, hb₂, hb1t, hb2]; simp
      have heq := H_sperner m₁ hH₁ m₂ hH₂ (subMask_shift1_lift hsub h0)
      rw [heq] at hb₁
      rw [hb1t] at hb₁
      rw [hb2] at hb₂
      rw [hb₂] at hb₁
      exact Bool.noConfusion hb₁
    · rfl
  · intro hbeq
    have h0 : m₁.testBit 0 = true → m₂.testBit 0 = true := by
      rw [hb₁, hb₂, hbeq]; intro h; exact h
    exact H_sperner m₁ hH₁ m₂ hH₂ (subMask_shift1_lift hsub h0)

private theorem bool_opp_flower (b₁ b₂ b₃ : Bool) :
    ((b₁ && b₂) = (b₁ && b₃) ∧ (b₁ && b₂) = (b₂ && b₃)) ∨
    (((!b₁) && (!b₂)) = ((!b₁) && (!b₃)) ∧ ((!b₁) && (!b₂)) = ((!b₂) && (!b₃))) := by
  cases b₁ <;> cases b₂ <;> cases b₃ <;> decide

private theorem flowerMask_shift1_lift {m₁ m₂ m₃ : Nat}
    (h1 : flowerMask (m₁ >>> 1) (m₂ >>> 1) (m₃ >>> 1) = true)
    (h0 : (m₁.testBit 0 && m₂.testBit 0) = (m₁.testBit 0 && m₃.testBit 0) ∧
          (m₁.testBit 0 && m₂.testBit 0) = (m₂.testBit 0 && m₃.testBit 0)) :
    flowerMask m₁ m₂ m₃ = true := by
  rw [flowerMask_eq_true_iff] at h1 ⊢
  intro k
  cases k with
  | zero => exact h0
  | succ k' =>
    have h' := h1 k'
    simp only [Nat.testBit_shiftRight] at h'
    have hsum : 1 + k' = k' + 1 := Nat.add_comm 1 k'
    rw [hsum] at h'
    exact h'

/-- DEGKM opposite-port lemma on a single `H` slot: if `flowerMask` holds on the `10`-bit
projections of three `H` masks with opposite bits `b₁, b₂, b₃`, then `(b₁, b₂, b₃)` MUST satisfy
bit-level flower equality, AND if `b₁ = b₂ = b₃` then `m₁ = m₂ = m₃`. -/
private theorem H_opp_flower_bit {b₁ b₂ b₃ : Bool} {m₁ m₂ m₃ : Nat}
    (hm₁ : m₁ ∈ HMasks b₁) (hm₂ : m₂ ∈ HMasks b₂) (hm₃ : m₃ ∈ HMasks b₃)
    (hfl : flowerMask (m₁ >>> 1) (m₂ >>> 1) (m₃ >>> 1) = true) :
    ((b₁ && b₂) = (b₁ && b₃) ∧ (b₁ && b₂) = (b₂ && b₃)) ∧
    (b₁ = b₂ → b₂ = b₃ → m₁ = m₂ ∧ m₂ = m₃) := by
  obtain ⟨hH₁, hb₁⟩ := mem_HMasks.mp hm₁
  obtain ⟨hH₂, hb₂⟩ := mem_HMasks.mp hm₂
  obtain ⟨hH₃, hb₃⟩ := mem_HMasks.mp hm₃
  constructor
  · rcases bool_opp_flower b₁ b₂ b₃ with hpos | hneg
    · exact hpos
    · have h0 : (m₁.testBit 0 && m₂.testBit 0) = (m₁.testBit 0 && m₃.testBit 0) ∧
          (m₁.testBit 0 && m₂.testBit 0) = (m₂.testBit 0 && m₃.testBit 0) := by
        rw [hb₁, hb₂, hb₃]; exact hneg
      obtain ⟨rfl, rfl⟩ := H_strongSF m₁ hH₁ m₂ hH₂ m₃ hH₃ (flowerMask_shift1_lift hfl h0)
      have h12 : (!b₁) = (!b₂) := hb₁.symm.trans hb₂
      have h23 : (!b₂) = (!b₃) := hb₂.symm.trans hb₃
      have e12 : b₁ = b₂ := Bool.not_inj h12
      have e23 : b₂ = b₃ := Bool.not_inj h23
      rw [e12, e23]; exact ⟨rfl, rfl⟩
  · intro e12 e23
    have h0 : (m₁.testBit 0 && m₂.testBit 0) = (m₁.testBit 0 && m₃.testBit 0) ∧
        (m₁.testBit 0 && m₂.testBit 0) = (m₂.testBit 0 && m₃.testBit 0) := by
      rw [hb₁, hb₂, hb₃, e12, e23]; exact ⟨rfl, rfl⟩
    exact H_strongSF m₁ hH₁ m₂ hH₂ m₃ hH₃ (flowerMask_shift1_lift hfl h0)

/-- Two nonempty pendants intersect, ruling out a triple with exactly one empty pendant. -/
private theorem H_inter_kill_0 {m₁ m₂ : Nat} (h₁ : m₁ ∈ HList) (h₂ : m₂ ∈ HList)
    (hfl : flowerMask (m₁ >>> 1) (m₂ >>> 1) 0 = true) : False := by
  unfold flowerMask at hfl
  rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at hfl
  have hzero : ((m₁ >>> 1) &&& (m₂ >>> 1)) = 0 := by simpa using hfl.1
  exact H_inter h₁ h₂ hzero

private theorem subMask_shift2_lift {x₁ x₂ : Nat}
    (hc : subMask (x₁ >>> 2) (x₂ >>> 2) = true)
    (h0 : x₁.testBit 0 = true → x₂.testBit 0 = true)
    (h1 : x₁.testBit 1 = true → x₂.testBit 1 = true) :
    subMask x₁ x₂ = true := by
  rw [subMask_eq_true_iff] at hc ⊢
  intro k hk
  match k with
  | 0 => exact h0 hk
  | 1 => exact h1 hk
  | k' + 2 =>
    have h' := hc k'
    simp only [Nat.testBit_shiftRight] at h'
    have hsum : 2 + k' = k' + 2 := Nat.add_comm 2 k'
    rw [hsum] at h'
    exact h' hk

private theorem flowerMask_shift2_lift {x₁ x₂ x₃ : Nat}
    (hc : flowerMask (x₁ >>> 2) (x₂ >>> 2) (x₃ >>> 2) = true)
    (h0 : (x₁.testBit 0 && x₂.testBit 0) = (x₁.testBit 0 && x₃.testBit 0) ∧
          (x₁.testBit 0 && x₂.testBit 0) = (x₂.testBit 0 && x₃.testBit 0))
    (h1 : (x₁.testBit 1 && x₂.testBit 1) = (x₁.testBit 1 && x₃.testBit 1) ∧
          (x₁.testBit 1 && x₂.testBit 1) = (x₂.testBit 1 && x₃.testBit 1)) :
    flowerMask x₁ x₂ x₃ = true := by
  rw [flowerMask_eq_true_iff] at hc ⊢
  intro k
  match k with
  | 0 => exact h0
  | 1 => exact h1
  | k' + 2 =>
    have h' := hc k'
    simp only [Nat.testBit_shiftRight] at h'
    have hsum : 2 + k' = k' + 2 := Nat.add_comm 2 k'
    rw [hsum] at h'
    exact h'

private theorem testBit_and_254 {x : Nat} (hx : x < 256) (k : Nat) :
    (x &&& 254).testBit k = if k = 0 then false else x.testBit k := by
  rw [Nat.testBit_and]
  by_cases hk0 : k = 0
  · subst hk0; simp
  · by_cases hk8 : k < 8
    · have h254 : (254 : Nat).testBit k = true := by
        interval_cases k <;> first | exact absurd rfl hk0 | decide
      simp [hk0, h254]
    · have hge : 8 ≤ k := Nat.le_of_not_lt hk8
      have hpow : 2 ^ 8 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hge
      have hx0 : x.testBit k = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hx hpow)
      simp [hk0, hx0]

private theorem testBit_and_253 {x : Nat} (hx : x < 256) (k : Nat) :
    (x &&& 253).testBit k = if k = 1 then false else x.testBit k := by
  rw [Nat.testBit_and]
  by_cases hk1 : k = 1
  · subst hk1
    have h253_1 : (253 : Nat).testBit 1 = false := by decide
    simp [h253_1]
  · by_cases hk8 : k < 8
    · have h253 : (253 : Nat).testBit k = true := by
        interval_cases k <;> first | exact absurd rfl hk1 | decide
      simp [hk1, h253]
    · have hge : 8 ≤ k := Nat.le_of_not_lt hk8
      have hpow : 2 ^ 8 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hge
      have hx0 : x.testBit k = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hx hpow)
      simp [hk1, hx0]

/-! ### Construction of `baseFamily = mainFamily ∪ aug1Family ∪ aug2Family` -/

/-- Fiber of `mainFamily` for a fixed mask `x ∈ XList`. -/
noncomputable def mainFiber (x : Nat) : Finset (Finset Block26Dom) :=
  (HMasks (x.testBit 0) ×ˢ HMasks (x.testBit 1)).image
    (fun p => mkSet26 (x >>> 2) (p.1 >>> 1) (p.2 >>> 1))

/-- Fiber of `aug1Family` for a fixed mask `x ∈ E1List` (empty in first pendant). -/
noncomputable def aug1Fiber (x : Nat) : Finset (Finset Block26Dom) :=
  (HMasks (x.testBit 1)).image (fun m2 => mkSet26 (x >>> 2) 0 (m2 >>> 1))

/-- Fiber of `aug2Family` for a fixed mask `x ∈ E2List` (empty in second pendant). -/
noncomputable def aug2Fiber (x : Nat) : Finset (Finset Block26Dom) :=
  (HMasks (x.testBit 0)).image (fun m1 => mkSet26 (x >>> 2) (m1 >>> 1) 0)

noncomputable def mainFamily : Finset (Finset Block26Dom) :=
  XFin.biUnion mainFiber

noncomputable def aug1Family : Finset (Finset Block26Dom) :=
  E1Fin.biUnion aug1Fiber

noncomputable def aug2Family : Finset (Finset Block26Dom) :=
  E2Fin.biUnion aug2Fiber

/-- The original 105,476 sets, before full-pendant augmentation. -/
noncomputable def baseFamily : Finset (Finset Block26Dom) :=
  mainFamily ∪ aug1Family ∪ aug2Family

/-- Tagged representation of membership in `baseFamily`. -/
private inductive Tag26
  | main (x m1 m2 : Nat) (hx : x ∈ XList) (hm1 : m1 ∈ HMasks (x.testBit 0)) (hm2 : m2 ∈ HMasks (x.testBit 1))
  | aug1 (x m2 : Nat) (hx : x ∈ E1List) (hm2 : m2 ∈ HMasks (x.testBit 1))
  | aug2 (x m1 : Nat) (hx : x ∈ E2List) (hm1 : m1 ∈ HMasks (x.testBit 0))

private def Tag26.toSet : Tag26 → Finset Block26Dom
  | .main x m1 m2 _ _ _ => mkSet26 (x >>> 2) (m1 >>> 1) (m2 >>> 1)
  | .aug1 x m2 _ _ => mkSet26 (x >>> 2) 0 (m2 >>> 1)
  | .aug2 x m1 _ _ => mkSet26 (x >>> 2) (m1 >>> 1) 0

private theorem mem_baseFamily_iff {S : Finset Block26Dom} :
    S ∈ baseFamily ↔ ∃ t : Tag26, t.toSet = S := by
  constructor
  · intro hS
    simp only [baseFamily, Finset.mem_union] at hS
    rcases hS with (hM | hA1) | hA2
    · unfold mainFamily at hM
      rcases Finset.mem_biUnion.mp hM with ⟨x, hx, hSx⟩
      unfold mainFiber at hSx
      rcases Finset.mem_image.mp hSx with ⟨⟨m1, m2⟩, hp, rfl⟩
      rcases Finset.mem_product.mp hp with ⟨hm1, hm2⟩
      exact ⟨Tag26.main x m1 m2 (mem_XFin.mp hx) hm1 hm2, rfl⟩
    · unfold aug1Family at hA1
      rcases Finset.mem_biUnion.mp hA1 with ⟨x, hx, hSx⟩
      unfold aug1Fiber at hSx
      rcases Finset.mem_image.mp hSx with ⟨m2, hm2, rfl⟩
      exact ⟨Tag26.aug1 x m2 (mem_E1Fin.mp hx) hm2, rfl⟩
    · unfold aug2Family at hA2
      rcases Finset.mem_biUnion.mp hA2 with ⟨x, hx, hSx⟩
      unfold aug2Fiber at hSx
      rcases Finset.mem_image.mp hSx with ⟨m1, hm1, rfl⟩
      exact ⟨Tag26.aug2 x m1 (mem_E2Fin.mp hx) hm1, rfl⟩
  · rintro ⟨t, rfl⟩
    cases t with
    | main x m1 m2 hx hm1 hm2 =>
      refine Finset.mem_union_left _ (Finset.mem_union_left _ ?_)
      unfold mainFamily mainFiber
      exact Finset.mem_biUnion.mpr ⟨x, mem_XFin.mpr hx,
        Finset.mem_image.mpr ⟨(m1, m2), Finset.mem_product.mpr ⟨hm1, hm2⟩, rfl⟩⟩
    | aug1 x m2 hx hm2 =>
      refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
      unfold aug1Family aug1Fiber
      exact Finset.mem_biUnion.mpr ⟨x, mem_E1Fin.mpr hx,
        Finset.mem_image.mpr ⟨m2, hm2, rfl⟩⟩
    | aug2 x m1 hx hm1 =>
      refine Finset.mem_union_right _ ?_
      unfold aug2Family aug2Fiber
      exact Finset.mem_biUnion.mpr ⟨x, mem_E2Fin.mpr hx,
        Finset.mem_image.mpr ⟨m1, hm1, rfl⟩⟩

/-! ### Strong sunflower-freeness of `baseFamily` -/

private theorem aug1_aug1_main_absurd {x₁ x₂ x₃ m2₁ m2₂ m2₃ : Nat}
    (hx₁ : x₁ ∈ E1List) (hx₂ : x₂ ∈ E1List) (hx₃ : x₃ ∈ XList)
    (hm2₁ : m2₁ ∈ HMasks (x₁.testBit 1)) (hm2₂ : m2₂ ∈ HMasks (x₂.testBit 1))
    (hm2₃ : m2₃ ∈ HMasks (x₃.testBit 1))
    (hflC : flowerMask (x₁ >>> 2) (x₂ >>> 2) (x₃ >>> 2) = true)
    (hfl2 : flowerMask (m2₁ >>> 1) (m2₂ >>> 1) (m2₃ >>> 1) = true) : False := by
  obtain ⟨hbit1, _⟩ := H_opp_flower_bit hm2₁ hm2₂ hm2₃ hfl2
  have hfl_proj : flowerMask x₁ x₂ (x₃ &&& 254) = true := by
    rw [flowerMask_eq_true_iff]
    intro k
    rw [testBit_and_254 (X_lt hx₃) k]
    match k with
    | 0 => rw [E1_bit0_false hx₁, E1_bit0_false hx₂]; simp
    | 1 => simp only [Nat.one_ne_zero, ↓reduceIte]; exact hbit1
    | k' + 2 =>
      simp only [Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte]
      have h' := (flowerMask_eq_true_iff _ _ _).mp hflC k'
      simp only [Nat.testBit_shiftRight] at h'
      rw [Nat.add_comm 2 k'] at h'
      exact h'
  by_cases heq : x₁ = x₂
  · subst heq
    have hsub := flowerMask_self_left hfl_proj
    have hf := E1_no_sub_X hx₁ hx₃
    rw [hsub] at hf
    exact Bool.noConfusion hf
  · have hf := E1_no_cross_X hx₁ hx₂ heq hx₃
    rw [hfl_proj] at hf
    exact Bool.noConfusion hf

private theorem aug2_aug2_main_absurd {x₁ x₂ x₃ m1₁ m1₂ m1₃ : Nat}
    (hx₁ : x₁ ∈ E2List) (hx₂ : x₂ ∈ E2List) (hx₃ : x₃ ∈ XList)
    (hm1₁ : m1₁ ∈ HMasks (x₁.testBit 0)) (hm1₂ : m1₂ ∈ HMasks (x₂.testBit 0))
    (hm1₃ : m1₃ ∈ HMasks (x₃.testBit 0))
    (hflC : flowerMask (x₁ >>> 2) (x₂ >>> 2) (x₃ >>> 2) = true)
    (hfl1 : flowerMask (m1₁ >>> 1) (m1₂ >>> 1) (m1₃ >>> 1) = true) : False := by
  obtain ⟨hbit0, _⟩ := H_opp_flower_bit hm1₁ hm1₂ hm1₃ hfl1
  have hfl_proj : flowerMask x₁ x₂ (x₃ &&& 253) = true := by
    rw [flowerMask_eq_true_iff]
    intro k
    rw [testBit_and_253 (X_lt hx₃) k]
    match k with
    | 0 => simp only [Nat.zero_ne_one, ↓reduceIte]; exact hbit0
    | 1 => rw [E2_bit1_false hx₁, E2_bit1_false hx₂]; simp
    | k' + 2 =>
      have hne1 : k' + 2 ≠ 1 := by omega
      simp only [hne1, ↓reduceIte]
      have h' := (flowerMask_eq_true_iff _ _ _).mp hflC k'
      simp only [Nat.testBit_shiftRight] at h'
      rw [Nat.add_comm 2 k'] at h'
      exact h'
  by_cases heq : x₁ = x₂
  · subst heq
    have hsub := flowerMask_self_left hfl_proj
    have hf := E2_no_sub_X hx₁ hx₃
    rw [hsub] at hf
    exact Bool.noConfusion hf
  · have hf := E2_no_cross_X hx₁ hx₂ heq hx₃
    rw [hfl_proj] at hf
    exact Bool.noConfusion hf

private theorem tag26_isInterEq_imp_eq {t₁ t₂ t₃ : Tag26}
    (hie : IsInterEq t₁.toSet t₂.toSet t₃.toSet) :
    t₁.toSet = t₂.toSet ∧ t₂.toSet = t₃.toSet := by
  cases t₁ with
  | main x₁ m1₁ m2₁ hx₁ hm1₁ hm2₁ =>
    have hc₁ := shift2_lt_64 (X_lt hx₁)
    have ha₁ := shift1_lt_1024 (mem_HMasks.mp hm1₁).1
    have hb₁ := shift1_lt_1024 (mem_HMasks.mp hm2₁).1
    cases t₂ with
    | main x₂ m1₂ m2₂ hx₂ hm1₂ hm2₂ =>
      have hc₂ := shift2_lt_64 (X_lt hx₂)
      have ha₂ := shift1_lt_1024 (mem_HMasks.mp hm1₂).1
      have hb₂ := shift1_lt_1024 (mem_HMasks.mp hm2₂).1
      cases t₃ with
      | main x₃ m1₃ m2₃ hx₃ hm1₃ hm2₃ =>
        obtain ⟨hflC, hfl1, hfl2⟩ := (mkSet26_isInterEq_iff hc₁ hc₂ ha₁ ha₂ hb₁ hb₂).mp hie
        obtain ⟨hb0, hm1eq⟩ := H_opp_flower_bit hm1₁ hm1₂ hm1₃ hfl1
        obtain ⟨hb1, hm2eq⟩ := H_opp_flower_bit hm2₁ hm2₂ hm2₃ hfl2
        obtain ⟨hx12, hx23⟩ := X_strongSF x₁ hx₁ x₂ hx₂ x₃ hx₃ (flowerMask_shift2_lift hflC hb0 hb1)
        subst hx12 hx23
        obtain ⟨e11, e12⟩ := hm1eq rfl rfl
        obtain ⟨e21, e22⟩ := hm2eq rfl rfl
        dsimp only [Tag26.toSet]
        rw [e11, e12, e21, e22]; exact ⟨rfl, rfl⟩
      | aug1 x₃ m2₃ hx₃ hm2₃ =>
        obtain ⟨_, hfl1, _⟩ := (mkSet26_isInterEq_iff hc₁ hc₂ ha₁ ha₂ hb₁ hb₂).mp hie
        exact False.elim (H_inter_kill_0 (mem_HMasks.mp hm1₁).1 (mem_HMasks.mp hm1₂).1 hfl1)
      | aug2 x₃ m1₃ hx₃ hm1₃ =>
        obtain ⟨_, _, hfl2⟩ := (mkSet26_isInterEq_iff hc₁ hc₂ ha₁ ha₂ hb₁ hb₂).mp hie
        exact False.elim (H_inter_kill_0 (mem_HMasks.mp hm2₁).1 (mem_HMasks.mp hm2₂).1 hfl2)
    | aug1 x₂ m2₂ hx₂ hm2₂ =>
      have hc₂ := shift2_lt_64 (E1_lt hx₂)
      have hb₂ := shift1_lt_1024 (mem_HMasks.mp hm2₂).1
      cases t₃ with
      | main x₃ m1₃ m2₃ hx₃ hm1₃ hm2₃ =>
        obtain ⟨_, hfl1, _⟩ := (mkSet26_isInterEq_iff hc₁ hc₂ ha₁ (by decide) hb₁ hb₂).mp hie
        rw [flowerMask_comm23] at hfl1
        exact False.elim (H_inter_kill_0 (mem_HMasks.mp hm1₁).1 (mem_HMasks.mp hm1₃).1 hfl1)
      | aug1 x₃ m2₃ hx₃ hm2₃ =>
        obtain ⟨hflC, _, hfl2⟩ := (mkSet26_isInterEq_iff hc₁ hc₂ ha₁ (by decide) hb₁ hb₂).mp hie
        rw [flowerMask_comm13] at hflC hfl2
        exact False.elim (aug1_aug1_main_absurd hx₃ hx₂ hx₁ hm2₃ hm2₂ hm2₁ hflC hfl2)
      | aug2 x₃ m1₃ hx₃ hm1₃ =>
        obtain ⟨_, hfl1, _⟩ := (mkSet26_isInterEq_iff hc₁ hc₂ ha₁ (by decide) hb₁ hb₂).mp hie
        rw [flowerMask_comm23] at hfl1
        exact False.elim (H_inter_kill_0 (mem_HMasks.mp hm1₁).1 (mem_HMasks.mp hm1₃).1 hfl1)
    | aug2 x₂ m1₂ hx₂ hm1₂ =>
      have hc₂ := shift2_lt_64 (E2_lt hx₂)
      have ha₂ := shift1_lt_1024 (mem_HMasks.mp hm1₂).1
      cases t₃ with
      | main x₃ m1₃ m2₃ hx₃ hm1₃ hm2₃ =>
        obtain ⟨_, _, hfl2⟩ := (mkSet26_isInterEq_iff hc₁ hc₂ ha₁ ha₂ hb₁ (by decide)).mp hie
        rw [flowerMask_comm23] at hfl2
        exact False.elim (H_inter_kill_0 (mem_HMasks.mp hm2₁).1 (mem_HMasks.mp hm2₃).1 hfl2)
      | aug1 x₃ m2₃ hx₃ hm2₃ =>
        obtain ⟨_, hfl1, _⟩ := (mkSet26_isInterEq_iff hc₁ hc₂ ha₁ ha₂ hb₁ (by decide)).mp hie
        exact False.elim (H_inter_kill_0 (mem_HMasks.mp hm1₁).1 (mem_HMasks.mp hm1₂).1 hfl1)
      | aug2 x₃ m1₃ hx₃ hm1₃ =>
        obtain ⟨hflC, hfl1, _⟩ := (mkSet26_isInterEq_iff hc₁ hc₂ ha₁ ha₂ hb₁ (by decide)).mp hie
        rw [flowerMask_comm13] at hflC hfl1
        exact False.elim (aug2_aug2_main_absurd hx₃ hx₂ hx₁ hm1₃ hm1₂ hm1₁ hflC hfl1)
  | aug1 x₁ m2₁ hx₁ hm2₁ =>
    have hc₁ := shift2_lt_64 (E1_lt hx₁)
    have hb₁ := shift1_lt_1024 (mem_HMasks.mp hm2₁).1
    cases t₂ with
    | main x₂ m1₂ m2₂ hx₂ hm1₂ hm2₂ =>
      have hc₂ := shift2_lt_64 (X_lt hx₂)
      have ha₂ := shift1_lt_1024 (mem_HMasks.mp hm1₂).1
      have hb₂ := shift1_lt_1024 (mem_HMasks.mp hm2₂).1
      cases t₃ with
      | main x₃ m1₃ m2₃ hx₃ hm1₃ hm2₃ =>
        obtain ⟨_, hfl1, _⟩ := (mkSet26_isInterEq_iff hc₁ hc₂ (by decide) ha₂ hb₁ hb₂).mp hie
        rw [flowerMask_comm13] at hfl1
        exact False.elim (H_inter_kill_0 (mem_HMasks.mp hm1₃).1 (mem_HMasks.mp hm1₂).1 hfl1)
      | aug1 x₃ m2₃ hx₃ hm2₃ =>
        obtain ⟨hflC, _, hfl2⟩ := (mkSet26_isInterEq_iff hc₁ hc₂ (by decide) ha₂ hb₁ hb₂).mp hie
        rw [flowerMask_comm23] at hflC hfl2
        exact False.elim (aug1_aug1_main_absurd hx₁ hx₃ hx₂ hm2₁ hm2₃ hm2₂ hflC hfl2)
      | aug2 x₃ m1₃ hx₃ hm1₃ =>
        obtain ⟨_, hfl1, _⟩ := (mkSet26_isInterEq_iff hc₁ hc₂ (by decide) ha₂ hb₁ hb₂).mp hie
        rw [flowerMask_comm13] at hfl1
        exact False.elim (H_inter_kill_0 (mem_HMasks.mp hm1₃).1 (mem_HMasks.mp hm1₂).1 hfl1)
    | aug1 x₂ m2₂ hx₂ hm2₂ =>
      have hc₂ := shift2_lt_64 (E1_lt hx₂)
      have hb₂ := shift1_lt_1024 (mem_HMasks.mp hm2₂).1
      cases t₃ with
      | main x₃ m1₃ m2₃ hx₃ hm1₃ hm2₃ =>
        obtain ⟨hflC, _, hfl2⟩ := (mkSet26_isInterEq_iff hc₁ hc₂ (by decide) (by decide) hb₁ hb₂).mp hie
        exact False.elim (aug1_aug1_main_absurd hx₁ hx₂ hx₃ hm2₁ hm2₂ hm2₃ hflC hfl2)
      | aug1 x₃ m2₃ hx₃ hm2₃ =>
        obtain ⟨hflC, _, hfl2⟩ := (mkSet26_isInterEq_iff hc₁ hc₂ (by decide) (by decide) hb₁ hb₂).mp hie
        obtain ⟨hb1, hm2eq⟩ := H_opp_flower_bit hm2₁ hm2₂ hm2₃ hfl2
        have hb0 : (x₁.testBit 0 && x₂.testBit 0) = (x₁.testBit 0 && x₃.testBit 0) ∧
            (x₁.testBit 0 && x₂.testBit 0) = (x₂.testBit 0 && x₃.testBit 0) := by
          rw [E1_bit0_false hx₁, E1_bit0_false hx₂, E1_bit0_false hx₃]; simp
        obtain ⟨hx12, hx23⟩ := E1_strongSF x₁ hx₁ x₂ hx₂ x₃ hx₃ (flowerMask_shift2_lift hflC hb0 hb1)
        subst hx12 hx23
        obtain ⟨e21, e22⟩ := hm2eq rfl rfl
        dsimp only [Tag26.toSet]
        rw [e21, e22]; exact ⟨rfl, rfl⟩
      | aug2 x₃ m1₃ hx₃ hm1₃ =>
        obtain ⟨_, _, hfl2⟩ := (mkSet26_isInterEq_iff hc₁ hc₂ (by decide) (by decide) hb₁ hb₂).mp hie
        exact False.elim (H_inter_kill_0 (mem_HMasks.mp hm2₁).1 (mem_HMasks.mp hm2₂).1 hfl2)
    | aug2 x₂ m1₂ hx₂ hm1₂ =>
      have hc₂ := shift2_lt_64 (E2_lt hx₂)
      have ha₂ := shift1_lt_1024 (mem_HMasks.mp hm1₂).1
      cases t₃ with
      | main x₃ m1₃ m2₃ hx₃ hm1₃ hm2₃ =>
        obtain ⟨_, hfl1, _⟩ := (mkSet26_isInterEq_iff hc₁ hc₂ (by decide) ha₂ hb₁ (by decide)).mp hie
        rw [flowerMask_comm13] at hfl1
        exact False.elim (H_inter_kill_0 (mem_HMasks.mp hm1₃).1 (mem_HMasks.mp hm1₂).1 hfl1)
      | aug1 x₃ m2₃ hx₃ hm2₃ =>
        obtain ⟨_, _, hfl2⟩ := (mkSet26_isInterEq_iff hc₁ hc₂ (by decide) ha₂ hb₁ (by decide)).mp hie
        rw [flowerMask_comm23] at hfl2
        exact False.elim (H_inter_kill_0 (mem_HMasks.mp hm2₁).1 (mem_HMasks.mp hm2₃).1 hfl2)
      | aug2 x₃ m1₃ hx₃ hm1₃ =>
        obtain ⟨_, hfl1, _⟩ := (mkSet26_isInterEq_iff hc₁ hc₂ (by decide) ha₂ hb₁ (by decide)).mp hie
        rw [flowerMask_comm13] at hfl1
        exact False.elim (H_inter_kill_0 (mem_HMasks.mp hm1₃).1 (mem_HMasks.mp hm1₂).1 hfl1)
  | aug2 x₁ m1₁ hx₁ hm1₁ =>
    have hc₁ := shift2_lt_64 (E2_lt hx₁)
    have ha₁ := shift1_lt_1024 (mem_HMasks.mp hm1₁).1
    cases t₂ with
    | main x₂ m1₂ m2₂ hx₂ hm1₂ hm2₂ =>
      have hc₂ := shift2_lt_64 (X_lt hx₂)
      have ha₂ := shift1_lt_1024 (mem_HMasks.mp hm1₂).1
      have hb₂ := shift1_lt_1024 (mem_HMasks.mp hm2₂).1
      cases t₃ with
      | main x₃ m1₃ m2₃ hx₃ hm1₃ hm2₃ =>
        obtain ⟨_, _, hfl2⟩ := (mkSet26_isInterEq_iff hc₁ hc₂ ha₁ ha₂ (by decide) hb₂).mp hie
        rw [flowerMask_comm13] at hfl2
        exact False.elim (H_inter_kill_0 (mem_HMasks.mp hm2₃).1 (mem_HMasks.mp hm2₂).1 hfl2)
      | aug1 x₃ m2₃ hx₃ hm2₃ =>
        obtain ⟨_, hfl1, _⟩ := (mkSet26_isInterEq_iff hc₁ hc₂ ha₁ ha₂ (by decide) hb₂).mp hie
        exact False.elim (H_inter_kill_0 (mem_HMasks.mp hm1₁).1 (mem_HMasks.mp hm1₂).1 hfl1)
      | aug2 x₃ m1₃ hx₃ hm1₃ =>
        obtain ⟨hflC, hfl1, _⟩ := (mkSet26_isInterEq_iff hc₁ hc₂ ha₁ ha₂ (by decide) hb₂).mp hie
        rw [flowerMask_comm23] at hflC hfl1
        exact False.elim (aug2_aug2_main_absurd hx₁ hx₃ hx₂ hm1₁ hm1₃ hm1₂ hflC hfl1)
    | aug1 x₂ m2₂ hx₂ hm2₂ =>
      have hc₂ := shift2_lt_64 (E1_lt hx₂)
      have hb₂ := shift1_lt_1024 (mem_HMasks.mp hm2₂).1
      cases t₃ with
      | main x₃ m1₃ m2₃ hx₃ hm1₃ hm2₃ =>
        obtain ⟨_, hfl1, _⟩ := (mkSet26_isInterEq_iff hc₁ hc₂ ha₁ (by decide) (by decide) hb₂).mp hie
        rw [flowerMask_comm23] at hfl1
        exact False.elim (H_inter_kill_0 (mem_HMasks.mp hm1₁).1 (mem_HMasks.mp hm1₃).1 hfl1)
      | aug1 x₃ m2₃ hx₃ hm2₃ =>
        obtain ⟨_, _, hfl2⟩ := (mkSet26_isInterEq_iff hc₁ hc₂ ha₁ (by decide) (by decide) hb₂).mp hie
        rw [flowerMask_comm13] at hfl2
        exact False.elim (H_inter_kill_0 (mem_HMasks.mp hm2₃).1 (mem_HMasks.mp hm2₂).1 hfl2)
      | aug2 x₃ m1₃ hx₃ hm1₃ =>
        obtain ⟨_, hfl1, _⟩ := (mkSet26_isInterEq_iff hc₁ hc₂ ha₁ (by decide) (by decide) hb₂).mp hie
        rw [flowerMask_comm23] at hfl1
        exact False.elim (H_inter_kill_0 (mem_HMasks.mp hm1₁).1 (mem_HMasks.mp hm1₃).1 hfl1)
    | aug2 x₂ m1₂ hx₂ hm1₂ =>
      have hc₂ := shift2_lt_64 (E2_lt hx₂)
      have ha₂ := shift1_lt_1024 (mem_HMasks.mp hm1₂).1
      cases t₃ with
      | main x₃ m1₃ m2₃ hx₃ hm1₃ hm2₃ =>
        obtain ⟨hflC, hfl1, _⟩ := (mkSet26_isInterEq_iff hc₁ hc₂ ha₁ ha₂ (by decide) (by decide)).mp hie
        exact False.elim (aug2_aug2_main_absurd hx₁ hx₂ hx₃ hm1₁ hm1₂ hm1₃ hflC hfl1)
      | aug1 x₃ m2₃ hx₃ hm2₃ =>
        obtain ⟨_, hfl1, _⟩ := (mkSet26_isInterEq_iff hc₁ hc₂ ha₁ ha₂ (by decide) (by decide)).mp hie
        exact False.elim (H_inter_kill_0 (mem_HMasks.mp hm1₁).1 (mem_HMasks.mp hm1₂).1 hfl1)
      | aug2 x₃ m1₃ hx₃ hm1₃ =>
        obtain ⟨hflC, hfl1, _⟩ := (mkSet26_isInterEq_iff hc₁ hc₂ ha₁ ha₂ (by decide) (by decide)).mp hie
        obtain ⟨hb0, hm1eq⟩ := H_opp_flower_bit hm1₁ hm1₂ hm1₃ hfl1
        have hb1 : (x₁.testBit 1 && x₂.testBit 1) = (x₁.testBit 1 && x₃.testBit 1) ∧
            (x₁.testBit 1 && x₂.testBit 1) = (x₂.testBit 1 && x₃.testBit 1) := by
          rw [E2_bit1_false hx₁, E2_bit1_false hx₂, E2_bit1_false hx₃]; simp
        obtain ⟨hx12, hx23⟩ := E2_strongSF x₁ hx₁ x₂ hx₂ x₃ hx₃ (flowerMask_shift2_lift hflC hb0 hb1)
        subst hx12 hx23
        obtain ⟨e11, e12⟩ := hm1eq rfl rfl
        dsimp only [Tag26.toSet]
        rw [e11, e12]; exact ⟨rfl, rfl⟩

private theorem base_strongSF : IsStrongSF baseFamily := by
  intro S₁ hS₁ S₂ hS₂ S₃ hS₃ hie
  rcases mem_baseFamily_iff.mp hS₁ with ⟨t₁, rfl⟩
  rcases mem_baseFamily_iff.mp hS₂ with ⟨t₂, rfl⟩
  rcases mem_baseFamily_iff.mp hS₃ with ⟨t₃, rfl⟩
  exact tag26_isInterEq_imp_eq hie


/-! ### Full-pendant augmentations

When one member has a full pendant, equal intersections force the other two
pendants to coincide. On the opposite (empty) pendant, at least one must be
empty, since all nonempty pendants intersect. Thus the only information needed
for this check is the core and, per pendant, empty / H-root class / full. -/

abbrev Profile := Nat × Nat × Nat

def extras : List Profile :=
  [(5, 1023, 0), (6, 1023, 0), (18, 1023, 0), (33, 1023, 0), (48, 1023, 0),
   (6, 0, 1023), (9, 0, 1023), (12, 0, 1023), (33, 0, 1023), (34, 0, 1023)]

def realize (t : Profile) := mkSet26 t.1 t.2.1 t.2.2

def extraFamily := extras.toFinset.image realize

noncomputable def block26Family := baseFamily ∪ extraFamily

private def hClass (b : Bool) : Nat := if b then 1 else 2

private def baseProfiles : List Profile :=
  XList.map (fun x => (x >>> 2, hClass (x.testBit 0), hClass (x.testBit 1))) ++
  E1List.map (fun x => (x >>> 2, 0, hClass (x.testBit 1))) ++
  E2List.map (fun x => (x >>> 2, hClass (x.testBit 0), 0))

private def profiles := baseProfiles ++ extras

private def slotClass (a : Nat) : Nat :=
  if a = 0 then 0 else if a = 1023 then 1023 else if H0List.contains a then 1 else 2

private def profile (t : Profile) : Profile := (t.1, slotClass t.2.1, slotClass t.2.2)

private theorem slotClass_H {m : Nat} {b : Bool} (hm : m ∈ HMasks b) :
    slotClass (m >>> 1) = hClass b := by
  have cert : HList.all (fun n => slotClass (n >>> 1) == hClass (!n.testBit 0)) = true := by
    decide +kernel
  obtain ⟨hn, hb⟩ := mem_HMasks.mp hm
  simpa only [beq_iff_eq, hb, Bool.not_not] using List.all_eq_true.mp cert m hn

private def ValidSlot (a : Nat) : Prop :=
  a = 0 ∨ a = 1023 ∨ ∃ m ∈ HList, a = m >>> 1

private def Valid (t : Profile) : Prop :=
  t.1 < 64 ∧ ValidSlot t.2.1 ∧ ValidSlot t.2.2

private theorem valid_H {m : Nat} {b : Bool} (hm : m ∈ HMasks b) : ValidSlot (m >>> 1) :=
  Or.inr (Or.inr ⟨m, (mem_HMasks.mp hm).1, rfl⟩)

private theorem slot_bound {a : Nat} (ha : ValidSlot a) : a < 1024 := by
  rcases ha with rfl | rfl | ⟨m, hm, rfl⟩
  · decide
  · decide
  · exact shift1_lt_1024 hm

private theorem base_repr {S : Finset Block26Dom} (h : S ∈ baseFamily) :
    ∃ t, Valid t ∧ profile t ∈ baseProfiles ∧ realize t = S := by
  obtain ⟨t, rfl⟩ := mem_baseFamily_iff.mp h
  cases t with
  | main x a b hx ha hb =>
    refine ⟨(x >>> 2, a >>> 1, b >>> 1), ⟨shift2_lt_64 (X_lt hx), valid_H ha, valid_H hb⟩, ?_, rfl⟩
    simp only [profile, slotClass_H ha, slotClass_H hb, baseProfiles, List.mem_append]
    exact Or.inl (Or.inl (List.mem_map_of_mem hx))
  | aug1 x b hx hb =>
    refine ⟨(x >>> 2, 0, b >>> 1), ⟨shift2_lt_64 (E1_lt hx), Or.inl rfl, valid_H hb⟩, ?_, rfl⟩
    simp only [profile, slotClass_H hb, baseProfiles, List.mem_append]
    exact Or.inl (Or.inr (List.mem_map_of_mem hx))
  | aug2 x a hx ha =>
    refine ⟨(x >>> 2, a >>> 1, 0), ⟨shift2_lt_64 (E2_lt hx), valid_H ha, Or.inl rfl⟩, ?_, rfl⟩
    simp only [profile, slotClass_H ha, baseProfiles, List.mem_append]
    exact Or.inr (List.mem_map_of_mem hx)

private theorem extra_repr {S : Finset Block26Dom} (h : S ∈ extraFamily) :
    ∃ t ∈ extras, realize t = S := by
  simpa only [extraFamily, Finset.mem_image, List.mem_toFinset] using h

private theorem extra_spec {t : Profile} (ht : t ∈ extras) :
    t.1 < 64 ∧ (t.2.1 = 0 ∨ t.2.1 = 1023) ∧ (t.2.2 = 0 ∨ t.2.2 = 1023) ∧
      profile t = t ∧ t ∉ baseProfiles := by
  have cert : ∀ u ∈ extras, u.1 < 64 ∧ (u.2.1 = 0 ∨ u.2.1 = 1023) ∧
      (u.2.2 = 0 ∨ u.2.2 = 1023) ∧ profile u = u ∧ u ∉ baseProfiles := by decide +kernel
  exact cert t ht

private theorem block_repr {S : Finset Block26Dom} (h : S ∈ block26Family) :
    ∃ t, Valid t ∧ profile t ∈ profiles ∧ realize t = S := by
  rcases Finset.mem_union.mp h with hb | he
  · obtain ⟨t, hv, hp, rfl⟩ := base_repr hb
    exact ⟨t, hv, List.mem_append_left _ hp, rfl⟩
  · obtain ⟨t, ht, rfl⟩ := extra_repr he
    obtain ⟨hc, ha, hb, hp, _⟩ := extra_spec ht
    exact ⟨t, ⟨hc, ha.imp_right Or.inl, hb.imp_right Or.inl⟩,
      hp.symm ▸ List.mem_append_right baseProfiles ht, rfl⟩

private theorem and_full {a : Nat} (ha : ValidSlot a) : 1023 &&& a = a := by
  rw [Nat.and_comm]
  change a &&& (2 ^ 10 - 1) = a
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (slot_bound ha)]

private theorem disjoint_slots {a b : Nat} (ha : ValidSlot a) (hb : ValidSlot b)
    (hd : a &&& b = 0) : a = 0 ∨ b = 0 := by
  rcases ha with h | rfl | ⟨m, hm, rfl⟩
  · exact Or.inl h
  · rw [and_full hb] at hd; exact Or.inr hd
  rcases hb with h | rfl | ⟨n, hn, rfl⟩
  · exact Or.inr h
  · rw [Nat.and_comm, and_full (Or.inr (Or.inr ⟨m, hm, rfl⟩))] at hd
    exact Or.inl hd
  · exact (H_inter hm hn hd).elim

private def compatible (x y z : Nat) : Bool :=
  if x = 0 then y == 0 || z == 0 else y == z

private theorem slot_compatible {x a b : Nat} (hx : x = 0 ∨ x = 1023)
    (ha : ValidSlot a) (hb : ValidSlot b) (hf : flowerMask x a b = true) :
    compatible x (slotClass a) (slotClass b) = true := by
  rw [flowerMask, Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at hf
  rcases hx with rfl | rfl
  · have hd : a &&& b = 0 := by simpa using hf.2.symm
    rcases disjoint_slots ha hb hd with rfl | rfl <;> simp [compatible, slotClass]
  · have h := hf.1
    rw [and_full ha, and_full hb] at h
    simp [compatible, h]

private def crossCheck (x y z : Profile) : Bool :=
  !(flowerMask x.1 y.1 z.1 && compatible x.2.1 y.2.1 z.2.1 &&
    compatible x.2.2 y.2.2 z.2.2) || (y == x && z == x)

private theorem cross_cert :
    extras.all (fun x => profiles.all (fun y => profiles.all (crossCheck x y))) = true := by
  decide +kernel

private theorem recover_slot {x a : Nat} (hx : x = 0 ∨ x = 1023) (h : slotClass a = x) :
    a = x := by
  unfold slotClass at h
  split_ifs at h <;> omega

private theorem recover_extra {x y : Profile} (hx : x ∈ extras) (h : profile y = x) : y = x := by
  obtain ⟨_, ha, hb, _⟩ := extra_spec hx
  have hc := congrArg Prod.fst h
  exact Prod.ext hc (Prod.ext
    (recover_slot ha (congrArg (fun t : Profile => t.2.1) h))
    (recover_slot hb (congrArg (fun t : Profile => t.2.2) h)))

private theorem extra_strong {A B C : Finset Block26Dom}
    (hA : A ∈ extraFamily) (hB : B ∈ block26Family) (hC : C ∈ block26Family)
    (hf : IsInterEq A B C) : A = B ∧ B = C := by
  obtain ⟨x, hx, rfl⟩ := extra_repr hA
  obtain ⟨y, ⟨yc, ya, yb⟩, hy, rfl⟩ := block_repr hB
  obtain ⟨z, ⟨_, za, zb⟩, hz, rfl⟩ := block_repr hC
  obtain ⟨xc, xa, xb, _⟩ := extra_spec hx
  obtain ⟨fc, fa, fb⟩ := (mkSet26_isInterEq_iff xc yc
    (slot_bound (xa.imp_right Or.inl)) (slot_bound ya)
    (slot_bound (xb.imp_right Or.inl)) (slot_bound yb)).mp hf
  have cert := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp cross_cert x hx)
    (profile y) hy) (profile z) hz
  simp only [crossCheck, profile, fc, slot_compatible xa ya za fa, slot_compatible xb yb zb fb,
    Bool.true_and, Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at cert
  rw [recover_extra hx cert.1, recover_extra hx cert.2]
  exact ⟨rfl, rfl⟩

theorem block26_strongSF : IsStrongSF block26Family := by
  intro A hA B hB C hC hf
  rcases Finset.mem_union.mp hA with ha | ha
  · rcases Finset.mem_union.mp hB with hb | hb
    · rcases Finset.mem_union.mp hC with hc | hc
      · exact base_strongSF A ha B hb C hc hf
      · have h : IsInterEq C A B := by
          unfold IsInterEq; rw [Finset.inter_comm C A, Finset.inter_comm C B]
          exact ⟨hf.1.symm.trans hf.2, hf.1.symm⟩
        obtain ⟨e, f⟩ := extra_strong hc hA hB h
        exact ⟨f, (e.trans f).symm⟩
    · have h : IsInterEq B A C := by
        unfold IsInterEq; rw [Finset.inter_comm B A]
        exact ⟨hf.2, hf.1⟩
      obtain ⟨e, f⟩ := extra_strong hb hA hC h
      exact ⟨e.symm, e.trans f⟩
  · exact extra_strong ha hB hC hf

theorem block26_sperner : IsSperner block26Family := by
  intro A hA B hB h
  exact (block26_strongSF A hA A hA B hB (by
    simp [IsInterEq, Finset.inter_eq_left.mpr h])).2

private theorem disj_base_extra : Disjoint baseFamily extraFamily := by
  apply Finset.disjoint_left.mpr
  intro S hs ht
  obtain ⟨x, ⟨xc, xa, xb⟩, hp, rfl⟩ := base_repr hs
  obtain ⟨y, hy, he⟩ := extra_repr ht
  obtain ⟨yc, ya, yb, hpy, hn⟩ := extra_spec hy
  obtain ⟨ec, ea, eb⟩ := mkSet26_inj yc xc (slot_bound (ya.imp_right Or.inl)) (slot_bound xa)
    (slot_bound (yb.imp_right Or.inl)) (slot_bound xb) he
  have e : y = x := Prod.ext ec (Prod.ext ea eb)
  rw [← e, hpy] at hp
  exact hn hp

/-- The verified `26`-point `2`-port Sperner strongly `3`-sunflower-free block. -/
noncomputable def block26 : TwoPortBlock Block26Dom where
  family := block26Family
  lp := leftPort26
  rp := rightPort26
  lp_ne_rp := leftPort26_ne_rightPort26
  sperner := block26_sperner
  strongSF := block26_strongSF

/-! ### Exact Port Counts `N = [[16010, 26421], [26421, 36634]]` -/

private theorem main_eq_imp_x {x₁ x₂ m1₁ m2₁ m1₂ m2₂ : Nat}
    (hx₁ : x₁ ∈ XList) (hx₂ : x₂ ∈ XList)
    (hm1₁ : m1₁ ∈ HMasks (x₁.testBit 0)) (hm2₁ : m2₁ ∈ HMasks (x₁.testBit 1))
    (hm1₂ : m1₂ ∈ HMasks (x₂.testBit 0)) (hm2₂ : m2₂ ∈ HMasks (x₂.testBit 1))
    (heq : mkSet26 (x₁ >>> 2) (m1₁ >>> 1) (m2₁ >>> 1) =
           mkSet26 (x₂ >>> 2) (m1₂ >>> 1) (m2₂ >>> 1)) :
    x₁ = x₂ ∧ m1₁ = m1₂ ∧ m2₁ = m2₂ := by
  have hc₁ := shift2_lt_64 (X_lt hx₁)
  have ha₁ := shift1_lt_1024 (mem_HMasks.mp hm1₁).1
  have hb₁ := shift1_lt_1024 (mem_HMasks.mp hm2₁).1
  obtain ⟨hsubC, hsub1, hsub2⟩ := (mkSet26_subset_iff hc₁ ha₁ hb₁).mp heq.subset
  obtain ⟨h0, h1eq⟩ := H_opp_sub_bit hm1₁ hm1₂ hsub1
  obtain ⟨h1, h2eq⟩ := H_opp_sub_bit hm2₁ hm2₂ hsub2
  have hxeq := X_sperner x₁ hx₁ x₂ hx₂ (subMask_shift2_lift hsubC h0 h1)
  subst hxeq
  exact ⟨rfl, h1eq rfl, h2eq rfl⟩

private theorem aug1_eq_imp_x {x₁ x₂ m2₁ m2₂ : Nat}
    (hx₁ : x₁ ∈ E1List) (hx₂ : x₂ ∈ E1List)
    (hm2₁ : m2₁ ∈ HMasks (x₁.testBit 1)) (hm2₂ : m2₂ ∈ HMasks (x₂.testBit 1))
    (heq : mkSet26 (x₁ >>> 2) 0 (m2₁ >>> 1) = mkSet26 (x₂ >>> 2) 0 (m2₂ >>> 1)) :
    x₁ = x₂ ∧ m2₁ = m2₂ := by
  have hc₁ := shift2_lt_64 (E1_lt hx₁)
  have hb₁ := shift1_lt_1024 (mem_HMasks.mp hm2₁).1
  obtain ⟨hsubC, _, hsub2⟩ := (mkSet26_subset_iff hc₁ (by decide : 0 < 1024) hb₁).mp heq.subset
  obtain ⟨h1, h2eq⟩ := H_opp_sub_bit hm2₁ hm2₂ hsub2
  have h0 : x₁.testBit 0 = true → x₂.testBit 0 = true := by
    rw [E1_bit0_false hx₁]; intro h; exact Bool.noConfusion h
  have hxeq := E1_sperner x₁ hx₁ x₂ hx₂ (subMask_shift2_lift hsubC h0 h1)
  subst hxeq
  exact ⟨rfl, h2eq rfl⟩

private theorem aug2_eq_imp_x {x₁ x₂ m1₁ m1₂ : Nat}
    (hx₁ : x₁ ∈ E2List) (hx₂ : x₂ ∈ E2List)
    (hm1₁ : m1₁ ∈ HMasks (x₁.testBit 0)) (hm1₂ : m1₂ ∈ HMasks (x₂.testBit 0))
    (heq : mkSet26 (x₁ >>> 2) (m1₁ >>> 1) 0 = mkSet26 (x₂ >>> 2) (m1₂ >>> 1) 0) :
    x₁ = x₂ ∧ m1₁ = m1₂ := by
  have hc₁ := shift2_lt_64 (E2_lt hx₁)
  have ha₁ := shift1_lt_1024 (mem_HMasks.mp hm1₁).1
  obtain ⟨hsubC, hsub1, _⟩ := (mkSet26_subset_iff hc₁ ha₁ (by decide : 0 < 1024)).mp heq.subset
  obtain ⟨h0, h1eq⟩ := H_opp_sub_bit hm1₁ hm1₂ hsub1
  have h1 : x₁.testBit 1 = true → x₂.testBit 1 = true := by
    rw [E2_bit1_false hx₁]; intro h; exact Bool.noConfusion h
  have hxeq := E2_sperner x₁ hx₁ x₂ hx₂ (subMask_shift2_lift hsubC h0 h1)
  subst hxeq
  exact ⟨rfl, h1eq rfl⟩

private theorem foldl_add_shift {α : Type*} (xs : List α) (f : α → Nat) (acc : Nat) :
    xs.foldl (fun a x => a + f x) acc = acc + xs.foldl (fun a x => a + f x) 0 := by
  induction xs generalizing acc with
  | nil => simp
  | cons x rest ih =>
    simp only [List.foldl_cons]
    rw [ih (acc + f x), ih (0 + f x)]
    omega

private theorem foldl_ite_eq_sum {xs : List Nat} (hnd : xs.Nodup) (P : Nat → Bool) (w : Nat → Nat) :
    xs.foldl (fun acc x => if P x then acc + w x else acc) 0 =
      xs.toFinset.sum (fun x => if P x then w x else 0) := by
  have h1 : ∀ acc, xs.foldl (fun a x => if P x then a + w x else a) acc =
      xs.foldl (fun a x => a + if P x then w x else 0) acc := by
    intro acc
    congr 1
    funext a x
    cases P x <;> simp
  rw [h1]
  clear h1
  induction xs with
  | nil => simp
  | cons x rest ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.foldl_cons, List.toFinset_cons]
    rw [foldl_add_shift rest (fun y => if P y then w y else 0) (0 + if P x then w x else 0),
        ih hnd.2, Finset.sum_insert (by simpa using hnd.1)]
    omega

private theorem portPred_mkSet26 (x h1 h2 : Nat) (p q : Bool) :
    (decide (leftPort26 ∈ mkSet26 (x >>> 2) h1 h2) == p &&
     decide (rightPort26 ∈ mkSet26 (x >>> 2) h1 h2) == q) =
    ((x.testBit 2 == p) && (x.testBit 3 == q)) := by
  have hL : decide (leftPort26 ∈ mkSet26 (x >>> 2) h1 h2) = x.testBit 2 := by
    cases hb : x.testBit 2 <;> simp [mkSet26_leftPort_mem, hb]
  have hR : decide (rightPort26 ∈ mkSet26 (x >>> 2) h1 h2) = x.testBit 3 := by
    cases hb : x.testBit 3 <;> simp [mkSet26_rightPort_mem, hb]
  rw [hL, hR]

private theorem mainFamily_port_card (p q : Bool) :
    (mainFamily.filter (fun S =>
      decide (leftPort26 ∈ S) == p && decide (rightPort26 ∈ S) == q)).card =
    XList.foldl (fun acc x =>
      if (x.testBit 2 == p) && (x.testBit 3 == q) then
        acc + hCount (x.testBit 0) * hCount (x.testBit 1)
      else acc) 0 := by
  rw [foldl_ite_eq_sum X_nodup, ← XFin_eq]
  unfold mainFamily
  rw [Finset.filter_biUnion, Finset.card_biUnion]
  · apply Finset.sum_congr rfl
    intro x hx
    have hxX : x ∈ XList := mem_XFin.mp hx
    by_cases hcond : ((x.testBit 2 == p) && (x.testBit 3 == q)) = true
    · simp only [hcond, ↓reduceIte]
      have hfilt : (mainFiber x).filter (fun S =>
          decide (leftPort26 ∈ S) == p && decide (rightPort26 ∈ S) == q) = mainFiber x := by
        apply Finset.filter_true_of_mem
        intro S hS
        unfold mainFiber at hS
        rcases Finset.mem_image.mp hS with ⟨pr, _, rfl⟩
        rw [portPred_mkSet26]; exact hcond
      rw [hfilt, mainFiber, Finset.card_image_of_injOn]
      · rw [Finset.card_product, HMasks_card, HMasks_card]
      · intro p₁ hp₁ p₂ hp₂ heq
        rcases Finset.mem_product.mp hp₁ with ⟨h1₁, h2₁⟩
        rcases Finset.mem_product.mp hp₂ with ⟨h1₂, h2₂⟩
        obtain ⟨_, e1, e2⟩ := main_eq_imp_x hxX hxX h1₁ h2₁ h1₂ h2₂ heq
        exact Prod.ext e1 e2
    · have hfilt : (mainFiber x).filter (fun S =>
          decide (leftPort26 ∈ S) == p && decide (rightPort26 ∈ S) == q) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro S hS
        unfold mainFiber at hS
        rcases Finset.mem_image.mp hS with ⟨pr, _, rfl⟩
        rw [portPred_mkSet26]; exact hcond
      rw [hfilt, Finset.card_empty]
      simp [hcond]
  · intro x₁ hx₁ x₂ hx₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro S hS₁ hS₂
    have h1 := (Finset.mem_filter.mp hS₁).1
    have h2 := (Finset.mem_filter.mp hS₂).1
    unfold mainFiber at h1 h2
    rcases Finset.mem_image.mp h1 with ⟨⟨m1₁, m2₁⟩, hp₁, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨⟨m1₂, m2₂⟩, hp₂, heq⟩
    rcases Finset.mem_product.mp hp₁ with ⟨hm1₁, hm2₁⟩
    rcases Finset.mem_product.mp hp₂ with ⟨hm1₂, hm2₂⟩
    exact hne (main_eq_imp_x (mem_XFin.mp hx₁) (mem_XFin.mp hx₂)
      hm1₁ hm2₁ hm1₂ hm2₂ heq.symm).1

private theorem aug1Family_port_card (p q : Bool) :
    (aug1Family.filter (fun S =>
      decide (leftPort26 ∈ S) == p && decide (rightPort26 ∈ S) == q)).card =
    E1List.foldl (fun acc x =>
      if (x.testBit 2 == p) && (x.testBit 3 == q) then
        acc + hCount (x.testBit 1)
      else acc) 0 := by
  rw [foldl_ite_eq_sum E1_nodup, ← E1Fin_eq]
  unfold aug1Family
  rw [Finset.filter_biUnion, Finset.card_biUnion]
  · apply Finset.sum_congr rfl
    intro x hx
    have hxE : x ∈ E1List := mem_E1Fin.mp hx
    by_cases hcond : ((x.testBit 2 == p) && (x.testBit 3 == q)) = true
    · simp only [hcond, ↓reduceIte]
      have hfilt : (aug1Fiber x).filter (fun S =>
          decide (leftPort26 ∈ S) == p && decide (rightPort26 ∈ S) == q) = aug1Fiber x := by
        apply Finset.filter_true_of_mem
        intro S hS
        unfold aug1Fiber at hS
        rcases Finset.mem_image.mp hS with ⟨m2, _, rfl⟩
        rw [portPred_mkSet26]; exact hcond
      rw [hfilt, aug1Fiber, Finset.card_image_of_injOn]
      · exact HMasks_card _
      · intro m₁ hm₁ m₂ hm₂ heq
        exact (aug1_eq_imp_x hxE hxE hm₁ hm₂ heq).2
    · have hfilt : (aug1Fiber x).filter (fun S =>
          decide (leftPort26 ∈ S) == p && decide (rightPort26 ∈ S) == q) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro S hS
        unfold aug1Fiber at hS
        rcases Finset.mem_image.mp hS with ⟨m2, _, rfl⟩
        rw [portPred_mkSet26]; exact hcond
      rw [hfilt, Finset.card_empty]
      simp [hcond]
  · intro x₁ hx₁ x₂ hx₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro S hS₁ hS₂
    have h1 := (Finset.mem_filter.mp hS₁).1
    have h2 := (Finset.mem_filter.mp hS₂).1
    unfold aug1Fiber at h1 h2
    rcases Finset.mem_image.mp h1 with ⟨m2₁, hm2₁, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨m2₂, hm2₂, heq⟩
    exact hne (aug1_eq_imp_x (mem_E1Fin.mp hx₁) (mem_E1Fin.mp hx₂)
      hm2₁ hm2₂ heq.symm).1

private theorem aug2Family_port_card (p q : Bool) :
    (aug2Family.filter (fun S =>
      decide (leftPort26 ∈ S) == p && decide (rightPort26 ∈ S) == q)).card =
    E2List.foldl (fun acc x =>
      if (x.testBit 2 == p) && (x.testBit 3 == q) then
        acc + hCount (x.testBit 0)
      else acc) 0 := by
  rw [foldl_ite_eq_sum E2_nodup, ← E2Fin_eq]
  unfold aug2Family
  rw [Finset.filter_biUnion, Finset.card_biUnion]
  · apply Finset.sum_congr rfl
    intro x hx
    have hxE : x ∈ E2List := mem_E2Fin.mp hx
    by_cases hcond : ((x.testBit 2 == p) && (x.testBit 3 == q)) = true
    · simp only [hcond, ↓reduceIte]
      have hfilt : (aug2Fiber x).filter (fun S =>
          decide (leftPort26 ∈ S) == p && decide (rightPort26 ∈ S) == q) = aug2Fiber x := by
        apply Finset.filter_true_of_mem
        intro S hS
        unfold aug2Fiber at hS
        rcases Finset.mem_image.mp hS with ⟨m1, _, rfl⟩
        rw [portPred_mkSet26]; exact hcond
      rw [hfilt, aug2Fiber, Finset.card_image_of_injOn]
      · exact HMasks_card _
      · intro m₁ hm₁ m₂ hm₂ heq
        exact (aug2_eq_imp_x hxE hxE hm₁ hm₂ heq).2
    · have hfilt : (aug2Fiber x).filter (fun S =>
          decide (leftPort26 ∈ S) == p && decide (rightPort26 ∈ S) == q) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro S hS
        unfold aug2Fiber at hS
        rcases Finset.mem_image.mp hS with ⟨m1, _, rfl⟩
        rw [portPred_mkSet26]; exact hcond
      rw [hfilt, Finset.card_empty]
      simp [hcond]
  · intro x₁ hx₁ x₂ hx₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro S hS₁ hS₂
    have h1 := (Finset.mem_filter.mp hS₁).1
    have h2 := (Finset.mem_filter.mp hS₂).1
    unfold aug2Fiber at h1 h2
    rcases Finset.mem_image.mp h1 with ⟨m1₁, hm1₁, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨m1₂, hm1₂, heq⟩
    exact hne (aug2_eq_imp_x (mem_E2Fin.mp hx₁) (mem_E2Fin.mp hx₂)
      hm1₁ hm1₂ heq.symm).1

private theorem disj_main_aug1 : Disjoint mainFamily aug1Family := by
  rw [Finset.disjoint_left]
  intro S hM hA
  unfold mainFamily at hM; unfold aug1Family at hA
  rcases Finset.mem_biUnion.mp hM with ⟨x₁, hx₁, hS₁⟩
  unfold mainFiber at hS₁
  rcases Finset.mem_image.mp hS₁ with ⟨⟨m1, m2⟩, hp, rfl⟩
  rcases Finset.mem_biUnion.mp hA with ⟨x₂, hx₂, hS₂⟩
  unfold aug1Fiber at hS₂
  rcases Finset.mem_image.mp hS₂ with ⟨m2', hm2', heq⟩
  have hm1 := (Finset.mem_product.mp hp).1
  have hm2 := (Finset.mem_product.mp hp).2
  have ⟨_, h1eq, _⟩ := mkSet26_inj (shift2_lt_64 (X_lt (mem_XFin.mp hx₁)))
    (shift2_lt_64 (E1_lt (mem_E1Fin.mp hx₂)))
    (shift1_lt_1024 (mem_HMasks.mp hm1).1) (by decide)
    (shift1_lt_1024 (mem_HMasks.mp hm2).1) (shift1_lt_1024 (mem_HMasks.mp hm2').1) heq.symm
  exact shift1_ne_zero (mem_HMasks.mp hm1).1 h1eq

private theorem disj_main_aug2 : Disjoint mainFamily aug2Family := by
  rw [Finset.disjoint_left]
  intro S hM hA
  unfold mainFamily at hM; unfold aug2Family at hA
  rcases Finset.mem_biUnion.mp hM with ⟨x₁, hx₁, hS₁⟩
  unfold mainFiber at hS₁
  rcases Finset.mem_image.mp hS₁ with ⟨⟨m1, m2⟩, hp, rfl⟩
  rcases Finset.mem_biUnion.mp hA with ⟨x₂, hx₂, hS₂⟩
  unfold aug2Fiber at hS₂
  rcases Finset.mem_image.mp hS₂ with ⟨m1', hm1', heq⟩
  have hm1 := (Finset.mem_product.mp hp).1
  have hm2 := (Finset.mem_product.mp hp).2
  have ⟨_, _, h2eq⟩ := mkSet26_inj (shift2_lt_64 (X_lt (mem_XFin.mp hx₁)))
    (shift2_lt_64 (E2_lt (mem_E2Fin.mp hx₂)))
    (shift1_lt_1024 (mem_HMasks.mp hm1).1) (shift1_lt_1024 (mem_HMasks.mp hm1').1)
    (shift1_lt_1024 (mem_HMasks.mp hm2).1) (by decide) heq.symm
  exact shift1_ne_zero (mem_HMasks.mp hm2).1 h2eq

private theorem disj_aug1_aug2 : Disjoint aug1Family aug2Family := by
  rw [Finset.disjoint_left]
  intro S hA1 hA2
  unfold aug1Family at hA1; unfold aug2Family at hA2
  rcases Finset.mem_biUnion.mp hA1 with ⟨x₁, hx₁, hS₁⟩
  unfold aug1Fiber at hS₁
  rcases Finset.mem_image.mp hS₁ with ⟨m2, hm2, rfl⟩
  rcases Finset.mem_biUnion.mp hA2 with ⟨x₂, hx₂, hS₂⟩
  unfold aug2Fiber at hS₂
  rcases Finset.mem_image.mp hS₂ with ⟨m1, hm1, heq⟩
  have ⟨_, _, h2eq⟩ := mkSet26_inj (shift2_lt_64 (E1_lt (mem_E1Fin.mp hx₁)))
    (shift2_lt_64 (E2_lt (mem_E2Fin.mp hx₂)))
    (by decide) (shift1_lt_1024 (mem_HMasks.mp hm1).1)
    (shift1_lt_1024 (mem_HMasks.mp hm2).1) (by decide) heq.symm
  exact shift1_ne_zero (mem_HMasks.mp hm2).1 h2eq

def extraCount (p q : Bool) : Nat :=
  (extraFamily.filter (fun S => decide (leftPort26 ∈ S) == p && decide (rightPort26 ∈ S) == q)).card

theorem block26_portCount_eq (p q : Bool) :
    block26.portCount p q = totalPortCount p q + extraCount p q := by
  unfold TwoPortBlock.portCount block26 block26Family totalPortCount extraCount
  dsimp only
  rw [Finset.filter_union, Finset.card_union_of_disjoint
    (disj_base_extra.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
  unfold baseFamily
  rw [Finset.filter_union]
  have hd12 : Disjoint (mainFamily ∪ aug1Family) aug2Family :=
    Finset.disjoint_union_left.mpr ⟨disj_main_aug2, disj_aug1_aug2⟩
  rw [Finset.card_union_of_disjoint (hd12.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
      Finset.filter_union,
      Finset.card_union_of_disjoint (disj_main_aug1.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
      mainFamily_port_card, aug1Family_port_card, aug2Family_port_card]

theorem block26_port_00 : block26.portCount false false = 16010 := by
  rw [block26_portCount_eq, cert_port_00]; decide +kernel

theorem block26_port_01 : block26.portCount false true = 26421 := by
  rw [block26_portCount_eq, cert_port_01]; decide +kernel

theorem block26_port_10 : block26.portCount true false = 26421 := by
  rw [block26_portCount_eq, cert_port_10]; decide +kernel

theorem block26_port_11 : block26.portCount true true = 36634 := by
  rw [block26_portCount_eq, cert_port_11]; decide +kernel

theorem card_block26Family : block26Family.card = 105486 := by
  have total (B : TwoPortBlock Block26Dom) :
      (B.portCount false false + B.portCount false true) +
      (B.portCount true false + B.portCount true true) = B.family.card := by
    rw [B.row_sum, B.row_sum, card_split_port]
  change block26.family.card = _
  rw [← total, block26_port_00, block26_port_01, block26_port_10, block26_port_11]

end C49aSunflower.Block26
