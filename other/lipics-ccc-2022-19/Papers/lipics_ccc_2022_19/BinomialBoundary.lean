/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Lecomte, Prasanna Ramakrishnan, and
   Li-Yang Tan, "The Composition Complexity of Majority", lipics-ccc-2022-19, DOI:
   https://doi.org/10.4230/LIPIcs.CCC.2022.19. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_ccc_2022_19.Defs
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Central Binomial Window and Boundary Bounds for "The Composition Complexity of Majority"

This module formalizes the combinatorial properties of the central Hamming-weight window `D`
used in Section 4.2 (proof of Theorem 28) of Lecomte, Ramakrishnan, and Tan (CCC 2022):
exact layer cardinalities, window nonemptiness, the deficit bound `n - log₂ |D| ≤ log₂(n + 1)`,
and the unimodal hypercube boundary bound `Pr_{X ~ D}[X^{⊕ i} ∉ D] ≤ 2 / (2R + 2) ≤ 1 / R`.

All proofs use standard Lean axioms via Mathlib.
-/

public section

namespace Papers.lipics_ccc_2022_19

/-- The central Hamming-weight window `{x ∈ {0,1}^n | ⌈n/2⌉ - R - 1 ≤ |x| ≤ ⌈n/2⌉ + R}`
used in Section 4.2 (proof of Theorem 28). -/
def centralWindow (n R : ℕ) : Finset (Fin n → Bool) :=
  Finset.univ.filter fun x =>
    (n + 1) / 2 - R - 1 ≤ hammingWeight x ∧ hammingWeight x ≤ (n + 1) / 2 + R

theorem mem_centralWindow_iff {n R : ℕ} {x : Fin n → Bool} :
    x ∈ centralWindow n R ↔
      (n + 1) / 2 - R - 1 ≤ hammingWeight x ∧ hammingWeight x ≤ (n + 1) / 2 + R := by
  simp [centralWindow]

theorem card_filter_hammingWeight_eq (n w : ℕ) :
    (Finset.univ.filter fun x : Fin n → Bool => hammingWeight x = w).card = Nat.choose n w := by
  have hcard :
      (Finset.univ.filter fun x : Fin n → Bool => hammingWeight x = w).card =
        (Finset.powersetCard w (Finset.univ : Finset (Fin n))).card := by
    refine Finset.card_bij (fun x _ => Finset.univ.filter fun i => x i = true) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      exact Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, by rwa [← hammingWeight_eq_card]⟩
    · intro x₁ _ x₂ _ h
      ext i
      have hi : i ∈ (Finset.univ.filter fun j => x₁ j = true) ↔
          i ∈ (Finset.univ.filter fun j => x₂ j = true) := by rw [h]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      cases hx₁ : x₁ i <;> cases hx₂ : x₂ i <;> simp_all
    · intro S hS
      obtain ⟨_, hScard⟩ := Finset.mem_powersetCard.mp hS
      refine ⟨fun i => decide (i ∈ S), ?_, ?_⟩
      · have hfilter : (Finset.univ.filter fun i => decide (i ∈ S) = true) = S := by
          ext i
          simp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hammingWeight_eq_card, hfilter, hScard]
      · ext i
        simp
  rw [hcard, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

theorem card_centralWindow_eq_sum {n R : ℕ}
    (hlo : R + 1 ≤ (n + 1) / 2) (hhi : (n + 1) / 2 + R ≤ n) :
    (centralWindow n R).card =
      ∑ w ∈ Finset.Icc ((n + 1) / 2 - R - 1) ((n + 1) / 2 + R), Nat.choose n w := by
  have hb : (n + 1) / 2 + R = (n + 1) / 2 - R - 1 + (2 * R + 1) := by omega
  have hIcc : Finset.Icc ((n + 1) / 2 - R - 1) ((n + 1) / 2 + R) =
      (Finset.range (n + 1)).filter fun w =>
        (n + 1) / 2 - R - 1 ≤ w ∧ w ≤ (n + 1) / 2 - R - 1 + (2 * R + 1) := by
    ext w
    simp only [Finset.mem_Icc, Finset.mem_filter, Finset.mem_range]
    constructor
    · intro ⟨hw1, hw2⟩
      exact ⟨Nat.lt_succ_of_le (hw2.trans hhi), hw1, hb ▸ hw2⟩
    · rintro ⟨_, hw1, hw2⟩
      exact ⟨hw1, hb.symm ▸ hw2⟩
  have hpart : centralWindow n R =
      (Finset.Icc ((n + 1) / 2 - R - 1) ((n + 1) / 2 + R)).biUnion
        fun w => Finset.univ.filter fun x : Fin n → Bool => hammingWeight x = w := by
    rw [hIcc]
    ext x
    simp only [mem_centralWindow_iff, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
      Finset.mem_range, true_and]
    constructor
    · rintro ⟨hx1, hx2⟩
      exact ⟨hammingWeight x,
        ⟨Nat.lt_succ_of_le (hammingWeight_le x), hx1, hb ▸ hx2⟩, rfl⟩
    · rintro ⟨w, ⟨_, hw1, hw2⟩, rfl⟩
      exact ⟨hw1, hb.symm ▸ hw2⟩
  rw [hpart, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun w _ => card_filter_hammingWeight_eq n w
  · intro w₁ _ w₂ _ hne
    refine Finset.disjoint_left.mpr fun x hx₁ hx₂ => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
    exact hne (hx₁.symm.trans hx₂)

theorem choose_ceil_le_card_centralWindow (n R : ℕ) :
    Nat.choose n ((n + 1) / 2) ≤ (centralWindow n R).card := by
  rw [← card_filter_hammingWeight_eq n ((n + 1) / 2)]
  refine Finset.card_le_card fun x hx => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
  rw [mem_centralWindow_iff, hx]
  omega

theorem centralWindow_nonempty (n R : ℕ) : (centralWindow n R).Nonempty := by
  rw [← Finset.card_pos]
  have hpos : 0 < Nat.choose n ((n + 1) / 2) := Nat.choose_pos (by omega)
  exact hpos.trans_le (choose_ceil_le_card_centralWindow n R)

private theorem choose_half_eq_choose_ceil (n : ℕ) :
    Nat.choose n (n / 2) = Nat.choose n ((n + 1) / 2) := by
  have hsub : n - n / 2 = (n + 1) / 2 := by omega
  rw [← hsub, Nat.choose_symm (by omega)]

theorem two_pow_le_succ_mul_choose_ceil (n : ℕ) :
    2 ^ n ≤ (n + 1) * Nat.choose n ((n + 1) / 2) := by
  rw [← Nat.sum_range_choose n]
  calc
    ∑ w ∈ Finset.range (n + 1), Nat.choose n w
      ≤ ∑ _w ∈ Finset.range (n + 1), Nat.choose n ((n + 1) / 2) := by
        refine Finset.sum_le_sum fun w _ => ?_
        rw [← choose_half_eq_choose_ceil n]
        exact Nat.choose_le_middle w n
    _ = (n + 1) * Nat.choose n ((n + 1) / 2) := by simp

theorem sub_logb_card_centralWindow_le (n R : ℕ) :
    (n : ℝ) - Real.logb 2 ((centralWindow n R).card : ℝ) ≤ Real.logb 2 (n + 1 : ℝ) := by
  have hcard_pos : (0 : ℝ) < ((centralWindow n R).card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr (centralWindow_nonempty n R))
  have hpow : (2 : ℝ) ^ n ≤ (n + 1 : ℝ) * ((centralWindow n R).card : ℝ) := by
    have hnat : 2 ^ n ≤ (n + 1) * (centralWindow n R).card :=
      (two_pow_le_succ_mul_choose_ceil n).trans
        (Nat.mul_le_mul_left (n + 1) (choose_ceil_le_card_centralWindow n R))
    exact_mod_cast hnat
  have hlog : (n : ℝ) ≤ Real.logb 2 ((n + 1 : ℝ) * ((centralWindow n R).card : ℝ)) := by
    calc
      (n : ℝ) = Real.logb 2 ((2 : ℝ) ^ n) := by
        rw [Real.logb_pow]
        simp
      _ ≤ Real.logb 2 ((n + 1 : ℝ) * ((centralWindow n R).card : ℝ)) :=
        Real.logb_le_logb_of_le (by norm_num) (by positivity) hpow
  rw [Real.logb_mul (by positivity) hcard_pos.ne'] at hlog
  linarith

private theorem choose_le_succ_of_succ_le_ceil {n k : ℕ} (hk : k + 1 ≤ (n + 1) / 2) :
    Nat.choose n k ≤ Nat.choose n (k + 1) := by
  have hle : k + 1 ≤ n - k := by omega
  have heq : Nat.choose n (k + 1) * (k + 1) = Nat.choose n k * (n - k) := by
    simpa [Nat.mul_comm] using Nat.choose_succ_right_eq n k
  have hmul : Nat.choose n k * (k + 1) ≤ Nat.choose n (k + 1) * (k + 1) := by
    rw [heq]
    exact Nat.mul_le_mul_left _ hle
  exact Nat.le_of_mul_le_mul_right hmul (Nat.succ_pos k)

private theorem choose_le_of_le_ceil {n k₁ k₂ : ℕ} (h12 : k₁ ≤ k₂) (hk₂ : k₂ ≤ (n + 1) / 2) :
    Nat.choose n k₁ ≤ Nat.choose n k₂ := by
  induction h12 with
  | refl => exact le_rfl
  | @step m hm ih =>
    exact (ih (by omega)).trans (choose_le_succ_of_succ_le_ceil hk₂)

private theorem boundary_filter_card_le {n R : ℕ} (i : Fin n) :
    ((centralWindow n R).filter fun x => flipBit x i ∉ centralWindow n R).card ≤
      Nat.choose n ((n + 1) / 2 - R - 1) + Nat.choose n ((n + 1) / 2 + R) := by
  set a := (n + 1) / 2 - R - 1
  set b := (n + 1) / 2 + R
  have hsub : (centralWindow n R).filter (fun x => flipBit x i ∉ centralWindow n R) ⊆
      (Finset.univ.filter fun x : Fin n → Bool => hammingWeight x = a) ∪
      (Finset.univ.filter fun x : Fin n → Bool => hammingWeight x = b) := by
    intro x hx
    simp only [Finset.mem_filter, mem_centralWindow_iff] at hx
    rcases hx with ⟨⟨hax, hxb⟩, hflip⟩
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    cases hxi : x i
    · have hw := hammingWeight_flipBit_of_false hxi
      right
      omega
    · have hw := hammingWeight_flipBit_of_true hxi
      left
      omega
  calc
    ((centralWindow n R).filter fun x => flipBit x i ∉ centralWindow n R).card
      ≤ ((Finset.univ.filter fun x : Fin n → Bool => hammingWeight x = a) ∪
          (Finset.univ.filter fun x : Fin n → Bool => hammingWeight x = b)).card :=
        Finset.card_le_card hsub
    _ ≤ (Finset.univ.filter fun x : Fin n → Bool => hammingWeight x = a).card +
          (Finset.univ.filter fun x : Fin n → Bool => hammingWeight x = b).card :=
        Finset.card_union_le _ _
    _ = Nat.choose n a + Nat.choose n b := by
        rw [card_filter_hammingWeight_eq, card_filter_hammingWeight_eq]

private theorem choose_endpoints_le_interior {n R w : ℕ}
    (hlo : R + 1 ≤ (n + 1) / 2) (hhi : (n + 1) / 2 + R ≤ n)
    (hw : w ∈ Finset.Icc ((n + 1) / 2 - R) ((n + 1) / 2 + R - 1)) :
    max (Nat.choose n ((n + 1) / 2 - R - 1)) (Nat.choose n ((n + 1) / 2 + R)) ≤
      Nat.choose n w := by
  set a := (n + 1) / 2 - R - 1
  set b := (n + 1) / 2 + R
  simp only [Finset.mem_Icc] at hw
  have hsym_b : Nat.choose n b = Nat.choose n (n - b) :=
    (Nat.choose_symm hhi).symm
  rw [hsym_b]
  refine max_le ?_ ?_
  · by_cases hwm : w ≤ (n + 1) / 2
    · exact choose_le_of_le_ceil (by omega) hwm
    · have hwn : w ≤ n := by omega
      rw [← Nat.choose_symm hwn]
      exact choose_le_of_le_ceil (by omega) (by omega)
  · by_cases hwm : w ≤ (n + 1) / 2
    · exact choose_le_of_le_ceil (by omega) hwm
    · have hwn : w ≤ n := by omega
      rw [← Nat.choose_symm hwn]
      exact choose_le_of_le_ceil (by omega) (by omega)

theorem probFlipOut_centralWindow_le {n R : ℕ} (hR : 1 ≤ R)
    (hlo : R + 1 ≤ (n + 1) / 2) (hhi : (n + 1) / 2 + R ≤ n) (i : Fin n) :
    probFlipOut (centralWindow n R) i ≤ (2 : ℝ) / (2 * (R : ℝ) + 2) := by
  set a := (n + 1) / 2 - R - 1
  set b := (n + 1) / 2 + R
  set mid := Finset.Icc ((n + 1) / 2 - R) ((n + 1) / 2 + R - 1)
  have hab : a < b := by omega
  have ha_not : a ∉ mid := by simp [mid, a]; omega
  have hb_not : b ∉ mid := by simp [mid, b]; omega
  have hsub_icc : insert a (insert b mid) ⊆ Finset.Icc a b := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_Icc, mid] at hw ⊢
    rcases hw with rfl | rfl | ⟨hw1, hw2⟩ <;> omega
  have hsum_split :
      Nat.choose n a + Nat.choose n b + ∑ w ∈ mid, Nat.choose n w ≤
        ∑ w ∈ Finset.Icc a b, Nat.choose n w := by
    have hdisj := Finset.sum_le_sum_of_subset (f := Nat.choose n) hsub_icc
    rw [Finset.sum_insert (by simp [hab.ne, ha_not]), Finset.sum_insert hb_not] at hdisj
    omega
  set M := max (Nat.choose n a) (Nat.choose n b)
  set m := min (Nat.choose n a) (Nat.choose n b)
  have hmid_card : mid.card = 2 * R := by
    simp only [mid, Nat.card_Icc]
    omega
  have hmid_ge : 2 * R * M ≤ ∑ w ∈ mid, Nat.choose n w := by
    calc
      2 * R * M = ∑ _w ∈ mid, M := by rw [Finset.sum_const, hmid_card, smul_eq_mul]
      _ ≤ ∑ w ∈ mid, Nat.choose n w :=
        Finset.sum_le_sum fun w hw => choose_endpoints_le_interior hlo hhi hw
  have hcard_ge : (R + 1) * (Nat.choose n a + Nat.choose n b) ≤ (centralWindow n R).card := by
    rw [card_centralWindow_eq_sum hlo hhi]
    have hadd : Nat.choose n a + Nat.choose n b = m + M := (min_add_max _ _).symm
    have hmM : m ≤ M := min_le_max
    have hmul_le : (R + 1) * (m + M) ≤ (m + M) + 2 * R * M := by
      have hRm : R * m ≤ R * M := Nat.mul_le_mul_left R hmM
      linarith
    calc
      (R + 1) * (Nat.choose n a + Nat.choose n b)
        = (R + 1) * (m + M) := by rw [hadd]
      _ ≤ (m + M) + 2 * R * M := hmul_le
      _ ≤ Nat.choose n a + Nat.choose n b + ∑ w ∈ mid, Nat.choose n w := by omega
      _ ≤ ∑ w ∈ Finset.Icc a b, Nat.choose n w := hsum_split
  have hnum_le :
      ((centralWindow n R).filter fun x => flipBit x i ∉ centralWindow n R).card * (R + 1) ≤
        (centralWindow n R).card := by
    calc
      ((centralWindow n R).filter fun x => flipBit x i ∉ centralWindow n R).card * (R + 1)
        ≤ (Nat.choose n a + Nat.choose n b) * (R + 1) :=
          Nat.mul_le_mul_right (R + 1) (boundary_filter_card_le i)
      _ = (R + 1) * (Nat.choose n a + Nat.choose n b) := Nat.mul_comm _ _
      _ ≤ (centralWindow n R).card := hcard_ge
  have hcard_pos : (0 : ℝ) < ((centralWindow n R).card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr (centralWindow_nonempty n R))
  have hR1_pos : (0 : ℝ) < (R : ℝ) + 1 := by positivity
  have hcast :
      (((centralWindow n R).filter fun x => flipBit x i ∉ centralWindow n R).card : ℝ) *
          ((R : ℝ) + 1) ≤
        ((centralWindow n R).card : ℝ) := by
    exact_mod_cast hnum_le
  rw [probFlipOut_eq, div_le_iff₀ hcard_pos]
  calc
    (((centralWindow n R).filter fun x => flipBit x i ∉ centralWindow n R).card : ℝ)
      ≤ ((centralWindow n R).card : ℝ) / ((R : ℝ) + 1) := (le_div_iff₀ hR1_pos).mpr hcast
    _ = (2 : ℝ) / (2 * (R : ℝ) + 2) * ((centralWindow n R).card : ℝ) := by
      field_simp

theorem probFlipOut_centralWindow_le_inv {n R : ℕ} (hR : 1 ≤ R)
    (hlo : R + 1 ≤ (n + 1) / 2) (hhi : (n + 1) / 2 + R ≤ n) (i : Fin n) :
    probFlipOut (centralWindow n R) i ≤ ((R : ℝ))⁻¹ := by
  have h1 := probFlipOut_centralWindow_le hR hlo hhi i
  have hR_pos : (0 : ℝ) < (R : ℝ) := by positivity
  have h2 : (2 : ℝ) / (2 * (R : ℝ) + 2) ≤ ((R : ℝ))⁻¹ := by
    rw [div_le_iff₀ (by positivity)]
    have hmul : (2 : ℝ) ≤ (R : ℝ)⁻¹ * (2 * (R : ℝ) + 2) := by
      have : (R : ℝ)⁻¹ * (2 * (R : ℝ) + 2) = 2 + 2 * (R : ℝ)⁻¹ := by
        field_simp
      rw [this]
      linarith [inv_pos.mpr hR_pos]
    exact hmul
  exact h1.trans h2

end Papers.lipics_ccc_2022_19
