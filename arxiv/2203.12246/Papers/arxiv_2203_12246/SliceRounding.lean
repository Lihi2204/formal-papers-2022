module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhihuai Chen, Siyao Guo, Qian Li, Chengyu
   Lin, Xiaoming Sun, "New Distinguishers for Negation-Limited Weak Pseudorandom Functions",
   arXiv:2203.12246, https://arxiv.org/abs/2203.12246. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Computability.Circuit.Boolean.Basic
public import Cslib.Computability.Circuit.Synthesis
public import Cslib.MachineLearning.PACLearning.Defs
public import CslibFrontier.Computability.Circuit.Boolean.Word
public import CslibFrontier.MachineLearning.UniformLearning.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2203_12246.CircuitArith
public import Papers.arxiv_2203_12246.SliceBasis
public import Papers.arxiv_2203_12246.SliceEstimator
public import Papers.arxiv_2203_12246.SliceFourier

import Cslib.Probability.PMF
import CslibFrontier.Computability.Circuit.Boolean.Synthesis
import CslibFrontier.Probability.PMF.Event
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.BitVec
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Slice Threshold Rounding and Fixed-Point Weak Learner Circuit

This module formalizes Claim 5.2 (`lem:learn`, `paper.tex:548-559`) on randomized threshold
rounding over Boolean slices, its discrete grid corollary, and the fixed-point De Morgan circuit
construction for Algorithm 2 (`alg:learner`, `paper.tex:495-539`).

## Main definitions

* `Papers.arxiv_2203_12246.sliceL1Norm`, `sliceError`: slice `L¹` norm and misclassification rate.
* `Papers.arxiv_2203_12246.packSamplesAndQuery`: bitstring encoding of labeled examples and a
  query point.
* `Papers.arxiv_2203_12246.sliceWeakLearner`: fixed-point De Morgan circuit learner implementing
  Algorithm 2 (`alg:learner`).

## Main results

* `Papers.arxiv_2203_12246.randomized_threshold_rounding_le`: Claim 5.2 (`lem:learn`).
* `Papers.arxiv_2203_12246.grid_threshold_rounding_le`: discrete `K`-point threshold rounding.
* `Papers.arxiv_2203_12246.exists_circuit_sliceWeakLearner`: De Morgan circuit gate bound for
  Algorithm 2.
-/

public section

namespace Papers.arxiv_2203_12246

open Cslib Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean
open Cslib.MachineLearning.UniformLearning Cslib.MachineLearning.PACLearning Cslib.Probability
open Finset MeasureTheory Real
open scoped BigOperators

/-! ### Slice `L¹` norm, slice error, and Claim 5.2 (`lem:learn`) -/

/-- The normalized `L¹` norm `‖f‖₁ = E_{x ∈ Slice n r}[|f x|]` on `Slice n r`. -/
noncomputable def sliceL1Norm {n r : ℕ} (f : Slice n r → ℝ) : ℝ :=
  (∑ x : Slice n r, |f x|) / (n.choose r : ℝ)

/-- Formula characterization of `sliceL1Norm`. -/
theorem sliceL1Norm_eq_sum_div {n r : ℕ} (f : Slice n r → ℝ) :
    sliceL1Norm f = (∑ x : Slice n r, |f x|) / (n.choose r : ℝ) := by rfl

/-- Nonnegativity of `sliceL1Norm`. -/
theorem sliceL1Norm_nonneg {n r : ℕ} (f : Slice n r → ℝ) : 0 ≤ sliceL1Norm f :=
  div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (Nat.cast_nonneg _)

/-- Cauchy–Schwarz on `Slice n r`: `‖f‖₁ ≤ ‖f‖₂ = √(sliceNormSq f)`. -/
theorem sliceL1Norm_le_sqrt_sliceNormSq {n r : ℕ} (hr : r ≤ n) (f : Slice n r → ℝ) :
    sliceL1Norm f ≤ Real.sqrt (sliceNormSq f) := by
  have hch_pos : (0 : ℝ) < (n.choose r : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hr)
  refine Real.le_sqrt_of_sq_le ?_
  rw [sliceL1Norm_eq_sum_div, sliceNormSq_eq_inner, sliceInner_eq_sum_div, div_pow]
  have hcs : (∑ x : Slice n r, |f x|) ^ 2 ≤
      (n.choose r : ℝ) * ∑ x : Slice n r, f x * f x := by
    have hnonneg : (0 : ℝ) ≤
        ∑ x : Slice n r, ∑ y : Slice n r, (|f x| - |f y|) ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hexpand : ∑ x : Slice n r, ∑ y : Slice n r, (|f x| - |f y|) ^ 2 =
        2 * (n.choose r : ℝ) * (∑ x : Slice n r, f x * f x) -
          2 * (∑ x : Slice n r, |f x|) ^ 2 := by
      have hterm : ∀ x y : Slice n r,
          (|f x| - |f y|) ^ 2 = f x * f x + f y * f y - 2 * |f x| * |f y| := by
        intro x y
        have hx : |f x| ^ 2 = f x * f x := by rw [sq_abs, sq]
        have hy : |f y| ^ 2 = f y * f y := by rw [sq_abs, sq]
        nlinarith
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, card_slice, nsmul_eq_mul]
      have hmul : ∑ x : Slice n r, ∑ y : Slice n r, 2 * |f x| * |f y| =
          2 * (∑ x : Slice n r, |f x|) ^ 2 := by
        rw [sq, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => by ring
      rw [hmul, ← Finset.mul_sum]
      ring
    linarith
  rw [div_le_div_iff₀ (pow_pos hch_pos 2) hch_pos]
  nlinarith

/-- Misclassification probability of Boolean hypothesis `h` against `f` on `Slice n r`. -/
noncomputable def sliceError {n r : ℕ} (f h : Slice n r → Bool) : ℝ :=
  ((Finset.univ.filter fun x : Slice n r => h x ≠ f x).card : ℝ) / (n.choose r : ℝ)

/-- Sum representation of `sliceError`. -/
theorem sliceError_eq_sum_div {n r : ℕ} (f h : Slice n r → Bool) :
    sliceError f h =
      (∑ x : Slice n r, if h x ≠ f x then (1 : ℝ) else 0) / (n.choose r : ℝ) := by
  unfold sliceError
  congr 1
  rw [← Finset.sum_boole]

/-- Pointwise Lebesgue integral bound for randomized threshold rounding on `[-1, 1]`. -/
private theorem pointwise_threshold_integral_le (b : Bool) (y : ℝ) :
    ∫ θ in Set.Icc (-1 : ℝ) 1, (if decide (y < θ) ≠ b then (1 : ℝ) else 0) ≤
      |signVal b - y| := by
  cases b with
  | false =>
    have hset : (fun θ : ℝ => if decide (y < θ) ≠ false then (1 : ℝ) else 0) =
        (Set.Ioi y).indicator (1 : ℝ → ℝ) := by
      funext θ
      by_cases h : y < θ
      · simp [Set.indicator, h]
      · simp [Set.indicator, h]
    rw [hset, ← MeasureTheory.integral_indicator measurableSet_Icc,
      Set.indicator_indicator, MeasureTheory.integral_indicator_one
        (measurableSet_Icc.inter measurableSet_Ioi)]
    have hsub : Set.Icc (-1 : ℝ) 1 ∩ Set.Ioi y ⊆ Set.Icc (max (-1 : ℝ) y) 1 := by
      rintro θ ⟨⟨h1, h2⟩, hy⟩
      exact ⟨max_le h1 (le_of_lt hy), h2⟩
    have hvol : volume.real (Set.Icc (-1 : ℝ) 1 ∩ Set.Ioi y) ≤
        volume.real (Set.Icc (max (-1 : ℝ) y) 1) := by
      unfold Measure.real
      exact ENNReal.toReal_mono measure_Icc_lt_top.ne (measure_mono hsub)
    refine hvol.trans ?_
    rw [Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal']
    simp only [signVal_false]
    have h1 : 1 - max (-1 : ℝ) y ≤ |1 - y| := by
      have : y ≤ max (-1 : ℝ) y := le_max_right _ _
      have : 1 - y ≤ |1 - y| := le_abs_self _
      linarith
    exact max_le h1 (abs_nonneg _)
  | true =>
    have hset : (fun θ : ℝ => if decide (y < θ) ≠ true then (1 : ℝ) else 0) =
        (Set.Iic y).indicator (1 : ℝ → ℝ) := by
      funext θ
      by_cases h : y < θ
      · simp [Set.indicator, h, not_le.mpr h]
      · simp [Set.indicator, h, le_of_not_gt h]
    rw [hset, ← MeasureTheory.integral_indicator measurableSet_Icc,
      Set.indicator_indicator, MeasureTheory.integral_indicator_one
        (measurableSet_Icc.inter measurableSet_Iic)]
    have hinter : Set.Icc (-1 : ℝ) 1 ∩ Set.Iic y = Set.Icc (-1 : ℝ) (min 1 y) := by
      ext θ
      simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Iic, le_min_iff]
      tauto
    rw [hinter, Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal']
    simp only [signVal_true]
    have h1 : min 1 y - (-1 : ℝ) ≤ |-1 - y| := by
      have : min 1 y ≤ y := min_le_right _ _
      have : y + 1 ≤ |-1 - y| := by
        have := neg_le_abs (-1 - y)
        linarith
      linarith
    exact max_le h1 (abs_nonneg _)

/-- **Claim 5.2** (`lem:learn`, `paper.tex:548-559`): for `f : Slice n r → Bool` (viewed in `{±1}`
via `signVal`) and any real function `g : Slice n r → ℝ`, picking `θ ∈ [-1, 1]` uniformly at random
and rounding to `x ↦ decide (g x < θ)` (which corresponds to `sgn(g(x) - θ)` in `{±1}`) achieves
expected slice error at most `‖signVal ∘ f - g‖₁ / 2`. -/
theorem randomized_threshold_rounding_le {n r : ℕ} (hr : r ≤ n)
    (f : Slice n r → Bool) (g : Slice n r → ℝ) :
    (1 / 2 : ℝ) * ∫ θ in Set.Icc (-1 : ℝ) 1, sliceError f (fun x => decide (g x < θ)) ≤
      sliceL1Norm (fun x => signVal (f x) - g x) / 2 := by
  have hch_pos : (0 : ℝ) < (n.choose r : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hr)
  simp_rw [sliceError_eq_sum_div]
  rw [MeasureTheory.integral_div]
  have hint : ∀ x ∈ (Finset.univ : Finset (Slice n r)),
      IntegrableOn (fun θ : ℝ => if decide (g x < θ) ≠ f x then (1 : ℝ) else 0)
        (Set.Icc (-1 : ℝ) 1) volume := by
    intro x _
    cases hf : f x with
    | false =>
      have hset : (fun θ : ℝ => if decide (g x < θ) ≠ false then (1 : ℝ) else 0) =
          (Set.Ioi (g x)).indicator (1 : ℝ → ℝ) := by
        funext θ; by_cases h : g x < θ <;> simp [Set.indicator, h]
      rw [hset]
      exact (integrableOn_const (hs := measure_Icc_lt_top.ne)).indicator measurableSet_Ioi
    | true =>
      have hset : (fun θ : ℝ => if decide (g x < θ) ≠ true then (1 : ℝ) else 0) =
          (Set.Iic (g x)).indicator (1 : ℝ → ℝ) := by
        funext θ; by_cases h : g x < θ <;> simp [Set.indicator, h, le_of_not_gt, not_le.mpr]
      rw [hset]
      exact (integrableOn_const (hs := measure_Icc_lt_top.ne)).indicator measurableSet_Iic
  rw [MeasureTheory.integral_finsetSum Finset.univ hint, sliceL1Norm_eq_sum_div]
  have hsum : ∑ x : Slice n r,
        ∫ θ in Set.Icc (-1 : ℝ) 1, (if decide (g x < θ) ≠ f x then (1 : ℝ) else 0) ≤
      ∑ x : Slice n r, |signVal (f x) - g x| :=
    Finset.sum_le_sum fun x _ => pointwise_threshold_integral_le (f x) (g x)
  have hdiv := div_le_div_of_nonneg_right hsum (le_of_lt hch_pos)
  linarith

/-- Discrete `K`-point grid corollary of Claim 5.2: among the `K` midpoints
`θ_j = -1 + (2j + 1) / K` (`j : Fin K`), at least one achieves slice error at most
`‖signVal ∘ f - g‖₁ / 2 + 1 / (2K)`. -/
theorem grid_threshold_rounding_le {n r K : ℕ} (hr : r ≤ n) (hK : 0 < K)
    (f : Slice n r → Bool) (g : Slice n r → ℝ) :
    ∃ j : Fin K,
      sliceError f (fun x => decide (g x < -1 + (2 * (j.1 : ℝ) + 1) / (K : ℝ))) ≤
        sliceL1Norm (fun x => signVal (f x) - g x) / 2 + 1 / (2 * (K : ℝ)) := by
  have hch_pos : (0 : ℝ) < (n.choose r : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hr)
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hpt : ∀ x : Slice n r,
      (∑ j : Fin K,
        if decide (g x < -1 + (2 * (j.1 : ℝ) + 1) / (K : ℝ)) ≠ f x then (1 : ℝ) else 0) ≤
        (K : ℝ) * |signVal (f x) - g x| / 2 + 1 / 2 := by
    intro x
    let S : Finset (Fin K) := Finset.univ.filter fun j : Fin K =>
      decide (g x < -1 + (2 * (j.1 : ℝ) + 1) / (K : ℝ)) ≠ f x
    have hcard_eq : (∑ j : Fin K,
        if decide (g x < -1 + (2 * (j.1 : ℝ) + 1) / (K : ℝ)) ≠ f x then (1 : ℝ) else 0) =
        (S.card : ℝ) := by
      dsimp only [S]
      rw [Finset.sum_boole]
    rw [hcard_eq]
    by_cases hne : S.Nonempty
    · cases hf : f x with
      | false =>
        let j₀ : Fin K := S.min' hne
        have hj₀_mem : j₀ ∈ S := Finset.min'_mem S hne
        have hj₀_lt : g x < -1 + (2 * (j₀.1 : ℝ) + 1) / (K : ℝ) := by
          have := (Finset.mem_filter.mp hj₀_mem).2
          simpa [hf] using this
        have hS_sub : S ⊆ Finset.univ.filter fun j : Fin K => j₀.1 ≤ j.1 := by
          intro j hj
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.min'_le S j hj⟩
        have hcard_le : S.card ≤ K - j₀.1 := by
          have h1 := Finset.card_le_card hS_sub
          have h2 : (Finset.univ.filter fun j : Fin K => j₀.1 ≤ j.1).card = K - j₀.1 := by
            have hbij : (Finset.univ.filter fun j : Fin K => j₀.1 ≤ j.1).card =
                (Finset.range (K - j₀.1)).card := by
              refine Finset.card_bij (fun j _ => j.1 - j₀.1)
                (fun j hj => Finset.mem_range.mpr (by
                  have := (Finset.mem_filter.mp hj).2; omega))
                (fun j₁ hj₁ j₂ hj₂ hEq => by
                  have h1' := (Finset.mem_filter.mp hj₁).2
                  have h2' := (Finset.mem_filter.mp hj₂).2
                  exact Fin.ext (by omega))
                (fun t ht => ⟨⟨j₀.1 + t, by have := Finset.mem_range.mp ht; omega⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩, by simp⟩)
            simpa using hbij
          omega
        have hcast : (S.card : ℝ) ≤ (K : ℝ) - (j₀.1 : ℝ) := by
          have hle_r : (S.card : ℝ) ≤ ((K - j₀.1 : ℕ) : ℝ) := Nat.cast_le.mpr hcard_le
          rwa [Nat.cast_sub (le_of_lt j₀.2)] at hle_r
        have hmul : (K : ℝ) * g x < -(K : ℝ) + (2 * (j₀.1 : ℝ) + 1) := by
          have h1 := mul_lt_mul_of_pos_left hj₀_lt hK_pos
          have hrew : (K : ℝ) * (-1 + (2 * (j₀.1 : ℝ) + 1) / (K : ℝ)) =
              -(K : ℝ) + (2 * (j₀.1 : ℝ) + 1) := by field_simp [ne_of_gt hK_pos]
          linarith
        have habs : 1 - g x ≤ |signVal false - g x| := by
          simpa [signVal_false] using le_abs_self (1 - g x)
        have hKabs : (K : ℝ) * (1 - g x) ≤ (K : ℝ) * |signVal false - g x| :=
          mul_le_mul_of_nonneg_left habs (le_of_lt hK_pos)
        linarith
      | true =>
        let j₁ : Fin K := S.max' hne
        have hj₁_mem : j₁ ∈ S := Finset.max'_mem S hne
        have hj₁_le : -1 + (2 * (j₁.1 : ℝ) + 1) / (K : ℝ) ≤ g x := by
          have := (Finset.mem_filter.mp hj₁_mem).2
          simpa [hf, not_lt] using this
        have hS_sub : S ⊆ Finset.univ.filter fun j : Fin K => j.1 ≤ j₁.1 := by
          intro j hj
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.le_max' S j hj⟩
        have hcard_le : S.card ≤ j₁.1 + 1 := by
          have h1 := Finset.card_le_card hS_sub
          have h2 : (Finset.univ.filter fun j : Fin K => j.1 ≤ j₁.1).card = j₁.1 + 1 := by
            have hbij : (Finset.univ.filter fun j : Fin K => j.1 ≤ j₁.1).card =
                (Finset.range (j₁.1 + 1)).card := by
              refine Finset.card_bij (fun j _ => j.1)
                (fun j hj => Finset.mem_range.mpr (by
                  have := (Finset.mem_filter.mp hj).2; omega))
                (fun _ _ _ _ hEq => Fin.ext hEq)
                (fun t ht => ⟨⟨t, by have := Finset.mem_range.mp ht; omega⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                    have := Finset.mem_range.mp ht; simp; omega⟩, rfl⟩)
            simpa using hbij
          omega
        have hcast : (S.card : ℝ) ≤ (j₁.1 : ℝ) + 1 := by exact_mod_cast hcard_le
        have hmul : -(K : ℝ) + (2 * (j₁.1 : ℝ) + 1) ≤ (K : ℝ) * g x := by
          have h1 := mul_le_mul_of_nonneg_left hj₁_le (le_of_lt hK_pos)
          have hrew : (K : ℝ) * (-1 + (2 * (j₁.1 : ℝ) + 1) / (K : ℝ)) =
              -(K : ℝ) + (2 * (j₁.1 : ℝ) + 1) := by field_simp [ne_of_gt hK_pos]
          linarith
        have habs : 1 + g x ≤ |signVal true - g x| := by
          simp only [signVal_true]
          have := neg_le_abs (-1 - g x)
          linarith
        have hKabs : (K : ℝ) * (1 + g x) ≤ (K : ℝ) * |signVal true - g x| :=
          mul_le_mul_of_nonneg_left habs (le_of_lt hK_pos)
        linarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
      positivity
  have hsum_avg : ∑ j : Fin K,
        sliceError f (fun x => decide (g x < -1 + (2 * (j.1 : ℝ) + 1) / (K : ℝ))) ≤
      (K : ℝ) * (sliceL1Norm (fun x => signVal (f x) - g x) / 2 + 1 / (2 * (K : ℝ))) := by
    simp_rw [sliceError_eq_sum_div]
    rw [← Finset.sum_div, Finset.sum_comm]
    have hsum_le : ∑ x : Slice n r, ∑ j : Fin K,
          (if decide (g x < -1 + (2 * (j.1 : ℝ) + 1) / (K : ℝ)) ≠ f x then (1 : ℝ) else 0) ≤
        ∑ x : Slice n r, ((K : ℝ) * |signVal (f x) - g x| / 2 + 1 / 2) :=
      Finset.sum_le_sum fun x _ => hpt x
    refine (div_le_div_of_nonneg_right hsum_le (le_of_lt hch_pos)).trans_eq ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, card_slice, nsmul_eq_mul,
      sliceL1Norm_eq_sum_div]
    have hmul_sum : ∑ x : Slice n r, (K : ℝ) * |signVal (f x) - g x| / 2 =
        ((K : ℝ) / 2) * ∑ x : Slice n r, |signVal (f x) - g x| := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => by ring
    rw [hmul_sum]
    field_simp [ne_of_gt hch_pos, ne_of_gt hK_pos]
  by_contra hall
  push Not at hall
  have hne : (Finset.univ : Finset (Fin K)).Nonempty := ⟨⟨0, hK⟩, Finset.mem_univ _⟩
  have hlt := Finset.sum_lt_sum_of_nonempty hne fun j _ => hall j
  have hconst : ∑ _j : Fin K,
      (sliceL1Norm (fun x => signVal (f x) - g x) / 2 + 1 / (2 * (K : ℝ))) =
      (K : ℝ) * (sliceL1Norm (fun x => signVal (f x) - g x) / 2 + 1 / (2 * (K : ℝ))) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  linarith

/-- Decomposing `uniformError f h` into the contribution of `Slice n r` and the off-slice
complement `{x | weight x ≠ r}`. -/
theorem uniformError_slice_decompose {n r : ℕ} (hr : r ≤ n) (f h : BooleanFunction n) :
    uniformError f h =
      ((n.choose r : ℝ) / (2 : ℝ) ^ n) *
        sliceError (fun x : Slice n r => f x.1) (fun x : Slice n r => h x.1) +
      ((Finset.univ.filter fun x : BitString n => weight x ≠ r ∧ h x ≠ f x).card : ℝ) /
        (2 : ℝ) ^ n := by
  have hch_ne : (n.choose r : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr (Nat.choose_pos hr))
  unfold uniformError sliceError
  rw [show Fintype.card (Fin n) = n from Fintype.card_fin n]
  have hham : hammingDist h f =
      (Finset.univ.filter fun x : Slice n r => h x.1 ≠ f x.1).card +
      (Finset.univ.filter fun x : BitString n => weight x ≠ r ∧ h x ≠ f x).card := by
    have hsplit : (Finset.univ.filter fun x : BitString n => h x ≠ f x).card =
        (Finset.univ.filter fun x : BitString n => weight x = r ∧ h x ≠ f x).card +
        (Finset.univ.filter fun x : BitString n => weight x ≠ r ∧ h x ≠ f x).card := by
      have hdisj : Disjoint
          (Finset.univ.filter fun x : BitString n => weight x = r ∧ h x ≠ f x)
          (Finset.univ.filter fun x : BitString n => weight x ≠ r ∧ h x ≠ f x) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        exact (Finset.mem_filter.mp hx2).2.1 (Finset.mem_filter.mp hx1).2.1
      rw [← Finset.card_union_of_disjoint hdisj]
      congr 1
      ext x
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
      tauto
    have hbij : (Finset.univ.filter fun x : BitString n => weight x = r ∧ h x ≠ f x).card =
        (Finset.univ.filter fun x : Slice n r => h x.1 ≠ f x.1).card := by
      refine Finset.card_bij (fun x hx => ⟨x, (Finset.mem_filter.mp hx).2.1⟩)
        (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2.2⟩)
        (fun _ _ _ _ hEq => congrArg Subtype.val hEq)
        (fun y hy => ⟨y.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2,
          (Finset.mem_filter.mp hy).2⟩, rfl⟩)
    simpa [hammingDist, hbij] using hsplit
  rw [hham]
  push_cast
  field_simp [hch_ne]

/-- One of the two constant off-slice predictions `false` or `true` errs on at most half of
the off-slice points `{x | weight x ≠ r}`. -/
theorem exists_offSlice_const_le_half {n r : ℕ} (f : BooleanFunction n) :
    ∃ b : Bool,
      ((Finset.univ.filter fun x : BitString n => weight x ≠ r ∧ b ≠ f x).card : ℝ) /
        (2 : ℝ) ^ n ≤
      (1 - (n.choose r : ℝ) / (2 : ℝ) ^ n) / 2 := by
  let S0 := Finset.univ.filter fun x : BitString n => weight x ≠ r ∧ false ≠ f x
  let S1 := Finset.univ.filter fun x : BitString n => weight x ≠ r ∧ true ≠ f x
  have hsum : S0.card + S1.card = 2 ^ n - n.choose r := by
    have hdisj : Disjoint S0 S1 := by
      rw [Finset.disjoint_left]
      intro x hx0 hx1
      have h0 := (Finset.mem_filter.mp hx0).2.2
      have h1 := (Finset.mem_filter.mp hx1).2.2
      cases hfx : f x <;> simp_all
    have hunion : S0 ∪ S1 = Finset.univ.filter fun x : BitString n => weight x ≠ r := by
      ext x
      simp only [S0, S1, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      cases f x <;> simp
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
    have htot : (Finset.univ.filter fun x : BitString n => weight x = r).card +
        (Finset.univ.filter fun x : BitString n => weight x ≠ r).card = 2 ^ n := by
      have hdisj : Disjoint
          (Finset.univ.filter fun x : BitString n => weight x = r)
          (Finset.univ.filter fun x : BitString n => weight x ≠ r) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        exact (Finset.mem_filter.mp hx2).2 (Finset.mem_filter.mp hx1).2
      rw [← Finset.card_union_of_disjoint hdisj]
      have hun : (Finset.univ.filter fun x : BitString n => weight x = r) ∪
          (Finset.univ.filter fun x : BitString n => weight x ≠ r) = Finset.univ := by
        ext x
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        exact iff_true_intro (em (weight x = r))
      rw [hun, Finset.card_univ, Fintype.card_pi]
      simp
    have heq : (Finset.univ.filter fun x : BitString n => weight x = r).card = n.choose r := by
      have hbij : (Finset.univ.filter fun x : BitString n => weight x = r).card =
          Fintype.card (Slice n r) := by
        refine Finset.card_bij (fun x hx => ⟨x, (Finset.mem_filter.mp hx).2⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ hEq => congrArg Subtype.val hEq)
          (fun y _ => ⟨y.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2⟩, rfl⟩)
      rw [hbij, card_slice]
    omega
  have hch_le : n.choose r ≤ 2 ^ n := by
    have h := Nat.sum_range_choose n
    by_cases hr : r ≤ n
    · exact (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hr))).trans_eq h
    · rw [Nat.choose_eq_zero_of_lt (not_le.mp hr)]
      exact Nat.zero_le _
  have hsum_r : (S0.card : ℝ) + (S1.card : ℝ) = (2 : ℝ) ^ n - (n.choose r : ℝ) := by
    have hcast : ((S0.card + S1.card : ℕ) : ℝ) = ((2 ^ n - n.choose r : ℕ) : ℝ) := by
      exact_mod_cast hsum
    rw [Nat.cast_add, Nat.cast_sub hch_le] at hcast
    simpa using hcast
  by_cases hle : S0.card ≤ S1.card
  · refine ⟨false, ?_⟩
    have hle_r : (S0.card : ℝ) ≤ (S1.card : ℝ) := Nat.cast_le.mpr hle
    have h2 : 2 * (S0.card : ℝ) ≤ (2 : ℝ) ^ n - (n.choose r : ℝ) := by linarith
    have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    rw [div_le_iff₀ h2n_pos]
    have hrew : (1 - (n.choose r : ℝ) / (2 : ℝ) ^ n) / 2 * (2 : ℝ) ^ n =
        ((2 : ℝ) ^ n - (n.choose r : ℝ)) / 2 := by field_simp [ne_of_gt h2n_pos]
    linarith
  · refine ⟨true, ?_⟩
    have hle_r : (S1.card : ℝ) ≤ (S0.card : ℝ) := Nat.cast_le.mpr (le_of_not_ge hle)
    have h2 : 2 * (S1.card : ℝ) ≤ (2 : ℝ) ^ n - (n.choose r : ℝ) := by linarith
    have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    rw [div_le_iff₀ h2n_pos]
    have hrew : (1 - (n.choose r : ℝ) / (2 : ℝ) ^ n) / 2 * (2 : ℝ) ^ n =
        ((2 : ℝ) ^ n - (n.choose r : ℝ)) / 2 := by field_simp [ne_of_gt h2n_pos]
    linarith

/-! ### Bitstring packing for `(LabeledSample, query)` -/

/-- Pack `M` labeled examples and a query bitstring `x` into a single `BitString (M * (n + 1) + n)`.
-/
def packSamplesAndQuery {M n : ℕ} (S : LabeledSample (BitString n) Bool M) (x : BitString n) :
    BitString (M * (n + 1) + n) :=
  fun idx =>
    if h : idx.1 < M * (n + 1) then
      packSamples S ⟨idx.1, h⟩
    else
      x ⟨idx.1 - M * (n + 1), by omega⟩

/-- Extract the query bitstring from a packed `(samples, query)` bitstring. -/
def unpackQuery {M n : ℕ} (z : BitString (M * (n + 1) + n)) : BitString n :=
  fun i => z ⟨M * (n + 1) + i.1, by omega⟩

/-- Extracting the query from `packSamplesAndQuery S x` recovers `x`. -/
theorem unpackQuery_packSamplesAndQuery {M n : ℕ} (S : LabeledSample (BitString n) Bool M)
    (x : BitString n) : unpackQuery (packSamplesAndQuery S x) = x := by
  funext i
  unfold unpackQuery packSamplesAndQuery
  have hge : ¬ M * (n + 1) + i.1 < M * (n + 1) := by omega
  rw [dite_eq_right_of_eq_false (eq_false hge)]
  congr 1
  apply Fin.ext
  change M * (n + 1) + i.1 - M * (n + 1) = i.1
  omega

/-- Coordinate evaluation of `unpackQuery`. -/
theorem unpackQuery_apply {M n : ℕ} (z : BitString (M * (n + 1) + n)) (i : Fin n) :
    unpackQuery z i = z ⟨M * (n + 1) + i.1, by omega⟩ := by rfl

/-- Extract the packed prefix of all `M` samples from a packed `(samples, query)` bitstring. -/
def unpackAllSamplesBits {M n : ℕ} (z : BitString (M * (n + 1) + n)) :
    BitString (M * (n + 1)) :=
  fun i => z ⟨i.1, by omega⟩

/-- Coordinate evaluation of `unpackAllSamplesBits`. -/
theorem unpackAllSamplesBits_apply {M n : ℕ} (z : BitString (M * (n + 1) + n))
    (i : Fin (M * (n + 1))) :
    unpackAllSamplesBits z i = z ⟨i.1, by omega⟩ := by rfl

/-- Extracting all sample bits from `packSamplesAndQuery S x` recovers `packSamples S`. -/
theorem unpackAllSamplesBits_packSamplesAndQuery {M n : ℕ}
    (S : LabeledSample (BitString n) Bool M) (x : BitString n) :
    unpackAllSamplesBits (packSamplesAndQuery S x) = packSamples S := by
  funext i
  unfold unpackAllSamplesBits packSamplesAndQuery
  rw [dite_eq_left_of_eq_true (eq_true i.2)]

/-- Extract the first `m₁` training examples as a `BitString (m₁ * (n + 1))`. -/
def unpackTrainBits {m₁ m₂ n : ℕ} (z : BitString ((m₁ + m₂) * (n + 1) + n)) :
    BitString (m₁ * (n + 1)) :=
  fun i => z ⟨i.1, by
    have h1 : m₁ * (n + 1) ≤ (m₁ + m₂) * (n + 1) :=
      Nat.mul_le_mul_right (n + 1) (Nat.le_add_right m₁ m₂)
    omega⟩

/-- Extract the `j`-th validation input from the second block of `m₂` examples. -/
def unpackValX {m₁ m₂ n : ℕ} (z : BitString ((m₁ + m₂) * (n + 1) + n)) (j : Fin m₂) :
    BitString n :=
  fun i => z ⟨(m₁ + j.1) * (n + 1) + i.1, by nlinarith [j.2, i.2]⟩

/-- Extract the `j`-th validation label from the second block of `m₂` examples. -/
def unpackValY {m₁ m₂ n : ℕ} (z : BitString ((m₁ + m₂) * (n + 1) + n)) (j : Fin m₂) : Bool :=
  z ⟨(m₁ + j.1) * (n + 1) + n, by nlinarith [j.2]⟩

/-- Extracting the `j`-th training input from `unpackTrainBits (packSamplesAndQuery S x)` recovers
`(S ⟨j.1, _⟩).1`. -/
theorem unpackSampleX_unpackTrainBits_packSamplesAndQuery {m₁ m₂ n : ℕ}
    (S : LabeledSample (BitString n) Bool (m₁ + m₂)) (x : BitString n) (j : Fin m₁) :
    unpackSampleX (unpackTrainBits (m₁ := m₁) (m₂ := m₂) (packSamplesAndQuery S x)) j =
      (S ⟨j.1, by omega⟩).1 := by
  funext i
  rw [unpackSampleX_apply]
  unfold unpackTrainBits packSamplesAndQuery
  have hlt : (sampleXIdx j i).1 < (m₁ + m₂) * (n + 1) := by
    have h1 : m₁ * (n + 1) ≤ (m₁ + m₂) * (n + 1) :=
      Nat.mul_le_mul_right (n + 1) (Nat.le_add_right m₁ m₂)
    exact lt_of_lt_of_le (sampleXIdx j i).2 h1
  rw [dite_eq_left_of_eq_true (eq_true hlt)]
  have hidx : (⟨(sampleXIdx j i).1, hlt⟩ : Fin ((m₁ + m₂) * (n + 1))) =
      sampleXIdx (⟨j.1, by omega⟩ : Fin (m₁ + m₂)) i := by
    apply Fin.ext
    rw [sampleXIdx_val, sampleXIdx_val]
  rw [hidx]
  exact (unpackSampleX_apply (packSamples S) ⟨j.1, by omega⟩ i).symm.trans
    (congrFun (unpackSampleX_packSamples S ⟨j.1, by omega⟩) i)

/-- Extracting the `j`-th training label from `unpackTrainBits (packSamplesAndQuery S x)` recovers
`(S ⟨j.1, _⟩).2`. -/
theorem unpackSampleY_unpackTrainBits_packSamplesAndQuery {m₁ m₂ n : ℕ}
    (S : LabeledSample (BitString n) Bool (m₁ + m₂)) (x : BitString n) (j : Fin m₁) :
    unpackSampleY (unpackTrainBits (m₁ := m₁) (m₂ := m₂) (packSamplesAndQuery S x)) j =
      (S ⟨j.1, by omega⟩).2 := by
  rw [unpackSampleY_apply]
  unfold unpackTrainBits packSamplesAndQuery
  have hlt : (sampleYIdx (n := n) j).1 < (m₁ + m₂) * (n + 1) := by
    have h1 : m₁ * (n + 1) ≤ (m₁ + m₂) * (n + 1) :=
      Nat.mul_le_mul_right (n + 1) (Nat.le_add_right m₁ m₂)
    exact lt_of_lt_of_le (sampleYIdx (n := n) j).2 h1
  rw [dite_eq_left_of_eq_true (eq_true hlt)]
  have hidx : (⟨(sampleYIdx (n := n) j).1, hlt⟩ : Fin ((m₁ + m₂) * (n + 1))) =
      sampleYIdx (n := n) (⟨j.1, by omega⟩ : Fin (m₁ + m₂)) := by
    apply Fin.ext
    rw [sampleYIdx_val n, sampleYIdx_val n]
  rw [hidx]
  exact (unpackSampleY_apply (packSamples S) ⟨j.1, by omega⟩).symm.trans
    (unpackSampleY_packSamples S ⟨j.1, by omega⟩)

/-- Semantic equation for `unpackValX` on `packSamplesAndQuery`. -/
theorem unpackValX_packSamplesAndQuery {m₁ m₂ n : ℕ}
    (S : LabeledSample (BitString n) Bool (m₁ + m₂)) (x : BitString n) (j : Fin m₂) :
    unpackValX (m₁ := m₁) (m₂ := m₂) (packSamplesAndQuery S x) j =
      (S ⟨m₁ + j.1, by omega⟩).1 := by
  funext i
  unfold unpackValX packSamplesAndQuery
  have hlt : (m₁ + j.1) * (n + 1) + i.1 < (m₁ + m₂) * (n + 1) := by nlinarith [j.2, i.2]
  rw [dite_eq_left_of_eq_true (eq_true hlt)]
  have hidx : (⟨(m₁ + j.1) * (n + 1) + i.1, hlt⟩ : Fin ((m₁ + m₂) * (n + 1))) =
      sampleXIdx (⟨m₁ + j.1, by omega⟩ : Fin (m₁ + m₂)) i := by
    apply Fin.ext
    rw [sampleXIdx_val]
  rw [hidx]
  exact (unpackSampleX_apply (packSamples S) ⟨m₁ + j.1, by omega⟩ i).symm.trans
    (congrFun (unpackSampleX_packSamples S ⟨m₁ + j.1, by omega⟩) i)

/-- Semantic equation for `unpackValY` on `packSamplesAndQuery`. -/
theorem unpackValY_packSamplesAndQuery {m₁ m₂ n : ℕ}
    (S : LabeledSample (BitString n) Bool (m₁ + m₂)) (x : BitString n) (j : Fin m₂) :
    unpackValY (m₁ := m₁) (m₂ := m₂) (packSamplesAndQuery S x) j =
      (S ⟨m₁ + j.1, by omega⟩).2 := by
  unfold unpackValY packSamplesAndQuery
  have hlt : (m₁ + j.1) * (n + 1) + n < (m₁ + m₂) * (n + 1) := by nlinarith [j.2]
  rw [dite_eq_left_of_eq_true (eq_true hlt)]
  have hidx : (⟨(m₁ + j.1) * (n + 1) + n, hlt⟩ : Fin ((m₁ + m₂) * (n + 1))) =
      sampleYIdx (n := n) (⟨m₁ + j.1, by omega⟩ : Fin (m₁ + m₂)) := by
    apply Fin.ext
    rw [sampleYIdx_val n]
  rw [hidx]
  exact (unpackSampleY_apply (packSamples S) ⟨m₁ + j.1, by omega⟩).symm.trans
    (unpackSampleY_packSamples S ⟨m₁ + j.1, by omega⟩)

/-! ### Fixed-point slice Fourier evaluator and Algorithm 2 (`alg:learner`) -/

/-- Accumulated positive count in `BitVec w` for `χ_B(x)`. -/
noncomputable def chiBasisPosWord {n d : ℕ} (w : ℕ) (B : TopSet n d) (x : BitString n) :
    BitVec w :=
  bitVecSum ((seqLtList B).map fun A => BitVec.ofNat w (chiPairPos A B.1 x).toNat)

/-- Accumulated negative count in `BitVec w` for `χ_B(x)`. -/
noncomputable def chiBasisNegWord {n d : ℕ} (w : ℕ) (B : TopSet n d) (x : BitString n) :
    BitVec w :=
  bitVecSum ((seqLtList B).map fun A => BitVec.ofNat w (chiPairNeg A B.1 x).toNat)

/-- Exact signed representation `chiBasisPosWord - chiBasisNegWord = χ_B(x)` and magnitude bounds
when `0 < w` and `n ^ d < 2 ^ w`. -/
theorem toNat_chiBasisPosNeg_spec {w n d : ℕ} (B : TopSet n d)
    (hw_pos : 0 < w) (hw : n ^ d < 2 ^ w) (x : BitString n) :
    (chiBasisPosWord w B x).toNat ≤ n ^ d ∧
    (chiBasisNegWord w B x).toNat ≤ n ^ d ∧
    ((chiBasisPosWord w B x).toNat : ℝ) - ((chiBasisNegWord w B x).toNat : ℝ) =
      chiBasis B x := by
  have h1lt : 1 < 2 ^ w := by
    calc 1 < 2 ^ 1 := by norm_num
      _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw_pos
  have hbit : ∀ b : Bool, (BitVec.ofNat w b.toNat).toNat = b.toNat := fun b => by
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (lt_of_le_of_lt (by cases b <;> simp) h1lt)
  have hpos_sum_le : (((seqLtList B).map fun A =>
      BitVec.ofNat w (chiPairPos A B.1 x).toNat).map BitVec.toNat).sum ≤ n ^ d := by
    rw [List.map_map]
    have hle := list_sum_map_le_mul (seqLtList B)
      (fun A => (BitVec.ofNat w (chiPairPos A B.1 x).toNat).toNat) 1 fun A _ => by
        rw [hbit]; cases chiPairPos A B.1 x <;> simp
    rw [mul_one] at hle
    exact hle.trans (length_seqLtList_le B)
  have hneg_sum_le : (((seqLtList B).map fun A =>
      BitVec.ofNat w (chiPairNeg A B.1 x).toNat).map BitVec.toNat).sum ≤ n ^ d := by
    rw [List.map_map]
    have hle := list_sum_map_le_mul (seqLtList B)
      (fun A => (BitVec.ofNat w (chiPairNeg A B.1 x).toNat).toNat) 1 fun A _ => by
        rw [hbit]; cases chiPairNeg A B.1 x <;> simp
    rw [mul_one] at hle
    exact hle.trans (length_seqLtList_le B)
  have hpos_eq : (chiBasisPosWord w B x).toNat =
      (((seqLtList B).map fun A => BitVec.ofNat w (chiPairPos A B.1 x).toNat).map
        BitVec.toNat).sum :=
    toNat_bitVecSum_of_lt _ (lt_of_le_of_lt hpos_sum_le hw)
  have hneg_eq : (chiBasisNegWord w B x).toNat =
      (((seqLtList B).map fun A => BitVec.ofNat w (chiPairNeg A B.1 x).toNat).map
        BitVec.toNat).sum :=
    toNat_bitVecSum_of_lt _ (lt_of_le_of_lt hneg_sum_le hw)
  have hcast : ∀ (l : List (Fin d ↪ Fin n)) (g : (Fin d ↪ Fin n) → ℕ),
      ((l.map g).sum : ℝ) = (l.map fun A => (g A : ℝ)).sum := by
    intro l g
    induction l with
    | nil => simp
    | cons a l ih => simp [ih]
  refine ⟨hpos_eq.le.trans hpos_sum_le, hneg_eq.le.trans hneg_sum_le, ?_⟩
  rw [hpos_eq, hneg_eq]
  simp only [List.map_map, Function.comp_def, hbit]
  rw [hcast, hcast, seqLtList_eq, finset_sum_toList_real, finset_sum_toList_real,
    ← Finset.sum_sub_distrib, chiBasis_eq_sum]
  refine Finset.sum_congr rfl fun A _ => (chiPair_eq_pos_sub_neg A B.1 x).symm

/-- Fixed-point integer weight `⌊M_scale / (m₁ · p_r · ‖χ_B‖₂²)⌋` for evaluating `g_r(x)`. -/
noncomputable def evalScaledWeight (M_scale m₁ n r d : ℕ) (B : TopSet n d) : ℕ :=
  let pr : ℝ := (n.choose r : ℝ) / (2 : ℝ) ^ n
  ⌊(M_scale : ℝ) / ((m₁ : ℝ) * pr * sliceNormSq (fun x : Slice n r => chiBasis B x.1))⌋₊

/-- Formula characterization of `evalScaledWeight`. -/
theorem evalScaledWeight_eq_floor (M_scale m₁ n r d : ℕ) (B : TopSet n d) :
    evalScaledWeight M_scale m₁ n r d B =
      ⌊(M_scale : ℝ) / ((m₁ : ℝ) * ((n.choose r : ℝ) / (2 : ℝ) ^ n) *
        sliceNormSq (fun x : Slice n r => chiBasis B x.1))⌋₊ := by rfl

/-- Positive fixed-point term for `(d', B)` in the degree-`≤ d` slice Fourier approximator `g_r`. -/
noncomputable def gTermPosWord (w M_scale m₁ n r d' : ℕ) (B : TopSet n d')
    (z₁ : BitString (m₁ * (n + 1))) (x : BitString n) : BitVec w :=
  (estPosWord w m₁ r B z₁ * chiBasisPosWord w B x +
    estNegWord w m₁ r B z₁ * chiBasisNegWord w B x) *
    BitVec.ofNat w (evalScaledWeight M_scale m₁ n r d' B)

/-- Negative fixed-point term for `(d', B)` in the degree-`≤ d` slice Fourier approximator `g_r`. -/
noncomputable def gTermNegWord (w M_scale m₁ n r d' : ℕ) (B : TopSet n d')
    (z₁ : BitString (m₁ * (n + 1))) (x : BitString n) : BitVec w :=
  (estPosWord w m₁ r B z₁ * chiBasisNegWord w B x +
    estNegWord w m₁ r B z₁ * chiBasisPosWord w B x) *
    BitVec.ofNat w (evalScaledWeight M_scale m₁ n r d' B)

/-- Positive fixed-point accumulator `g_pos(x)` for slice `r`. -/
noncomputable def gPosWord (w M_scale m₁ n d r : ℕ)
    (z₁ : BitString (m₁ * (n + 1))) (x : BitString n) : BitVec w :=
  bitVecSum ((topSetPairs n d).map fun p => gTermPosWord w M_scale m₁ n r p.1.1 p.2 z₁ x)

/-- Negative fixed-point accumulator `g_neg(x)` for slice `r`. -/
noncomputable def gNegWord (w M_scale m₁ n d r : ℕ)
    (z₁ : BitString (m₁ * (n + 1))) (x : BitString n) : BitVec w :=
  bitVecSum ((topSetPairs n d).map fun p => gTermNegWord w M_scale m₁ n r p.1.1 p.2 z₁ x)

/-- Candidate list `(r, j, b_off)` for Algorithm 2 across slices `r ∈ [L, U]`, `100`-point
threshold grid `j : Fin 100`, and off-slice constant `b_off : Bool`. -/
def sliceCandList (L U : ℕ) : List (ℕ × Fin 100 × Bool) :=
  (List.range (U + 1 - L)).flatMap fun dr =>
    (List.finRange 100).flatMap fun j =>
      [false, true].map fun b => (L + dr, j, b)

/-- Length upper bound for `sliceCandList L U`. -/
theorem length_sliceCandList_le (L U : ℕ) :
    (sliceCandList L U).length ≤ 200 * (U + 1) := by
  unfold sliceCandList
  rw [List.length_flatMap]
  have hinner : ∀ dr ∈ List.range (U + 1 - L),
      ((List.finRange 100).flatMap fun j => [false, true].map fun b => (L + dr, j, b)).length =
        200 := by
    intro dr _
    rw [List.length_flatMap]
    have hconst : ((List.finRange 100).map fun j =>
        ([false, true].map fun b => (L + dr, j, b)).length) =
        List.replicate 100 2 := by
      apply List.ext_getElem <;> simp
    rw [hconst, List.sum_replicate, smul_eq_mul]
  have hle := list_sum_map_le_mul (List.range (U + 1 - L))
    (fun dr => ((List.finRange 100).flatMap fun j =>
      [false, true].map fun b => (L + dr, j, b)).length) 200
    (fun dr hdr => le_of_eq (hinner dr hdr))
  rw [List.length_range] at hle
  calc _ ≤ (U + 1 - L) * 200 := hle
    _ ≤ (U + 1) * 200 := Nat.mul_le_mul_right 200 (Nat.sub_le _ _)
    _ = 200 * (U + 1) := Nat.mul_comm _ _

/-- Membership characterization for `sliceCandList L U`. -/
theorem mem_sliceCandList_iff {L U : ℕ} (c : ℕ × Fin 100 × Bool) :
    c ∈ sliceCandList L U ↔ c.1 ∈ Finset.Icc L U := by
  unfold sliceCandList
  simp only [List.mem_flatMap, List.mem_range, List.mem_finRange, List.mem_map, List.mem_cons,
    List.not_mem_nil, or_false, true_and, Finset.mem_Icc]
  constructor
  · rintro ⟨dr, hdr, j, b, _, hEq⟩
    cases hEq
    omega
  · rintro ⟨hL, hU⟩
    refine ⟨c.1 - L, by omega, c.2.1, c.2.2, by cases c.2.2 <;> simp, ?_⟩
    rcases c with ⟨r, j, b⟩
    simp only [Prod.mk.injEq, and_true]
    omega

/-- Candidate hypothesis evaluation at query `x` given training bits `z₁`: predicts the rounded
slice approximator `g_r(x) < -1 + (2j + 1) / 100` on `Slice n r`, and constant `b_off` off-slice.
-/
noncomputable def candEval (w M_scale m₁ n d : ℕ) (c : ℕ × Fin 100 × Bool)
    (z₁ : BitString (m₁ * (n + 1))) (x : BitString n) : Bool :=
  if weight x = c.1 then
    (gPosWord w M_scale m₁ n d c.1 z₁ x * BitVec.ofNat w 100 +
        BitVec.ofNat w (100 * M_scale)).ult
      (gNegWord w M_scale m₁ n d c.1 z₁ x * BitVec.ofNat w 100 +
        BitVec.ofNat w ((2 * c.2.1.1 + 1) * M_scale))
  else
    c.2.2

/-- Empirical validation error count of candidate `c` on the `m₂` validation samples. -/
noncomputable def valErrWord (w M_scale m₁ m₂ n d : ℕ) (c : ℕ × Fin 100 × Bool)
    (z : BitString ((m₁ + m₂) * (n + 1) + n)) : BitVec w :=
  bitVecSum ((List.finRange m₂).map fun k =>
    BitVec.ofNat w
      (candEval w M_scale m₁ n d c (unpackTrainBits (m₁ := m₁) (m₂ := m₂) z)
          (unpackValX (m₁ := m₁) (m₂ := m₂) z k) ^^
        unpackValY (m₁ := m₁) (m₂ := m₂) z k).toNat)

/-- **Algorithm 2** (`alg:learner`, `paper.tex:495-539`) as a Boolean function of packed
`(training samples, validation samples, query)` bits: evaluates every candidate `(r, j, b_off)`
on the `m₂` validation samples and outputs the prediction of the empirically best candidate. -/
noncomputable def sliceWeakLearnerFn (w M_scale m₁ m₂ n d L U : ℕ)
    (z : BitString ((m₁ + m₂) * (n + 1) + n)) : Bool :=
  (((sliceCandList L U).map fun c =>
      (valErrWord w M_scale m₁ m₂ n d c z,
        candEval w M_scale m₁ n d c (unpackTrainBits (m₁ := m₁) (m₂ := m₂) z)
          (unpackQuery z))).foldl
    keyedMinWord (BitVec.ofNat w (m₂ + 1), false)).2

/-- **Algorithm 2** (`alg:learner`) packaged as a `Cslib.PACLearning.Learner`. -/
noncomputable def sliceWeakLearner (w M_scale m₁ m₂ n d L U : ℕ) :
    Learner (BitString n) Bool (m₁ + m₂) :=
  fun S x => sliceWeakLearnerFn w M_scale m₁ m₂ n d L U (packSamplesAndQuery S x)

/-! ### De Morgan circuit synthesis for Algorithm 2 -/

/-- Synthesizing `estPosWord` and `estNegWord` on any ambient wire set containing the `m₁`
training sample bits. -/
theorem synthesis_estPosNeg_on_train {w m₁ m₂ n d : ℕ} (r : ℕ) (B : TopSet n d)
    (hn : n < 2 ^ w) (hr : r < 2 ^ w) :
    let N := (m₁ + m₂) * (n + 1) + n
    Synthesis interpretation (inputs N)
      (wordWires (fun z : BitString N =>
          estPosWord w m₁ r B (unpackTrainBits (m₁ := m₁) (m₂ := m₂) z)) ∪
        wordWires (fun z : BitString N =>
          estNegWord w m₁ r B (unpackTrainBits (m₁ := m₁) (m₂ := m₂) z)))
      (2 * (w + m₁ * n ^ d * (n * (12 * w + 2) + 15 * w + 11 * d + 17))) := by
  intro N
  have htrain_x : ∀ (j : Fin m₁) (i : Fin n),
      (fun z : BitString N =>
        unpackSampleX (unpackTrainBits (m₁ := m₁) (m₂ := m₂) z) j i) ∈ inputs N := by
    intro j i
    have hlt : j.1 * (n + 1) + i.1 < N := by
      have h1 : m₁ * (n + 1) ≤ (m₁ + m₂) * (n + 1) :=
        Nat.mul_le_mul_right (n + 1) (Nat.le_add_right m₁ m₂)
      have h2 := (sampleXIdx j i).2
      rw [sampleXIdx_val] at h2
      omega
    refine ⟨⟨j.1 * (n + 1) + i.1, hlt⟩, funext fun z => ?_⟩
    rw [unpackSampleX_apply]
    unfold unpackTrainBits
    change z ⟨j.1 * (n + 1) + i.1, hlt⟩ = z ⟨(sampleXIdx j i).1, _⟩
    congr 1
    exact Fin.ext (sampleXIdx_val j i).symm
  have htrain_y : ∀ (j : Fin m₁),
      (fun z : BitString N =>
        unpackSampleY (unpackTrainBits (m₁ := m₁) (m₂ := m₂) z) j) ∈ inputs N := by
    intro j
    have hlt : j.1 * (n + 1) + n < N := by
      have h1 : m₁ * (n + 1) ≤ (m₁ + m₂) * (n + 1) :=
        Nat.mul_le_mul_right (n + 1) (Nat.le_add_right m₁ m₂)
      have h2 := (sampleYIdx (n := n) j).2
      rw [sampleYIdx_val n] at h2
      omega
    refine ⟨⟨j.1 * (n + 1) + n, hlt⟩, funext fun z => ?_⟩
    rw [unpackSampleY_apply]
    unfold unpackTrainBits
    change z ⟨j.1 * (n + 1) + n, hlt⟩ = z ⟨(sampleYIdx (n := n) j).1, _⟩
    congr 1
    exact Fin.ext (sampleYIdx_val n j).symm
  exact synthesis_estPosNeg_general (s := inputs N) (w := w) (m := m₁) (n := n)
    (fun z => unpackTrainBits (m₁ := m₁) (m₂ := m₂) z) htrain_x htrain_y r B hn hr

/-- Synthesizing both `chiBasisPosWord` and `chiBasisNegWord` at an available bitstring `x z`. -/
theorem synthesis_chiBasisPosNeg {N w n d : ℕ} {s : Set (BooleanFunction N)}
    (x : BitString N → BitString n) (hx : ∀ i : Fin n, (fun z => x z i) ∈ s) (B : TopSet n d) :
    Synthesis interpretation s
      (wordWires (fun z => chiBasisPosWord w B (x z)) ∪
        wordWires (fun z => chiBasisNegWord w B (x z)))
      (2 * (w + n ^ d * (12 * w + 11 * d + 8))) := by
  have hpos_term : ∀ A ∈ seqLtList B,
      Synthesis interpretation s
        (wordWires fun z => BitVec.ofNat w (chiPairPos A B.1 (x z)).toNat) (11 * d + 6) := by
    intro A _
    have hchi := synthesis_chiPairFlags x hx A B.1
    have hword := synthesis_word_ofBool (w := w)
      (s := s ∪ {fun z => chiPairPos A B.1 (x z), fun z => chiPairNeg A B.1 (x z)})
      (f := fun z => chiPairPos A B.1 (x z)) (Or.inr (Or.inl rfl))
    exact (hchi.trans hword).mono Set.Subset.rfl Set.Subset.rfl (by omega)
  have hneg_term : ∀ A ∈ seqLtList B,
      Synthesis interpretation s
        (wordWires fun z => BitVec.ofNat w (chiPairNeg A B.1 (x z)).toNat) (11 * d + 6) := by
    intro A _
    have hchi := synthesis_chiPairFlags x hx A B.1
    have hword := synthesis_word_ofBool (w := w)
      (s := s ∪ {fun z => chiPairPos A B.1 (x z), fun z => chiPairNeg A B.1 (x z)})
      (f := fun z => chiPairNeg A B.1 (x z)) (Or.inr (Or.inr rfl))
    exact (hchi.trans hword).mono Set.Subset.rfl Set.Subset.rfl (by omega)
  have hpos := synthesis_word_sum_list (seqLtList B)
    (fun A z => BitVec.ofNat w (chiPairPos A B.1 (x z)).toNat) hpos_term
  have hneg := synthesis_word_sum_list (seqLtList B)
    (fun A z => BitVec.ofNat w (chiPairNeg A B.1 (x z)).toNat) hneg_term
  have hlen := length_seqLtList_le B
  have hbound : w + (seqLtList B).length * (11 * d + 6 + 12 * w + 1) ≤
      w + n ^ d * (12 * w + 11 * d + 8) := by
    have hmul := Nat.mul_le_mul_right (11 * d + 6 + 12 * w + 1) hlen
    have hcoeff : 11 * d + 6 + 12 * w + 1 ≤ 12 * w + 11 * d + 8 := by omega
    exact Nat.add_le_add_left (hmul.trans (Nat.mul_le_mul_left _ hcoeff)) w
  exact ((hpos.mono Set.Subset.rfl Set.Subset.rfl hbound).union
    (hneg.mono Set.Subset.rfl Set.Subset.rfl hbound)).mono Set.Subset.rfl Set.Subset.rfl (by omega)

/-- Synthesizing `candEval` at any available input bitstring `x z` from `inputs N`. -/
theorem synthesis_candEval {w M_scale m₁ m₂ n d : ℕ}
    (hn1 : 1 ≤ n) (hnw : n < 2 ^ w) (c : ℕ × Fin 100 × Bool) (hc : c.1 ≤ n)
    (x : BitString ((m₁ + m₂) * (n + 1) + n) → BitString n)
    (hx : ∀ i : Fin n, (fun z => x z i) ∈ inputs ((m₁ + m₂) * (n + 1) + n)) :
    let N := (m₁ + m₂) * (n + 1) + n
    let cTerm : ℕ :=
      2 * (w + m₁ * n ^ d * (n * (12 * w + 2) + 15 * w + 11 * d + 17)) +
      2 * (w + n ^ d * (12 * w + 11 * d + 8)) +
      80 * w ^ 2 + 60 * w + 12
    Synthesis interpretation (inputs N)
      {(fun z : BitString N =>
        candEval w M_scale m₁ n d c (unpackTrainBits (m₁ := m₁) (m₂ := m₂) z) (x z))}
      (2 * (w + (n + 1) ^ d * (cTerm + 12 * w + 1)) + n * (12 * w + 2) + 30 * w ^ 2 + 50 * w +
        16) := by
  intro N cTerm
  have hcw : c.1 < 2 ^ w := lt_of_le_of_lt hc hnw
  have hpair : ∀ p ∈ topSetPairs n d,
      Synthesis interpretation (inputs N)
        (wordWires (fun z : BitString N =>
            gTermPosWord w M_scale m₁ n c.1 p.1.1 p.2
              (unpackTrainBits (m₁ := m₁) (m₂ := m₂) z) (x z)) ∪
          wordWires (fun z : BitString N =>
            gTermNegWord w M_scale m₁ n c.1 p.1.1 p.2
              (unpackTrainBits (m₁ := m₁) (m₂ := m₂) z) (x z)))
        cTerm := by
    intro p _
    have hd'_le : p.1.1 ≤ d := Nat.lt_succ_iff.mp p.1.2
    have hest := synthesis_estPosNeg_on_train (w := w) (m₁ := m₁) (m₂ := m₂) c.1 p.2 hnw hcw
    have hchi := synthesis_chiBasisPosNeg (w := w) x hx p.2
    have hbase := hest.union hchi
    let ep : BitString N → BitVec w := fun z =>
      estPosWord w m₁ c.1 p.2 (unpackTrainBits (m₁ := m₁) (m₂ := m₂) z)
    let en : BitString N → BitVec w := fun z =>
      estNegWord w m₁ c.1 p.2 (unpackTrainBits (m₁ := m₁) (m₂ := m₂) z)
    let cp : BitString N → BitVec w := fun z => chiBasisPosWord w p.2 (x z)
    let cn : BitString N → BitVec w := fun z => chiBasisNegWord w p.2 (x z)
    let s1 := inputs N ∪ ((wordWires ep ∪ wordWires en) ∪ (wordWires cp ∪ wordWires cn))
    have hep : wordWires ep ⊆ s1 := Set.Subset.trans
      (Set.Subset.trans Set.subset_union_left Set.subset_union_left) Set.subset_union_right
    have hen : wordWires en ⊆ s1 := Set.Subset.trans
      (Set.Subset.trans Set.subset_union_right Set.subset_union_left) Set.subset_union_right
    have hcp : wordWires cp ⊆ s1 := Set.Subset.trans
      (Set.Subset.trans Set.subset_union_left Set.subset_union_right) Set.subset_union_right
    have hcn : wordWires cn ⊆ s1 := Set.Subset.trans
      (Set.Subset.trans Set.subset_union_right Set.subset_union_right) Set.subset_union_right
    have hm1 := synthesis_word_mul (s := s1) hep hcp
    have hm2 := synthesis_word_mul (s := s1) hen hcn
    have hm3 := synthesis_word_mul (s := s1) hep hcn
    have hm4 := synthesis_word_mul (s := s1) hen hcp
    let W := BitVec.ofNat w (evalScaledWeight M_scale m₁ n c.1 p.1.1 p.2)
    have hsumP : Synthesis interpretation s1
        (wordWires fun z => (ep z * cp z + en z * cn z) * W)
        (2 * (13 * w ^ 2 + 2 * w + 1) + (12 * w + 1) + (13 * w ^ 2 + 3 * w + 1)) := by
      have ha := Synthesis.word_add (s := s1 ∪ (wordWires (fun z => ep z * cp z) ∪
          wordWires (fun z => en z * cn z)))
        (fun z => ep z * cp z) (fun z => en z * cn z)
        (fun i => Or.inr (Or.inl ⟨i, rfl⟩)) (fun i => Or.inr (Or.inr ⟨i, rfl⟩))
      have hmulc := synthesis_word_mul_const
        (s := s1 ∪ wordWires (fun z => ep z * cp z + en z * cn z))
        (a := fun z => ep z * cp z + en z * cn z) Set.subset_union_right W
      exact (((hm1.union hm2).trans ha).trans hmulc).mono Set.Subset.rfl Set.Subset.rfl (by omega)
    have hsumN : Synthesis interpretation s1
        (wordWires fun z => (ep z * cn z + en z * cp z) * W)
        (2 * (13 * w ^ 2 + 2 * w + 1) + (12 * w + 1) + (13 * w ^ 2 + 3 * w + 1)) := by
      have ha := Synthesis.word_add (s := s1 ∪ (wordWires (fun z => ep z * cn z) ∪
          wordWires (fun z => en z * cp z)))
        (fun z => ep z * cn z) (fun z => en z * cp z)
        (fun i => Or.inr (Or.inl ⟨i, rfl⟩)) (fun i => Or.inr (Or.inr ⟨i, rfl⟩))
      have hmulc := synthesis_word_mul_const
        (s := s1 ∪ wordWires (fun z => ep z * cn z + en z * cp z))
        (a := fun z => ep z * cn z + en z * cp z) Set.subset_union_right W
      exact (((hm3.union hm4).trans ha).trans hmulc).mono Set.Subset.rfl Set.Subset.rfl (by omega)
    have hfin := hbase.trans (hsumP.union hsumN)
    refine hfin.mono Set.Subset.rfl Set.Subset.rfl ?_
    have hpow_le : n ^ p.1.1 ≤ n ^ d := Nat.pow_le_pow_right hn1 hd'_le
    have h1 : m₁ * n ^ p.1.1 * (n * (12 * w + 2) + 15 * w + 11 * p.1.1 + 17) ≤
        m₁ * n ^ d * (n * (12 * w + 2) + 15 * w + 11 * d + 17) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left m₁ hpow_le) (by omega)
    have h2 : n ^ p.1.1 * (12 * w + 11 * p.1.1 + 8) ≤ n ^ d * (12 * w + 11 * d + 8) :=
      Nat.mul_le_mul hpow_le (by omega)
    dsimp only [cTerm]
    nlinarith
  have hgPos := synthesis_word_sum_list (topSetPairs n d)
    (fun p z => gTermPosWord w M_scale m₁ n c.1 p.1.1 p.2
      (unpackTrainBits (m₁ := m₁) (m₂ := m₂) z) (x z))
    (fun p hp => (hpair p hp).mono Set.Subset.rfl Set.subset_union_left le_rfl)
  have hgNeg := synthesis_word_sum_list (topSetPairs n d)
    (fun p z => gTermNegWord w M_scale m₁ n c.1 p.1.1 p.2
      (unpackTrainBits (m₁ := m₁) (m₂ := m₂) z) (x z))
    (fun p hp => (hpair p hp).mono Set.Subset.rfl Set.subset_union_right le_rfl)
  have hlen := length_topSetPairs_le n d
  have hsum_le : w + (topSetPairs n d).length * (cTerm + 12 * w + 1) ≤
      w + (n + 1) ^ d * (cTerm + 12 * w + 1) :=
    Nat.add_le_add_left (Nat.mul_le_mul_right _ hlen) w
  have hgBoth := (hgPos.mono Set.Subset.rfl Set.Subset.rfl hsum_le).union
    (hgNeg.mono Set.Subset.rfl Set.Subset.rfl hsum_le)
  have hwt := synthesis_weight_eq (w := w) (r := c.1) (fun i z => x z i) hx hnw hcw
  have hpre := hgBoth.union hwt
  let gp : BitString N → BitVec w := fun z =>
    gPosWord w M_scale m₁ n d c.1 (unpackTrainBits (m₁ := m₁) (m₂ := m₂) z) (x z)
  let gn : BitString N → BitVec w := fun z =>
    gNegWord w M_scale m₁ n d c.1 (unpackTrainBits (m₁ := m₁) (m₂ := m₂) z) (x z)
  let wtEq : BooleanFunction N := fun z => decide (weight (x z) = c.1)
  let s2 := inputs N ∪ ((wordWires gp ∪ wordWires gn) ∪ {wtEq})
  have hgp : wordWires gp ⊆ s2 := Set.Subset.trans
    (Set.Subset.trans Set.subset_union_left Set.subset_union_left) Set.subset_union_right
  have hgn : wordWires gn ⊆ s2 := Set.Subset.trans
    (Set.Subset.trans Set.subset_union_right Set.subset_union_left) Set.subset_union_right
  have hwt_mem : wtEq ∈ s2 := Or.inr (Or.inr rfl)
  have hlhs : Synthesis interpretation s2
      (wordWires fun z => gp z * BitVec.ofNat w 100 + BitVec.ofNat w (100 * M_scale))
      ((13 * w ^ 2 + 3 * w + 1) + w + (12 * w + 1)) := by
    have hmul := synthesis_word_mul_const (s := s2) (a := gp) hgp (BitVec.ofNat w 100)
    have hcst := Synthesis.word_const (s := s2) (BitVec.ofNat w (100 * M_scale))
    have hadd := Synthesis.word_add
      (s := s2 ∪ (wordWires (fun z => gp z * BitVec.ofNat w 100) ∪
        wordWires fun _ : BitString N => BitVec.ofNat w (100 * M_scale)))
      (fun z => gp z * BitVec.ofNat w 100) (fun _ => BitVec.ofNat w (100 * M_scale))
      (fun i => Or.inr (Or.inl ⟨i, rfl⟩)) (fun i => Or.inr (Or.inr ⟨i, rfl⟩))
    exact ((hmul.union hcst).trans hadd).mono Set.Subset.rfl Set.Subset.rfl (by omega)
  have hrhs : Synthesis interpretation s2
      (wordWires fun z => gn z * BitVec.ofNat w 100 + BitVec.ofNat w ((2 * c.2.1.1 + 1) * M_scale))
      ((13 * w ^ 2 + 3 * w + 1) + w + (12 * w + 1)) := by
    have hmul := synthesis_word_mul_const (s := s2) (a := gn) hgn (BitVec.ofNat w 100)
    have hcst := Synthesis.word_const (s := s2) (BitVec.ofNat w ((2 * c.2.1.1 + 1) * M_scale))
    have hadd := Synthesis.word_add
      (s := s2 ∪ (wordWires (fun z => gn z * BitVec.ofNat w 100) ∪
        wordWires fun _ : BitString N => BitVec.ofNat w ((2 * c.2.1.1 + 1) * M_scale)))
      (fun z => gn z * BitVec.ofNat w 100) (fun _ => BitVec.ofNat w ((2 * c.2.1.1 + 1) * M_scale))
      (fun i => Or.inr (Or.inl ⟨i, rfl⟩)) (fun i => Or.inr (Or.inr ⟨i, rfl⟩))
    exact ((hmul.union hcst).trans hadd).mono Set.Subset.rfl Set.Subset.rfl (by omega)
  have hult := Synthesis.word_ult
    (s := s2 ∪ (wordWires (fun z => gp z * BitVec.ofNat w 100 + BitVec.ofNat w (100 * M_scale)) ∪
      wordWires (fun z => gn z * BitVec.ofNat w 100 +
        BitVec.ofNat w ((2 * c.2.1.1 + 1) * M_scale))))
    (fun z => gp z * BitVec.ofNat w 100 + BitVec.ofNat w (100 * M_scale))
    (fun z => gn z * BitVec.ofNat w 100 + BitVec.ofNat w ((2 * c.2.1.1 + 1) * M_scale))
    (fun i => Or.inr (Or.inl ⟨i, rfl⟩)) (fun i => Or.inr (Or.inr ⟨i, rfl⟩))
  have hcmp := (hlhs.union hrhs).trans hult
  have hboff := Synthesis.const (s := s2) (n := N) c.2.2
  have hmux := Synthesis.mux
    (s := s2 ∪ ({(fun z : BitString N =>
        (gp z * BitVec.ofNat w 100 + BitVec.ofNat w (100 * M_scale)).ult
          (gn z * BitVec.ofNat w 100 + BitVec.ofNat w ((2 * c.2.1.1 + 1) * M_scale)))} ∪
      {(fun _ : BitString N => c.2.2)}))
    (f := wtEq)
    (a := fun z : BitString N =>
      (gp z * BitVec.ofNat w 100 + BitVec.ofNat w (100 * M_scale)).ult
        (gn z * BitVec.ofNat w 100 + BitVec.ofNat w ((2 * c.2.1.1 + 1) * M_scale)))
    (b := fun _ => c.2.2)
    (Or.inl hwt_mem) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))
  have hres := hpre.trans ((hcmp.union hboff).trans hmux)
  have heq : (fun z : BitString N =>
      if wtEq z then
        (gp z * BitVec.ofNat w 100 + BitVec.ofNat w (100 * M_scale)).ult
          (gn z * BitVec.ofNat w 100 + BitVec.ofNat w ((2 * c.2.1.1 + 1) * M_scale))
      else c.2.2) =
      fun z : BitString N =>
        candEval w M_scale m₁ n d c (unpackTrainBits (m₁ := m₁) (m₂ := m₂) z) (x z) := by
    funext z
    unfold candEval
    simp only [wtEq, gp, gn, decide_eq_true_eq]
  rw [heq] at hres
  refine hres.mono Set.Subset.rfl Set.Subset.rfl ?_
  nlinarith

/-- Explicit De Morgan circuit gate bound for Algorithm 2 (`sliceWeakLearnerFn`). -/
theorem exists_circuit_sliceWeakLearner {w M_scale m₁ m₂ n d L U : ℕ}
    (hn1 : 1 ≤ n) (hnw : n < 2 ^ w) (hUn : U ≤ n) :
    let N := (m₁ + m₂) * (n + 1) + n
    let cTerm : ℕ :=
      2 * (w + m₁ * n ^ d * (n * (12 * w + 2) + 15 * w + 11 * d + 17)) +
      2 * (w + n ^ d * (12 * w + 11 * d + 8)) +
      80 * w ^ 2 + 60 * w + 12
    let cEval : ℕ :=
      2 * (w + (n + 1) ^ d * (cTerm + 12 * w + 1)) + n * (12 * w + 2) + 30 * w ^ 2 + 50 * w + 16
    ∃ D : Circuit Boolean.signature N 1,
      D.Computes interpretation (single (sliceWeakLearnerFn w M_scale m₁ m₂ n d L U)) ∧
      D.size ≤ w + 1 + 200 * (n + 1) * (w + m₂ * (cEval + 12 * w + 6) + cEval + 9 * w + 6) := by
  intro N cTerm cEval
  have hval_x : ∀ (k : Fin m₂) (i : Fin n),
      (fun z : BitString N => unpackValX (m₁ := m₁) (m₂ := m₂) z k i) ∈ inputs N := by
    intro k i
    refine ⟨⟨(m₁ + k.1) * (n + 1) + i.1, by dsimp only [N]; nlinarith [k.2, i.2]⟩, rfl⟩
  have hval_y : ∀ (k : Fin m₂),
      (fun z : BitString N => unpackValY (m₁ := m₁) (m₂ := m₂) z k) ∈ inputs N := by
    intro k
    refine ⟨⟨(m₁ + k.1) * (n + 1) + n, by dsimp only [N]; nlinarith [k.2]⟩, rfl⟩
  have hqry : ∀ (i : Fin n),
      (fun z : BitString N => unpackQuery (M := m₁ + m₂) z i) ∈ inputs N := by
    intro i
    refine ⟨⟨(m₁ + m₂) * (n + 1) + i.1, by dsimp only [N]; omega⟩, rfl⟩
  have hcand : ∀ c ∈ sliceCandList L U,
      Synthesis interpretation (inputs N)
        (wordWires (valErrWord w M_scale m₁ m₂ n d c) ∪
          {(fun z : BitString N =>
            candEval w M_scale m₁ n d c (unpackTrainBits (m₁ := m₁) (m₂ := m₂) z)
              (unpackQuery z))})
        (w + m₂ * (cEval + 12 * w + 6) + cEval) := by
    intro c hc
    have hcn : c.1 ≤ n := (Finset.mem_Icc.mp ((mem_sliceCandList_iff c).mp hc)).2.trans hUn
    have hval_bit : ∀ k ∈ List.finRange m₂,
        Synthesis interpretation (inputs N)
          (wordWires fun z : BitString N =>
            BitVec.ofNat w
              (candEval w M_scale m₁ n d c (unpackTrainBits (m₁ := m₁) (m₂ := m₂) z)
                  (unpackValX (m₁ := m₁) (m₂ := m₂) z k) ^^
                unpackValY (m₁ := m₁) (m₂ := m₂) z k).toNat)
          (cEval + 5) := by
      intro k _
      have hev := synthesis_candEval (w := w) (M_scale := M_scale) (m₁ := m₁) (m₂ := m₂)
        (d := d) hn1 hnw c hcn (fun z => unpackValX (m₁ := m₁) (m₂ := m₂) z k) (hval_x k)
      have hxor := hev.xor (Synthesis.of_mem (hval_y k))
      have hword := synthesis_word_ofBool (w := w)
        (s := inputs N ∪ {(fun z : BitString N =>
          candEval w M_scale m₁ n d c (unpackTrainBits (m₁ := m₁) (m₂ := m₂) z)
            (unpackValX (m₁ := m₁) (m₂ := m₂) z k) ^^
          unpackValY (m₁ := m₁) (m₂ := m₂) z k)}) (Or.inr rfl)
      have hle_bit : cEval + 0 + 4 + 1 ≤ cEval + 5 := by omega
      exact (hxor.trans hword).mono Set.Subset.rfl Set.Subset.rfl hle_bit
    have herr := synthesis_word_sum_list (List.finRange m₂)
      (fun k z => BitVec.ofNat w
        (candEval w M_scale m₁ n d c (unpackTrainBits (m₁ := m₁) (m₂ := m₂) z)
            (unpackValX (m₁ := m₁) (m₂ := m₂) z k) ^^
          unpackValY (m₁ := m₁) (m₂ := m₂) z k).toNat)
      hval_bit
    have hq := synthesis_candEval (w := w) (M_scale := M_scale) (m₁ := m₁) (m₂ := m₂)
      (d := d) hn1 hnw c hcn (fun z => unpackQuery z) hqry
    refine (herr.union hq).mono Set.Subset.rfl Set.Subset.rfl ?_
    rw [List.length_finRange]
    have hrew : cEval + 5 + 12 * w + 1 = cEval + 12 * w + 6 := by omega
    rw [hrew]
  -- Synthesize all candidates plus sentinel `(BitVec.ofNat w (m₂ + 1), false)`.
  let pairs : List ((BitString N → BitVec w) × BooleanFunction N) :=
    (sliceCandList L U).map fun c =>
      (valErrWord w M_scale m₁ m₂ n d c,
        fun z => candEval w M_scale m₁ n d c (unpackTrainBits (m₁ := m₁) (m₂ := m₂) z)
          (unpackQuery z))
  let hd : (BitString N → BitVec w) × BooleanFunction N :=
    (fun _ => BitVec.ofNat w (m₂ + 1), fun _ => false)
  have hall : Synthesis interpretation (inputs N)
      ((wordWires hd.1 ∪ {hd.2}) ∪
        ⋃ p ∈ pairs, (wordWires p.1 ∪ {p.2}))
      (w + 1 + pairs.length * (w + m₂ * (cEval + 12 * w + 6) + cEval)) := by
    have hhd : Synthesis interpretation (inputs N) (wordWires hd.1 ∪ {hd.2}) (w + 1) :=
      (Synthesis.word_const (BitVec.ofNat w (m₂ + 1))).union (Synthesis.const false)
    have hlist : ∀ (l : List (ℕ × Fin 100 × Bool)),
        (∀ c ∈ l, c ∈ sliceCandList L U) →
        Synthesis interpretation (inputs N)
          (⋃ c ∈ l, (wordWires (valErrWord w M_scale m₁ m₂ n d c) ∪
            {(fun z : BitString N =>
              candEval w M_scale m₁ n d c (unpackTrainBits (m₁ := m₁) (m₂ := m₂) z)
                (unpackQuery z))}))
          (l.length * (w + m₂ * (cEval + 12 * w + 6) + cEval)) := by
      intro l hl
      induction l with
      | nil =>
        simp only [List.not_mem_nil, Set.iUnion_of_empty, Set.iUnion_empty, List.length_nil,
          zero_mul]
        exact Synthesis.of_subset (Set.empty_subset _)
      | cons c tl ih =>
        have hc := hcand c (hl c (List.mem_cons_self ..))
        have htl := ih fun c' hc' => hl c' (List.mem_cons_of_mem c hc')
        have hu := hc.union htl
        refine hu.mono Set.Subset.rfl ?_ ?_
        · intro f hf
          simp only [Set.mem_iUnion, List.mem_cons] at hf
          rcases hf with ⟨c', rfl | hmem, hf'⟩
          · exact Or.inl hf'
          · exact Or.inr (Set.mem_iUnion₂.mpr ⟨c', hmem, hf'⟩)
        · simp only [List.length_cons]
          ring_nf
          omega
    have hcand_all := hlist (sliceCandList L U) fun _ h => h
    have hEq_set : (⋃ p ∈ pairs, (wordWires p.1 ∪ {p.2})) =
        ⋃ c ∈ sliceCandList L U, (wordWires (valErrWord w M_scale m₁ m₂ n d c) ∪
          {(fun z : BitString N =>
            candEval w M_scale m₁ n d c (unpackTrainBits (m₁ := m₁) (m₂ := m₂) z)
              (unpackQuery z))}) := by
      ext f
      simp only [pairs, Set.mem_iUnion, List.mem_map]
      constructor
      · rintro ⟨p, ⟨c, hc, rfl⟩, hf⟩
        exact ⟨c, hc, hf⟩
      · rintro ⟨c, hc, hf⟩
        exact ⟨_, ⟨c, hc, rfl⟩, hf⟩
    rw [hEq_set]
    simpa [pairs, List.length_map] using hhd.union hcand_all
  let sAll := inputs N ∪ ((wordWires hd.1 ∪ {hd.2}) ∪ ⋃ p ∈ pairs, (wordWires p.1 ∪ {p.2}))
  have hfold := synthesis_foldl_keyedMinWord (s := sAll) hd pairs
    ⟨fun _ hf => Or.inr (Or.inl (Or.inl hf)),
      Or.inr (Or.inl (Or.inr rfl))⟩
    (fun p hp => ⟨fun _ hf => Or.inr (Or.inr (Set.mem_iUnion₂.mpr ⟨p, hp, Or.inl hf⟩)),
      Or.inr (Or.inr (Set.mem_iUnion₂.mpr ⟨p, hp, Or.inr rfl⟩))⟩)
  have hfin := hall.trans (hfold.mono Set.Subset.rfl Set.subset_union_right le_rfl)
  have hfn_eq : (fun z : BitString N =>
      ((pairs.map fun p => (p.1 z, p.2 z)).foldl keyedMinWord (hd.1 z, hd.2 z)).2) =
      sliceWeakLearnerFn w M_scale m₁ m₂ n d L U := by
    funext z
    simp [pairs, hd, sliceWeakLearnerFn, List.map_map, Function.comp_def]
  rw [hfn_eq] at hfin
  have hlen_pairs : pairs.length ≤ 200 * (n + 1) := by
    simp only [pairs, List.length_map]
    exact (length_sliceCandList_le L U).trans (Nat.mul_le_mul_left 200 (by omega))
  have hcost : w + 1 + pairs.length * (w + m₂ * (cEval + 12 * w + 6) + cEval) +
      pairs.length * (9 * w + 6) ≤
      w + 1 + 200 * (n + 1) * (w + m₂ * (cEval + 12 * w + 6) + cEval + 9 * w + 6) := by
    have hfac : pairs.length * (w + m₂ * (cEval + 12 * w + 6) + cEval) +
        pairs.length * (9 * w + 6) =
        pairs.length * (w + m₂ * (cEval + 12 * w + 6) + cEval + 9 * w + 6) := by ring
    rw [Nat.add_assoc, hfac]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hlen_pairs) (w + 1)
  obtain ⟨D, hD_comp, hD_size⟩ := (hfin.mono Set.Subset.rfl Set.Subset.rfl hcost).exists_circuit
  exact ⟨D, hD_comp, hD_size⟩

/-! ### Semantic equations for Algorithm 2 evaluation -/

/-- Formula equation for `gTermPosWord`. -/
theorem gTermPosWord_eq (w M_scale m₁ n r d' : ℕ) (B : TopSet n d')
    (z₁ : BitString (m₁ * (n + 1))) (x : BitString n) :
    gTermPosWord w M_scale m₁ n r d' B z₁ x =
      (estPosWord w m₁ r B z₁ * chiBasisPosWord w B x +
        estNegWord w m₁ r B z₁ * chiBasisNegWord w B x) *
        BitVec.ofNat w (evalScaledWeight M_scale m₁ n r d' B) := by rfl

/-- Formula equation for `gTermNegWord`. -/
theorem gTermNegWord_eq (w M_scale m₁ n r d' : ℕ) (B : TopSet n d')
    (z₁ : BitString (m₁ * (n + 1))) (x : BitString n) :
    gTermNegWord w M_scale m₁ n r d' B z₁ x =
      (estPosWord w m₁ r B z₁ * chiBasisNegWord w B x +
        estNegWord w m₁ r B z₁ * chiBasisPosWord w B x) *
        BitVec.ofNat w (evalScaledWeight M_scale m₁ n r d' B) := by rfl

/-- Formula equation for `gPosWord`. -/
theorem gPosWord_eq (w M_scale m₁ n d r : ℕ)
    (z₁ : BitString (m₁ * (n + 1))) (x : BitString n) :
    gPosWord w M_scale m₁ n d r z₁ x =
      bitVecSum ((topSetPairs n d).map fun p =>
        gTermPosWord w M_scale m₁ n r p.1.1 p.2 z₁ x) := by rfl

/-- Formula equation for `gNegWord`. -/
theorem gNegWord_eq (w M_scale m₁ n d r : ℕ)
    (z₁ : BitString (m₁ * (n + 1))) (x : BitString n) :
    gNegWord w M_scale m₁ n d r z₁ x =
      bitVecSum ((topSetPairs n d).map fun p =>
        gTermNegWord w M_scale m₁ n r p.1.1 p.2 z₁ x) := by rfl

/-- Formula equation for `candEval`. -/
theorem candEval_eq (w M_scale m₁ n d : ℕ) (c : ℕ × Fin 100 × Bool)
    (z₁ : BitString (m₁ * (n + 1))) (x : BitString n) :
    candEval w M_scale m₁ n d c z₁ x =
      if weight x = c.1 then
        (gPosWord w M_scale m₁ n d c.1 z₁ x * BitVec.ofNat w 100 +
            BitVec.ofNat w (100 * M_scale)).ult
          (gNegWord w M_scale m₁ n d c.1 z₁ x * BitVec.ofNat w 100 +
            BitVec.ofNat w ((2 * c.2.1.1 + 1) * M_scale))
      else c.2.2 := by rfl

/-- Formula equation for `valErrWord`. -/
theorem valErrWord_eq (w M_scale m₁ m₂ n d : ℕ) (c : ℕ × Fin 100 × Bool)
    (z : BitString ((m₁ + m₂) * (n + 1) + n)) :
    valErrWord w M_scale m₁ m₂ n d c z =
      bitVecSum ((List.finRange m₂).map fun k =>
        BitVec.ofNat w
          (candEval w M_scale m₁ n d c (unpackTrainBits (m₁ := m₁) (m₂ := m₂) z)
              (unpackValX (m₁ := m₁) (m₂ := m₂) z k) ^^
            unpackValY (m₁ := m₁) (m₂ := m₂) z k).toNat) := by rfl

/-- Formula equation for `sliceWeakLearner`. -/
theorem sliceWeakLearner_eq (w M_scale m₁ m₂ n d L U : ℕ)
    (S : LabeledSample (BitString n) Bool (m₁ + m₂)) (x : BitString n) :
    sliceWeakLearner w M_scale m₁ m₂ n d L U S x =
      sliceWeakLearnerFn w M_scale m₁ m₂ n d L U (packSamplesAndQuery S x) := by rfl

/-- Formula equation for `sliceWeakLearnerFn`. -/
theorem sliceWeakLearnerFn_eq (w M_scale m₁ m₂ n d L U : ℕ)
    (z : BitString ((m₁ + m₂) * (n + 1) + n)) :
    sliceWeakLearnerFn w M_scale m₁ m₂ n d L U z =
      (((sliceCandList L U).map fun c =>
          (valErrWord w M_scale m₁ m₂ n d c z,
            candEval w M_scale m₁ n d c (unpackTrainBits (m₁ := m₁) (m₂ := m₂) z)
              (unpackQuery z))).foldl
        keyedMinWord (BitVec.ofNat w (m₂ + 1), false)).2 := by rfl

/-- `unpackTrainBits (packSamplesAndQuery S x)` is independent of the query `x`. -/
theorem unpackTrainBits_packSamplesAndQuery_indep {m₁ m₂ n : ℕ}
    (S : LabeledSample (BitString n) Bool (m₁ + m₂)) (x₁ x₂ : BitString n) :
    unpackTrainBits (m₁ := m₁) (m₂ := m₂) (packSamplesAndQuery S x₁) =
      unpackTrainBits (m₁ := m₁) (m₂ := m₂) (packSamplesAndQuery S x₂) := by
  funext idx
  unfold unpackTrainBits packSamplesAndQuery
  have hlt : idx.1 < (m₁ + m₂) * (n + 1) := by
    have h1 : m₁ * (n + 1) ≤ (m₁ + m₂) * (n + 1) :=
      Nat.mul_le_mul_right (n + 1) (Nat.le_add_right m₁ m₂)
    exact lt_of_lt_of_le idx.2 h1
  rw [dite_eq_left_of_eq_true (eq_true hlt), dite_eq_left_of_eq_true (eq_true hlt)]

end Papers.arxiv_2203_12246
