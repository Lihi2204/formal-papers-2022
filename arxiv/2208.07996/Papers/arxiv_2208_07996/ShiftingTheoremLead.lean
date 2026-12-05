module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chao Ma, Lexing Ying, "Correcting Convexity
   Bias in Function and Functional Estimate", arXiv:2208.07996 (v2),
   https://arxiv.org/abs/2208.07996. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_07996.ShiftingIntegrability

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Shifting Debiasing Mean Squared Error: Leading Taylor Residual Bound

This module formalizes the pointwise Taylor expansion residual bound for the conditional expected
shift $\bar{c}$ under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2208_07996.abs_expectedShiftC_add_leading_le`:
  pointwise Taylor expansion residual bound for $\bar{c}$.

## Source correspondence

Source: `main.tex` (`arXiv:2208.07996v2`).

- `\label{eqn:I_est}` (§6.2.1): `abs_expectedShiftC_add_leading_le`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Matrix InnerProductSpace

namespace Papers.arxiv_2208_07996

/-! ### Section 3a: Pointwise Taylor Expansion Residual Identity and Term Bounds -/

private lemma expectedShiftC_add_leading_eq {d n : ℕ} (hn : 1 ≤ n)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    let xbar := sampleAvg x
    let Hbar := hessianMatrix F xbar
    let Tbar := thirdDerivTensor F xbar
    let H₀ := hessianMatrix F (xStar μ)
    let T₀ := thirdDerivTensor F (xStar μ)
    let rF : (Fin n → Fin n) → ℝ := fun k₀ ↦
      F (bootstrapMean x k₀) -
        (F xbar + ⟪gradVec F xbar, bootstrapMean x k₀ - xbar⟫_ℝ +
          (1 / 2 : ℝ) * quadForm Hbar (bootstrapMean x k₀ - xbar) +
          (1 / 6 : ℝ) * thirdForm Tbar (bootstrapMean x k₀ - xbar)
            (bootstrapMean x k₀ - xbar) (bootstrapMean x k₀ - xbar))
    let rH : Fin n → ℝ := fun i ↦
      quadForm Hbar (x i - xbar) - quadForm H₀ (x i - xbar) -
        thirdForm T₀ (x i - xbar) (x i - xbar) (xbar - xStar μ)
    expectedShiftC F x +
      (2 * (n : ℝ) ^ 2)⁻¹ * ∑ i : Fin n, quadForm H₀ (x i - xbar) +
      (2 * (n : ℝ) ^ 2)⁻¹ *
        ∑ i : Fin n, thirdForm T₀ (x i - xbar) (x i - xbar) (xbar - xStar μ) =
      -((2 * (n : ℝ) ^ 2)⁻¹ * ∑ i : Fin n, rH i +
        (6 * (n : ℝ) ^ 3)⁻¹ *
          ∑ i : Fin n, thirdForm Tbar (x i - xbar) (x i - xbar) (x i - xbar) +
        bootstrapSingleExpect rF) := by
  intro xbar Hbar Tbar H₀ T₀ rF rH
  have hdecomp_k : (fun k₀ : Fin n → Fin n ↦ F (bootstrapMean x k₀) - F xbar) =
      fun k₀ ↦ ⟪gradVec F xbar, bootstrapMean x k₀ - xbar⟫_ℝ +
        (1 / 2 : ℝ) * quadForm Hbar (bootstrapMean x k₀ - xbar) +
        (1 / 6 : ℝ) * thirdForm Tbar (bootstrapMean x k₀ - xbar)
          (bootstrapMean x k₀ - xbar) (bootstrapMean x k₀ - xbar) +
        rF k₀ := by
    funext k₀; dsimp [rF]; ring
  have hneg_c : -expectedShiftC F x =
      bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦ F (bootstrapMean x k₀) - F xbar) := by
    rw [expectedShiftC_def, bootstrapSingleExpect_sub, bootstrapSingleExpect_const hn]
    change -(F xbar - bootstrapSingleExpect _) = bootstrapSingleExpect _ - F xbar; ring
  have hlin0 : bootstrapSingleExpect
      (fun k₀ : Fin n → Fin n ↦ ⟪gradVec F xbar, bootstrapMean x k₀ - xbar⟫_ℝ) = 0 :=
    bootstrapSingleExpect_inner_sub_sampleAvg hn hn x (gradVec F xbar)
  have hquad_bs : bootstrapSingleExpect
      (fun k₀ : Fin n → Fin n ↦ (1 / 2 : ℝ) * quadForm Hbar (bootstrapMean x k₀ - xbar)) =
      (2 * (n : ℝ) ^ 2)⁻¹ * ∑ i : Fin n, quadForm Hbar (x i - xbar) := by
    rw [bootstrapSingleExpect_const_mul, bootstrapSingleExpect_quadForm hn hn x Hbar]
    rw [sq, mul_inv, mul_inv]; ring
  have hcub_bs : bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦
      (1 / 6 : ℝ) * thirdForm Tbar (bootstrapMean x k₀ - xbar)
        (bootstrapMean x k₀ - xbar) (bootstrapMean x k₀ - xbar)) =
      (6 * (n : ℝ) ^ 3)⁻¹ *
        ∑ i : Fin n, thirdForm Tbar (x i - xbar) (x i - xbar) (x i - xbar) := by
    rw [bootstrapSingleExpect_const_mul, bootstrapSingleExpect_thirdForm hn hn x Tbar]
    rw [show (n : ℝ) ^ 2 * (n : ℝ) = (n : ℝ) ^ 3 by ring, mul_inv]; ring
  have hexp_c : -expectedShiftC F x =
      (2 * (n : ℝ) ^ 2)⁻¹ * ∑ i : Fin n, quadForm Hbar (x i - xbar) +
      (6 * (n : ℝ) ^ 3)⁻¹ *
        ∑ i : Fin n, thirdForm Tbar (x i - xbar) (x i - xbar) (x i - xbar) +
      bootstrapSingleExpect rF := by
    rw [hneg_c, hdecomp_k, bootstrapSingleExpect_add, bootstrapSingleExpect_add,
      bootstrapSingleExpect_add, hlin0, zero_add, hquad_bs, hcub_bs]
  have hH_split : ∑ i : Fin n, quadForm Hbar (x i - xbar) =
      (∑ i : Fin n, quadForm H₀ (x i - xbar)) +
      (∑ i : Fin n, thirdForm T₀ (x i - xbar) (x i - xbar) (xbar - xStar μ)) +
      ∑ i : Fin n, rH i := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp [rH]; ring
  have hneg_eq : -expectedShiftC F x =
      (2 * (n : ℝ) ^ 2)⁻¹ * ∑ i : Fin n, quadForm H₀ (x i - xbar) +
      (2 * (n : ℝ) ^ 2)⁻¹ *
        ∑ i : Fin n, thirdForm T₀ (x i - xbar) (x i - xbar) (xbar - xStar μ) +
      ((2 * (n : ℝ) ^ 2)⁻¹ * ∑ i : Fin n, rH i +
        (6 * (n : ℝ) ^ 3)⁻¹ *
          ∑ i : Fin n, thirdForm Tbar (x i - xbar) (x i - xbar) (x i - xbar) +
        bootstrapSingleExpect rF) := by
    rw [hexp_c, hH_split]; ring
  linarith

private lemma abs_sum_rH_bound {d n : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (rH : Fin n → ℝ) {MH : ℝ}
    (hrH : ∀ i : Fin n,
      |rH i| ≤ MH * ‖x i - sampleAvg x‖ ^ 2 * ‖sampleAvg x - xStar μ‖ ^ 2) :
    |(2 * (n : ℝ) ^ 2)⁻¹ * ∑ i : Fin n, rH i| ≤
      MH * (((n : ℝ) ^ 2)⁻¹ * (∑ i : Fin n, ‖x i - sampleAvg x‖ ^ 2) *
        ‖sampleAvg x - xStar μ‖ ^ 2) := by
  let xbar := sampleAvg x
  have hsum_le : |∑ i : Fin n, rH i| ≤
      MH * (∑ i : Fin n, ‖x i - xbar‖ ^ 2) * ‖xbar - xStar μ‖ ^ 2 := by
    calc |∑ i : Fin n, rH i| ≤ ∑ i : Fin n, |rH i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin n, (MH * ‖x i - xbar‖ ^ 2 * ‖xbar - xStar μ‖ ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ hrH i
      _ = MH * (∑ i : Fin n, ‖x i - xbar‖ ^ 2) * ‖xbar - xStar μ‖ ^ 2 := by
          rw [← Finset.sum_mul, ← Finset.mul_sum]
  have hhalf : (2 * (n : ℝ) ^ 2)⁻¹ ≤ ((n : ℝ) ^ 2)⁻¹ := by
    rw [mul_inv]; nlinarith [show (0 : ℝ) ≤ ((n : ℝ) ^ 2)⁻¹ by positivity]
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (2 * (n : ℝ) ^ 2)⁻¹)]
  calc (2 * (n : ℝ) ^ 2)⁻¹ * |∑ i : Fin n, rH i|
      ≤ ((n : ℝ) ^ 2)⁻¹ * |∑ i : Fin n, rH i| :=
        mul_le_mul_of_nonneg_right hhalf (abs_nonneg _)
    _ ≤ ((n : ℝ) ^ 2)⁻¹ * (MH * (∑ i : Fin n, ‖x i - xbar‖ ^ 2) * ‖xbar - xStar μ‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = MH * (((n : ℝ) ^ 2)⁻¹ * (∑ i : Fin n, ‖x i - xbar‖ ^ 2) * ‖xbar - xStar μ‖ ^ 2) := by ring

private lemma abs_sum_thirdForm_Tbar_bound {d n : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (x : Fin n → EuclideanSpace ℝ (Fin d))
    (Tbar T₀ : Fin d → Fin d → Fin d → ℝ) {MT : ℝ}
    (hT_lip : ∀ v : EuclideanSpace ℝ (Fin d),
      |thirdForm Tbar v v v - thirdForm T₀ v v v| ≤
        MT * ‖sampleAvg x - xStar μ‖ * ‖v‖ ^ 3) :
    let CT₀ : ℝ := ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, |T₀ a b c|
    |(6 * (n : ℝ) ^ 3)⁻¹ *
        ∑ i : Fin n, thirdForm Tbar (x i - sampleAvg x) (x i - sampleAvg x)
          (x i - sampleAvg x)| ≤
      CT₀ * (((n : ℝ) ^ 3)⁻¹ * ∑ i : Fin n, ‖x i - sampleAvg x‖ ^ 3) +
      MT * (((n : ℝ) ^ 3)⁻¹ * (∑ i : Fin n, ‖x i - sampleAvg x‖ ^ 3) *
        ‖sampleAvg x - xStar μ‖) := by
  intro CT₀
  let xbar := sampleAvg x
  have hitem : ∀ i : Fin n, |thirdForm Tbar (x i - xbar) (x i - xbar) (x i - xbar)| ≤
      (CT₀ + MT * ‖xbar - xStar μ‖) * ‖x i - xbar‖ ^ 3 := fun i ↦ by
    let v := x i - xbar
    have h1' : |thirdForm Tbar v v v - thirdForm T₀ v v v| ≤
        MT * ‖xbar - xStar μ‖ * ‖v‖ ^ 3 := hT_lip v
    have h2 : |thirdForm T₀ v v v| ≤ CT₀ * ‖v‖ ^ 3 :=
      (abs_thirdForm_le_sum_abs_mul_norm T₀ v v v).trans_eq (by dsimp [CT₀]; ring)
    have htri : |thirdForm Tbar v v v| ≤
        |thirdForm Tbar v v v - thirdForm T₀ v v v| + |thirdForm T₀ v v v| := by
      simpa only [sub_add_cancel] using abs_add_le (thirdForm Tbar v v v - thirdForm T₀ v v v)
        (thirdForm T₀ v v v)
    calc |thirdForm Tbar v v v| ≤ MT * ‖xbar - xStar μ‖ * ‖v‖ ^ 3 + CT₀ * ‖v‖ ^ 3 := by linarith
      _ = (CT₀ + MT * ‖xbar - xStar μ‖) * ‖v‖ ^ 3 := by ring
  have hsum_le : |∑ i : Fin n, thirdForm Tbar (x i - xbar) (x i - xbar) (x i - xbar)| ≤
      (CT₀ + MT * ‖xbar - xStar μ‖) * ∑ i : Fin n, ‖x i - xbar‖ ^ 3 := by
    calc |∑ i : Fin n, thirdForm Tbar (x i - xbar) (x i - xbar) (x i - xbar)|
        ≤ ∑ i : Fin n, |thirdForm Tbar (x i - xbar) (x i - xbar) (x i - xbar)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin n, (CT₀ + MT * ‖xbar - xStar μ‖) * ‖x i - xbar‖ ^ 3 :=
          Finset.sum_le_sum fun i _ ↦ hitem i
      _ = (CT₀ + MT * ‖xbar - xStar μ‖) * ∑ i : Fin n, ‖x i - xbar‖ ^ 3 := by rw [← Finset.mul_sum]
  have hsixth : (6 * (n : ℝ) ^ 3)⁻¹ ≤ ((n : ℝ) ^ 3)⁻¹ := by
    rw [mul_inv]; nlinarith [show (0 : ℝ) ≤ ((n : ℝ) ^ 3)⁻¹ by positivity]
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (6 * (n : ℝ) ^ 3)⁻¹)]
  calc (6 * (n : ℝ) ^ 3)⁻¹ *
        |∑ i : Fin n, thirdForm Tbar (x i - xbar) (x i - xbar) (x i - xbar)|
      ≤ ((n : ℝ) ^ 3)⁻¹ *
        |∑ i : Fin n, thirdForm Tbar (x i - xbar) (x i - xbar) (x i - xbar)| :=
        mul_le_mul_of_nonneg_right hsixth (abs_nonneg _)
    _ ≤ ((n : ℝ) ^ 3)⁻¹ *
        ((CT₀ + MT * ‖xbar - xStar μ‖) * ∑ i : Fin n, ‖x i - xbar‖ ^ 3) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = CT₀ * (((n : ℝ) ^ 3)⁻¹ * ∑ i : Fin n, ‖x i - xbar‖ ^ 3) +
        MT * (((n : ℝ) ^ 3)⁻¹ * (∑ i : Fin n, ‖x i - xbar‖ ^ 3) * ‖xbar - xStar μ‖) := by ring

private lemma abs_bootstrapSingleExpect_rF_bound {d n : ℕ} (hn : 1 ≤ n)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (rF : (Fin n → Fin n) → ℝ)
    {MF : ℝ} (hMF0 : 0 ≤ MF)
    (hrF : ∀ k₀ : Fin n → Fin n,
      |rF k₀| ≤ MF * ‖bootstrapMean x k₀ - sampleAvg x‖ ^ 4) :
    |bootstrapSingleExpect rF| ≤
      4 * MF * (((n : ℝ) ^ 3)⁻¹ * ∑ i : Fin n, ‖x i - sampleAvg x‖ ^ 4) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  let xbar := sampleAvg x
  have hpt_rF : ∀ k₀ : Fin n → Fin n,
      -(MF * ‖bootstrapMean x k₀ - xbar‖ ^ 4) ≤ rF k₀ ∧
        rF k₀ ≤ MF * ‖bootstrapMean x k₀ - xbar‖ ^ 4 := fun k₀ ↦
    abs_le.mp (hrF k₀)
  have hbs_upper : bootstrapSingleExpect rF ≤
      MF * bootstrapSingleExpect
        (fun k₀ : Fin n → Fin n ↦ ‖bootstrapMean x k₀ - xbar‖ ^ 4) := by
    rw [← bootstrapSingleExpect_const_mul]
    exact bootstrapSingleExpect_mono fun k₀ ↦ (hpt_rF k₀).2
  have hbs_lower : -(MF * bootstrapSingleExpect
      (fun k₀ : Fin n → Fin n ↦ ‖bootstrapMean x k₀ - xbar‖ ^ 4)) ≤
      bootstrapSingleExpect rF := by
    have hneg : bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦
        -(MF * ‖bootstrapMean x k₀ - xbar‖ ^ 4)) =
        -(MF * bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦
          ‖bootstrapMean x k₀ - xbar‖ ^ 4)) := by
      simp_rw [← neg_one_mul (MF * _)]
      rw [bootstrapSingleExpect_const_mul, bootstrapSingleExpect_const_mul]
    rw [← hneg]
    exact bootstrapSingleExpect_mono fun k₀ ↦ (hpt_rF k₀).1
  have hbs_abs : |bootstrapSingleExpect rF| ≤
      MF * bootstrapSingleExpect
        (fun k₀ : Fin n → Fin n ↦ ‖bootstrapMean x k₀ - xbar‖ ^ 4) :=
    abs_le.mpr ⟨hbs_lower, hbs_upper⟩
  have hbs4 := bootstrapSingleExpect_norm_sub_pow_four_le hn x
  have hsq_sum : (∑ i : Fin n, ‖x i - xbar‖ ^ 2) ^ 2 ≤
      (n : ℝ) * ∑ i : Fin n, ‖x i - xbar‖ ^ 4 := by
    have h := sq_sum_finset_le Finset.univ (fun i : Fin n ↦ ‖x i - xbar‖ ^ 2)
    rw [Finset.card_univ, Fintype.card_fin] at h
    refine h.trans_eq ?_; congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hterm1 : 3 * ((n : ℝ) ^ 2)⁻¹ * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖x i - xbar‖ ^ 2) ^ 2 ≤
      3 * (((n : ℝ) ^ 3)⁻¹ * ∑ i : Fin n, ‖x i - xbar‖ ^ 4) := by
    have heq : 3 * ((n : ℝ) ^ 2)⁻¹ * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖x i - xbar‖ ^ 2) ^ 2 =
        3 * ((n : ℝ) ^ 4)⁻¹ * (∑ i : Fin n, ‖x i - xbar‖ ^ 2) ^ 2 := by
      rw [mul_pow, ← inv_pow]; ring
    rw [heq]
    calc 3 * ((n : ℝ) ^ 4)⁻¹ * (∑ i : Fin n, ‖x i - xbar‖ ^ 2) ^ 2
        ≤ 3 * ((n : ℝ) ^ 4)⁻¹ * ((n : ℝ) * ∑ i : Fin n, ‖x i - xbar‖ ^ 4) :=
          mul_le_mul_of_nonneg_left hsq_sum (by positivity)
      _ = 3 * (((n : ℝ) ^ 3)⁻¹ * ∑ i : Fin n, ‖x i - xbar‖ ^ 4) := by
          field_simp [hn_pos.ne']
  have hterm2 : ((n : ℝ) ^ 3)⁻¹ * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖x i - xbar‖ ^ 4) ≤
      ((n : ℝ) ^ 3)⁻¹ * ∑ i : Fin n, ‖x i - xbar‖ ^ 4 := by
    have hn_inv : (n : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hn1
    have hnn : 0 ≤ ∑ i : Fin n, ‖x i - xbar‖ ^ 4 := Finset.sum_nonneg fun _ _ ↦ by positivity
    exact mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right hn_inv hnn).trans_eq (one_mul _)) (by positivity)
  calc |bootstrapSingleExpect rF|
      ≤ MF * bootstrapSingleExpect
          (fun k₀ : Fin n → Fin n ↦ ‖bootstrapMean x k₀ - xbar‖ ^ 4) := hbs_abs
    _ ≤ MF * (3 * ((n : ℝ) ^ 2)⁻¹ * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖x i - xbar‖ ^ 2) ^ 2 +
          ((n : ℝ) ^ 3)⁻¹ * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖x i - xbar‖ ^ 4)) :=
        mul_le_mul_of_nonneg_left hbs4 hMF0
    _ ≤ MF * (4 * (((n : ℝ) ^ 3)⁻¹ * ∑ i : Fin n, ‖x i - xbar‖ ^ 4)) := by gcongr; linarith
    _ = 4 * MF * (((n : ℝ) ^ 3)⁻¹ * ∑ i : Fin n, ‖x i - xbar‖ ^ 4) := by ring

/-- Pointwise Taylor expansion residual bound for the conditional expected shift $\bar{c}$. -/
lemma abs_expectedShiftC_add_leading_le {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : HasBoundedFourthDeriv F) :
    ∃ C ≥ (0 : ℝ), ∀ (n : ℕ), 1 ≤ n → ∀ x : Fin n → EuclideanSpace ℝ (Fin d),
      |expectedShiftC F x +
        (2 * (n : ℝ) ^ 2)⁻¹ *
          ∑ i : Fin n, quadForm (hessianMatrix F (xStar μ)) (x i - sampleAvg x) +
        (2 * (n : ℝ) ^ 2)⁻¹ * ∑ i : Fin n,
          thirdForm (thirdDerivTensor F (xStar μ))
            (x i - sampleAvg x) (x i - sampleAvg x) (sampleAvg x - xStar μ)| ≤
        C * (((n : ℝ) ^ 2)⁻¹ * (∑ i : Fin n, ‖x i - sampleAvg x‖ ^ 2) *
            ‖sampleAvg x - xStar μ‖ ^ 2 +
          ((n : ℝ) ^ 3)⁻¹ * ∑ i : Fin n, ‖x i - sampleAvg x‖ ^ 3 +
          ((n : ℝ) ^ 3)⁻¹ * (∑ i : Fin n, ‖x i - sampleAvg x‖ ^ 3) *
            ‖sampleAvg x - xStar μ‖ +
          ((n : ℝ) ^ 3)⁻¹ * ∑ i : Fin n, ‖x i - sampleAvg x‖ ^ 4) := by
  obtain ⟨MF, hMF0, hMF⟩ := taylor_F_bound hF
  obtain ⟨MH, hMH0, hMH⟩ := taylor_quadForm_hessian_bound hF
  obtain ⟨MT, hMT0, _, hMT⟩ := taylor_thirdDeriv_bound hF
  let T₀ := thirdDerivTensor F (xStar μ)
  let CT₀ : ℝ := ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, |T₀ a b c|
  have hCT₀ : 0 ≤ CT₀ := Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  let C : ℝ := MH + CT₀ + MT + 4 * MF
  refine ⟨C, by dsimp [C]; positivity, fun n hn x ↦ ?_⟩
  let xbar := sampleAvg x
  let Hbar := hessianMatrix F xbar
  let Tbar := thirdDerivTensor F xbar
  let H₀ := hessianMatrix F (xStar μ)
  let rF : (Fin n → Fin n) → ℝ := fun k₀ ↦
    F (bootstrapMean x k₀) -
      (F xbar + ⟪gradVec F xbar, bootstrapMean x k₀ - xbar⟫_ℝ +
        (1 / 2 : ℝ) * quadForm Hbar (bootstrapMean x k₀ - xbar) +
        (1 / 6 : ℝ) * thirdForm Tbar (bootstrapMean x k₀ - xbar)
          (bootstrapMean x k₀ - xbar) (bootstrapMean x k₀ - xbar))
  let rH : Fin n → ℝ := fun i ↦
    quadForm Hbar (x i - xbar) - quadForm H₀ (x i - xbar) -
      thirdForm T₀ (x i - xbar) (x i - xbar) (xbar - xStar μ)
  have hdiff_eq : expectedShiftC F x +
      (2 * (n : ℝ) ^ 2)⁻¹ * ∑ i : Fin n, quadForm H₀ (x i - xbar) +
      (2 * (n : ℝ) ^ 2)⁻¹ *
        ∑ i : Fin n, thirdForm T₀ (x i - xbar) (x i - xbar) (xbar - xStar μ) =
      -((2 * (n : ℝ) ^ 2)⁻¹ * ∑ i : Fin n, rH i +
        (6 * (n : ℝ) ^ 3)⁻¹ *
          ∑ i : Fin n, thirdForm Tbar (x i - xbar) (x i - xbar) (x i - xbar) +
        bootstrapSingleExpect rF) :=
    expectedShiftC_add_leading_eq hn μ F x
  have h_rH_bound : |(2 * (n : ℝ) ^ 2)⁻¹ * ∑ i : Fin n, rH i| ≤
      MH * (((n : ℝ) ^ 2)⁻¹ * (∑ i : Fin n, ‖x i - xbar‖ ^ 2) * ‖xbar - xStar μ‖ ^ 2) :=
    abs_sum_rH_bound μ x rH fun i ↦ hMH (xStar μ) xbar (x i - xbar)
  have h_cub_bound : |(6 * (n : ℝ) ^ 3)⁻¹ *
      ∑ i : Fin n, thirdForm Tbar (x i - xbar) (x i - xbar) (x i - xbar)| ≤
      CT₀ * (((n : ℝ) ^ 3)⁻¹ * ∑ i : Fin n, ‖x i - xbar‖ ^ 3) +
      MT * (((n : ℝ) ^ 3)⁻¹ * (∑ i : Fin n, ‖x i - xbar‖ ^ 3) * ‖xbar - xStar μ‖) :=
    abs_sum_thirdForm_Tbar_bound μ x Tbar T₀ fun v ↦ (hMT (xStar μ) xbar v v v).trans_eq (by ring)
  have h_rF_bound : |bootstrapSingleExpect rF| ≤
      4 * MF * (((n : ℝ) ^ 3)⁻¹ * ∑ i : Fin n, ‖x i - xbar‖ ^ 4) :=
    abs_bootstrapSingleExpect_rF_bound hn x rF hMF0 fun k₀ ↦ hMF xbar (bootstrapMean x k₀)
  rw [hdiff_eq, abs_neg]
  have htri1 := abs_add_le
    ((2 * (n : ℝ) ^ 2)⁻¹ * ∑ i : Fin n, rH i +
      (6 * (n : ℝ) ^ 3)⁻¹ * ∑ i : Fin n, thirdForm Tbar (x i - xbar) (x i - xbar) (x i - xbar))
    (bootstrapSingleExpect rF)
  have htri2 := abs_add_le
    ((2 * (n : ℝ) ^ 2)⁻¹ * ∑ i : Fin n, rH i)
    ((6 * (n : ℝ) ^ 3)⁻¹ * ∑ i : Fin n, thirdForm Tbar (x i - xbar) (x i - xbar) (x i - xbar))
  let E2 : ℝ := ((n : ℝ) ^ 2)⁻¹ * (∑ i : Fin n, ‖x i - xbar‖ ^ 2) * ‖xbar - xStar μ‖ ^ 2
  let E3 : ℝ := ((n : ℝ) ^ 3)⁻¹ * ∑ i : Fin n, ‖x i - xbar‖ ^ 3
  let E4 : ℝ := ((n : ℝ) ^ 3)⁻¹ * (∑ i : Fin n, ‖x i - xbar‖ ^ 3) * ‖xbar - xStar μ‖
  let E5 : ℝ := ((n : ℝ) ^ 3)⁻¹ * ∑ i : Fin n, ‖x i - xbar‖ ^ 4
  have hE2 : 0 ≤ E2 := by dsimp [E2]; positivity
  have hE3 : 0 ≤ E3 := by dsimp [E3]; positivity
  have hE4 : 0 ≤ E4 := by dsimp [E4]; positivity
  have hE5 : 0 ≤ E5 := by dsimp [E5]; positivity
  have hcomb : MH * E2 + CT₀ * E3 + MT * E4 + 4 * MF * E5 ≤ C * (E2 + E3 + E4 + E5) := by
    dsimp [C]; nlinarith [hMH0, hCT₀, hMT0, hMF0]
  change _ ≤ C * (E2 + E3 + E4 + E5)
  linarith

end Papers.arxiv_2208_07996
