module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gilles Mordant, "About limiting spectral
   distributions of block-rescaled empirical covariance matrices", arXiv:2201.07621,
   https://arxiv.org/abs/2201.07621. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.CircleIntegral

import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Fisher Matrix Reduction and Cauchy Contour Integral Moments

This module formalizes the Fisher-matrix reduction, the Fisher limiting spectral distribution
(LSD), its Cauchy contour integral moment representation, and the closed-form rational moments `I₁`
and `I₂` in Mordant's paper `arXiv:2201.07621v1` (*About limiting spectral distributions of
block-rescaled empirical covariance matrices*).

## Main declarations

* `orthProjRow`, `fisherSampleMatrix`, `fisherSampleMatrix_mul_add_inv_eq`,
  `trace_cross_gram_pow_eq_trace_fisher_pow`, `trace_cross_gram_pow_eq_trace_fisher_pow_of_pos`:
  row-space orthogonal projector `P_X = Xᵀ (X Xᵀ)⁻¹ X` and deterministic trace reduction to the
  sample Fisher matrix `F`.
* `fisherLSDH`, `fisherLSDA`, `fisherLSDB`, `fisherLSDDensity`, `fisherLSDMeasure`,
  `fisherLSDMoment`: parameters, Lebesgue density, measure, and rational moments `I_k(s, t)` of
  the Fisher limiting spectral distribution.
* `fisherLSDMoment_eq_setIntegral_Ioo`, `fisherLSDMoment_eq_circleIntegral`,
  `circleIntegral_div_mul_sub_pow`, `fisherLSDMoment_one`, `fisherLSDMoment_two`: Lebesgue set
  integral and Cauchy unit-circle contour integral formulas for `I_k(s, t)`, the two-pole Cauchy
  residue evaluation, and exact closed forms for `I₁` and `I₂`.

## Source correspondence

* `LSD_blockCov.tex` (`arXiv:2201.07621v1`), §1.3 lines 258–315, including equations
  `\eqref{eq: funcOfFish}` (lines 263–271) and `\eqref{eq: firstMom}` (line 313).

## Source Notes

None in this module; the two finite-sample/parameter discrepancies elsewhere in the source are
recorded in `README.md` (`## Formalization Notes`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Complex Set Filter
open scoped Matrix ENNReal NNReal Topology

namespace Papers.arxiv_2201_07621

/-! ### Part 1: Row-space orthogonal projector and Fisher matrix trace identity -/

section FisherMatrix

/-- The orthogonal projector `P_X = Xᵀ * (X * Xᵀ)⁻¹ * X` onto the row space of `X : Matrix α γ ℝ`
(`LSD_blockCov.tex` line 260). -/
def orthProjRow {α γ : Type*} [Fintype α] [DecidableEq α] [Fintype γ] (X : Matrix α γ ℝ) :
    Matrix γ γ ℝ :=
  Xᵀ * (X * Xᵀ)⁻¹ * X

/-- Definitional expansion of `orthProjRow`. -/
theorem orthProjRow_def {α γ : Type*} [Fintype α] [DecidableEq α] [Fintype γ] (X : Matrix α γ ℝ) :
    orthProjRow X = Xᵀ * (X * Xᵀ)⁻¹ * X := by rfl

/-- `orthProjRow X` is always symmetric (Hermitian over `ℝ`). -/
theorem orthProjRow_isHermitian {α γ : Type*} [Fintype α] [DecidableEq α] [Fintype γ]
    (X : Matrix α γ ℝ) : (orthProjRow X).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, orthProjRow_def, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.transpose_nonsing_inv, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.mul_assoc]

/-- Right multiplication of `X` by `orthProjRow X` reproduces `X` when `X * Xᵀ` is positive
definite. -/
theorem mul_orthProjRow_eq {α γ : Type*} [Fintype α] [DecidableEq α] [Fintype γ]
    {X : Matrix α γ ℝ} (hX : (X * Xᵀ).PosDef) : X * orthProjRow X = X := by
  have hunit : IsUnit (X * Xᵀ).det := isUnit_iff_ne_zero.mpr hX.det_pos.ne'
  calc X * orthProjRow X = (X * Xᵀ) * (X * Xᵀ)⁻¹ * X := by
        simp only [orthProjRow_def, Matrix.mul_assoc]
    _ = (1 : Matrix α α ℝ) * X := by rw [Matrix.mul_nonsing_inv _ hunit]
    _ = X := Matrix.one_mul X

/-- `orthProjRow X` is idempotent when `X * Xᵀ` is positive definite. -/
theorem orthProjRow_mul_self {α γ : Type*} [Fintype α] [DecidableEq α] [Fintype γ]
    {X : Matrix α γ ℝ} (hX : (X * Xᵀ).PosDef) :
    orthProjRow X * orthProjRow X = orthProjRow X := by
  calc orthProjRow X * orthProjRow X = Xᵀ * (X * Xᵀ)⁻¹ * (X * orthProjRow X) := by
        rw [orthProjRow_def, Matrix.mul_assoc, Matrix.mul_assoc]
    _ = orthProjRow X := by rw [mul_orthProjRow_eq hX, orthProjRow_def]

/-- `orthProjRow X` and `1 - orthProjRow X` are mutually orthogonal when `X * Xᵀ` is positive
definite. -/
theorem orthProjRow_mul_one_sub {α γ : Type*} [Fintype α] [DecidableEq α]
    [Fintype γ] [DecidableEq γ] {X : Matrix α γ ℝ} (hX : (X * Xᵀ).PosDef) :
    orthProjRow X * (1 - orthProjRow X) = 0 := by
  rw [Matrix.mul_sub, Matrix.mul_one, orthProjRow_mul_self hX, sub_self]

/-- The complementary projector `1 - orthProjRow X` is idempotent when `X * Xᵀ` is positive
definite. -/
theorem one_sub_orthProjRow_mul_self {α γ : Type*} [Fintype α] [DecidableEq α]
    [Fintype γ] [DecidableEq γ] {X : Matrix α γ ℝ} (hX : (X * Xᵀ).PosDef) :
    (1 - orthProjRow X) * (1 - orthProjRow X) = 1 - orthProjRow X := by
  rw [Matrix.sub_mul, Matrix.one_mul, orthProjRow_mul_one_sub hX, sub_zero]

/-- `orthProjRow X` is positive semidefinite when `X * Xᵀ` is positive definite. -/
theorem posSemidef_orthProjRow {α γ : Type*} [Fintype α] [DecidableEq α] [Fintype γ]
    {X : Matrix α γ ℝ} (hX : (X * Xᵀ).PosDef) : (orthProjRow X).PosSemidef := by
  have heq : (orthProjRow X)ᴴ * orthProjRow X = orthProjRow X := by
    rw [(orthProjRow_isHermitian X).eq, orthProjRow_mul_self hX]
  rw [← heq]
  exact Matrix.posSemidef_conjTranspose_mul_self (orthProjRow X)

/-- The sample Fisher matrix
`F = ((card α)⁻¹ • (Y * P_X * Yᵀ)) * (((card γ - card α)⁻¹ • (Y * (1 - P_X) * Yᵀ)))⁻¹`
(`LSD_blockCov.tex` line 269). -/
def fisherSampleMatrix {α β γ : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    [Fintype γ] [DecidableEq γ] (X : Matrix α γ ℝ) (Y : Matrix β γ ℝ) : Matrix β β ℝ :=
  ((Fintype.card α : ℝ)⁻¹ • (Y * orthProjRow X * Yᵀ)) *
    ((((Fintype.card γ : ℝ) - Fintype.card α)⁻¹ • (Y * (1 - orthProjRow X) * Yᵀ)))⁻¹

/-- Definitional expansion of `fisherSampleMatrix`. -/
theorem fisherSampleMatrix_def {α β γ : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
    (X : Matrix α γ ℝ) (Y : Matrix β γ ℝ) :
    fisherSampleMatrix X Y =
      ((Fintype.card α : ℝ)⁻¹ • (Y * orthProjRow X * Yᵀ)) *
        ((((Fintype.card γ : ℝ) - Fintype.card α)⁻¹ • (Y * (1 - orthProjRow X) * Yᵀ)))⁻¹ := by rfl

/-- Matrix-level Fisher identity: `F * (F + α_n • 1)⁻¹ = Y * P_X * Yᵀ * (Y * Yᵀ)⁻¹` where
`α_n = (card γ - card α) / card α` (`LSD_blockCov.tex` lines 265–271). -/
theorem fisherSampleMatrix_mul_add_inv_eq {α β γ : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
    {X : Matrix α γ ℝ} {Y : Matrix β γ ℝ} (hX : (X * Xᵀ).PosDef)
    (hYorth : (Y * (1 - orthProjRow X) * Yᵀ).PosDef)
    (hα : 0 < ((Fintype.card γ : ℝ) - Fintype.card α) / Fintype.card α) :
    let αn : ℝ := ((Fintype.card γ : ℝ) - Fintype.card α) / Fintype.card α
    let F := fisherSampleMatrix X Y
    F * (F + αn • 1)⁻¹ = Y * orthProjRow X * Yᵀ * (Y * Yᵀ)⁻¹ := by
  intro αn F
  set A : Matrix β β ℝ := Y * orthProjRow X * Yᵀ
  set B : Matrix β β ℝ := Y * (1 - orthProjRow X) * Yᵀ
  set p : ℝ := (Fintype.card α : ℝ)
  set m : ℝ := (Fintype.card γ : ℝ) - Fintype.card α
  have hp_pos : 0 < p := by
    by_contra hp
    have hp0 : p = 0 := le_antisymm (not_lt.mp hp) (Nat.cast_nonneg _)
    simp [hp0] at hα
  have hm_pos : 0 < m := (div_pos_iff_of_pos_right hp_pos).mp hα
  have hAB : A + B = Y * Yᵀ := by
    calc A + B = Y * (orthProjRow X + (1 - orthProjRow X)) * Yᵀ := by
          simp only [A, B, Matrix.mul_add, Matrix.add_mul]
      _ = Y * (1 : Matrix γ γ ℝ) * Yᵀ := by rw [add_sub_cancel]
      _ = Y * Yᵀ := by rw [Matrix.mul_one]
  have hA_psd : A.PosSemidef := by
    have hYt : Yᵀ = Yᴴ := by rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    rw [show A = Y * orthProjRow X * Yᴴ from by rw [← hYt]]
    exact (posSemidef_orthProjRow hX).mul_mul_conjTranspose_same Y
  have hYY_pd : (Y * Yᵀ).PosDef := by
    rw [← hAB]
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (hA_psd.isHermitian.add hYorth.isHermitian) fun x hx ↦ ?_
    rw [Matrix.add_mulVec, dotProduct_add]
    exact add_pos_of_nonneg_of_pos (hA_psd.dotProduct_mulVec_nonneg x)
      (hYorth.dotProduct_mulVec_pos hx)
  have hB_unit : IsUnit B.det := isUnit_iff_ne_zero.mpr hYorth.det_pos.ne'
  have hYY_unit : IsUnit (Y * Yᵀ).det := isUnit_iff_ne_zero.mpr hYY_pd.det_pos.ne'
  have hmB_inv : (m⁻¹ • B)⁻¹ = m • B⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hm_pos.ne', one_smul,
      Matrix.mul_nonsing_inv _ hB_unit]
  have hF : F = αn • (A * B⁻¹) := by
    change (p⁻¹ • A) * (m⁻¹ • B)⁻¹ = (m / p) • (A * B⁻¹)
    rw [hmB_inv, Matrix.smul_mul, Matrix.mul_smul, smul_smul, div_eq_inv_mul]
  have hsum : F + αn • (1 : Matrix β β ℝ) = αn • ((Y * Yᵀ) * B⁻¹) := by
    rw [hF, ← smul_add, ← hAB, Matrix.add_mul, ← Matrix.mul_nonsing_inv B hB_unit]
  have hsum_inv : (F + αn • (1 : Matrix β β ℝ))⁻¹ = αn⁻¹ • (B * (Y * Yᵀ)⁻¹) := by
    rw [hsum]
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hα.ne', one_smul]
    calc (Y * Yᵀ) * B⁻¹ * (B * (Y * Yᵀ)⁻¹) = (Y * Yᵀ) * (B⁻¹ * B) * (Y * Yᵀ)⁻¹ := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by
        rw [Matrix.nonsing_inv_mul _ hB_unit, Matrix.mul_one, Matrix.mul_nonsing_inv _ hYY_unit]
  rw [hsum_inv, hF, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hα.ne', one_smul]
  calc A * B⁻¹ * (B * (Y * Yᵀ)⁻¹) = A * (B⁻¹ * B) * (Y * Yᵀ)⁻¹ := by simp only [Matrix.mul_assoc]
    _ = A * (Y * Yᵀ)⁻¹ := by rw [Matrix.nonsing_inv_mul _ hB_unit, Matrix.mul_one]

private theorem trace_mul_pow_comm {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (U : Matrix α β ℝ) (V : Matrix β α ℝ) :
    ∀ {η : ℕ}, 1 ≤ η → ((U * V) ^ η).trace = ((V * U) ^ η).trace
  | 0, hη => absurd hη (Nat.not_succ_le_zero 0)
  | m + 1, _ => by
    have hpow : ∀ n : ℕ, (U * V) ^ (n + 1) = U * ((V * U) ^ n * V) := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ (U * V), ih, pow_succ (V * U)]; simp only [Matrix.mul_assoc]
    rw [hpow m, Matrix.trace_mul_comm, Matrix.mul_assoc, ← pow_succ]

/-- Rectangular Fisher trace identity (`\eqref{eq: funcOfFish}`, `LSD_blockCov.tex` lines 263–271):
for positive exponent `1 ≤ η`, the trace of the `η`-th power of the cross-Gram product equals the
trace of `(F * (F + α_n • 1)⁻¹) ^ η`. -/
theorem trace_cross_gram_pow_eq_trace_fisher_pow_of_pos {α β γ : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
    {X : Matrix α γ ℝ} {Y : Matrix β γ ℝ} (hX : (X * Xᵀ).PosDef)
    (hYorth : (Y * (1 - orthProjRow X) * Yᵀ).PosDef)
    (hα : 0 < ((Fintype.card γ : ℝ) - Fintype.card α) / Fintype.card α) {η : ℕ} (hη : 1 ≤ η) :
    let αn : ℝ := ((Fintype.card γ : ℝ) - Fintype.card α) / Fintype.card α
    let F := fisherSampleMatrix X Y
    (((X * Yᵀ) * (Y * Yᵀ)⁻¹ * (Y * Xᵀ) * (X * Xᵀ)⁻¹) ^ η).trace =
      ((F * (F + αn • 1)⁻¹) ^ η).trace := by
  intro αn F
  rw [show F * (F + αn • 1)⁻¹ = Y * orthProjRow X * Yᵀ * (Y * Yᵀ)⁻¹ from
    fisherSampleMatrix_mul_add_inv_eq hX hYorth hα]
  let U : Matrix α β ℝ := (X * Yᵀ) * (Y * Yᵀ)⁻¹
  let V : Matrix β α ℝ := (Y * Xᵀ) * (X * Xᵀ)⁻¹
  have hUV : U * V = (X * Yᵀ) * (Y * Yᵀ)⁻¹ * (Y * Xᵀ) * (X * Xᵀ)⁻¹ := by
    simp only [U, V, Matrix.mul_assoc]
  have hVU : V * U = Y * orthProjRow X * Yᵀ * (Y * Yᵀ)⁻¹ := by
    simp only [U, V, orthProjRow_def, Matrix.mul_assoc]
  rw [← hUV, ← hVU]
  exact trace_mul_pow_comm U V hη

/-- Fisher trace identity (`\eqref{eq: funcOfFish}`, `LSD_blockCov.tex` lines 263–271) for
equal-block-size matrices `X : Matrix α γ ℝ` and `Y : Matrix β γ ℝ` (`card α = card β`), valid
for every `η : ℕ` (including `η = 0`). In particular, when `α = β` (`p = q`), the cardinality
condition holds by `rfl`. -/
theorem trace_cross_gram_pow_eq_trace_fisher_pow {α β γ : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
    {X : Matrix α γ ℝ} {Y : Matrix β γ ℝ} (hcard : Fintype.card α = Fintype.card β)
    (hX : (X * Xᵀ).PosDef) (hYorth : (Y * (1 - orthProjRow X) * Yᵀ).PosDef)
    (hα : 0 < ((Fintype.card γ : ℝ) - Fintype.card α) / Fintype.card α) (η : ℕ) :
    let αn : ℝ := ((Fintype.card γ : ℝ) - Fintype.card α) / Fintype.card α
    let F := fisherSampleMatrix X Y
    (((X * Yᵀ) * (Y * Yᵀ)⁻¹ * (Y * Xᵀ) * (X * Xᵀ)⁻¹) ^ η).trace =
      ((F * (F + αn • 1)⁻¹) ^ η).trace := by
  rcases Nat.eq_zero_or_pos η with rfl | hη
  · simp [Matrix.trace_one, hcard]
  · exact trace_cross_gram_pow_eq_trace_fisher_pow_of_pos hX hYorth hα hη

end FisherMatrix

/-! ### Part 2: Fisher limiting spectral distribution and moments -/

section FisherLSD

/-- Parameter `h(s, t) = √(s + t - s * t)` of the Fisher limiting spectral distribution
(`LSD_blockCov.tex` line 284). -/
def fisherLSDH (s t : ℝ) : ℝ :=
  Real.sqrt (s + t - s * t)

/-- Left support endpoint `a(s, t) = (1 - h(s, t)) ^ 2 / (1 - t) ^ 2` of the Fisher limiting
spectral distribution (`LSD_blockCov.tex` line 284). -/
def fisherLSDA (s t : ℝ) : ℝ :=
  (1 - fisherLSDH s t) ^ 2 / (1 - t) ^ 2

/-- Right support endpoint `b(s, t) = (1 + h(s, t)) ^ 2 / (1 - t) ^ 2` of the Fisher limiting
spectral distribution (`LSD_blockCov.tex` line 284). -/
def fisherLSDB (s t : ℝ) : ℝ :=
  (1 + fisherLSDH s t) ^ 2 / (1 - t) ^ 2

/-- Lebesgue density `p_{s, t}(x)` of the continuous part of the Fisher limiting spectral
distribution (`LSD_blockCov.tex` line 280). -/
def fisherLSDDensity (s t x : ℝ) : ℝ :=
  if 0 < s ∧ 0 < t ∧ t < 1 ∧ x ∈ Set.Ioo (fisherLSDA s t) (fisherLSDB s t) then
    (1 - t) / (2 * Real.pi * x * (s + t * x)) *
      Real.sqrt ((fisherLSDB s t - x) * (x - fisherLSDA s t))
  else 0

/-- The continuous Fisher limiting spectral measure with Lebesgue density `fisherLSDDensity s t`
(`LSD_blockCov.tex` lines 278–280). -/
def fisherLSDMeasure (s t : ℝ) : Measure ℝ :=
  volume.withDensity (fun x ↦ ENNReal.ofReal (fisherLSDDensity s t x))

/-- The rational Fisher LSD moment `I_k(s, t) = ∫ (x / (x + s / t)) ^ k dF_{s, t}(x)`
(`LSD_blockCov.tex` lines 276, 289). -/
def fisherLSDMoment (s t : ℝ) (k : ℕ) : ℝ :=
  ∫ x, (x / (x + s / t)) ^ k ∂fisherLSDMeasure s t

theorem fisherLSDH_def (s t : ℝ) : fisherLSDH s t = Real.sqrt (s + t - s * t) := by rfl
theorem fisherLSDA_def (s t : ℝ) : fisherLSDA s t = (1 - fisherLSDH s t) ^ 2 / (1 - t) ^ 2 := by
  rfl
theorem fisherLSDB_def (s t : ℝ) : fisherLSDB s t = (1 + fisherLSDH s t) ^ 2 / (1 - t) ^ 2 := by
  rfl
theorem fisherLSDDensity_def (s t x : ℝ) :
    fisherLSDDensity s t x =
      if 0 < s ∧ 0 < t ∧ t < 1 ∧ x ∈ Set.Ioo (fisherLSDA s t) (fisherLSDB s t) then
        (1 - t) / (2 * Real.pi * x * (s + t * x)) *
          Real.sqrt ((fisherLSDB s t - x) * (x - fisherLSDA s t))
      else 0 := by rfl

/-- Outside `0 < t < 1` (`1 ≤ t`), `fisherLSDDensity s t` vanishes identically on `ℝ`. -/
theorem fisherLSDDensity_eq_zero_of_one_le {s t : ℝ} (ht : 1 ≤ t) (x : ℝ) :
    fisherLSDDensity s t x = 0 := by
  rw [fisherLSDDensity_def, ite_eq_right_iff]
  rintro ⟨_, _, ht₁, _⟩
  exact absurd ht₁ (not_lt.mpr ht)
theorem fisherLSDMeasure_def (s t : ℝ) :
    fisherLSDMeasure s t = volume.withDensity (fun x ↦ ENNReal.ofReal (fisherLSDDensity s t x)) :=
  by rfl
theorem fisherLSDMoment_def (s t : ℝ) (k : ℕ) :
    fisherLSDMoment s t k = ∫ x, (x / (x + s / t)) ^ k ∂fisherLSDMeasure s t := by rfl

/-- `fisherLSDH s t` is strictly positive for `0 < s` and `0 < t < 1`. -/
theorem fisherLSDH_pos {s t : ℝ} (hs : 0 < s) (ht₀ : 0 < t) (ht₁ : t < 1) :
    0 < fisherLSDH s t := by
  rw [fisherLSDH_def]; exact Real.sqrt_pos.mpr (by nlinarith)

/-- Square of `fisherLSDH s t` when `0 ≤ s`, `0 ≤ t`, and `t ≤ 1`. -/
theorem fisherLSDH_sq {s t : ℝ} (hs : 0 ≤ s) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    fisherLSDH s t ^ 2 = s + t - s * t := by
  rw [fisherLSDH_def, Real.sq_sqrt (by nlinarith)]

@[simp]
theorem fisherLSDH_one_left (t : ℝ) : fisherLSDH 1 t = 1 := by
  rw [fisherLSDH_def]; ring_nf; exact Real.sqrt_one

@[simp]
theorem fisherLSDA_one_left (t : ℝ) : fisherLSDA 1 t = 0 := by simp [fisherLSDA_def]

theorem fisherLSDA_nonneg (s t : ℝ) : 0 ≤ fisherLSDA s t := by rw [fisherLSDA_def]; positivity

theorem fisherLSDA_lt_fisherLSDB {s t : ℝ} (hs : 0 < s) (ht₀ : 0 < t) (ht₁ : t < 1) :
    fisherLSDA s t < fisherLSDB s t := by
  have hh : 0 < fisherLSDH s t := fisherLSDH_pos hs ht₀ ht₁
  have hdiff : fisherLSDB s t - fisherLSDA s t = 4 * fisherLSDH s t / (1 - t) ^ 2 := by
    rw [fisherLSDA_def, fisherLSDB_def]; ring
  linarith [show 0 < 4 * fisherLSDH s t / (1 - t) ^ 2 by positivity]

/-- Fundamental separation `t < fisherLSDH s t` for `0 < s` and `0 < t < 1`, placing the pole
`-t / h` strictly inside the unit disc and `-h / t` strictly outside. -/
theorem lt_fisherLSDH_of_lt_one {s t : ℝ} (hs : 0 < s) (ht₀ : 0 < t) (ht₁ : t < 1) :
    t < fisherLSDH s t := by
  have hh : 0 < fisherLSDH s t := fisherLSDH_pos hs ht₀ ht₁
  have hsq : fisherLSDH s t ^ 2 - t ^ 2 = (s + t) * (1 - t) := by
    rw [fisherLSDH_sq hs.le ht₀.le ht₁.le]; ring
  have hpos : 0 < fisherLSDH s t ^ 2 - t ^ 2 := by rw [hsq]; positivity
  nlinarith

/-- `fisherLSDDensity s t` is nonnegative everywhere. -/
theorem fisherLSDDensity_nonneg (s t x : ℝ) : 0 ≤ fisherLSDDensity s t x := by
  unfold fisherLSDDensity
  split_ifs with h
  · rcases h with ⟨hs, ht₀, ht₁, hx⟩
    have hx_pos : 0 < x := lt_of_le_of_lt (fisherLSDA_nonneg s t) hx.1
    have hstx : 0 < s + t * x := by positivity
    have h1t : 0 < 1 - t := sub_pos.mpr ht₁
    positivity
  · exact le_rfl

/-- Borel measurability of `fisherLSDDensity s t`. -/
@[fun_prop]
theorem measurable_fisherLSDDensity (s t : ℝ) : Measurable (fisherLSDDensity s t) := by
  by_cases hst : 0 < s ∧ 0 < t ∧ t < 1
  · rcases hst with ⟨hs, ht₀, ht₁⟩
    have hfun : fisherLSDDensity s t =
        (Set.Ioo (fisherLSDA s t) (fisherLSDB s t)).indicator (fun x ↦
          (1 - t) / (2 * Real.pi * x * (s + t * x)) *
            Real.sqrt ((fisherLSDB s t - x) * (x - fisherLSDA s t))) := by
      ext x; unfold fisherLSDDensity
      by_cases hx : x ∈ Set.Ioo (fisherLSDA s t) (fisherLSDB s t) <;> simp [hs, ht₀, ht₁, hx]
    rw [hfun]
    exact Measurable.indicator (by fun_prop) measurableSet_Ioo
  · have hfun : fisherLSDDensity s t = fun _ ↦ 0 := by
      ext x; unfold fisherLSDDensity
      rw [ite_eq_right_iff]
      rintro ⟨hs, ht₀, ht₁, _⟩
      exact absurd ⟨hs, ht₀, ht₁⟩ hst
    rw [hfun]; exact measurable_const

end FisherLSD

/-! ### Part 3: Cauchy contour integral representation and moments `I₁`, `I₂` -/

section ContourMoments

/-- Lebesgue set-integral representation of `fisherLSDMoment s t k` over the support interval
`(fisherLSDA s t, fisherLSDB s t)` (`LSD_blockCov.tex` lines 273–284). -/
theorem fisherLSDMoment_eq_setIntegral_Ioo {s t : ℝ} (hs : 0 < s) (ht₀ : 0 < t)
    (ht₁ : t < 1) (k : ℕ) :
    fisherLSDMoment s t k =
      ∫ x in Set.Ioo (fisherLSDA s t) (fisherLSDB s t),
        (x / (x + s / t)) ^ k *
          ((1 - t) / (2 * Real.pi * x * (s + t * x)) *
            Real.sqrt ((fisherLSDB s t - x) * (x - fisherLSDA s t))) := by
  have hmeas : Measurable (fun x ↦ ENNReal.ofReal (fisherLSDDensity s t x)) :=
    (measurable_fisherLSDDensity s t).ennreal_ofReal
  rw [fisherLSDMoment_def, fisherLSDMeasure_def,
    integral_withDensity_eq_integral_toReal_smul hmeas (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have hsupp : ∀ x ∉ Set.Ioo (fisherLSDA s t) (fisherLSDB s t),
      (ENNReal.ofReal (fisherLSDDensity s t x)).toReal • (x / (x + s / t)) ^ k = 0 := by
    intro x hx
    have hd : fisherLSDDensity s t x = 0 := by unfold fisherLSDDensity; simp [hx]
    simp [hd]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp]
  refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
  have hd : fisherLSDDensity s t x =
      (1 - t) / (2 * Real.pi * x * (s + t * x)) *
        Real.sqrt ((fisherLSDB s t - x) * (x - fisherLSDA s t)) := by
    unfold fisherLSDDensity; simp [hs, ht₀, ht₁, hx]
  rw [ENNReal.toReal_ofReal (fisherLSDDensity_nonneg s t x), hd, smul_eq_mul, mul_comm]

private theorem fisherLSDMoment_eq_trig_integral {s t : ℝ} (hs : 0 < s) (ht₀ : 0 < t)
    (ht₁ : t < 1) {k : ℕ} (hk : 1 ≤ k) :
    fisherLSDMoment s t k =
      ∫ θ in (0 : ℝ)..Real.pi,
        (2 * (1 - t) * t ^ k * fisherLSDH s t ^ 2 / Real.pi) *
          ((1 + fisherLSDH s t ^ 2 + 2 * fisherLSDH s t * Real.cos θ) ^ (k - 1) *
            Real.sin θ ^ 2) /
          (s * (1 - t) ^ 2 + t * (1 + fisherLSDH s t ^ 2 + 2 * fisherLSDH s t * Real.cos θ)) ^
            (k + 1) := by
  set h := fisherLSDH s t; set a := fisherLSDA s t; set b := fisherLSDB s t
  have hh : 0 < h := fisherLSDH_pos hs ht₀ ht₁
  have h1t : 0 < 1 - t := sub_pos.mpr ht₁
  let f : ℝ → ℝ := fun θ ↦ (1 + h ^ 2 + 2 * h * Real.cos θ) / (1 - t) ^ 2
  let f' : ℝ → ℝ := fun θ ↦ -(2 * h * Real.sin θ / (1 - t) ^ 2)
  let g : ℝ → ℝ := fun x ↦ (x / (x + s / t)) ^ k *
    ((1 - t) / (2 * Real.pi * x * (s + t * x)) * Real.sqrt ((b - x) * (x - a)))
  have hf0 : f 0 = b := by simp [f, b, fisherLSDB_def, h]; ring
  have hfpi : f Real.pi = a := by simp [f, a, fisherLSDA_def, h]; ring
  have hf_cont : ContinuousOn f (Set.Icc 0 Real.pi) := by fun_prop
  have hff' : ∀ θ ∈ Set.Ioo 0 Real.pi, HasDerivAt f (f' θ) θ := fun θ _ ↦ by
    have hd := (((Real.hasDerivAt_cos θ).const_mul (2 * h)).const_add (1 + h ^ 2)).div_const
      ((1 - t) ^ 2)
    exact hd.congr_deriv (by simp [f']; ring)
  have hf'_le : ∀ θ ∈ Set.Ioo 0 Real.pi, f' θ ≤ 0 := fun θ hθ ↦ by
    have hsin : 0 < Real.sin θ := Real.sin_pos_of_mem_Ioo hθ
    dsimp only [f']
    linarith [show 0 < 2 * h * Real.sin θ / (1 - t) ^ 2 by positivity]
  have hjac := MeasureTheory.integral_Icc_deriv_smul_of_deriv_nonpos (g := g)
    hf_cont hff' hf'_le Real.pi_pos.le
  rw [hfpi, hf0] at hjac
  rw [fisherLSDMoment_eq_setIntegral_Ioo hs ht₀ ht₁ k, ← integral_Icc_eq_integral_Ioo]
  have hjac' : ∫ u in Set.Icc a b, g u = ∫ θ in Set.Icc 0 Real.pi, -(f' θ • g (f θ)) := by
    rw [integral_neg, hjac, neg_neg]
  rw [hjac', integral_Icc_eq_integral_Ioo, intervalIntegral.integral_of_le Real.pi_pos.le,
    Measure.restrict_congr_set Ioc_ae_eq_Icc,
    ← Measure.restrict_congr_set (μ := volume) Ioo_ae_eq_Icc]
  refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦ ?_
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_mem_Ioo hθ
  have hcos_gt : -1 < Real.cos θ := by
    rw [← Real.cos_pi]
    exact Real.strictAntiOn_cos (Set.Ioo_subset_Icc_self hθ) (Set.right_mem_Icc.mpr Real.pi_pos.le)
      hθ.2
  have hnum_pos : 0 < 1 + h ^ 2 + 2 * h * Real.cos θ := by
    have hsq : 0 ≤ (1 - h) ^ 2 := sq_nonneg (1 - h)
    nlinarith
  have hfx_pos : 0 < f θ := div_pos hnum_pos (sq_pos_of_pos h1t)
  have hstfx_pos : 0 < s + t * f θ := by positivity
  have hrad : (b - f θ) * (f θ - a) = (2 * h * Real.sin θ / (1 - t) ^ 2) ^ 2 := by
    have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
    dsimp only [f, a, b]
    rw [fisherLSDA_def, fisherLSDB_def]
    change (((1 + h) ^ 2 / (1 - t) ^ 2 - (1 + h ^ 2 + 2 * h * Real.cos θ) / (1 - t) ^ 2) *
      ((1 + h ^ 2 + 2 * h * Real.cos θ) / (1 - t) ^ 2 - (1 - h) ^ 2 / (1 - t) ^ 2)) =
      (2 * h * Real.sin θ / (1 - t) ^ 2) ^ 2
    field_simp [h1t.ne']
    linear_combination -4 * h ^ 2 * hcs
  have hsqrt : Real.sqrt ((b - f θ) * (f θ - a)) = 2 * h * Real.sin θ / (1 - t) ^ 2 := by
    rw [hrad, Real.sqrt_sq (by positivity)]
  have hpow_fx : f θ ^ k = f θ ^ (k - 1) * f θ := by rw [← pow_succ, Nat.sub_add_cancel hk]
  have hdiv_fx : (f θ / (f θ + s / t)) ^ k = t ^ k * f θ ^ k / (s + t * f θ) ^ k := by
    rw [show f θ / (f θ + s / t) = t * f θ / (s + t * f θ) by
        field_simp [ht₀.ne', hstfx_pos.ne']; ring,
      div_pow, mul_pow]
  dsimp only [g, f']
  rw [smul_eq_mul, hsqrt, hdiv_fx, hpow_fx]
  dsimp only [f]
  have hden_pos : 0 < s * (1 - t) ^ 2 + t * (1 + h ^ 2 + 2 * h * Real.cos θ) := by positivity
  have hst_fx : s + t * ((1 + h ^ 2 + 2 * h * Real.cos θ) / (1 - t) ^ 2) =
      (s * (1 - t) ^ 2 + t * (1 + h ^ 2 + 2 * h * Real.cos θ)) / (1 - t) ^ 2 := by
    field_simp [h1t.ne']
  rw [hst_fx, div_pow, div_pow]
  have h1t2_k : ((1 - t) ^ 2) ^ k = ((1 - t) ^ 2) ^ (k - 1) * (1 - t) ^ 2 := by
    rw [← pow_succ, Nat.sub_add_cancel hk]
  have hden_k : (s * (1 - t) ^ 2 + t * (1 + h ^ 2 + 2 * h * Real.cos θ)) ^ (k + 1) =
      (s * (1 - t) ^ 2 + t * (1 + h ^ 2 + 2 * h * Real.cos θ)) ^ k *
        (s * (1 - t) ^ 2 + t * (1 + h ^ 2 + 2 * h * Real.cos θ)) := pow_succ _ k
  rw [h1t2_k, hden_k]
  field_simp [Real.pi_pos.ne', h1t.ne', hnum_pos.ne', hden_pos.ne']

/-- Euler identity `2 cos θ = z + z⁻¹` along `z = circleMap 0 1 θ` on the unit circle. -/
theorem two_mul_cos_circleMap (θ : ℝ) :
    2 * (Real.cos θ : ℂ) = circleMap 0 1 θ + (circleMap 0 1 θ)⁻¹ := by
  rw [Complex.ofReal_cos, Complex.cos, circleMap]
  simp only [zero_add, Complex.ofReal_one, one_mul, ← Complex.exp_neg, neg_mul]
  ring

private theorem four_mul_sin_sq_circleMap (θ : ℝ) :
    4 * (Real.sin θ : ℂ) ^ 2 = -(1 - circleMap 0 1 θ ^ 2) ^ 2 / circleMap 0 1 θ ^ 2 := by
  have hz : circleMap 0 1 θ ≠ 0 := by simp [circleMap]
  have hsin : 2 * Complex.I * (Real.sin θ : ℂ) = circleMap 0 1 θ - (circleMap 0 1 θ)⁻¹ := by
    rw [Complex.ofReal_sin, Complex.sin, circleMap]
    simp only [zero_add, Complex.ofReal_one, one_mul, ← Complex.exp_neg, neg_mul]
    ring_nf; rw [Complex.I_sq]; ring
  have hsq : (2 * Complex.I * (Real.sin θ : ℂ)) ^ 2 =
      (circleMap 0 1 θ - (circleMap 0 1 θ)⁻¹) ^ 2 := congrArg (· ^ 2) hsin
  have hI : (2 * Complex.I * (Real.sin θ : ℂ)) ^ 2 = -4 * (Real.sin θ : ℂ) ^ 2 := by
    calc (2 * Complex.I * (Real.sin θ : ℂ)) ^ 2 = 4 * Complex.I ^ 2 * (Real.sin θ : ℂ) ^ 2 := by
          ring
      _ = -4 * (Real.sin θ : ℂ) ^ 2 := by rw [Complex.I_sq]; ring
  rw [hI] at hsq
  field_simp [hz] at hsq ⊢
  linear_combination -hsq

/-- **Cauchy contour integral representation of Fisher LSD moments** (`LSD_blockCov.tex`
lines 288–295): for `0 < s`, `0 < t < 1`, and `1 ≤ k`, `I_k(s, t)` equals the unit-circle contour
integral around `C(0, 1)`. -/
theorem fisherLSDMoment_eq_circleIntegral {s t : ℝ} (hs : 0 < s) (ht₀ : 0 < t) (ht₁ : t < 1)
    {k : ℕ} (hk : 1 ≤ k) :
    (fisherLSDMoment s t k : ℂ) =
      -(1 - t) / (4 * Real.pi * Complex.I * t * (fisherLSDH s t : ℂ) ^ (k - 1)) *
        ∮ z in C(0, 1),
          ((1 + fisherLSDH s t * z) ^ (k - 1) * (fisherLSDH s t + z) ^ (k - 1) *
              (1 - z ^ 2) ^ 2) /
            (z * (z + fisherLSDH s t / t) ^ (k + 1) * (z + t / fisherLSDH s t) ^ (k + 1)) := by
  set h := fisherLSDH s t
  have hh : 0 < h := fisherLSDH_pos hs ht₀ ht₁
  have hth : t < h := lt_fisherLSDH_of_lt_one hs ht₀ ht₁
  have hh_sq : h ^ 2 = s + t - s * t := fisherLSDH_sq hs.le ht₀.le ht₁.le
  let Φ : ℝ → ℝ := fun θ ↦
    (2 * (1 - t) * t ^ k * h ^ 2 / Real.pi) *
      ((1 + h ^ 2 + 2 * h * Real.cos θ) ^ (k - 1) * Real.sin θ ^ 2) /
      (s * (1 - t) ^ 2 + t * (1 + h ^ 2 + 2 * h * Real.cos θ)) ^ (k + 1)
  have hden_pos : ∀ θ : ℝ, 0 < s * (1 - t) ^ 2 + t * (1 + h ^ 2 + 2 * h * Real.cos θ) := fun θ ↦ by
    have hcos : -1 ≤ Real.cos θ := Real.neg_one_le_cos θ
    have hnum_nn : 0 ≤ 1 + h ^ 2 + 2 * h * Real.cos θ := by
      have : 0 ≤ (1 - h) ^ 2 := sq_nonneg (1 - h); nlinarith
    have h1t : 0 < (1 - t) ^ 2 := sq_pos_of_pos (sub_pos.mpr ht₁)
    positivity
  have hΦ_cont : Continuous Φ :=
    Continuous.div (by fun_prop) (by fun_prop) fun θ ↦ pow_ne_zero _ (hden_pos θ).ne'
  have hΦ_symm : ∀ θ : ℝ, Φ (2 * Real.pi - θ) = Φ θ := fun θ ↦ by
    dsimp only [Φ]; rw [Real.cos_two_pi_sub, Real.sin_two_pi_sub, neg_sq]
  have hfold : ∫ θ in (0 : ℝ)..Real.pi, Φ θ = (1 / 2 : ℝ) * ∫ θ in (0 : ℝ)..(2 * Real.pi), Φ θ :=
    by
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hΦ_cont.intervalIntegrable (μ := volume) 0 Real.pi)
      (hΦ_cont.intervalIntegrable (μ := volume) Real.pi (2 * Real.pi))
    have hsub := intervalIntegral.integral_comp_sub_left Φ (2 * Real.pi)
      (a := Real.pi) (b := 2 * Real.pi)
    simp_rw [hΦ_symm] at hsub
    rw [show 2 * Real.pi - Real.pi = Real.pi by ring, sub_self] at hsub
    linarith
  rw [fisherLSDMoment_eq_trig_integral hs ht₀ ht₁ hk]
  change ((∫ θ in (0 : ℝ)..Real.pi, Φ θ : ℝ) : ℂ) = _
  rw [hfold, Complex.ofReal_mul, ← intervalIntegral.integral_ofReal, circleIntegral,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  set z : ℂ := circleMap 0 1 θ
  have hz : z ≠ 0 := by simp [z, circleMap]
  have hz_norm : ‖z‖ = 1 := by simp [z]
  have hzt1 : z + (h : ℂ) / (t : ℂ) ≠ 0 := fun heq ↦ by
    have h1 : ‖(h : ℂ) / (t : ℂ)‖ = ‖-z‖ := congrArg (‖·‖) (eq_neg_of_add_eq_zero_right heq)
    rw [norm_neg, hz_norm, norm_div, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hh, abs_of_pos ht₀] at h1
    linarith [(one_lt_div ht₀).mpr hth]
  have hzt2 : z + (t : ℂ) / (h : ℂ) ≠ 0 := fun heq ↦ by
    have h1 : ‖(t : ℂ) / (h : ℂ)‖ = ‖-z‖ := congrArg (‖·‖) (eq_neg_of_add_eq_zero_right heq)
    rw [norm_neg, hz_norm, norm_div, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hh, abs_of_pos ht₀] at h1
    linarith [(div_lt_one hh).mpr hth]
  have hderiv : deriv (circleMap 0 1) θ = z * Complex.I := by simp [z]
  have hnum_z : (1 + (h : ℂ) ^ 2 + 2 * (h : ℂ) * (Real.cos θ : ℂ)) =
      (1 + (h : ℂ) * z) * ((h : ℂ) + z) / z := by
    rw [show 2 * (h : ℂ) * (Real.cos θ : ℂ) = (h : ℂ) * (2 * (Real.cos θ : ℂ)) by ring,
      two_mul_cos_circleMap]
    change 1 + (h : ℂ) ^ 2 + (h : ℂ) * (z + z⁻¹) = (1 + (h : ℂ) * z) * ((h : ℂ) + z) / z
    field_simp [hz]; ring
  have hden_z : ((s : ℂ) * (1 - (t : ℂ)) ^ 2 +
      (t : ℂ) * (1 + (h : ℂ) ^ 2 + 2 * (h : ℂ) * (Real.cos θ : ℂ))) =
      (t : ℂ) * (h : ℂ) * (z + (h : ℂ) / (t : ℂ)) * (z + (t : ℂ) / (h : ℂ)) / z := by
    have hst : (s : ℂ) * (1 - (t : ℂ)) ^ 2 + (t : ℂ) * (1 + (h : ℂ) ^ 2) =
        (h : ℂ) ^ 2 + (t : ℂ) ^ 2 := by
      exact_mod_cast (by rw [hh_sq]; ring :
        s * (1 - t) ^ 2 + t * (1 + h ^ 2) = h ^ 2 + t ^ 2)
    rw [show 2 * (h : ℂ) * (Real.cos θ : ℂ) = (h : ℂ) * (2 * (Real.cos θ : ℂ)) by ring,
      two_mul_cos_circleMap]
    change (s : ℂ) * (1 - (t : ℂ)) ^ 2 + (t : ℂ) * (1 + (h : ℂ) ^ 2 + (h : ℂ) * (z + z⁻¹)) = _
    have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht₀.ne'
    have hhC : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
    field_simp [hz, htC, hhC]; linear_combination z * hst
  have hsin_z : (Real.sin θ : ℂ) ^ 2 = -(1 - z ^ 2) ^ 2 / (4 * z ^ 2) := by
    have h4 := four_mul_sin_sq_circleMap θ
    change 4 * (Real.sin θ : ℂ) ^ 2 = -(1 - z ^ 2) ^ 2 / z ^ 2 at h4
    field_simp [hz] at h4 ⊢; linear_combination h4
  rw [hderiv]; simp only [Φ, smul_eq_mul]; push_cast
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, hden_z, hnum_z, hsin_z]
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht₀.ne'
  have hhC : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
  have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  have hzk : z ^ (k + 1) = z ^ (k - 1) * z ^ 2 := by
    rw [← pow_add, show k - 1 + 2 = k + 1 by omega]
  have hhk : (h : ℂ) ^ (k + 1) = (h : ℂ) ^ (k - 1) * (h : ℂ) ^ 2 := by
    rw [← pow_add, show k - 1 + 2 = k + 1 by omega]
  have htk : (t : ℂ) ^ (k + 1) = (t : ℂ) ^ k * (t : ℂ) := pow_succ (t : ℂ) k
  rw [div_pow, div_pow, mul_pow, mul_pow, mul_pow, mul_pow]
  field_simp [hz, htC, hhC, hpiC, hI, hzt1, hzt2]
  rw [hzk, hhk, htk]; ring

private theorem iteratedDeriv_pow_mul_eq_zero {k : ℕ} {R : ℂ → ℂ} (hR : ContDiffAt ℂ k R 0) :
    iteratedDeriv k (fun u : ℂ ↦ u ^ (k + 1) * R u) 0 = 0 := by
  have hp : ContDiffAt ℂ k (fun u : ℂ ↦ u ^ (k + 1)) 0 := by fun_prop
  rw [iteratedDeriv_fun_mul hp hR]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  have hi' : k + 1 - i ≠ 0 := by have := Finset.mem_range.mp hi; omega
  simp [hi']

/-- Two-pole Cauchy residue formula on the unit circle `C(0, 1)` for a simple pole at `0` and an
order-`(k + 1)` pole at `w ∈ ball 0 1 \ {0}` (`LSD_blockCov.tex` lines 296–299). -/
theorem circleIntegral_div_mul_sub_pow {R : ℝ} (hR : 1 < R) {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (Metric.ball 0 R)) {w : ℂ}
    (hw : w ∈ Metric.ball (0 : ℂ) 1) (hw0 : w ≠ 0) (k : ℕ) :
    (∮ z in C(0, 1), g z / (z * (z - w) ^ (k + 1))) =
      2 * Real.pi * Complex.I *
        (g 0 / (-w) ^ (k + 1) +
          (1 / (k.factorial : ℂ)) * iteratedDeriv k (fun z ↦ g z / z) w) := by
  have hR0 : 0 < R := by linarith
  let c₀ : ℂ := g 0 / (-w) ^ (k + 1)
  let H : ℂ → ℂ := fun z ↦ g z - c₀ * (z - w) ^ (k + 1)
  have hwn : (-w) ^ (k + 1) ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr hw0)
  have hH0 : H 0 = 0 := by simp [H, c₀, div_mul_cancel₀ _ hwn]
  have hH_diff : DifferentiableOn ℂ H (Metric.ball 0 R) :=
    hg.sub (((differentiableOn_id.sub (differentiableOn_const w)).pow (k + 1)).const_mul c₀)
  have hd_ball : DifferentiableOn ℂ (dslope H 0) (Metric.ball 0 R) :=
    (Complex.differentiableOn_dslope (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hR0))).mpr
      hH_diff
  have hd_cl : DifferentiableOn ℂ (dslope H 0) (Metric.closedBall 0 1) :=
    hd_ball.mono (Metric.closedBall_subset_ball hR)
  have hcongr : Set.EqOn (fun z ↦ g z / (z * (z - w) ^ (k + 1)))
      (fun z ↦ (z - 0)⁻¹ • c₀ + (1 / (z - w) ^ (k + 1)) • dslope H 0 z)
      (Metric.sphere (0 : ℂ) 1) := fun z hz ↦ by
    have hz1 : ‖z‖ = 1 := by simpa using hz
    have hz0 : z ≠ 0 := fun h0 ↦ by simp [h0] at hz1
    have hzw : z - w ≠ 0 := sub_ne_zero.mpr fun heq ↦ by
      have hw1 : ‖w‖ < 1 := by simpa using hw
      rw [← heq, hz1] at hw1; exact lt_irrefl 1 hw1
    dsimp only
    rw [dslope_of_ne H hz0, slope_def_field, hH0, sub_zero, sub_zero]
    simp only [H, smul_eq_mul]; field_simp [hz0, hzw]; ring
  have hint1 : CircleIntegrable (fun z : ℂ ↦ (z - 0)⁻¹ • c₀) 0 1 := by
    have hf : ContinuousOn (fun z : ℂ ↦ (z - 0)⁻¹) (Metric.sphere 0 1) := by
      refine (continuousOn_id.sub continuousOn_const).inv₀ fun z hz h0 ↦ ?_
      change z - 0 = 0 at h0
      rw [sub_zero] at h0
      simp [h0] at hz
    exact ContinuousOn.circleIntegrable zero_le_one (hf.smul continuousOn_const)
  have hint2 : CircleIntegrable (fun z : ℂ ↦ (1 / (z - w) ^ (k + 1)) • dslope H 0 z) 0 1 := by
    have hf : ContinuousOn (fun z : ℂ ↦ 1 / (z - w) ^ (k + 1)) (Metric.sphere 0 1) := by
      refine ContinuousOn.div continuousOn_const ((continuousOn_id.sub continuousOn_const).pow _)
        fun z hz ↦ pow_ne_zero _ (sub_ne_zero.mpr fun heq ↦ ?_)
      have hw1 : ‖w‖ < 1 := by simpa using hw
      have hz1 : ‖z‖ = 1 := by simpa using hz
      rw [← heq, hz1] at hw1; exact lt_irrefl 1 hw1
    exact ContinuousOn.circleIntegrable zero_le_one
      (hf.smul (hd_cl.continuousOn.mono Metric.sphere_subset_closedBall))
  rw [circleIntegral.integral_congr zero_le_one hcongr, circleIntegral.integral_add hint1 hint2]
  have hi1 : (∮ z in C(0, 1), (z - 0)⁻¹ • c₀) = 2 * Real.pi * Complex.I * c₀ := by
    simpa [smul_eq_mul] using
      (differentiableOn_const (s := Metric.closedBall (0 : ℂ) 1) c₀).circleIntegral_sub_inv_smul
        (Metric.mem_ball_self zero_lt_one)
  have hi2 : (∮ z in C(0, 1), (1 / (z - w) ^ (k + 1)) • dslope H 0 z) =
      (2 * Real.pi * Complex.I / k.factorial) * iteratedDeriv k (dslope H 0) w := by
    simpa [smul_eq_mul] using hd_cl.circleIntegral_one_div_sub_pow_smul k hw
  have hderiv_eq : iteratedDeriv k (dslope H 0) w = iteratedDeriv k (fun z ↦ g z / z) w := by
    let U : Set ℂ := Metric.ball 0 R \ {0}
    have hU_open : IsOpen U := Metric.isOpen_ball.sdiff isClosed_singleton
    have hwU : w ∈ U := ⟨Metric.ball_subset_ball hR.le hw, hw0⟩
    have hev : dslope H 0 =ᶠ[𝓝 w]
        (fun z ↦ g z / z) - (fun z ↦ (z - w) ^ (k + 1) * (c₀ / z)) := by
      filter_upwards [hU_open.mem_nhds hwU] with z hz
      rw [Pi.sub_apply, dslope_of_ne H hz.2, slope_def_field, hH0, sub_zero, sub_zero]
      dsimp only [H]; ring
    have hcd1 : ContDiffAt ℂ k (fun z ↦ g z / z) w := by
      have hd : DifferentiableOn ℂ (fun z ↦ g z / z) U :=
        (hg.mono Set.sdiff_subset).div differentiableOn_id fun _ hz ↦ hz.2
      exact (hd.contDiffOn hU_open).contDiffAt (hU_open.mem_nhds hwU)
    have hcd2 : ContDiffAt ℂ k (fun z ↦ (z - w) ^ (k + 1) * (c₀ / z)) w := by
      have hd : DifferentiableOn ℂ (fun z ↦ (z - w) ^ (k + 1) * (c₀ / z)) U :=
        ((differentiableOn_id.sub (differentiableOn_const w)).pow (k + 1)).mul
          ((differentiableOn_const c₀).div differentiableOn_id fun _ hz ↦ hz.2)
      exact (hd.contDiffOn hU_open).contDiffAt (hU_open.mem_nhds hwU)
    have hzero : iteratedDeriv k (fun z ↦ (z - w) ^ (k + 1) * (c₀ / z)) w = 0 := by
      have hshift := congrFun
        (iteratedDeriv_comp_const_add k (fun z ↦ (z - w) ^ (k + 1) * (c₀ / z)) w) 0
      rw [add_zero] at hshift; rw [← hshift]; simp only [add_sub_cancel_left]
      refine iteratedDeriv_pow_mul_eq_zero ?_
      have hd : DifferentiableOn ℂ (fun u : ℂ ↦ c₀ / (w + u)) (Metric.ball 0 ‖w‖) :=
        (differentiableOn_const c₀).div (differentiableOn_id.const_add w) fun u hu heq ↦ by
          have huw : ‖u‖ < ‖w‖ := by simpa using hu
          rw [eq_neg_of_add_eq_zero_left heq, norm_neg] at huw; exact lt_irrefl _ huw
      exact (hd.contDiffOn Metric.isOpen_ball).contDiffAt
        (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (norm_pos_iff.mpr hw0)))
    rw [hev.iteratedDeriv_eq k, iteratedDeriv_sub hcd1 hcd2, hzero, sub_zero]
  rw [hi1, hi2, hderiv_eq]; ring

/-- First rational Fisher LSD moment (`\eqref{eq: firstMom}`, `LSD_blockCov.tex` line 313):
`I₁(s, t) = t / (s + t)` for `0 < s` and `0 < t < 1`. -/
theorem fisherLSDMoment_one {s t : ℝ} (hs : 0 < s) (ht₀ : 0 < t) (ht₁ : t < 1) :
    fisherLSDMoment s t 1 = t / (s + t) := by
  apply Complex.ofReal_injective
  rw [fisherLSDMoment_eq_circleIntegral hs ht₀ ht₁ (le_refl 1)]
  set h := fisherLSDH s t
  have hh : 0 < h := fisherLSDH_pos hs ht₀ ht₁
  have hth : t < h := lt_fisherLSDH_of_lt_one hs ht₀ ht₁
  have hh_sq : (h : ℂ) ^ 2 = (s : ℂ) + (t : ℂ) - (s : ℂ) * (t : ℂ) := by
    exact_mod_cast fisherLSDH_sq hs.le ht₀.le ht₁.le
  have hh_diff : (h : ℂ) ^ 2 - (t : ℂ) ^ 2 = ((s : ℂ) + (t : ℂ)) * (1 - (t : ℂ)) := by
    linear_combination hh_sq
  let R : ℝ := (1 + h / t) / 2
  have hR : 1 < R := by dsimp [R]; linarith [(one_lt_div ht₀).mpr hth]
  let g : ℂ → ℂ := fun z ↦ (1 - z ^ 2) ^ 2 / (z + (h : ℂ) / (t : ℂ)) ^ 2
  let w : ℂ := -(t : ℂ) / (h : ℂ)
  have hw : w ∈ Metric.ball (0 : ℂ) 1 := by
    simp only [w, Metric.mem_ball, dist_zero_right, norm_div, norm_neg, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos ht₀, abs_of_pos hh]
    exact (div_lt_one hh).mpr hth
  have hw0 : w ≠ 0 := div_ne_zero (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr ht₀.ne'))
    (Complex.ofReal_ne_zero.mpr hh.ne')
  have hg : DifferentiableOn ℂ g (Metric.ball 0 R) := by
    refine ((differentiableOn_const 1 |>.sub (differentiableOn_id.pow 2)).pow 2).div
      ((differentiableOn_id.add (differentiableOn_const _)).pow 2) fun z hz ↦
        pow_ne_zero 2 fun heq ↦ ?_
    have hzR : ‖z‖ < R := by simpa using hz
    have hnorm : ‖(h : ℂ) / (t : ℂ)‖ = ‖-z‖ := congrArg (‖·‖) (eq_neg_of_add_eq_zero_right heq)
    rw [norm_neg, norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos hh, abs_of_pos ht₀] at hnorm
    dsimp [R] at hzR; linarith [(one_lt_div ht₀).mpr hth]
  have hint_eq : (∮ z in C(0, 1),
      ((1 + (h : ℂ) * z) ^ (1 - 1) * ((h : ℂ) + z) ^ (1 - 1) * (1 - z ^ 2) ^ 2) /
        (z * (z + (h : ℂ) / (t : ℂ)) ^ (1 + 1) * (z + (t : ℂ) / (h : ℂ)) ^ (1 + 1))) =
      ∮ z in C(0, 1), g z / (z * (z - w) ^ (1 + 1)) := by
    refine circleIntegral.integral_congr zero_le_one fun z _ ↦ ?_
    dsimp only [g, w]; rw [div_div]; congr 1 <;> ring
  rw [hint_eq, circleIntegral_div_mul_sub_pow hR hg hw hw0 1]
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht₀.ne'
  have hhC : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
  have h1tC : 1 - (t : ℂ) ≠ 0 := by exact_mod_cast (sub_pos.mpr ht₁).ne'
  have hstC : (s : ℂ) + (t : ℂ) ≠ 0 := by exact_mod_cast (add_pos hs ht₀).ne'
  have hht2 : (h : ℂ) ^ 2 - (t : ℂ) ^ 2 ≠ 0 := by rw [hh_diff]; exact mul_ne_zero hstC h1tC
  have hw_add : w + (h : ℂ) / (t : ℂ) ≠ 0 := fun heq ↦ hht2 (by
    dsimp [w] at heq; field_simp [htC, hhC] at heq; linear_combination heq)
  have hder : HasDerivAt (fun z ↦ g z / z)
      (((2 * (1 - w ^ 2) * (-2 * w) * (w + (h : ℂ) / (t : ℂ)) ^ 2 -
          (1 - w ^ 2) ^ 2 * (2 * (w + (h : ℂ) / (t : ℂ)))) /
          ((w + (h : ℂ) / (t : ℂ)) ^ 2) ^ 2 * w - g w * 1) / w ^ 2) w := by
    have hd1 : HasDerivAt (fun z : ℂ ↦ (1 - z ^ 2) ^ 2) (2 * (1 - w ^ 2) * (-2 * w)) w :=
      ((((hasDerivAt_id w).pow 2).const_sub 1).pow 2).congr_deriv (by simp)
    have hd2 : HasDerivAt (fun z : ℂ ↦ (z + (h : ℂ) / (t : ℂ)) ^ 2)
        (2 * (w + (h : ℂ) / (t : ℂ))) w :=
      (((hasDerivAt_id w).add_const ((h : ℂ) / (t : ℂ))).pow 2).congr_deriv (by simp)
    exact (hd1.div hd2 (pow_ne_zero 2 hw_add)).div (hasDerivAt_id w) hw0
  rw [iteratedDeriv_one, hder.deriv]
  have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  simp only [g, w, Nat.sub_self, pow_zero, mul_one, Nat.factorial_one, Nat.cast_one, div_one]
  push_cast
  have hwadd_eq : -(t : ℂ) / (h : ℂ) + (h : ℂ) / (t : ℂ) =
      ((h : ℂ) ^ 2 - (t : ℂ) ^ 2) / ((t : ℂ) * (h : ℂ)) := by
    field_simp [htC, hhC]; ring
  have hwsq_eq : 1 - (-(t : ℂ) / (h : ℂ)) ^ 2 = ((h : ℂ) ^ 2 - (t : ℂ) ^ 2) / (h : ℂ) ^ 2 := by
    field_simp [hhC]
  rw [hwadd_eq, hwsq_eq]
  field_simp [htC, hhC, hpiC, hI, hstC, hht2]
  have hh4 : (h : ℂ) ^ 4 = ((s : ℂ) + (t : ℂ) - (s : ℂ) * (t : ℂ)) ^ 2 := by
    rw [show (h : ℂ) ^ 4 = ((h : ℂ) ^ 2) ^ 2 by ring, hh_sq]
  ring_nf
  simp only [hh_sq, hh4]
  ring

/-- Second rational Fisher LSD moment (`\eqref{eq: firstMom}`, `LSD_blockCov.tex` line 313):
`I₂(s, t) = t ^ 2 * (s ^ 2 + s + t) / (s + t) ^ 3` for `0 < s` and `0 < t < 1`. -/
theorem fisherLSDMoment_two {s t : ℝ} (hs : 0 < s) (ht₀ : 0 < t) (ht₁ : t < 1) :
    fisherLSDMoment s t 2 = t ^ 2 * (s ^ 2 + s + t) / (s + t) ^ 3 := by
  apply Complex.ofReal_injective
  rw [fisherLSDMoment_eq_circleIntegral hs ht₀ ht₁ (by decide : 1 ≤ 2)]
  set h := fisherLSDH s t
  have hh : 0 < h := fisherLSDH_pos hs ht₀ ht₁
  have hth : t < h := lt_fisherLSDH_of_lt_one hs ht₀ ht₁
  have hh_sq : (h : ℂ) ^ 2 = (s : ℂ) + (t : ℂ) - (s : ℂ) * (t : ℂ) := by
    exact_mod_cast fisherLSDH_sq hs.le ht₀.le ht₁.le
  have hh_diff : (h : ℂ) ^ 2 - (t : ℂ) ^ 2 = ((s : ℂ) + (t : ℂ)) * (1 - (t : ℂ)) := by
    linear_combination hh_sq
  let R : ℝ := (1 + h / t) / 2
  have hR : 1 < R := by dsimp [R]; linarith [(one_lt_div ht₀).mpr hth]
  let c : ℂ := (h : ℂ) / (t : ℂ)
  let N : ℂ → ℂ := fun z ↦ (1 + (h : ℂ) * z) * ((h : ℂ) + z) * (1 - z ^ 2) ^ 2
  let g : ℂ → ℂ := fun z ↦ N z / (z + c) ^ 3
  let w : ℂ := -(t : ℂ) / (h : ℂ)
  have hw : w ∈ Metric.ball (0 : ℂ) 1 := by
    simp only [w, Metric.mem_ball, dist_zero_right, norm_div, norm_neg, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos ht₀, abs_of_pos hh]
    exact (div_lt_one hh).mpr hth
  have hw0 : w ≠ 0 := div_ne_zero (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr ht₀.ne'))
    (Complex.ofReal_ne_zero.mpr hh.ne')
  have hg : DifferentiableOn ℂ g (Metric.ball 0 R) := by
    have hN : DifferentiableOn ℂ N (Metric.ball 0 R) := by dsimp [N]; fun_prop
    refine hN.div ((differentiableOn_id.add (differentiableOn_const c)).pow 3) fun z hz ↦
      pow_ne_zero 3 fun heq ↦ ?_
    have hzR : ‖z‖ < R := by simpa using hz
    have hnorm : ‖c‖ = ‖-z‖ := congrArg (‖·‖) (eq_neg_of_add_eq_zero_right heq)
    rw [norm_neg, show ‖c‖ = h / t by
      simp [c, Complex.norm_real, abs_of_pos hh, abs_of_pos ht₀]] at hnorm
    dsimp [R] at hzR; linarith [(one_lt_div ht₀).mpr hth]
  have hint_eq : (∮ z in C(0, 1),
      ((1 + (h : ℂ) * z) ^ (2 - 1) * ((h : ℂ) + z) ^ (2 - 1) * (1 - z ^ 2) ^ 2) /
        (z * (z + (h : ℂ) / (t : ℂ)) ^ (2 + 1) * (z + (t : ℂ) / (h : ℂ)) ^ (2 + 1))) =
      ∮ z in C(0, 1), g z / (z * (z - w) ^ (2 + 1)) := by
    refine circleIntegral.integral_congr zero_le_one fun z _ ↦ ?_
    dsimp only [g, N, c, w]; rw [div_div]; congr 1 <;> ring
  rw [hint_eq, circleIntegral_div_mul_sub_pow hR hg hw hw0 2]
  let N' : ℂ → ℂ := fun z ↦
    ((h : ℂ) * ((h : ℂ) + z) + (1 + (h : ℂ) * z)) * (1 - z ^ 2) ^ 2 +
      (1 + (h : ℂ) * z) * ((h : ℂ) + z) * (-4 * z * (1 - z ^ 2))
  let M : ℂ → ℂ := fun z ↦ N' z * z * (z + c) - N z * (4 * z + c)
  let E : ℂ → ℂ := fun z ↦ z ^ 2 * (z + c) ^ 4
  have hN_der : ∀ z : ℂ, HasDerivAt N (N' z) z := fun z ↦ by
    have h1 : HasDerivAt (fun z : ℂ ↦ (1 + (h : ℂ) * z) * ((h : ℂ) + z))
        ((h : ℂ) * ((h : ℂ) + z) + (1 + (h : ℂ) * z) * 1) z := by
      have ha : HasDerivAt (fun z : ℂ ↦ 1 + (h : ℂ) * z) (h : ℂ) z := by
        simpa using ((hasDerivAt_id z).const_mul (h : ℂ)).const_add 1
      have hb : HasDerivAt (fun z : ℂ ↦ (h : ℂ) + z) 1 z := by
        simpa using (hasDerivAt_id z).const_add (h : ℂ)
      exact ha.mul hb
    have h2 : HasDerivAt (fun z : ℂ ↦ (1 - z ^ 2) ^ 2) (-4 * z * (1 - z ^ 2)) z :=
      ((((hasDerivAt_id z).pow 2).const_sub 1).pow 2).congr_deriv (by simp; ring)
    exact (h1.mul h2).congr_deriv (by dsimp [N']; ring)
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht₀.ne'
  have hhC : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
  have h1tC : 1 - (t : ℂ) ≠ 0 := by exact_mod_cast (sub_pos.mpr ht₁).ne'
  have hstC : (s : ℂ) + (t : ℂ) ≠ 0 := by exact_mod_cast (add_pos hs ht₀).ne'
  have hht2 : (h : ℂ) ^ 2 - (t : ℂ) ^ 2 ≠ 0 := by rw [hh_diff]; exact mul_ne_zero hstC h1tC
  have hwc : w + c ≠ 0 := fun heq ↦ hht2 (by
    dsimp [w, c] at heq; field_simp [htC, hhC] at heq; linear_combination heq)
  have hF1_ev : deriv (fun z ↦ g z / z) =ᶠ[𝓝 w] fun z ↦ M z / E z := by
    let V : Set ℂ := {0}ᶜ ∩ {z | z + c ≠ 0}
    have hV_open : IsOpen V := isOpen_compl_singleton.inter
      (isOpen_compl_singleton.preimage (continuous_id.add continuous_const))
    filter_upwards [hV_open.mem_nhds ⟨hw0, hwc⟩] with z ⟨hz0, hzc⟩
    have hF_eq : ∀ y : ℂ, g y / y = N y / (y * (y + c) ^ 3) := fun y ↦ by
      dsimp [g]; rw [div_div, mul_comm]
    rw [funext hF_eq]
    have hdD : HasDerivAt (fun y : ℂ ↦ y * (y + c) ^ 3)
        (1 * (z + c) ^ 3 + z * (3 * (z + c) ^ 2 * 1)) z :=
      (hasDerivAt_id z).mul (((hasDerivAt_id z).add_const c).pow 3)
    have hd : HasDerivAt (fun y : ℂ ↦ N y / (y * (y + c) ^ 3)) _ z :=
      (hN_der z).div hdD (mul_ne_zero hz0 (pow_ne_zero 3 hzc))
    rw [hd.deriv]; dsimp only [M, E]; field_simp [hz0, hzc]; ring
  let N'' : ℂ :=
    2 * (h : ℂ) * (1 - w ^ 2) ^ 2 +
      2 * ((h : ℂ) * ((h : ℂ) + w) + (1 + (h : ℂ) * w)) * (-4 * w * (1 - w ^ 2)) +
      (1 + (h : ℂ) * w) * ((h : ℂ) + w) * (-4 * (1 - 3 * w ^ 2))
  have hN'_der : HasDerivAt N' N'' w := by
    have hp1 : HasDerivAt (fun z : ℂ ↦ (h : ℂ) * ((h : ℂ) + z) + (1 + (h : ℂ) * z))
        (2 * (h : ℂ)) w := by
      have ha : HasDerivAt (fun z : ℂ ↦ (h : ℂ) * ((h : ℂ) + z)) (h : ℂ) w := by
        simpa using ((hasDerivAt_id w).const_add (h : ℂ)).const_mul (h : ℂ)
      have hb : HasDerivAt (fun z : ℂ ↦ 1 + (h : ℂ) * z) (h : ℂ) w := by
        simpa using ((hasDerivAt_id w).const_mul (h : ℂ)).const_add 1
      exact (ha.add hb).congr_deriv (by ring)
    have hp2 : HasDerivAt (fun z : ℂ ↦ (1 - z ^ 2) ^ 2) (-4 * w * (1 - w ^ 2)) w :=
      ((((hasDerivAt_id w).pow 2).const_sub 1).pow 2).congr_deriv (by simp; ring)
    have hp3 : HasDerivAt (fun z : ℂ ↦ (1 + (h : ℂ) * z) * ((h : ℂ) + z))
        ((h : ℂ) * ((h : ℂ) + w) + (1 + (h : ℂ) * w)) w := by
      have ha : HasDerivAt (fun z : ℂ ↦ 1 + (h : ℂ) * z) (h : ℂ) w := by
        simpa using ((hasDerivAt_id w).const_mul (h : ℂ)).const_add 1
      have hb : HasDerivAt (fun z : ℂ ↦ (h : ℂ) + z) 1 w := by
        simpa using (hasDerivAt_id w).const_add (h : ℂ)
      exact (ha.mul hb).congr_deriv (by ring)
    have hp4 : HasDerivAt (fun z : ℂ ↦ -4 * z * (1 - z ^ 2)) (-4 * (1 - 3 * w ^ 2)) w := by
      have ha : HasDerivAt (fun z : ℂ ↦ -4 * z) (-4) w := by
        simpa using (hasDerivAt_id w).const_mul (-4)
      have hb : HasDerivAt (fun z : ℂ ↦ 1 - z ^ 2) (-(2 * w)) w :=
        (((hasDerivAt_id w).pow 2).const_sub 1).congr_deriv (by simp)
      exact (ha.mul hb).congr_deriv (by ring)
    exact ((hp1.mul hp2).add (hp3.mul hp4)).congr_deriv (by dsimp [N'']; ring)
  have hM_der : HasDerivAt M
      ((N'' * w + N' w) * (w + c) + N' w * w - (N' w * (4 * w + c) + N w * 4)) w := by
    have h4w : HasDerivAt (fun z : ℂ ↦ 4 * z + c) 4 w := by
      simpa using ((hasDerivAt_id w).const_mul 4).add_const c
    exact (((hN'_der.mul (hasDerivAt_id w)).mul ((hasDerivAt_id w).add_const c)).sub
      ((hN_der w).mul h4w)).congr_deriv (by simp only [Pi.mul_apply, id_eq, mul_one])
  have hE_der : HasDerivAt E (2 * w * (w + c) ^ 4 + w ^ 2 * (4 * (w + c) ^ 3)) w :=
    (((hasDerivAt_id w).pow 2).mul (((hasDerivAt_id w).add_const c).pow 4)).congr_deriv (by simp)
  have hE_ne : E w ≠ 0 := mul_ne_zero (pow_ne_zero 2 hw0) (pow_ne_zero 4 hwc)
  have hF2_der : HasDerivAt (fun z ↦ M z / E z) _ w := hM_der.div hE_der hE_ne
  rw [iteratedDeriv_succ, iteratedDeriv_one, hF1_ev.deriv_eq, hF2_der.deriv]
  have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  simp only [M, E, N'', N', N, g, c, w, show (2 : ℕ) - 1 = 1 from rfl, pow_one,
    show Nat.factorial 2 = 2 from rfl, Nat.cast_ofNat]
  push_cast
  have hwadd_eq : -(t : ℂ) / (h : ℂ) + (h : ℂ) / (t : ℂ) =
      ((h : ℂ) ^ 2 - (t : ℂ) ^ 2) / ((t : ℂ) * (h : ℂ)) := by
    field_simp [htC, hhC]; ring
  have hwsq_eq : 1 - (-(t : ℂ) / (h : ℂ)) ^ 2 = ((h : ℂ) ^ 2 - (t : ℂ) ^ 2) / (h : ℂ) ^ 2 := by
    field_simp [hhC]
  rw [hwadd_eq, hwsq_eq]
  field_simp [htC, hhC, hpiC, hI, hstC, hht2]
  have hh3 : (h : ℂ) ^ 3 = (h : ℂ) * ((s : ℂ) + (t : ℂ) - (s : ℂ) * (t : ℂ)) := by
    rw [show (h : ℂ) ^ 3 = (h : ℂ) * (h : ℂ) ^ 2 by ring, hh_sq]
  have hh5 : (h : ℂ) ^ 5 = (h : ℂ) * ((s : ℂ) + (t : ℂ) - (s : ℂ) * (t : ℂ)) ^ 2 := by
    rw [show (h : ℂ) ^ 5 = (h : ℂ) * ((h : ℂ) ^ 2) ^ 2 by ring, hh_sq]
  have hh7 : (h : ℂ) ^ 7 = (h : ℂ) * ((s : ℂ) + (t : ℂ) - (s : ℂ) * (t : ℂ)) ^ 3 := by
    rw [show (h : ℂ) ^ 7 = (h : ℂ) * ((h : ℂ) ^ 2) ^ 3 by ring, hh_sq]
  have hh9 : (h : ℂ) ^ 9 = (h : ℂ) * ((s : ℂ) + (t : ℂ) - (s : ℂ) * (t : ℂ)) ^ 4 := by
    rw [show (h : ℂ) ^ 9 = (h : ℂ) * ((h : ℂ) ^ 2) ^ 4 by ring, hh_sq]
  ring_nf
  simp only [hh9, hh7, hh5, hh3]
  ring

end ContourMoments

end Papers.arxiv_2201_07621
