module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dean Dustin, Bertrand Clarke, "Testing for
   the Important Components of Posterior Predictive Variance", arXiv:2209.00636 (v1),
   https://arxiv.org/abs/2209.00636. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_00636.StackingMixture
public import PaperLib.Probability.Distributions.GaussianQuadraticForm
public import TauCeti.Probability.Distributions.NoncentralChiSquared.Basic

import Mathlib.Data.Fin.Tuple.Basic
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.NoncentralChiSquared.Gaussian
import TauCeti.Probability.Distributions.NoncentralChiSquared.Moments

/-!
# Predictive Analog of Cochran's Theorem and Weighted Chi-Squared Quadratic Forms

Formalization of Section 3.2 (`\label{analog}`, `siuro_article.tex` L710–1012) of Dean Dustin and
Bertrand Clarke, *Testing for the Important Components of Posterior Predictive Variance*
(`arXiv:2209.00636v1`), under standard Lean axioms on `Mathlib`, `TauCeti`, and `PaperLib`.

## Main declarations

* `Papers.arxiv_2209_00636.weightDiagMatrix`, `diagonal_sqrt_mul_transpose`,
  `inner_weightDiagMatrix_eq_sum_mul_sq`, `gaussianReal_map_sq_scaled_noncentral`,
  `integral_sq_gaussianReal_eq`: diagonal weight matrices and residual chi-squared laws.
* `Papers.arxiv_2209_00636.withinScenarioCenteredVec`, `betweenScenarioCenteredVec`,
  `twoLevelPredVariance_quadratic`, `twoLevelBetweenVariance_quadratic`: repaired $K = 2$
  quadratic-form decompositions (`\eqref{Quad_T1}`–`\eqref{Cochrandist1}`).
* `Papers.arxiv_2209_00636.hasLaw_withinScenario_quadratic`, `hasLaw_betweenScenario_quadratic`,
  `hasLaw_twoLevel_cochran_indep`, `cumulant_betweenScenario_quadratic`,
  `satterthwaite_betweenScenario_moments`: Box spectral laws, cumulants, and Satterthwaite moments.
* `Papers.arxiv_2209_00636.extendPrefix`, `stepCondWeight`, `factorCenteredPredVec`,
  `prefixWeight_mul_inner_stepCondWeight`, `predCochran_general_split`, `predCochran_general`,
  `weightChiSq_termwise`, `weightChiSq_indep_sum`, `jointStepWeight`, `weightChiSq_jointGaussian`,
  `cochran_fin_two_three_witness`: repaired Propositions 3–4 and `Fin 2 × Fin 3` witness.

## Source correspondence

* `siuro_article.tex` L773–930 (`\eqref{T1Q}`–`\eqref{T3_approx}`): Sections 1–3 declarations.
* `siuro_article.tex` L944–1011: Section 4–5
  declarations (`predCochran_general*`, `weightChiSq_*`, `cochran_fin_two_three_witness`).

## Formalization Notes

* Diagonal `weightDiagMatrix` replaces rank-1 `W W'` (`\eqref{T2Q}`, `\eqref{T3Q}`,
  `\eqref{sum_general_chi_squared}`); `\eqref{extraterm}` uses noncentrality `‖μ / σ‖₊ ^ 2`;
  `\eqref{Cochrandist2}` and Proposition 4 avoid duplicate `ξ i` / `prefixWeight` factors under
  explicit block-independence or joint-Gaussian hypotheses; L885 restores `λ_j^n`; L900/L907 restore
  Satterthwaite scale/inequality; L965 indexes top prefixes to `K - 1`. See
  `README.md#formalization-notes`.
-/

public section
namespace Papers.arxiv_2209_00636
noncomputable section

open Filter Finset Matrix MeasureTheory ProbabilityTheory Real TauCeti.Probability
open scoped BigOperators ENNReal MatrixOrder NNReal ProbabilityTheory RealInnerProductSpace

/-! ### 1. Diagonal Weight Matrices, Quadratic Forms, and Residual Laws -/

section WeightDiagMatrix
variable {ι : Type*} [DecidableEq ι]

/-- Diagonal weight matrix `Matrix.diagonal ω` (repaired `\eqref{T2Q}`, `\eqref{T3Q}`). -/
def weightDiagMatrix (ω : ι → ℝ) : Matrix ι ι ℝ := Matrix.diagonal ω
/-- Unfolding formula for `weightDiagMatrix`. -/
theorem weightDiagMatrix_def (ω : ι → ℝ) : weightDiagMatrix ω = Matrix.diagonal ω := by rfl
/-- `weightDiagMatrix ω` is symmetric (`IsHermitian`) for every `ω : ι → ℝ`. -/
theorem isHermitian_weightDiagMatrix (ω : ι → ℝ) : (weightDiagMatrix ω).IsHermitian :=
  Matrix.isHermitian_diagonal ω
/-- `weightDiagMatrix ω` is positive semidefinite whenever `∀ j, 0 ≤ ω j` (L837–840). -/
theorem posSemidef_weightDiagMatrix {ω : ι → ℝ} (hω : ∀ j, 0 ≤ ω j) :
    (weightDiagMatrix ω).PosSemidef := Matrix.posSemidef_diagonal_iff.mpr hω

section FintypeQuadForm
variable [Fintype ι]

/-- Diagonal root-weight factorization `diag(√ω) * diag(√ω)ᵀ = weightDiagMatrix ω` for `0 ≤ ω`
(repaired factorization for L780, L789, L975). -/
theorem diagonal_sqrt_mul_transpose {ω : ι → ℝ} (hω : ∀ j, 0 ≤ ω j) :
    Matrix.diagonal (fun j ↦ √(ω j)) * (Matrix.diagonal (fun j ↦ √(ω j)))ᵀ =
      weightDiagMatrix ω := by
  rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, weightDiagMatrix_def]
  congr 1; ext j; exact Real.mul_self_sqrt (hω j)

/-- Euclidean quadratic form of `weightDiagMatrix ω` equals `∑ j, ω j * y j ^ 2` (`\eqref{T2Q}`). -/
@[simp] theorem inner_weightDiagMatrix_eq_sum_mul_sq (ω : ι → ℝ) (y : EuclideanSpace ℝ ι) :
    ⟪y, (weightDiagMatrix ω).toEuclideanLin y⟫ = ∑ j, ω j * y j ^ 2 := by
  have h := Matrix.re_inner_toEuclideanLin_diagonal_apply_self (𝕜 := ℝ) ω y
  rw [real_inner_comm] at h
  simpa [weightDiagMatrix_def, Real.norm_eq_abs, sq_abs, mul_comm] using h

private lemma mul_inner_weightDiagMatrix_eq_inner_sqrt_smul {c : ℝ} (hc : 0 ≤ c) (ω : ι → ℝ)
    (y : EuclideanSpace ℝ ι) : c * ⟪y, (weightDiagMatrix ω).toEuclideanLin y⟫ =
      ⟪√c • y, (weightDiagMatrix ω).toEuclideanLin (√c • y)⟫ := by
  rw [map_smul, real_inner_smul_left, real_inner_smul_right, ← mul_assoc, Real.mul_self_sqrt hc]
end FintypeQuadForm
end WeightDiagMatrix

section ResidualGaussianChiSquared

/-- Repaired squared-normal residual law (`\eqref{extraterm}`, L858–860) with noncentrality
`‖μ / σ‖₊ ^ 2` for `0 < σ`. -/
theorem gaussianReal_map_sq_scaled_noncentral {σ : ℝ} (hσ : 0 < σ) (μ : ℝ) :
    (gaussianReal μ (NNReal.mk (σ ^ 2) (sq_nonneg σ))).map (fun x : ℝ ↦ x ^ 2) =
      (noncentralChiSquaredMeasure 1 (‖μ / σ‖₊ ^ 2)).map (fun z ↦ σ ^ 2 * z) := by
  have hscale := gaussianReal_map_const_add_const_mul (μ / σ) 1 0 σ
  rw [zero_add, mul_div_cancel₀ μ hσ.ne', mul_one] at hscale
  rw [← hscale, Measure.map_map (by fun_prop) (by fun_prop),
    ← gaussianReal_map_sq_noncentral (μ / σ), Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1; ext z; simp only [Function.comp_apply, zero_add]; ring

/-- Centered residual specialization (`μ = 0` in `\eqref{extraterm}`): squaring
`gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ))` gives `(chiSquaredMeasure 1).map (σ ^ 2 * ·)`. -/
theorem gaussianReal_zero_map_sq_scaled (σ : ℝ) :
    (gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ))).map (fun x : ℝ ↦ x ^ 2) =
      (chiSquaredMeasure 1).map (fun z ↦ σ ^ 2 * z) := by
  have hscale := gaussianReal_map_const_add_const_mul 0 1 0 σ
  rw [mul_zero, add_zero, mul_one] at hscale
  rw [← hscale, Measure.map_map (by fun_prop) (by fun_prop), ← gaussianReal_map_sq,
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1; ext z; simp only [Function.comp_apply, zero_add]; ring

/-- Second moment of `gaussianReal μ (NNReal.mk (σ ^ 2) (sq_nonneg σ))` equals `μ ^ 2 + σ ^ 2`
(`\eqref{extraterm}`, L861). -/
theorem integral_sq_gaussianReal_eq (μ σ : ℝ) :
    ∫ x, x ^ 2 ∂gaussianReal μ (NNReal.mk (σ ^ 2) (sq_nonneg σ)) = μ ^ 2 + σ ^ 2 := by
  let v : ℝ≥0 := NNReal.mk (σ ^ 2) (sq_nonneg σ)
  have hvar := variance_eq_sub (memLp_id_gaussianReal 2 : MemLp id 2 (gaussianReal μ v))
  simp only [variance_id_gaussianReal, Pi.pow_apply, id_eq, integral_id_gaussianReal] at hvar
  change (σ ^ 2 : ℝ) = (∫ x, x ^ 2 ∂gaussianReal μ v) - μ ^ 2 at hvar; linarith
end ResidualGaussianChiSquared

/-! ### 2. Repaired Two-Level ($K = 2$) Quadratic-Form Variance Decompositions -/

section TwoLevelQuadraticForms
variable {I J β : Type*}

/-- Mean-adjusted within-scenario prediction vector `\hat{Y}_i ∈ EuclideanSpace ℝ J` (L780–781). -/
def withinScenarioCenteredVec [Fintype J] (ω : I → J → ℝ) (yHat : I → J → ℝ) (i : I) :
    EuclideanSpace ℝ J := WithLp.toLp 2 fun j ↦ yHat i j - ∑ k, ω i k * yHat i k
/-- Unfolding formula for `withinScenarioCenteredVec`. -/
theorem withinScenarioCenteredVec_def [Fintype J] (ω : I → J → ℝ) (yHat : I → J → ℝ) (i : I) :
    withinScenarioCenteredVec ω yHat i =
      WithLp.toLp 2 fun j ↦ yHat i j - ∑ k, ω i k * yHat i k := by rfl
/-- Coordinate evaluation of `withinScenarioCenteredVec`. -/
@[simp] theorem withinScenarioCenteredVec_apply [Fintype J] (ω : I → J → ℝ) (yHat : I → J → ℝ)
    (i : I) (j : J) : withinScenarioCenteredVec ω yHat i j = yHat i j - ∑ k, ω i k * yHat i k := by
  rfl

/-- Mean-adjusted between-scenario prediction vector `\bar{Y} ∈ EuclideanSpace ℝ I` (L790). -/
def betweenScenarioCenteredVec [Fintype I] [Fintype J] (ξ : I → ℝ) (ω : I → J → ℝ)
    (yHat : I → J → ℝ) : EuclideanSpace ℝ I :=
  WithLp.toLp 2 fun i ↦ (∑ j, ω i j * yHat i j) - ∑ i', ξ i' * ∑ j, ω i' j * yHat i' j
/-- Unfolding formula for `betweenScenarioCenteredVec`. -/
theorem betweenScenarioCenteredVec_def [Fintype I] [Fintype J] (ξ : I → ℝ) (ω : I → J → ℝ)
    (yHat : I → J → ℝ) : betweenScenarioCenteredVec ξ ω yHat =
      WithLp.toLp 2 fun i ↦ (∑ j, ω i j * yHat i j) - ∑ i', ξ i' * ∑ j, ω i' j * yHat i' j := by rfl
/-- Coordinate evaluation of `betweenScenarioCenteredVec`. -/
@[simp] theorem betweenScenarioCenteredVec_apply [Fintype I] [Fintype J] (ξ : I → ℝ)
    (ω : I → J → ℝ) (yHat : I → J → ℝ) (i : I) : betweenScenarioCenteredVec ξ ω yHat i =
      (∑ j, ω i j * yHat i j) - ∑ i', ξ i' * ∑ j, ω i' j * yHat i' j := by rfl

section TwoLevelMeasureQuadratic
variable [Fintype I] [DecidableEq I] [MeasurableSpace I] [MeasurableSingletonClass I]
  [Fintype J] [DecidableEq J] [MeasurableSpace J] [MeasurableSingletonClass J] [MeasurableSpace β]

/-- Two-level predictive variance expressed via diagonal Euclidean quadratic forms (`\eqref{T1Q}`,
`\eqref{Quad_T1}`–`\eqref{Quad_T3}`): under `hξ : IsProbDist ξ`, `hω : ∀ i, IsProbDist (ω i)`, and
`L²` probability kernels `κ`, the mixture variance equals the within-model squared-residual
integral plus `∑ i, ξ i * ⟪Yhat i, diag(ω i) (Yhat i)⟫` plus `⟪Ybar, diag(ξ) Ybar⟫`. -/
theorem twoLevelPredVariance_quadratic {ξ : I → ℝ} (hξ : IsProbDist ξ) {ω : I → J → ℝ}
    (hω : ∀ i, IsProbDist (ω i)) (κ : I × J → Measure β) [∀ p, IsProbabilityMeasure (κ p)]
    {Y : β → ℝ} (hY : ∀ p, MemLp Y 2 (κ p)) :
    let yHat : I → J → ℝ := fun i j ↦ ∫ y, Y y ∂κ (i, j)
    let Yhat := withinScenarioCenteredVec ω yHat; let Ybar := betweenScenarioCenteredVec ξ ω yHat
    Var[Y; predictiveMixture (isProbDist_prod_mul hξ hω) κ] =
      (∑ i, ξ i * ∑ j, ω i j * ∫ y, (Y y - yHat i j) ^ 2 ∂κ (i, j)) +
        (∑ i, ξ i * ⟪Yhat i, (weightDiagMatrix (ω i)).toEuclideanLin (Yhat i)⟫) +
        ⟪Ybar, (weightDiagMatrix ξ).toEuclideanLin Ybar⟫ := by
  intro yHat Yhat Ybar; rw [twoLevelPredVariance_sum hξ hω κ hY]; congr 1
  · congr 1
    · exact Finset.sum_congr rfl fun i _ ↦ congrArg (ξ i * ·) <| Finset.sum_congr rfl fun j _ ↦
        congrArg (ω i j * ·) (variance_eq_integral (hY (i, j)).aemeasurable)
    · exact Finset.sum_congr rfl fun i _ ↦ by simp [Yhat, yHat]
  · simp [Ybar, yHat]

/-- Rearranged two-level between-model/scenario quadratic-form identity (`\eqref{Cochrandist1}`). -/
theorem twoLevelBetweenVariance_quadratic {ξ : I → ℝ} (hξ : IsProbDist ξ) {ω : I → J → ℝ}
    (hω : ∀ i, IsProbDist (ω i)) (κ : I × J → Measure β) [∀ p, IsProbabilityMeasure (κ p)]
    {Y : β → ℝ} (hY : ∀ p, MemLp Y 2 (κ p)) :
    let yHat : I → J → ℝ := fun i j ↦ ∫ y, Y y ∂κ (i, j)
    let Yhat := withinScenarioCenteredVec ω yHat; let Ybar := betweenScenarioCenteredVec ξ ω yHat
    Var[Y; predictiveMixture (isProbDist_prod_mul hξ hω) κ] -
        (∑ i, ξ i * ∑ j, ω i j * ∫ y, (Y y - yHat i j) ^ 2 ∂κ (i, j)) =
      (∑ i, ξ i * ⟪Yhat i, (weightDiagMatrix (ω i)).toEuclideanLin (Yhat i)⟫) +
        ⟪Ybar, (weightDiagMatrix ξ).toEuclideanLin Ybar⟫ := by
  intro yHat Yhat Ybar; linarith [twoLevelPredVariance_quadratic hξ hω κ hY]
end TwoLevelMeasureQuadratic
end TwoLevelQuadraticForms

/-! ### 3. Two-Level Box Spectral Laws, Cumulants, and Box–Satterthwaite Approximation -/

section TwoLevelGaussianLaws

private lemma hasLaw_add_weightedChiSquaredLaw {Ω ι₁ ι₂ : Type*} [MeasurableSpace Ω]
    [Fintype ι₁] [Fintype ι₂] {P : Measure Ω} {X Y : Ω → ℝ} {w₁ : ι₁ → ℝ} {w₂ : ι₂ → ℝ}
    (hXY : IndepFun X Y P) (hX : HasLaw X (weightedChiSquaredLaw w₁) P)
    (hY : HasLaw Y (weightedChiSquaredLaw w₂) P) :
    HasLaw (fun ω ↦ X ω + Y ω) (weightedChiSquaredLaw (Sum.elim w₁ w₂)) P := by
  let _ : IsProbabilityMeasure P := ⟨by
    have h := Measure.map_apply_of_aemeasurable hX.aemeasurable .univ
    rw [Set.preimage_univ, hX.map_eq, measure_univ] at h; exact h.symm⟩
  let _ : IsProbabilityMeasure (chiSquaredMeasure 1) :=
    isProbabilityMeasure_chiSquaredMeasure zero_le_one
  have hprod := ((indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable).mp hXY
    ).trans (by rw [hX.map_eq, hY.map_eq])
  have hmp := measurePreserving_sumPiEquivProdPi (fun _ : ι₁ ⊕ ι₂ ↦ chiSquaredMeasure 1)
  have hf₁ : Measurable fun z : ι₁ → ℝ ↦ ∑ j, w₁ j * z j := by fun_prop
  have hf₂ : Measurable fun z : ι₂ → ℝ ↦ ∑ j, w₂ j * z j := by fun_prop
  refine ⟨hX.aemeasurable.add hY.aemeasurable, ?_⟩
  change P.map ((fun p : ℝ × ℝ ↦ p.1 + p.2) ∘ fun ω ↦ (X ω, Y ω)) = _
  rw [← AEMeasurable.map_map_of_aemeasurable (Measurable.aemeasurable (by fun_prop))
    (hX.aemeasurable.prodMk hY.aemeasurable), hprod, weightedChiSquaredLaw_def,
    weightedChiSquaredLaw_def, Measure.map_prod_map _ _ hf₁ hf₂, ← hmp.map_eq,
    Measure.map_map (by fun_prop) (hf₁.prodMap hf₂),
    Measure.map_map (by fun_prop) hmp.measurable, weightedChiSquaredLaw_def]
  congr 1; ext z; simp only [Function.comp_apply, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  rfl


/-- Repaired spectral law of `ξ i * ⟪Yhat i ·, A_i (Yhat i ·)⟫` without duplicate `ξ i`
(L841–851). -/
theorem hasLaw_withinScenario_quadratic {Ω I J : Type*} [MeasurableSpace Ω] [Fintype J]
    [DecidableEq J] {P : Measure Ω} {Yhat : I → Ω → EuclideanSpace ℝ J} {ξ : I → ℝ}
    {ω : I → J → ℝ} {S_scen : I → Matrix J J ℝ} {i : I} (hξ : 0 ≤ ξ i)
    (hU : HasLaw (fun ω₀ ↦ √(ξ i) • Yhat i ω₀) (multivariateGaussian 0 (S_scen i)) P) :
    HasLaw (fun ω₀ ↦ ξ i * ⟪Yhat i ω₀, (weightDiagMatrix (ω i)).toEuclideanLin (Yhat i ω₀)⟫)
      (weightedChiSquaredLaw (Matrix.isHermitian_sqrt_mul_mul_sqrt (S_scen i)
        (isHermitian_weightDiagMatrix (ω i))).eigenvalues) P := by
  rw [funext fun ω₀ ↦ mul_inner_weightDiagMatrix_eq_inner_sqrt_smul hξ (ω i) (Yhat i ω₀)]
  exact hU.inner_toEuclideanLin_multivariateGaussian_zero (isHermitian_weightDiagMatrix (ω i))

variable {Ω I J : Type*} [MeasurableSpace Ω] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- Spectral law of the between-scenario Gaussian quadratic form `⟪Ybar ·, B (Ybar ·)⟫`
(L839–850). -/
theorem hasLaw_betweenScenario_quadratic {P : Measure Ω} {Ybar : Ω → EuclideanSpace ℝ I}
    {S_star : Matrix I I ℝ} (hYbar : HasLaw Ybar (multivariateGaussian 0 S_star) P) (ξ : I → ℝ) :
    HasLaw (fun ω₀ ↦ ⟪Ybar ω₀, (weightDiagMatrix ξ).toEuclideanLin (Ybar ω₀)⟫)
      (weightedChiSquaredLaw (Matrix.isHermitian_sqrt_mul_mul_sqrt S_star
        (isHermitian_weightDiagMatrix ξ)).eigenvalues) P :=
  hYbar.inner_toEuclideanLin_multivariateGaussian_zero (isHermitian_weightDiagMatrix ξ)

/-- Exact weighted `χ²(1)` spectral law of the sum of within-scenario and between-scenario diagonal
quadratic forms (`\eqref{Cochrandist2}`) when the scaled within-scenario Gaussian vectors
`U i ~ N(0, S_scen i)` are mutually independent and independent of `Ybar ~ N(0, S_star)`. -/
theorem hasLaw_twoLevel_cochran_indep {P : Measure Ω} {U : I → Ω → EuclideanSpace ℝ J}
    {Ybar : Ω → EuclideanSpace ℝ I} {S_scen : I → Matrix J J ℝ} {S_star : Matrix I I ℝ}
    (ξ : I → ℝ) (ω : I → J → ℝ) (hU_indep : iIndepFun U P)
    (hUY_indep : IndepFun (fun ω₀ i ↦ U i ω₀) Ybar P)
    (hU_law : ∀ i, HasLaw (U i) (multivariateGaussian 0 (S_scen i)) P)
    (hYbar_law : HasLaw Ybar (multivariateGaussian 0 S_star) P) :
    HasLaw (fun ω₀ ↦ (∑ i, ⟪U i ω₀, (weightDiagMatrix (ω i)).toEuclideanLin (U i ω₀)⟫) +
        ⟪Ybar ω₀, (weightDiagMatrix ξ).toEuclideanLin (Ybar ω₀)⟫)
      (weightedChiSquaredLaw (Sum.elim
        (fun p : Σ _ : I, J ↦ (Matrix.isHermitian_sqrt_mul_mul_sqrt (S_scen p.1)
          (isHermitian_weightDiagMatrix (ω p.1))).eigenvalues p.2)
        (Matrix.isHermitian_sqrt_mul_mul_sqrt S_star
          (isHermitian_weightDiagMatrix ξ)).eigenvalues)) P := by
  let qScen : I → EuclideanSpace ℝ J → ℝ := fun i x ↦ ⟪x, (weightDiagMatrix (ω i)).toEuclideanLin x⟫
  have hQ_indep := hU_indep.comp qScen fun _ ↦ by fun_prop
  have hQ_law := fun i ↦ (hU_law i).inner_toEuclideanLin_multivariateGaussian_zero
    (isHermitian_weightDiagMatrix (ω i))
  have hIndep_sum : IndepFun (fun ω₀ ↦ ∑ i, qScen i (U i ω₀))
      (fun ω₀ ↦ ⟪Ybar ω₀, (weightDiagMatrix ξ).toEuclideanLin (Ybar ω₀)⟫) P := by
    simpa [Function.comp_def] using hUY_indep.comp
      (φ := fun u : I → EuclideanSpace ℝ J ↦ ∑ i, qScen i (u i))
      (ψ := fun y : EuclideanSpace ℝ I ↦ ⟪y, (weightDiagMatrix ξ).toEuclideanLin y⟫)
      (by fun_prop) (by fun_prop)
  exact hasLaw_add_weightedChiSquaredLaw hIndep_sum
    (hQ_indep.hasLaw_sum_weightedChiSquaredLaw hQ_law)
    (hasLaw_betweenScenario_quadratic hYbar_law ξ)

/-- Exact `n`-th cumulant (`1 ≤ n`) of the centered Gaussian quadratic form
`⟪Ybar ·, (weightDiagMatrix ξ).toEuclideanLin (Ybar ·)⟫` under `Ybar ~ N(0, S_star)` in eigenvalue
and positive-semidefinite matrix-trace forms (`siuro_article.tex` L883–886; Box 1954, restoring
`λ_i ^ n`). -/
theorem cumulant_betweenScenario_quadratic {P : Measure Ω} {Ybar : Ω → EuclideanSpace ℝ I}
    {S_star : Matrix I I ℝ} (hYbar : HasLaw Ybar (multivariateGaussian 0 S_star) P)
    (ξ : I → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    let lam := (Matrix.isHermitian_sqrt_mul_mul_sqrt S_star
      (isHermitian_weightDiagMatrix ξ)).eigenvalues
    cumulant (fun ω₀ ↦ ⟪Ybar ω₀, (weightDiagMatrix ξ).toEuclideanLin (Ybar ω₀)⟫) n P =
        2 ^ (n - 1) * (Nat.factorial (n - 1) : ℝ) * ∑ i, lam i ^ n ∧
      (S_star.PosSemidef →
        cumulant (fun ω₀ ↦ ⟪Ybar ω₀, (weightDiagMatrix ξ).toEuclideanLin (Ybar ω₀)⟫) n P =
          2 ^ (n - 1) * (Nat.factorial (n - 1) : ℝ) *
            ((weightDiagMatrix ξ * S_star) ^ n).trace) := by
  intro lam; have hlaw := hasLaw_betweenScenario_quadratic hYbar ξ
  have h1 : cumulant (fun ω₀ ↦ ⟪Ybar ω₀, (weightDiagMatrix ξ).toEuclideanLin (Ybar ω₀)⟫) n P =
      2 ^ (n - 1) * (Nat.factorial (n - 1) : ℝ) * ∑ i, lam i ^ n := by
    rw [← cumulant_id_map hlaw.aemeasurable n, hlaw.map_eq, cumulant_id_weightedChiSquaredLaw _ hn]
  exact ⟨h1, fun hS ↦ h1.trans <| congrArg _ <|
    sum_eigenvalues_pow_sqrt_mul_mul_sqrt_eq_trace_pow hS (isHermitian_weightDiagMatrix ξ) n⟩

/-- **Box–Satterthwaite moment matching and degrees-of-freedom bound** (`\eqref{T3_approx}`,
L898–926; applies equally to each within-scenario vector `U i` on `J`). -/
theorem satterthwaite_betweenScenario_moments {P : Measure Ω} {Ybar : Ω → EuclideanSpace ℝ I}
    {S_star : Matrix I I ℝ} (hYbar : HasLaw Ybar (multivariateGaussian 0 S_star) P)
    (hS : S_star.PosSemidef) {ξ : I → ℝ} (hξ : ∀ i, 0 ≤ ξ i) :
    let lam := (Matrix.isHermitian_sqrt_mul_mul_sqrt S_star
      (isHermitian_weightDiagMatrix ξ)).eigenvalues
    let approxLaw := (chiSquaredMeasure (satterthwaiteDof lam)).map (satterthwaiteScale lam * ·)
    (∀ i, 0 ≤ lam i) ∧ satterthwaiteDof lam ≤ Fintype.card I ∧
      (∫ z, z ∂approxLaw = ∫ ω₀, ⟪Ybar ω₀, (weightDiagMatrix ξ).toEuclideanLin (Ybar ω₀)⟫ ∂P) ∧
      (∫ z, z ∂approxLaw = (weightDiagMatrix ξ * S_star).trace) ∧
      (Var[id; approxLaw] =
        Var[fun ω₀ ↦ ⟪Ybar ω₀, (weightDiagMatrix ξ).toEuclideanLin (Ybar ω₀)⟫; P]) ∧
      (Var[id; approxLaw] = 2 * ((weightDiagMatrix ξ * S_star) ^ 2).trace) := by
  intro lam approxLaw
  have hpsd : (CFC.sqrt S_star * weightDiagMatrix ξ * CFC.sqrt S_star).PosSemidef := by
    have h0 : (CFC.sqrt S_star * weightDiagMatrix ξ * star (CFC.sqrt S_star)).PosSemidef :=
      (posSemidef_weightDiagMatrix hξ).mul_mul_conjTranspose_same (CFC.sqrt S_star)
    rwa [(CFC.sqrt_nonneg S_star).isSelfAdjoint.star_eq] at h0
  have hlam : ∀ i, 0 ≤ lam i := hpsd.eigenvalues_nonneg
  have hlaw := hasLaw_betweenScenario_quadratic hYbar ξ
  refine ⟨hlam, satterthwaiteDof_le_card lam,
    by rw [integral_map_satterthwaite_eq, ← hlaw.integral_eq], ?_,
    by rw [variance_map_satterthwaite_eq hlam, hlaw.variance_eq],
    by rw [variance_map_satterthwaite_eq hlam, variance_id_weightedChiSquaredLaw,
      sum_eigenvalues_pow_sqrt_mul_mul_sqrt_eq_trace_pow hS (isHermitian_weightDiagMatrix ξ) 2]⟩
  rw [integral_map_satterthwaite_eq, integral_id_weightedChiSquaredLaw]
  simpa [lam, pow_one] using sum_eigenvalues_pow_sqrt_mul_mul_sqrt_eq_trace_pow hS
    (isHermitian_weightDiagMatrix ξ) 1

end TwoLevelGaussianLaws

/-! ### 4. General $K$: Multi-Factor Quadratic Forms and Weighted Chi-Squared Laws -/

section GeneralKCochran
variable {K : ℕ} {ι : Fin K → Type*}

/-- Prefix tuple of length `k.1` on factor family `ι : Fin K → Type*`. -/
abbrev FactorPrefix (ι : Fin K → Type*) (k : Fin (K + 1)) : Type _ :=
  Π j : Fin k.1, ι ⟨j.1, by omega⟩
/-- Block index `(k, p)` ranging over all factor levels `k : Fin K` and prefixes `p`. -/
abbrev FactorBlockIndex (ι : Fin K → Type*) : Type _ := Σ k : Fin K, FactorPrefix ι k.castSucc
/-- Stacked coordinate index `(k, (p, x))` across all blocks `(k, p)` and coordinates `x : ι k`. -/
abbrev FactorJointIndex (ι : Fin K → Type*) : Type _ :=
  Σ k : Fin K, FactorPrefix ι k.castSucc × ι k

/-- Appends coordinate `x : ι k` to a length-`k` factor prefix `p` (L981–987). -/
def extendPrefix (k : Fin K) (p : FactorPrefix ι k.castSucc) (x : ι k) : FactorPrefix ι k.succ :=
  Fin.snoc (α := fun j : Fin (k.1 + 1) ↦ ι ⟨j.1, by omega⟩) p x
/-- Unfolding formula for `extendPrefix`. -/
theorem extendPrefix_def (k : Fin K) (p : FactorPrefix ι k.castSucc) (x : ι k) :
    extendPrefix k p x = Fin.snoc (α := fun j : Fin (k.1 + 1) ↦ ι ⟨j.1, by omega⟩) p x := by rfl
/-- Prefix coordinates of `extendPrefix k p x` agree with `p`. -/
@[simp] theorem extendPrefix_castSucc (k : Fin K) (p : FactorPrefix ι k.castSucc) (x : ι k)
    (j : Fin k.1) : extendPrefix k p x j.castSucc = p j := by simp [extendPrefix_def]
/-- Extending `prefixProj ι k.castSucc v` by `v k` yields `prefixProj ι k.succ v`. -/
@[simp] theorem extendPrefix_prefixProj (k : Fin K) (v : Π j, ι j) :
    extendPrefix k (prefixProj ι k.castSucc v) (v k) = prefixProj ι k.succ v := by
  ext j; refine Fin.lastCases ?_ (fun _ ↦ ?_) j <;> simp [extendPrefix_def, prefixProj_def]

private def prefixStepEquiv (k : Fin K) :
    (FactorPrefix ι k.castSucc × ι k) ≃ FactorPrefix ι k.succ :=
  (Equiv.prodComm _ _).trans (Fin.snocEquiv fun j : Fin (k.1 + 1) ↦ ι ⟨j.1, by omega⟩)

section StepCondWeights
variable [∀ j, Fintype (ι j)]

private lemma sum_prefix_of_val_eq_zero {k : Fin (K + 1)} (hk : k.1 = 0)
    (f : FactorPrefix ι k → ℝ) (p₀ : FactorPrefix ι k) : (∑ p, f p) = f p₀ :=
  Finset.sum_eq_single p₀
    (fun _ _ hp ↦ (hp (funext fun j ↦ (Nat.not_lt_zero j.1 (hk ▸ j.2)).elim)).elim)
    (fun h ↦ (h (Finset.mem_univ p₀)).elim)

private lemma prefixWeight_of_val_eq_zero {w : (Π j, ι j) → ℝ} (hw : IsProbDist w)
    {k : Fin (K + 1)} (hk : k.1 = 0) (p₀ : FactorPrefix ι k) : prefixWeight w k p₀ = 1 := by
  have h1 := sum_prefixWeight_eq_one (ι := ι) hw k; rwa [sum_prefix_of_val_eq_zero hk _ p₀] at h1

private lemma sum_prefixWeight_extendPrefix (w : (Π j, ι j) → ℝ) (k : Fin K)
    (p : FactorPrefix ι k.castSucc) :
    ∑ x : ι k, prefixWeight w k.succ (extendPrefix k p x) = prefixWeight w k.castSucc p := by
  simp_rw [prefixWeight_def]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun v _ ↦ ?_
  have hinj : ∀ x : ι k, (prefixProj ι k.succ v = extendPrefix k p x) ↔
      (prefixProj ι k.castSucc v = p ∧ v k = x) := fun x ↦ by
    rw [← extendPrefix_prefixProj k v]
    exact ((prefixStepEquiv k).apply_eq_iff_eq (x := (prefixProj ι k.castSucc v, v k))
      (y := (p, x))).trans (iff_of_eq (Prod.mk.injEq _ _ _ _))
  by_cases hp : prefixProj ι k.castSucc v = p
  · classical
    have hc : ∀ x : ι k, (let _ := Classical.propDecidable (prefixProj ι k.succ v =
        extendPrefix k p x); if prefixProj ι k.succ v = extendPrefix k p x then w v else 0) =
        if v k = x then w v else 0 := fun x ↦ by by_cases hx : v k = x <;> simp [hinj x, hp, hx]
    simp_rw [hc]; simp [hp]
  · refine (Finset.sum_eq_zero fun x _ ↦ ?_).trans (by simp [hp])
    have hne : prefixProj ι k.succ v ≠ extendPrefix k p x := fun h ↦ hp ((hinj x).mp h).1
    simp [hne]

/-- Single-step conditional factor weight `prefixWeight w k.succ (extendPrefix k p x) /
prefixWeight w k.castSucc p` (totalized to `0` when `prefixWeight w k.castSucc p = 0`; L980–982). -/
def stepCondWeight (w : (Π j, ι j) → ℝ) (k : Fin K) (p : FactorPrefix ι k.castSucc) (x : ι k) :
    ℝ := prefixWeight w k.succ (extendPrefix k p x) / prefixWeight w k.castSucc p
/-- Unfolding formula for `stepCondWeight`. -/
theorem stepCondWeight_def (w : (Π j, ι j) → ℝ) (k : Fin K) (p : FactorPrefix ι k.castSucc)
    (x : ι k) : stepCondWeight w k p x =
      prefixWeight w k.succ (extendPrefix k p x) / prefixWeight w k.castSucc p := by rfl
/-- Nonnegativity of `stepCondWeight` under nonnegative weights `w`. -/
theorem stepCondWeight_nonneg {w : (Π j, ι j) → ℝ} (hw : ∀ v, 0 ≤ w v) (k : Fin K)
    (p : FactorPrefix ι k.castSucc) (x : ι k) : 0 ≤ stepCondWeight w k p x :=
  div_nonneg (prefixWeight_nonneg hw k.succ _) (prefixWeight_nonneg hw k.castSucc p)
/-- When `0 < prefixWeight w k.castSucc p`, `stepCondWeight w k p` sums to `1`. -/
theorem sum_stepCondWeight_eq_one (w : (Π j, ι j) → ℝ) {k : Fin K} {p : FactorPrefix ι k.castSucc}
    (hp : 0 < prefixWeight w k.castSucc p) : ∑ x : ι k, stepCondWeight w k p x = 1 := by
  simp_rw [stepCondWeight_def, ← Finset.sum_div, sum_prefixWeight_extendPrefix]
  exact div_self hp.ne'

/-- Chain rule `prefixWeight w k.castSucc p * stepCondWeight w k p x =
prefixWeight w k.succ (extendPrefix k p x)` for nonnegative `w`. -/
@[simp] theorem prefixWeight_mul_stepCondWeight {w : (Π j, ι j) → ℝ} (hw : ∀ v, 0 ≤ w v)
    (k : Fin K) (p : FactorPrefix ι k.castSucc) (x : ι k) :
    prefixWeight w k.castSucc p * stepCondWeight w k p x =
      prefixWeight w k.succ (extendPrefix k p x) := by
  rw [stepCondWeight_def]; rcases eq_or_ne (prefixWeight w k.castSucc p) 0 with h0 | hne
  · rw [h0, zero_mul]; rw [← sum_prefixWeight_extendPrefix w k p] at h0
    exact ((Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦
      prefixWeight_nonneg hw k.succ (extendPrefix k p y)).mp h0 x (Finset.mem_univ x)).symm
  · exact mul_div_cancel₀ _ hne

/-- Chain rule specialized to prefix projections of `v : Π j, ι j`. -/
theorem prefixWeight_mul_stepCondWeight_prefixProj {w : (Π j, ι j) → ℝ} (hw : ∀ v, 0 ≤ w v)
    (k : Fin K) (v : Π j, ι j) : prefixWeight w k.castSucc (prefixProj ι k.castSucc v) *
      stepCondWeight w k (prefixProj ι k.castSucc v) (v k) =
      prefixWeight w k.succ (prefixProj ι k.succ v) := by
  rw [prefixWeight_mul_stepCondWeight hw, extendPrefix_prefixProj]

/-- Mean-adjusted prediction vector `\hat{Y}_{k,...,1} ∈ EuclideanSpace ℝ (ι k)` (L983–987). -/
def factorCenteredPredVec (w g : (Π j, ι j) → ℝ) (k : Fin K) (p : FactorPrefix ι k.castSucc) :
    EuclideanSpace ℝ (ι k) := WithLp.toLp 2 fun x : ι k ↦
  prefixCondMean w g k.succ (extendPrefix k p x) - prefixCondMean w g k.castSucc p
/-- Unfolding formula for `factorCenteredPredVec`. -/
theorem factorCenteredPredVec_def (w g : (Π j, ι j) → ℝ) (k : Fin K)
    (p : FactorPrefix ι k.castSucc) : factorCenteredPredVec w g k p = WithLp.toLp 2 fun x : ι k ↦
      prefixCondMean w g k.succ (extendPrefix k p x) - prefixCondMean w g k.castSucc p := by rfl
/-- Coordinate evaluation of `factorCenteredPredVec`. -/
@[simp] theorem factorCenteredPredVec_apply (w g : (Π j, ι j) → ℝ) (k : Fin K)
    (p : FactorPrefix ι k.castSucc) (x : ι k) : factorCenteredPredVec w g k p x =
      prefixCondMean w g k.succ (extendPrefix k p x) - prefixCondMean w g k.castSucc p := by rfl

/-- Stacked diagonal step-weight vector across `FactorJointIndex ι`.
-/
def jointStepWeight (w : (Π j, ι j) → ℝ) (idx : FactorJointIndex ι) : ℝ :=
  stepCondWeight w idx.1 idx.2.1 idx.2.2
/-- Unfolding formula for `jointStepWeight`. -/
theorem jointStepWeight_def (w : (Π j, ι j) → ℝ) (idx : FactorJointIndex ι) :
    jointStepWeight w idx = stepCondWeight w idx.1 idx.2.1 idx.2.2 := by rfl
end StepCondWeights

section Proposition3And4
variable [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)]

/-- Root-prefix scaling identity:
`prefixWeight w k.castSucc p` absorbs as `√(prefixWeight w k.castSucc p)` into the vector argument
of `weightDiagMatrix (stepCondWeight w k p)`. -/
theorem prefixWeight_mul_inner_stepCondWeight {w : (Π j, ι j) → ℝ} (hw : ∀ v, 0 ≤ w v)
    (k : Fin K) (p : FactorPrefix ι k.castSucc) (y : EuclideanSpace ℝ (ι k)) :
    prefixWeight w k.castSucc p * ⟪y, (weightDiagMatrix (stepCondWeight w k p)).toEuclideanLin y⟫ =
      ⟪√(prefixWeight w k.castSucc p) • y, (weightDiagMatrix (stepCondWeight w k p)).toEuclideanLin
        (√(prefixWeight w k.castSucc p) • y)⟫ :=
  mul_inner_weightDiagMatrix_eq_inner_sqrt_smul (prefixWeight_nonneg hw k.castSucc p) _ y

private lemma sum_prefix_quadratic_eq_succ_sum {w : (Π j, ι j) → ℝ} (hw : ∀ v, 0 ≤ w v)
    (g : (Π j, ι j) → ℝ) (k : Fin K) :
    (∑ p : FactorPrefix ι k.castSucc, prefixWeight w k.castSucc p *
        ⟪factorCenteredPredVec w g k p, (weightDiagMatrix (stepCondWeight w k p)).toEuclideanLin
          (factorCenteredPredVec w g k p)⟫) =
      ∑ q : FactorPrefix ι k.succ, prefixWeight w k.succ q * (prefixCondMean w g k.succ q -
        prefixCondMean w g k.castSucc (fun j : Fin k.1 ↦ q ⟨j.1, Nat.lt_succ_of_lt j.2⟩)) ^ 2 := by
  let F : FactorPrefix ι k.succ → ℝ := fun q ↦ prefixWeight w k.succ q *
    (prefixCondMean w g k.succ q -
      prefixCondMean w g k.castSucc (fun j : Fin k.1 ↦ q ⟨j.1, Nat.lt_succ_of_lt j.2⟩)) ^ 2
  change _ = ∑ q : FactorPrefix ι k.succ, F q
  rw [← (prefixStepEquiv k).sum_comp F, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [inner_weightDiagMatrix_eq_sum_mul_sq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hpeq : prefixStepEquiv k (p, x) = extendPrefix k p x := rfl
  rw [hpeq, factorCenteredPredVec_apply, ← mul_assoc, prefixWeight_mul_stepCondWeight hw]
  dsimp only [F]; rw [show (fun j : Fin k.1 ↦ extendPrefix k p x ⟨j.1, Nat.lt_succ_of_lt j.2⟩) = p
    from funext fun j ↦ extendPrefix_castSucc k p x j]

/-- Multi-factor (`1 ≤ K`) diagonal quadratic-form predictive variance decomposition
(`\label{pred_cochran}`, `\eqref{sum_quad_from_general}`, split form): for `hw : IsProbDist w` and
`L²` probability kernels `κ`, `Var[Y; predictiveMixture hw κ]` equals the `w`-weighted residual
variance plus `K - 1` `prefixWeight`-weighted sums of Euclidean quadratic forms in
`weightDiagMatrix (stepCondWeight w k₁ p)` plus the outer `k = 0` quadratic form. -/
theorem predCochran_general_split (hK : 1 ≤ K) [∀ j, MeasurableSpace (ι j)]
    [∀ j, MeasurableSingletonClass (ι j)] {β : Type*} [MeasurableSpace β] {w : (Π j, ι j) → ℝ}
    (hw : IsProbDist w) (κ : (Π j, ι j) → Measure β) [∀ v, IsProbabilityMeasure (κ v)]
    {Y : β → ℝ} (hY : ∀ v, MemLp Y 2 (κ v)) :
    let g : (Π j, ι j) → ℝ := fun v ↦ ∫ y, Y y ∂κ v
    let p₀ : FactorPrefix ι (⟨0, hK⟩ : Fin K).castSucc := fun j ↦ Fin.elim0 j
    Var[Y; predictiveMixture hw κ] = (∑ v, w v * ∫ y, (Y y - g v) ^ 2 ∂κ v) +
      (∑ k : Fin (K - 1), let k₁ : Fin K := ⟨k.1 + 1, by omega⟩
        ∑ p : FactorPrefix ι k₁.castSucc, prefixWeight w k₁.castSucc p *
          ⟪factorCenteredPredVec w g k₁ p, (weightDiagMatrix (stepCondWeight w k₁ p)).toEuclideanLin
            (factorCenteredPredVec w g k₁ p)⟫) +
      ⟪factorCenteredPredVec w g ⟨0, hK⟩ p₀,
        (weightDiagMatrix (stepCondWeight w ⟨0, hK⟩ p₀)).toEuclideanLin
          (factorCenteredPredVec w g ⟨0, hK⟩ p₀)⟫ := by
  intro g p₀; rw [stackingPredVariance_clause_i hK hw κ hY]
  have hres : (∑ v, w v * Var[Y; κ v]) = ∑ v, w v * ∫ y, (Y y - g v) ^ 2 ∂κ v :=
    Finset.sum_congr rfl fun v _ ↦ congrArg (w v * ·) (variance_eq_integral (hY v).aemeasurable)
  rw [hres]; congr 1
  · congr 1; exact Finset.sum_congr rfl fun k _ ↦
      (sum_prefix_quadratic_eq_succ_sum hw.nonneg g ⟨k.1 + 1, by omega⟩).symm
  · have h0 := (sum_prefix_quadratic_eq_succ_sum hw.nonneg g ⟨0, hK⟩).symm
    rw [sum_prefix_of_val_eq_zero (k := (⟨0, hK⟩ : Fin K).castSucc) rfl _ p₀,
      prefixWeight_of_val_eq_zero (k := (⟨0, hK⟩ : Fin K).castSucc) hw rfl p₀, one_mul] at h0
    refine (Finset.sum_congr rfl fun q _ ↦ ?_).trans h0
    have hkc : ((⟨0, hK⟩ : Fin K).castSucc : Fin (K + 1)) = 0 := Fin.ext rfl
    have hmean : prefixCondMean w g (⟨0, hK⟩ : Fin K).castSucc
        (fun j : Fin 0 ↦ q ⟨j.1, Nat.lt_succ_of_lt j.2⟩) = ∑ u, w u * g u := by
      cases hkc; exact prefixCondMean_zero hw g _
    rw [← hmean]; rfl

/-- Multi-factor diagonal quadratic-form predictive variance decomposition across all `K : ℕ`
factor levels (`\label{pred_cochran}`, `\eqref{sum_quad_from_general}`): for `hw : IsProbDist w`
and `L²` probability kernels `κ`, `Var[Y; predictiveMixture hw κ]` equals the `w`-weighted
within-model squared-residual integral plus `∑ k : Fin K, ∑ p, prefixWeight w k.castSucc p *
⟪factorCenteredPredVec w g k p, diag(stepCondWeight w k p) (factorCenteredPredVec w g k p)⟫`. -/
theorem predCochran_general [∀ j, MeasurableSpace (ι j)] [∀ j, MeasurableSingletonClass (ι j)]
    {β : Type*} [MeasurableSpace β] {w : (Π j, ι j) → ℝ} (hw : IsProbDist w)
    (κ : (Π j, ι j) → Measure β) [∀ v, IsProbabilityMeasure (κ v)] {Y : β → ℝ}
    (hY : ∀ v, MemLp Y 2 (κ v)) :
    let g : (Π j, ι j) → ℝ := fun v ↦ ∫ y, Y y ∂κ v
    Var[Y; predictiveMixture hw κ] = (∑ v, w v * ∫ y, (Y y - g v) ^ 2 ∂κ v) +
      ∑ k : Fin K, ∑ p : FactorPrefix ι k.castSucc, prefixWeight w k.castSucc p *
        ⟪factorCenteredPredVec w g k p, (weightDiagMatrix (stepCondWeight w k p)).toEuclideanLin
          (factorCenteredPredVec w g k p)⟫ := by
  intro g; rcases Nat.eq_zero_or_pos K with rfl | hK
  · rw [stackingPredVariance_clause_ii hw κ hY]
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    have hres : (∑ v, w v * Var[Y; κ v]) = ∑ v, w v * ∫ y, (Y y - g v) ^ 2 ∂κ v :=
      Finset.sum_congr rfl fun v _ ↦ congrArg (w v * ·) (variance_eq_integral (hY v).aemeasurable)
    rw [hres, add_eq_left]; refine Finset.sum_eq_zero fun v _ ↦ ?_
    have hsum : ∑ u, w u * g u = g v := by
      trans ∑ u, w u * g v
      · exact Finset.sum_congr rfl fun u _ ↦ by rw [show u = v from funext fun j ↦ Fin.elim0 j]
      · rw [← Finset.sum_mul, hw.sum_eq_one, one_mul]
    change w v * (g v - ∑ u, w u * g u) ^ 2 = 0; rw [hsum, sub_self]; ring
  · rw [predCochran_general_split hK hw κ hY, add_assoc]; congr 1
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one.mpr hK; rw [Fin.sum_univ_succ, add_comm]; congr 1
    let p₀ : FactorPrefix ι (0 : Fin (m + 1)).castSucc := fun j ↦ Fin.elim0 j
    rw [sum_prefix_of_val_eq_zero (k := (0 : Fin (m + 1)).castSucc) rfl _ p₀,
      prefixWeight_of_val_eq_zero (k := (0 : Fin (m + 1)).castSucc) hw rfl p₀, one_mul]; rfl

/-- Spectral `weightedChiSquaredLaw` distribution and positive-semidefinite eigenvalue power-trace
identity for an individual factor-block quadratic form `⟪U_kp ·, diag(stepCondWeight w k p)
(U_kp ·)⟫` under `HasLaw U_kp (multivariateGaussian 0 S_kp) P`. -/
theorem weightChiSq_termwise {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (w : (Π j, ι j) → ℝ) (k : Fin K) (p : FactorPrefix ι k.castSucc)
    {U_kp : Ω → EuclideanSpace ℝ (ι k)} {S_kp : Matrix (ι k) (ι k) ℝ}
    (hU : HasLaw U_kp (multivariateGaussian 0 S_kp) P) :
    let lam := (Matrix.isHermitian_sqrt_mul_mul_sqrt S_kp
      (isHermitian_weightDiagMatrix (stepCondWeight w k p))).eigenvalues
    HasLaw (fun ω₀ ↦ ⟪U_kp ω₀, (weightDiagMatrix (stepCondWeight w k p)).toEuclideanLin (U_kp ω₀)⟫)
        (weightedChiSquaredLaw lam) P ∧
      (S_kp.PosSemidef → ∀ m : ℕ, ∑ x : ι k, lam x ^ m =
        ((weightDiagMatrix (stepCondWeight w k p) * S_kp) ^ m).trace) :=
  ⟨hU.inner_toEuclideanLin_multivariateGaussian_zero
      (isHermitian_weightDiagMatrix (stepCondWeight w k p)),
    fun hS m ↦ sum_eigenvalues_pow_sqrt_mul_mul_sqrt_eq_trace_pow hS
      (isHermitian_weightDiagMatrix (stepCondWeight w k p)) m⟩

/-- Joint `weightedChiSquaredLaw` distribution of the sum across all factor blocks `(k, p)` of
`⟪U ⟨k, p⟩ ·, diag(stepCondWeight w k p) (U ⟨k, p⟩ ·)⟫` when the block vectors `U b` are mutually
`P`-independent with centered Gaussian laws `multivariateGaussian 0 (S_blk b)`. -/
theorem weightChiSq_indep_sum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (w : (Π j, ι j) → ℝ) {U : (b : FactorBlockIndex ι) → Ω → EuclideanSpace ℝ (ι b.1)}
    {S_blk : (b : FactorBlockIndex ι) → Matrix (ι b.1) (ι b.1) ℝ}
    (hindep : iIndepFun U P) (hlaw : ∀ b, HasLaw (U b) (multivariateGaussian 0 (S_blk b)) P) :
    HasLaw (fun ω₀ ↦ ∑ k : Fin K, ∑ p : FactorPrefix ι k.castSucc,
        ⟪U ⟨k, p⟩ ω₀, (weightDiagMatrix (stepCondWeight w k p)).toEuclideanLin (U ⟨k, p⟩ ω₀)⟫)
      (weightedChiSquaredLaw (fun idx : (Σ b : FactorBlockIndex ι, ι b.1) ↦
        (Matrix.isHermitian_sqrt_mul_mul_sqrt (S_blk idx.1)
          (isHermitian_weightDiagMatrix (stepCondWeight w idx.1.1 idx.1.2))).eigenvalues
          idx.2)) P := by
  let qF : ∀ b : FactorBlockIndex ι, EuclideanSpace ℝ (ι b.1) → ℝ := fun b x ↦
    ⟪x, (weightDiagMatrix (stepCondWeight w b.1 b.2)).toEuclideanLin x⟫
  have hQ_indep := hindep.comp qF fun _ ↦ by fun_prop
  have hQ_law := fun b : FactorBlockIndex ι ↦
    (hlaw b).inner_toEuclideanLin_multivariateGaussian_zero
      (isHermitian_weightDiagMatrix (stepCondWeight w b.1 b.2))
  have hsum := hQ_indep.hasLaw_sum_weightedChiSquaredLaw hQ_law
  rwa [funext fun ω₀ ↦ (Fintype.sum_sigma (f := fun b : FactorBlockIndex ι ↦ qF b (U b ω₀))).symm]

/-- Stacked quadratic-form identity and exact `weightedChiSquaredLaw` distribution of the sum of
factor-block quadratic forms across arbitrarily correlated blocks when the joint stacked vector
`U_joint` has centered Gaussian law `multivariateGaussian 0 S_joint`. -/
theorem weightChiSq_jointGaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (w : (Π j, ι j) → ℝ) {U_joint : Ω → EuclideanSpace ℝ (FactorJointIndex ι)}
    {S_joint : Matrix (FactorJointIndex ι) (FactorJointIndex ι) ℝ}
    (hU : HasLaw U_joint (multivariateGaussian 0 S_joint) P) :
    let proj : EuclideanSpace ℝ (FactorJointIndex ι) → (k : Fin K) → FactorPrefix ι k.castSucc →
      EuclideanSpace ℝ (ι k) := fun u k p ↦ WithLp.toLp 2 fun x ↦ u ⟨k, (p, x)⟩
    (∀ ω₀, (∑ k : Fin K, ∑ p : FactorPrefix ι k.castSucc,
        ⟪proj (U_joint ω₀) k p, (weightDiagMatrix (stepCondWeight w k p)).toEuclideanLin
          (proj (U_joint ω₀) k p)⟫) =
      ⟪U_joint ω₀, (weightDiagMatrix (jointStepWeight w)).toEuclideanLin (U_joint ω₀)⟫) ∧
    HasLaw (fun ω₀ ↦ ∑ k : Fin K, ∑ p : FactorPrefix ι k.castSucc,
        ⟪proj (U_joint ω₀) k p, (weightDiagMatrix (stepCondWeight w k p)).toEuclideanLin
          (proj (U_joint ω₀) k p)⟫)
      (weightedChiSquaredLaw (Matrix.isHermitian_sqrt_mul_mul_sqrt S_joint
        (isHermitian_weightDiagMatrix (jointStepWeight w))).eigenvalues) P := by
  intro proj
  have hsum : ∀ u : EuclideanSpace ℝ (FactorJointIndex ι),
      (∑ k : Fin K, ∑ p : FactorPrefix ι k.castSucc,
        ⟪proj u k p, (weightDiagMatrix (stepCondWeight w k p)).toEuclideanLin (proj u k p)⟫) =
        ⟪u, (weightDiagMatrix (jointStepWeight w)).toEuclideanLin u⟫ := fun u ↦ by
    rw [inner_weightDiagMatrix_eq_sum_mul_sq, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun p _ ↦ by rw [inner_weightDiagMatrix_eq_sum_mul_sq]; rfl
  refine ⟨fun ω₀ ↦ hsum (U_joint ω₀), ?_⟩; rw [funext fun ω₀ ↦ hsum (U_joint ω₀)]
  exact hU.inner_toEuclideanLin_multivariateGaussian_zero
    (isHermitian_weightDiagMatrix (jointStepWeight w))
end Proposition3And4
end GeneralKCochran

/-! ### 5. Concrete Non-Degenerate Intended-Domain Witness on `Fin 2 × Fin 3` -/

section IntendedDomainWitness

private def witnessScenarioWeight : Fin 2 → ℝ := ![2 / 5, 3 / 5]
private def witnessModelWeight : Fin 2 → Fin 3 → ℝ
  | 0 => ![1 / 6, 1 / 3, 1 / 2] | 1 => ![1 / 4, 1 / 4, 1 / 2]
private def equicorrelatedCov (α : Type*) [DecidableEq α] : Matrix α α ℝ :=
  Matrix.of fun p q ↦ if p = q then 2 else 1
private def witnessScenCov : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ
  | 0 => Matrix.diagonal ![1, 2, 3] | 1 => Matrix.diagonal ![2, 3, 5]

private lemma posDef_equicorrelatedCov (α : Type*) [Finite α] [DecidableEq α] :
    (equicorrelatedCov α).PosDef := by
  cases nonempty_fintype α
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr
    ⟨by ext p q; simp [equicorrelatedCov, eq_comm], fun x hx ↦ ?_⟩
  obtain ⟨p₀, hp₀⟩ := Function.ne_iff.mp hx; rw [Pi.zero_apply] at hp₀
  have hquad : star x ⬝ᵥ (equicorrelatedCov α *ᵥ x) = (∑ p, x p ^ 2) + (∑ p, x p) ^ 2 := by
    simp only [dotProduct, Pi.star_apply, RCLike.star_def, conj_trivial, Matrix.mulVec,
      equicorrelatedCov, Matrix.of_apply]
    have hrow : ∀ p, (∑ q, (if p = q then 2 else 1) * x q) = x p + ∑ q, x q := fun p ↦ by
      have hite : ∀ q, (if p = q then (2 : ℝ) else 1) * x q = (if p = q then x q else 0) + x q :=
        fun q ↦ by split_ifs <;> ring
      simp_rw [hite, Finset.sum_add_distrib]; simp
    simp_rw [hrow, mul_add, Finset.sum_add_distrib, ← sq, ← Finset.sum_mul, ← sq]
  rw [hquad]
  have hp : 0 < ∑ p, x p ^ 2 := lt_of_lt_of_le (sq_pos_of_ne_zero hp₀)
    (Finset.single_le_sum (fun p _ ↦ sq_nonneg (x p)) (Finset.mem_univ p₀))
  linarith [sq_nonneg (∑ p, x p)]

/-- Concrete non-degenerate two-factor (`Fin 2 × Fin 3`) witness with strictly positive weights,
distinct Gaussian predictive kernels, and positive-definite correlated Gaussian covariance matrices
instantiating `predCochran_general`, `hasLaw_twoLevel_cochran_indep`, and
`weightChiSq_jointGaussian` (with non-zero cross-level off-diagonal covariance). -/
theorem cochran_fin_two_three_witness :
    let ι₂ : Fin 2 → Type := fun k ↦ Fin (k.1 + 2)
    ∃ (ξ : Fin 2 → ℝ) (hξ : IsProbDist ξ) (ω : Fin 2 → Fin 3 → ℝ) (hω : ∀ i, IsProbDist (ω i))
      (w : (Π k, ι₂ k) → ℝ) (hw : IsProbDist w)
      (κ₂ : Fin 2 × Fin 3 → Measure ℝ) (_ : ∀ p, IsProbabilityMeasure (κ₂ p))
      (κK : (Π k, ι₂ k) → Measure ℝ) (_ : ∀ v, IsProbabilityMeasure (κK v))
      (S_star : Matrix (Fin 2) (Fin 2) ℝ) (S_scen : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ)
      (S_joint : Matrix (FactorJointIndex ι₂) (FactorJointIndex ι₂) ℝ),
      (∀ p : Fin 2 × Fin 3, 0 < ξ p.1 * ω p.1 p.2) ∧ (∀ v, 0 < w v) ∧
      S_star 0 1 ≠ 0 ∧ S_joint ⟨0, (fun j ↦ Fin.elim0 j, 0)⟩ ⟨1, (fun _ ↦ 0, 0)⟩ ≠ 0 ∧
      S_star.PosDef ∧ (∀ i, (S_scen i).PosDef) ∧ S_joint.PosDef ∧
      0 < Var[id; predictiveMixture (isProbDist_prod_mul hξ hω) κ₂] ∧
      (Var[id; predictiveMixture hw κK] = (∑ v, w v * ∫ y, (y - ∫ y', y' ∂κK v) ^ 2 ∂κK v) +
        ∑ k : Fin 2, ∑ p : FactorPrefix ι₂ k.castSucc, prefixWeight w k.castSucc p *
          ⟪factorCenteredPredVec w (fun v ↦ ∫ y, y ∂κK v) k p,
            (weightDiagMatrix (stepCondWeight w k p)).toEuclideanLin
              (factorCenteredPredVec w (fun v ↦ ∫ y, y ∂κK v) k p)⟫) ∧
      HasLaw (fun ω₀ : (Fin 2 → EuclideanSpace ℝ (Fin 3)) × EuclideanSpace ℝ (Fin 2) ↦
          (∑ i : Fin 2, ⟪ω₀.1 i, (weightDiagMatrix (ω i)).toEuclideanLin (ω₀.1 i)⟫) +
            ⟪ω₀.2, (weightDiagMatrix ξ).toEuclideanLin ω₀.2⟫)
        (weightedChiSquaredLaw (Sum.elim
          (fun p : Σ _ : Fin 2, Fin 3 ↦ (Matrix.isHermitian_sqrt_mul_mul_sqrt (S_scen p.1)
            (isHermitian_weightDiagMatrix (ω p.1))).eigenvalues p.2)
          (Matrix.isHermitian_sqrt_mul_mul_sqrt S_star
            (isHermitian_weightDiagMatrix ξ)).eigenvalues))
        ((Measure.pi fun i : Fin 2 ↦ multivariateGaussian 0 (S_scen i)).prod
          (multivariateGaussian 0 S_star)) ∧
      HasLaw (fun u : EuclideanSpace ℝ (FactorJointIndex ι₂) ↦
          ∑ k : Fin 2, ∑ p : FactorPrefix ι₂ k.castSucc,
            ⟪WithLp.toLp 2 (fun x : ι₂ k ↦ u ⟨k, (p, x)⟩),
              (weightDiagMatrix (stepCondWeight w k p)).toEuclideanLin
                (WithLp.toLp 2 (fun x : ι₂ k ↦ u ⟨k, (p, x)⟩))⟫)
        (weightedChiSquaredLaw (Matrix.isHermitian_sqrt_mul_mul_sqrt S_joint
          (isHermitian_weightDiagMatrix (jointStepWeight w))).eigenvalues)
        (multivariateGaussian 0 S_joint) := by
  intro ι₂; let ξ := witnessScenarioWeight; let ω := witnessModelWeight
  have hξ : IsProbDist ξ := ⟨fun i ↦ by fin_cases i <;> norm_num [ξ, witnessScenarioWeight],
    by simp [ξ, witnessScenarioWeight, Fin.sum_univ_two]; norm_num⟩
  have hω : ∀ i, IsProbDist (ω i) := fun i ↦ by
    fin_cases i <;> refine ⟨fun j ↦ by fin_cases j <;> norm_num [ω, witnessModelWeight], ?_⟩ <;>
      (simp [ω, witnessModelWeight, Fin.sum_univ_three]; norm_num)
  have hpos : ∀ p : Fin 2 × Fin 3, 0 < ξ p.1 * ω p.1 p.2 := fun ⟨i, j⟩ ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [ξ, ω, witnessScenarioWeight, witnessModelWeight]
  let e : (Π k, ι₂ k) ≃ Fin 2 × Fin 3 :=
    { toFun := fun v ↦ (v 0, v 1), invFun := fun p k ↦ match k with | ⟨0, _⟩ => p.1 | ⟨1, _⟩ => p.2
      left_inv := fun v ↦ funext fun k ↦ by fin_cases k <;> rfl, right_inv := fun ⟨_, _⟩ ↦ rfl }
  let w : (Π k, ι₂ k) → ℝ := fun v ↦ ξ (e v).1 * ω (e v).1 (e v).2
  have hw : IsProbDist w := ⟨fun _ ↦ mul_nonneg (hξ.nonneg _) ((hω _).nonneg _),
    (e.sum_comp fun p : Fin 2 × Fin 3 ↦ ξ p.1 * ω p.1 p.2).trans
      (isProbDist_prod_mul hξ hω).sum_eq_one⟩
  let μ₂ : Fin 2 × Fin 3 → ℝ := fun p ↦ (p.1.1 : ℝ) + 2 * (p.2.1 : ℝ)
  let κ₂ : Fin 2 × Fin 3 → Measure ℝ := fun p ↦ gaussianReal (μ₂ p) 1
  let κK : (Π k, ι₂ k) → Measure ℝ := fun v ↦ κ₂ (e v)
  let S_joint := equicorrelatedCov (FactorJointIndex ι₂)
  have hS_scen : ∀ i, (witnessScenCov i).PosDef := fun i ↦ by
    fin_cases i <;> exact Matrix.posDef_diagonal_iff.mpr fun j ↦ by fin_cases j <;> norm_num
  refine ⟨ξ, hξ, ω, hω, w, hw, κ₂, inferInstance, κK, inferInstance, equicorrelatedCov (Fin 2),
    witnessScenCov, S_joint, hpos, fun v ↦ hpos (e v), by norm_num [equicorrelatedCov],
    by simp [S_joint, equicorrelatedCov], posDef_equicorrelatedCov _, hS_scen,
    posDef_equicorrelatedCov _, ?_, predCochran_general hw κK fun _ ↦ memLp_id_gaussianReal 2, ?_,
    (weightChiSq_jointGaussian w ⟨aemeasurable_id, Measure.map_id⟩).2⟩
  · have hdecomp := variance_gaussianPredictiveMixture (isProbDist_prod_mul hξ hω) μ₂ (fun _ ↦ 1)
    rw [gaussianPredictiveMixture_def] at hdecomp
    change 0 < Var[fun y ↦ y; predictiveMixture (isProbDist_prod_mul hξ hω) κ₂]; rw [hdecomp]
    have h1 : (∑ k : Fin 2 × Fin 3, (ξ k.1 * ω k.1 k.2) * ((1 : ℝ≥0) : ℝ)) = 1 := by
      rw [NNReal.coe_one]; simp only [mul_one]; exact (isProbDist_prod_mul hξ hω).sum_eq_one
    have h2 : 0 ≤ ∑ k : Fin 2 × Fin 3, (ξ k.1 * ω k.1 k.2) *
        (μ₂ k - ∑ u : Fin 2 × Fin 3, (ξ u.1 * ω u.1 u.2) * μ₂ u) ^ 2 :=
      Finset.sum_nonneg fun k _ ↦ mul_nonneg ((isProbDist_prod_mul hξ hω).nonneg k) (sq_nonneg _)
    linarith
  · let P₁ := Measure.pi fun i : Fin 2 ↦ multivariateGaussian 0 (witnessScenCov i)
    let P := P₁.prod (multivariateGaussian 0 (equicorrelatedCov (Fin 2)))
    have hfst : MeasurePreserving Prod.fst P P₁ := measurePreserving_fst
    have hU_indep : iIndepFun (fun i ω₀ ↦ ω₀.1 i) P := by
      rw [iIndepFun_iff_map_fun_eq_pi_map fun _ ↦ by fun_prop,
        show P.map (fun ω₀ i ↦ ω₀.1 i) = P₁ from hfst.map_eq]
      exact congrArg Measure.pi (funext fun i ↦ (((measurePreserving_eval
        (fun i : Fin 2 ↦ multivariateGaussian 0 (witnessScenCov i)) i).comp hfst).map_eq).symm)
    have hUY_indep : IndepFun (fun ω₀ i ↦ ω₀.1 i) Prod.snd P := by
      refine (indepFun_iff_map_prod_eq_prod_map_map (by fun_prop) (by fun_prop)).mpr ?_
      change P.map id = _; rw [Measure.map_id, hfst.map_eq, measurePreserving_snd.map_eq]
    exact hasLaw_twoLevel_cochran_indep ξ ω hU_indep hUY_indep
      (fun i ↦ ⟨by fun_prop, ((measurePreserving_eval _ i).comp hfst).map_eq⟩)
      ⟨by fun_prop, measurePreserving_snd.map_eq⟩
end IntendedDomainWitness
end
end Papers.arxiv_2209_00636
