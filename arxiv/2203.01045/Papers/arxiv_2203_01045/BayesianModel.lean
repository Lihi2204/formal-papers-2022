module

/- Source paper attribution (adapted work):
   Adapted from: Frederik H. Pedersen, Jakob S. Jørgensen, and Martin S. Andersen,
   "A Bayesian Approach to CT Reconstruction with Uncertain Geometry",
   arXiv:2203.01045 (v1), https://arxiv.org/abs/2203.01045.
   Copyright (c) 2022 Frederik H. Pedersen, Jakob S. Jørgensen, and Martin S. Andersen,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (CC BY 4.0 Section 5). Modifications: AI-generated Lean 4 formalization adapted
   from the preprint; no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2203_01045.JointPosterior

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Hierarchical Bayesian CT Reconstruction: Full Conditionals, MAP Equivalence, and Errata

Formalization of the full conditional distributions, Section 5.1 MAP equivalence with Tikhonov
regularization,
Section 5.2 noise-precision monotonicity, and concrete counterexample witnesses for the
nonnegative-prior hyperparameter display from Pedersen, Jørgensen, and Andersen
(`arXiv:2203.01045v1`).

## Main declarations

- **Full conditionals, MAP equivalence & comparative statics**:
  `ProbabilityTheory.BayesianCT.lambdaCondShape`, `ProbabilityTheory.BayesianCT.lambdaCondRate`,
  `ProbabilityTheory.BayesianCT.lambdaCondMeasure`,
  `ProbabilityTheory.BayesianCT.normalizedDensityMeasure_posteriorKernel_lambda`,
  `ProbabilityTheory.BayesianCT.integral_id_lambdaCondMeasure`,
  `ProbabilityTheory.BayesianCT.integral_id_lambdaCondMeasure_lt_of_norm_sq_lt`,
  `ProbabilityTheory.BayesianCT.deltaCondShape`, `ProbabilityTheory.BayesianCT.deltaCondRate`,
  `ProbabilityTheory.BayesianCT.deltaCondMeasure`,
  `ProbabilityTheory.BayesianCT.normalizedDensityMeasure_posteriorKernel_delta`,
  `ProbabilityTheory.BayesianCT.xCondPrecision`, `ProbabilityTheory.BayesianCT.xCondCov`,
  `ProbabilityTheory.BayesianCT.xCondMean`, `ProbabilityTheory.BayesianCT.xCondMeasure`,
  `ProbabilityTheory.BayesianCT.x_conditional_completion_of_square`,
  `ProbabilityTheory.BayesianCT.normalizedDensityMeasure_posteriorKernel_x`,
  `ProbabilityTheory.BayesianCT.supportCard`, `ProbabilityTheory.BayesianCT.deltaNonnegCondShape`,
  `ProbabilityTheory.BayesianCT.deltaNonnegCondMeasure`,
  `ProbabilityTheory.BayesianCT.integral_deltaNonnegKernel_zero_eq_ten_thousand`,
  `ProbabilityTheory.BayesianCT.deltaNonnegUnsquaredRate_ne_deltaCondRate`,
  `ProbabilityTheory.BayesianCT.gammaMeasure_deltaNonnegUnsquaredRate_ne_deltaNonnegCondMeasure`,
  `ProbabilityTheory.BayesianCT.corCondUnnormDensity`,
  `ProbabilityTheory.BayesianCT.corCondPartitionZ`, `ProbabilityTheory.BayesianCT.corCondPDF`,
  `ProbabilityTheory.BayesianCT.corCondMeasure`,
  `ProbabilityTheory.BayesianCT.normalizedDensityMeasure_posteriorKernel_cor`,
  `ProbabilityTheory.BayesianCT.isMaxOn_xCondPDF_iff_isMinOn_tikhonov`,
  `ProbabilityTheory.BayesianCT.isMaxOn_posteriorKernel_x_iff_isMinOn_tikhonov`.

## Source correspondence

- `main.tex` (`arXiv:2203.01045v1`):
  - Section 4.1,  (lines 138, 145) & Section 5.2 (line 265):
    `lambdaCondShape`, `lambdaCondRate`, `lambdaCondMeasure`,
    `normalizedDensityMeasure_posteriorKernel_lambda`, `integral_id_lambdaCondMeasure`,
    `integral_id_lambdaCondMeasure_lt_of_norm_sq_lt`.
  - Section 4.1,  (lines 139, 146): `deltaCondShape`, `deltaCondRate`,
    `deltaCondMeasure`, `normalizedDensityMeasure_posteriorKernel_delta`.
  - Section 4.1,  (lines 150–157): `xCondPrecision`, `xCondCov`,
    `xCondMean`, `xCondMeasure`, `x_conditional_completion_of_square`,
    `normalizedDensityMeasure_posteriorKernel_x`.
  - Section 4.1,  (lines 171–176): `supportCard`, `deltaNonnegCondShape`,
    `deltaNonnegCondMeasure`, `deltaNonnegCondMeasure_eq_deltaCondMeasure`,
    `integral_deltaNonnegKernel_zero_eq_ten_thousand`, `deltaNonnegUnsquaredRate_ne_deltaCondRate`,
    `gammaMeasure_deltaNonnegUnsquaredRate_ne_deltaNonnegCondMeasure`.
  - Section 4.1,  (lines 179–183): `corCondUnnormDensity`,
    `corCondPartitionZ`, `corCondPDF`, `corCondMeasure`,
    `normalizedDensityMeasure_posteriorKernel_cor`.
  - Section 5.1 (line 262): `isMaxOn_xCondPDF_iff_isMinOn_tikhonov`,
    `isMaxOn_posteriorKernel_x_iff_isMinOn_tikhonov`.

## Formalization Notes

- Section 4.1, display  (`arXiv:2203.01045v1`, lines 171–176) writes `=`
  instead of `\propto` (the unnormalized kernel integrates to `10000 ≠ 1` under Section 5.1
  parameters at `x = 0`), writes the unsquared norm `‖x‖_{Σ_x⁻¹}` instead of `‖x‖²_{Σ_x⁻¹}`
  (already discrepant at the interior point `x = (2)` in `ℝ¹`), and writes `β_x` in place of
  `β_δ` (Section 5.1 uses `α_δ = 1`, `β_δ = 10⁻⁴`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal RealInnerProductSpace Matrix

namespace ProbabilityTheory.BayesianCT

private lemma toEuclideanLin_one_apply' {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin x = x := by
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_one]; rfl

section ConditionalDistributions

/-! #### 3a. Noise Precision Conditional  & Section 5.2 -/

/-- Shape parameter `m / 2 + α_λ` of the Gamma conditional posterior for `λ`. -/
def lambdaCondShape (m : ℕ) (α_lam : ℝ) : ℝ := (m : ℝ) / 2 + α_lam

/-- Definitional unfolding of `ProbabilityTheory.BayesianCT.lambdaCondShape`. -/
theorem lambdaCondShape_def (m : ℕ) :
    lambdaCondShape m = fun α_lam ↦ (m : ℝ) / 2 + α_lam := rfl

/-- Evaluation form of `ProbabilityTheory.BayesianCT.lambdaCondShape`. -/
@[simp, grind =]
theorem lambdaCondShape_apply (m : ℕ) (α_lam : ℝ) :
    lambdaCondShape m α_lam = (m : ℝ) / 2 + α_lam := rfl

/-- Positivity of `lambdaCondShape m α_λ` for `0 < α_λ`. -/
theorem lambdaCondShape_pos (m : ℕ) {α_lam : ℝ} (hα : 0 < α_lam) :
    0 < lambdaCondShape m α_lam := by rw [lambdaCondShape_apply]; positivity

/-- Rate parameter `(1 / 2) ‖A_c x - b‖² + β_λ` of the Gamma conditional posterior for `λ`. -/
def lambdaCondRate {m n : ℕ} (A : ℝ → Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) (c β_lam : ℝ) : ℝ :=
  (1 / 2) * ‖(A c).toEuclideanLin x - b‖ ^ 2 + β_lam

/-- Definitional unfolding of `ProbabilityTheory.BayesianCT.lambdaCondRate`. -/
theorem lambdaCondRate_def {m n : ℕ} (A : ℝ → Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) (c : ℝ) :
    lambdaCondRate A b x c = fun β_lam ↦ (1 / 2) * ‖(A c).toEuclideanLin x - b‖ ^ 2 + β_lam := rfl

/-- Evaluation form of `ProbabilityTheory.BayesianCT.lambdaCondRate`. -/
@[simp, grind =]
theorem lambdaCondRate_apply {m n : ℕ} (A : ℝ → Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) (c β_lam : ℝ) :
    lambdaCondRate A b x c β_lam = (1 / 2) * ‖(A c).toEuclideanLin x - b‖ ^ 2 + β_lam := rfl

/-- Positivity of `lambdaCondRate` for `0 < β_λ`. -/
theorem lambdaCondRate_pos {m n : ℕ} (A : ℝ → Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) (c : ℝ)
    {β_lam : ℝ} (hβ : 0 < β_lam) : 0 < lambdaCondRate A b x c β_lam := by
  rw [lambdaCondRate_apply]; positivity

/-- Conditional posterior distribution of `λ | x, b, c`. -/
def lambdaCondMeasure {m n : ℕ} (A : ℝ → Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n))
    (c α_lam β_lam : ℝ) : Measure ℝ :=
  gammaMeasure (lambdaCondShape m α_lam) (lambdaCondRate A b x c β_lam)

/-- Definitional unfolding of `ProbabilityTheory.BayesianCT.lambdaCondMeasure`. -/
theorem lambdaCondMeasure_def {m n : ℕ} (A : ℝ → Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) (c α_lam β_lam : ℝ) :
    lambdaCondMeasure A b x c α_lam β_lam =
      gammaMeasure (lambdaCondShape m α_lam) (lambdaCondRate A b x c β_lam) := rfl

/-- `lambdaCondMeasure` is a probability measure whenever `0 < α_λ` and `0 < β_λ`. -/
theorem isProbabilityMeasure_lambdaCondMeasure {m n : ℕ} (A : ℝ → Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) (c : ℝ)
    {α_lam β_lam : ℝ} (hα : 0 < α_lam) (hβ : 0 < β_lam) :
    IsProbabilityMeasure (lambdaCondMeasure A b x c α_lam β_lam) :=
  isProbabilityMeasure_gammaMeasure (lambdaCondShape_pos m hα) (lambdaCondRate_pos A b x c hβ)

/-- Exact proportionality of the `λ`-slice of `posteriorKernel` to `gammaPDFReal`. -/
theorem posteriorKernel_lambda_eq_mul_gammaPDFReal {m n : ℕ}
    (A : ℝ → Matrix (Fin m) (Fin n) ℝ) (S_x : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (μ_c σ_c : ℝ) {α_lam β_lam : ℝ}
    (hα : 0 < α_lam) (hβ : 0 < β_lam) (α_δ β_δ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (c : ℝ) {δ : ℝ} (hδ : 0 < δ) {lam : ℝ} (hlam0 : lam ≠ 0) :
    posteriorKernel A S_x b μ_c σ_c α_lam β_lam α_δ β_δ (x, c, lam, δ) =
      (δ ^ ((n : ℝ) / 2 + α_δ - 1) *
        Real.exp (-δ * ((1 / 2) * weightedNormSq S_x x + β_δ) -
          (c - μ_c) ^ 2 / (2 * σ_c ^ 2)) *
        (Real.Gamma (lambdaCondShape m α_lam) /
          lambdaCondRate A b x c β_lam ^ lambdaCondShape m α_lam)) *
      gammaPDFReal (lambdaCondShape m α_lam) (lambdaCondRate A b x c β_lam) lam := by
  rcases hlam0.lt_or_gt with hlam | hlam
  · have hnot : ¬ (0 < lam ∧ 0 < δ) := fun h ↦ not_lt.mpr hlam.le h.1
    rw [posteriorKernel_of_not_pos A S_x b μ_c σ_c α_lam β_lam α_δ β_δ hnot,
      gammaPDFReal, ite_eq_right (not_le.mpr hlam), mul_zero]
  · rw [posteriorKernel_of_pos A S_x b μ_c σ_c α_lam β_lam α_δ β_δ hlam hδ,
      TauCeti.Probability.gammaPDFReal_of_nonneg hlam.le,
      lambdaCondShape_apply, lambdaCondRate_apply]
    have ha := lambdaCondShape_pos m hα
    have hr := lambdaCondRate_pos A b x c hβ
    have hexp : Real.exp (-lam * ((1 / 2) * ‖(A c).toEuclideanLin x - b‖ ^ 2 + β_lam) -
          δ * ((1 / 2) * weightedNormSq S_x x + β_δ) - (c - μ_c) ^ 2 / (2 * σ_c ^ 2)) =
        Real.exp (-δ * ((1 / 2) * weightedNormSq S_x x + β_δ) -
          (c - μ_c) ^ 2 / (2 * σ_c ^ 2)) *
        Real.exp (-(((1 / 2) * ‖(A c).toEuclideanLin x - b‖ ^ 2 + β_lam) * lam)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp]
    calc lam ^ ((m : ℝ) / 2 + α_lam - 1) * δ ^ ((n : ℝ) / 2 + α_δ - 1) *
          (Real.exp (-δ * ((1 / 2) * weightedNormSq S_x x + β_δ) -
            (c - μ_c) ^ 2 / (2 * σ_c ^ 2)) *
          Real.exp (-(((1 / 2) * ‖(A c).toEuclideanLin x - b‖ ^ 2 + β_lam) * lam)))
        = (δ ^ ((n : ℝ) / 2 + α_δ - 1) *
            Real.exp (-δ * ((1 / 2) * weightedNormSq S_x x + β_δ) -
              (c - μ_c) ^ 2 / (2 * σ_c ^ 2))) *
          (lam ^ ((m : ℝ) / 2 + α_lam - 1) *
            Real.exp (-(((1 / 2) * ‖(A c).toEuclideanLin x - b‖ ^ 2 + β_lam) * lam))) := by ring
      _ = _ := by
        have hG : Real.Gamma ((m : ℝ) / 2 + α_lam) ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
        have hrp : (((1 / 2) * ‖(A c).toEuclideanLin x - b‖ ^ 2 + β_lam) ^
            ((m : ℝ) / 2 + α_lam)) ≠ 0 := (Real.rpow_pos_of_pos hr _).ne'
        field_simp

/-- Normalizing the `λ`-slice of `posteriorKernel` recovers `lambdaCondMeasure`. -/
theorem normalizedDensityMeasure_posteriorKernel_lambda {m n : ℕ}
    (A : ℝ → Matrix (Fin m) (Fin n) ℝ) (S_x : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (μ_c σ_c : ℝ) {α_lam β_lam : ℝ}
    (hα : 0 < α_lam) (hβ : 0 < β_lam) (α_δ β_δ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (c : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    normalizedDensityMeasure volume (fun lam ↦ ENNReal.ofReal
      (posteriorKernel A S_x b μ_c σ_c α_lam β_lam α_δ β_δ (x, c, lam, δ))) =
      lambdaCondMeasure A b x c α_lam β_lam := by
  have ha := lambdaCondShape_pos m hα
  have hr := lambdaCondRate_pos A b x c hβ
  have hG : 0 < Real.Gamma (lambdaCondShape m α_lam) := Real.Gamma_pos_of_pos ha
  have hrp : 0 < lambdaCondRate A b x c β_lam ^ lambdaCondShape m α_lam :=
    Real.rpow_pos_of_pos hr _
  set C_lam : ℝ := δ ^ ((n : ℝ) / 2 + α_δ - 1) *
    Real.exp (-δ * ((1 / 2) * weightedNormSq S_x x + β_δ) - (c - μ_c) ^ 2 / (2 * σ_c ^ 2)) *
    (Real.Gamma (lambdaCondShape m α_lam) /
      lambdaCondRate A b x c β_lam ^ lambdaCondShape m α_lam)
  have hC : 0 < C_lam := by positivity
  have hae : (fun lam ↦
        posteriorKernel A S_x b μ_c σ_c α_lam β_lam α_δ β_δ (x, c, lam, δ)) =ᵐ[volume]
      fun lam ↦ C_lam *
        gammaPDFReal (lambdaCondShape m α_lam) (lambdaCondRate A b x c β_lam) lam := by
    filter_upwards [Measure.ae_ne volume (0 : ℝ)] with lam hlam0
    exact posteriorKernel_lambda_eq_mul_gammaPDFReal
      A S_x b μ_c σ_c hα hβ α_δ β_δ x c hδ hlam0
  rw [lambdaCondMeasure_def, gammaMeasure]
  exact normalizedDensityMeasure_ofReal_eq_withDensity hC
    (measurable_gammaPDFReal _ _) (lintegral_gammaPDF_eq_one ha hr) hae

/-- Conditional posterior expectation of the noise precision `λ`. -/
theorem integral_id_lambdaCondMeasure {m n : ℕ} (A : ℝ → Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) (c : ℝ)
    {α_lam β_lam : ℝ} (hα : 0 < α_lam) (hβ : 0 < β_lam) :
    ∫ lam, lam ∂(lambdaCondMeasure A b x c α_lam β_lam) =
      lambdaCondShape m α_lam / lambdaCondRate A b x c β_lam :=
  TauCeti.Probability.integral_id_gammaMeasure
    (lambdaCondShape_pos m hα) (lambdaCondRate_pos A b x c hβ)

/-- Comparative statics of the conditional noise precision: a strictly larger squared data misfit
yields a strictly smaller conditional posterior mean for `λ`. -/
theorem integral_id_lambdaCondMeasure_lt_of_norm_sq_lt {m n : ℕ}
    (A : ℝ → Matrix (Fin m) (Fin n) ℝ) (b₁ b₂ : EuclideanSpace ℝ (Fin m))
    (x₁ x₂ : EuclideanSpace ℝ (Fin n)) (c₁ c₂ : ℝ) {α_lam β_lam : ℝ}
    (hα : 0 < α_lam) (hβ : 0 < β_lam)
    (hlt : ‖(A c₁).toEuclideanLin x₁ - b₁‖ ^ 2 < ‖(A c₂).toEuclideanLin x₂ - b₂‖ ^ 2) :
    ∫ lam, lam ∂(lambdaCondMeasure A b₂ x₂ c₂ α_lam β_lam) <
      ∫ lam, lam ∂(lambdaCondMeasure A b₁ x₁ c₁ α_lam β_lam) := by
  rw [integral_id_lambdaCondMeasure A b₁ x₁ c₁ hα hβ,
    integral_id_lambdaCondMeasure A b₂ x₂ c₂ hα hβ]
  have ha := lambdaCondShape_pos m hα
  have hr₁ := lambdaCondRate_pos A b₁ x₁ c₁ hβ
  have hr_lt : lambdaCondRate A b₁ x₁ c₁ β_lam < lambdaCondRate A b₂ x₂ c₂ β_lam := by
    simp only [lambdaCondRate_apply]; linarith
  exact div_lt_div_of_pos_left ha hr₁ hr_lt

/-! #### 3b. Prior Precision Conditional  -/

/-- Shape parameter `n / 2 + α_δ` of the Gamma conditional posterior for `δ`. -/
def deltaCondShape (n : ℕ) (α_δ : ℝ) : ℝ := (n : ℝ) / 2 + α_δ

/-- Definitional unfolding of `ProbabilityTheory.BayesianCT.deltaCondShape`. -/
theorem deltaCondShape_def (n : ℕ) : deltaCondShape n = fun α_δ ↦ (n : ℝ) / 2 + α_δ := rfl

/-- Evaluation form of `ProbabilityTheory.BayesianCT.deltaCondShape`. -/
@[simp, grind =]
theorem deltaCondShape_apply (n : ℕ) (α_δ : ℝ) : deltaCondShape n α_δ = (n : ℝ) / 2 + α_δ := rfl

/-- Positivity of `deltaCondShape n α_δ` for `0 < α_δ`. -/
theorem deltaCondShape_pos (n : ℕ) {α_δ : ℝ} (hα : 0 < α_δ) : 0 < deltaCondShape n α_δ := by
  rw [deltaCondShape_apply]; positivity

/-- Rate parameter `(1 / 2) ‖x‖²_{S_x⁻¹} + β_δ` of the Gamma conditional posterior for `δ`. -/
def deltaCondRate {n : ℕ} (S_x : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (β_δ : ℝ) : ℝ :=
  (1 / 2) * weightedNormSq S_x x + β_δ

/-- Definitional unfolding of `ProbabilityTheory.BayesianCT.deltaCondRate`. -/
theorem deltaCondRate_def {n : ℕ} (S_x : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    deltaCondRate S_x x = fun β_δ ↦ (1 / 2) * weightedNormSq S_x x + β_δ := rfl

/-- Evaluation form of `ProbabilityTheory.BayesianCT.deltaCondRate`. -/
@[simp, grind =]
theorem deltaCondRate_apply {n : ℕ} (S_x : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (β_δ : ℝ) :
    deltaCondRate S_x x β_δ = (1 / 2) * weightedNormSq S_x x + β_δ := rfl

/-- Positivity of `deltaCondRate` for positive-definite `S_x` and `0 < β_δ`. -/
theorem deltaCondRate_pos {n : ℕ} {S_x : Matrix (Fin n) (Fin n) ℝ} (hS : S_x.PosDef)
    (x : EuclideanSpace ℝ (Fin n)) {β_δ : ℝ} (hβ : 0 < β_δ) : 0 < deltaCondRate S_x x β_δ := by
  have hw := weightedNormSq_nonneg hS x
  rw [deltaCondRate_apply]; positivity

/-- Conditional posterior distribution of `δ | x, b`. -/
def deltaCondMeasure {n : ℕ} (S_x : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (α_δ β_δ : ℝ) : Measure ℝ :=
  gammaMeasure (deltaCondShape n α_δ) (deltaCondRate S_x x β_δ)

/-- Definitional unfolding of `ProbabilityTheory.BayesianCT.deltaCondMeasure`. -/
theorem deltaCondMeasure_def {n : ℕ} (S_x : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (α_δ β_δ : ℝ) :
    deltaCondMeasure S_x x α_δ β_δ =
      gammaMeasure (deltaCondShape n α_δ) (deltaCondRate S_x x β_δ) := rfl

/-- `deltaCondMeasure` is a probability measure for `S_x.PosDef`, `0 < α_δ`, and `0 < β_δ`. -/
theorem isProbabilityMeasure_deltaCondMeasure {n : ℕ} {S_x : Matrix (Fin n) (Fin n) ℝ}
    (hS : S_x.PosDef) (x : EuclideanSpace ℝ (Fin n)) {α_δ β_δ : ℝ}
    (hα : 0 < α_δ) (hβ : 0 < β_δ) :
    IsProbabilityMeasure (deltaCondMeasure S_x x α_δ β_δ) :=
  isProbabilityMeasure_gammaMeasure (deltaCondShape_pos n hα) (deltaCondRate_pos hS x hβ)

/-- Exact proportionality of the `δ`-slice of `posteriorKernel` to `gammaPDFReal`. -/
theorem posteriorKernel_delta_eq_mul_gammaPDFReal {m n : ℕ}
    (A : ℝ → Matrix (Fin m) (Fin n) ℝ) {S_x : Matrix (Fin n) (Fin n) ℝ} (hS : S_x.PosDef)
    (b : EuclideanSpace ℝ (Fin m)) (μ_c σ_c α_lam β_lam : ℝ) {α_δ β_δ : ℝ}
    (hα : 0 < α_δ) (hβ : 0 < β_δ) (x : EuclideanSpace ℝ (Fin n)) (c : ℝ)
    {lam : ℝ} (hlam : 0 < lam) {δ : ℝ} (hδ0 : δ ≠ 0) :
    posteriorKernel A S_x b μ_c σ_c α_lam β_lam α_δ β_δ (x, c, lam, δ) =
      (lam ^ ((m : ℝ) / 2 + α_lam - 1) *
        Real.exp (-lam * ((1 / 2) * ‖(A c).toEuclideanLin x - b‖ ^ 2 + β_lam) -
          (c - μ_c) ^ 2 / (2 * σ_c ^ 2)) *
        (Real.Gamma (deltaCondShape n α_δ) /
          deltaCondRate S_x x β_δ ^ deltaCondShape n α_δ)) *
      gammaPDFReal (deltaCondShape n α_δ) (deltaCondRate S_x x β_δ) δ := by
  rcases hδ0.lt_or_gt with hδ | hδ
  · have hnot : ¬ (0 < lam ∧ 0 < δ) := fun h ↦ not_lt.mpr hδ.le h.2
    rw [posteriorKernel_of_not_pos A S_x b μ_c σ_c α_lam β_lam α_δ β_δ hnot,
      gammaPDFReal, ite_eq_right (not_le.mpr hδ), mul_zero]
  · rw [posteriorKernel_of_pos A S_x b μ_c σ_c α_lam β_lam α_δ β_δ hlam hδ,
      TauCeti.Probability.gammaPDFReal_of_nonneg hδ.le, deltaCondShape_apply, deltaCondRate_apply]
    have ha := deltaCondShape_pos n hα
    have hr := deltaCondRate_pos hS x hβ
    have hG : Real.Gamma ((n : ℝ) / 2 + α_δ) ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
    have hrp : (((1 / 2) * weightedNormSq S_x x + β_δ) ^ ((n : ℝ) / 2 + α_δ)) ≠ 0 :=
      (Real.rpow_pos_of_pos hr _).ne'
    have hexp : Real.exp (-lam * ((1 / 2) * ‖(A c).toEuclideanLin x - b‖ ^ 2 + β_lam) -
          δ * ((1 / 2) * weightedNormSq S_x x + β_δ) - (c - μ_c) ^ 2 / (2 * σ_c ^ 2)) =
        Real.exp (-lam * ((1 / 2) * ‖(A c).toEuclideanLin x - b‖ ^ 2 + β_lam) -
          (c - μ_c) ^ 2 / (2 * σ_c ^ 2)) *
        Real.exp (-(((1 / 2) * weightedNormSq S_x x + β_δ) * δ)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hcan : (Real.Gamma ((n : ℝ) / 2 + α_δ) /
        ((1 / 2) * weightedNormSq S_x x + β_δ) ^ ((n : ℝ) / 2 + α_δ)) *
        (((1 / 2) * weightedNormSq S_x x + β_δ) ^ ((n : ℝ) / 2 + α_δ) /
          Real.Gamma ((n : ℝ) / 2 + α_δ)) = 1 := by
      rw [div_mul_div_comm, mul_comm (Real.Gamma ((n : ℝ) / 2 + α_δ)),
        div_self (mul_ne_zero hrp hG)]
    rw [hexp]
    calc lam ^ ((m : ℝ) / 2 + α_lam - 1) * δ ^ ((n : ℝ) / 2 + α_δ - 1) *
          (Real.exp (-lam * ((1 / 2) * ‖(A c).toEuclideanLin x - b‖ ^ 2 + β_lam) -
            (c - μ_c) ^ 2 / (2 * σ_c ^ 2)) *
          Real.exp (-(((1 / 2) * weightedNormSq S_x x + β_δ) * δ)))
        = (lam ^ ((m : ℝ) / 2 + α_lam - 1) *
            Real.exp (-lam * ((1 / 2) * ‖(A c).toEuclideanLin x - b‖ ^ 2 + β_lam) -
              (c - μ_c) ^ 2 / (2 * σ_c ^ 2))) * 1 *
          (δ ^ ((n : ℝ) / 2 + α_δ - 1) *
            Real.exp (-(((1 / 2) * weightedNormSq S_x x + β_δ) * δ))) := by ring
      _ = (lam ^ ((m : ℝ) / 2 + α_lam - 1) *
            Real.exp (-lam * ((1 / 2) * ‖(A c).toEuclideanLin x - b‖ ^ 2 + β_lam) -
              (c - μ_c) ^ 2 / (2 * σ_c ^ 2))) *
            ((Real.Gamma ((n : ℝ) / 2 + α_δ) /
              ((1 / 2) * weightedNormSq S_x x + β_δ) ^ ((n : ℝ) / 2 + α_δ)) *
              (((1 / 2) * weightedNormSq S_x x + β_δ) ^ ((n : ℝ) / 2 + α_δ) /
                Real.Gamma ((n : ℝ) / 2 + α_δ))) *
            (δ ^ ((n : ℝ) / 2 + α_δ - 1) *
              Real.exp (-(((1 / 2) * weightedNormSq S_x x + β_δ) * δ))) := by rw [hcan]
      _ = _ := by ring

/-- Normalizing the `δ`-slice of `posteriorKernel` recovers `deltaCondMeasure`. -/
theorem normalizedDensityMeasure_posteriorKernel_delta {m n : ℕ}
    (A : ℝ → Matrix (Fin m) (Fin n) ℝ) {S_x : Matrix (Fin n) (Fin n) ℝ} (hS : S_x.PosDef)
    (b : EuclideanSpace ℝ (Fin m)) (μ_c σ_c α_lam β_lam : ℝ) {α_δ β_δ : ℝ}
    (hα : 0 < α_δ) (hβ : 0 < β_δ) (x : EuclideanSpace ℝ (Fin n)) (c : ℝ)
    {lam : ℝ} (hlam : 0 < lam) :
    normalizedDensityMeasure volume (fun δ ↦ ENNReal.ofReal
      (posteriorKernel A S_x b μ_c σ_c α_lam β_lam α_δ β_δ (x, c, lam, δ))) =
      deltaCondMeasure S_x x α_δ β_δ := by
  have ha := deltaCondShape_pos n hα
  have hr := deltaCondRate_pos hS x hβ
  have hG : 0 < Real.Gamma (deltaCondShape n α_δ) := Real.Gamma_pos_of_pos ha
  have hrp : 0 < deltaCondRate S_x x β_δ ^ deltaCondShape n α_δ := Real.rpow_pos_of_pos hr _
  set C_δ : ℝ := lam ^ ((m : ℝ) / 2 + α_lam - 1) *
    Real.exp (-lam * ((1 / 2) * ‖(A c).toEuclideanLin x - b‖ ^ 2 + β_lam) -
      (c - μ_c) ^ 2 / (2 * σ_c ^ 2)) *
    (Real.Gamma (deltaCondShape n α_δ) / deltaCondRate S_x x β_δ ^ deltaCondShape n α_δ)
  have hC : 0 < C_δ := by positivity
  have hae : (fun δ ↦
        posteriorKernel A S_x b μ_c σ_c α_lam β_lam α_δ β_δ (x, c, lam, δ)) =ᵐ[volume]
      fun δ ↦ C_δ * gammaPDFReal (deltaCondShape n α_δ) (deltaCondRate S_x x β_δ) δ := by
    filter_upwards [Measure.ae_ne volume (0 : ℝ)] with δ hδ0
    exact posteriorKernel_delta_eq_mul_gammaPDFReal
      A hS b μ_c σ_c α_lam β_lam hα hβ x c hlam hδ0
  rw [deltaCondMeasure_def, gammaMeasure]
  exact normalizedDensityMeasure_ofReal_eq_withDensity hC
    (measurable_gammaPDFReal _ _) (lintegral_gammaPDF_eq_one ha hr) hae

/-! #### 3c. Reconstruction Conditional  -/

/-- Precision matrix `λ A_cᵀ A_c + δ S_x⁻¹` of the Gaussian conditional posterior for `x`. -/
def xCondPrecision {m n : ℕ} (A : ℝ → Matrix (Fin m) (Fin n) ℝ)
    (S_x : Matrix (Fin n) (Fin n) ℝ) (c lam δ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  lam • ((A c)ᵀ * A c) + δ • S_x⁻¹

/-- Definitional unfolding of `ProbabilityTheory.BayesianCT.xCondPrecision`. -/
theorem xCondPrecision_def {m n : ℕ} (A : ℝ → Matrix (Fin m) (Fin n) ℝ)
    (S_x : Matrix (Fin n) (Fin n) ℝ) (c lam : ℝ) :
    xCondPrecision A S_x c lam = fun δ ↦ lam • ((A c)ᵀ * A c) + δ • S_x⁻¹ := rfl

/-- Evaluation form of `ProbabilityTheory.BayesianCT.xCondPrecision`. -/
@[simp, grind =]
theorem xCondPrecision_apply {m n : ℕ} (A : ℝ → Matrix (Fin m) (Fin n) ℝ)
    (S_x : Matrix (Fin n) (Fin n) ℝ) (c lam δ : ℝ) :
    xCondPrecision A S_x c lam δ = lam • ((A c)ᵀ * A c) + δ • S_x⁻¹ := rfl

/-- Unconditional positive definiteness of `xCondPrecision` for `0 < λ`, `0 < δ`, `S_x.PosDef`. -/
theorem posDef_xCondPrecision {m n : ℕ} (A : ℝ → Matrix (Fin m) (Fin n) ℝ)
    {S_x : Matrix (Fin n) (Fin n) ℝ} (hS : S_x.PosDef) (c : ℝ)
    {lam δ : ℝ} (hlam : 0 < lam) (hδ : 0 < δ) :
    (xCondPrecision A S_x c lam δ).PosDef := by
  have hgram : ((A c)ᵀ * A c).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self (A c)
  have hlam_gram : (lam • ((A c)ᵀ * A c)).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v ↦ ?_
    · rw [Matrix.isHermitian_iff_isSymm]
      exact (Matrix.isHermitian_iff_isSymm.mp hgram.isHermitian).smul lam
    · simp only [star_trivial, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      exact mul_nonneg hlam.le (by simpa [star_trivial] using hgram.dotProduct_mulVec_nonneg v)
  rw [xCondPrecision_apply]
  exact (hS.inv.smul hδ).posSemidef_add hlam_gram

/-- Covariance matrix `(λ A_cᵀ A_c + δ S_x⁻¹)⁻¹` of the conditional posterior for `x`. -/
def xCondCov {m n : ℕ} (A : ℝ → Matrix (Fin m) (Fin n) ℝ)
    (S_x : Matrix (Fin n) (Fin n) ℝ) (c lam δ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (xCondPrecision A S_x c lam δ)⁻¹

/-- Definitional unfolding of `ProbabilityTheory.BayesianCT.xCondCov`. -/
theorem xCondCov_def {m n : ℕ} (A : ℝ → Matrix (Fin m) (Fin n) ℝ)
    (S_x : Matrix (Fin n) (Fin n) ℝ) (c lam δ : ℝ) :
    xCondCov A S_x c lam δ = (xCondPrecision A S_x c lam δ)⁻¹ := rfl

/-- Positive definiteness of `xCondCov` for `0 < λ`, `0 < δ`, and positive-definite `S_x`. -/
theorem posDef_xCondCov {m n : ℕ} (A : ℝ → Matrix (Fin m) (Fin n) ℝ)
    {S_x : Matrix (Fin n) (Fin n) ℝ} (hS : S_x.PosDef) (c : ℝ)
    {lam δ : ℝ} (hlam : 0 < lam) (hδ : 0 < δ) :
    (xCondCov A S_x c lam δ).PosDef :=
  (posDef_xCondPrecision A hS c hlam hδ).inv

/-- Inversion identity `(xCondCov A S_x c lam δ)⁻¹ = xCondPrecision A S_x c lam δ`. -/
theorem xCondCov_inv {m n : ℕ} (A : ℝ → Matrix (Fin m) (Fin n) ℝ)
    {S_x : Matrix (Fin n) (Fin n) ℝ} (hS : S_x.PosDef) (c : ℝ)
    {lam δ : ℝ} (hlam : 0 < lam) (hδ : 0 < δ) :
    (xCondCov A S_x c lam δ)⁻¹ = xCondPrecision A S_x c lam δ := by
  have hP := posDef_xCondPrecision A hS c hlam hδ
  exact Matrix.inv_eq_right_inv
    (Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hP.det_pos.ne'))

/-- Conditional posterior mean `(λ A_cᵀ A_c + δ S_x⁻¹)⁻¹ (λ A_cᵀ b)` of `x`. -/
def xCondMean {m n : ℕ} (A : ℝ → Matrix (Fin m) (Fin n) ℝ)
    (S_x : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (c lam δ : ℝ) : EuclideanSpace ℝ (Fin n) :=
  (xCondCov A S_x c lam δ).toEuclideanLin (lam • (A c)ᵀ.toEuclideanLin b)

/-- Definitional unfolding of `ProbabilityTheory.BayesianCT.xCondMean`. -/
theorem xCondMean_def {m n : ℕ} (A : ℝ → Matrix (Fin m) (Fin n) ℝ)
    (S_x : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (c lam δ : ℝ) :
    xCondMean A S_x b c lam δ =
      (xCondCov A S_x c lam δ).toEuclideanLin (lam • (A c)ᵀ.toEuclideanLin b) := rfl

/-- Evaluation form of `ProbabilityTheory.BayesianCT.xCondMean`. -/
@[simp, grind =]
theorem xCondMean_apply {m n : ℕ} (A : ℝ → Matrix (Fin m) (Fin n) ℝ)
    (S_x : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (c lam δ : ℝ) :
    xCondMean A S_x b c lam δ =
      (xCondCov A S_x c lam δ).toEuclideanLin (lam • (A c)ᵀ.toEuclideanLin b) := rfl

/-- Multivariate Gaussian conditional posterior distribution of `x | λ, δ, b, c`. -/
def xCondMeasure {m n : ℕ} (A : ℝ → Matrix (Fin m) (Fin n) ℝ)
    (S_x : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (c lam δ : ℝ) : Measure (EuclideanSpace ℝ (Fin n)) :=
  multivariateGaussian (xCondMean A S_x b c lam δ) (xCondCov A S_x c lam δ)

/-- Definitional unfolding of `ProbabilityTheory.BayesianCT.xCondMeasure`. -/
theorem xCondMeasure_def {m n : ℕ} (A : ℝ → Matrix (Fin m) (Fin n) ℝ)
    (S_x : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (c lam δ : ℝ) :
    xCondMeasure A S_x b c lam δ =
      multivariateGaussian (xCondMean A S_x b c lam δ) (xCondCov A S_x c lam δ) := rfl

/-- `xCondMeasure` is unconditionally a probability measure. -/
theorem isProbabilityMeasure_xCondMeasure {m n : ℕ} (A : ℝ → Matrix (Fin m) (Fin n) ℝ)
    (S_x : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (c lam δ : ℝ) :
    IsProbabilityMeasure (xCondMeasure A S_x b c lam δ) := by
  rw [xCondMeasure_def]; infer_instance

/-- Exact completion of the square for the conditional posterior quadratic form in `x`. -/
theorem x_conditional_completion_of_square {m n : ℕ} (A : ℝ → Matrix (Fin m) (Fin n) ℝ)
    {S_x : Matrix (Fin n) (Fin n) ℝ} (hS : S_x.PosDef) (b : EuclideanSpace ℝ (Fin m))
    (c : ℝ) {lam δ : ℝ} (hlam : 0 < lam) (hδ : 0 < δ) (x : EuclideanSpace ℝ (Fin n)) :
    lam * ‖(A c).toEuclideanLin x - b‖ ^ 2 + δ * weightedNormSq S_x x =
      ⟪x - xCondMean A S_x b c lam δ,
        (xCondCov A S_x c lam δ)⁻¹.toEuclideanLin (x - xCondMean A S_x b c lam δ)⟫ +
      (lam * ‖b‖ ^ 2 -
        ⟪xCondMean A S_x b c lam δ,
          (xCondPrecision A S_x c lam δ).toEuclideanLin (xCondMean A S_x b c lam δ)⟫) := by
  set P := xCondPrecision A S_x c lam δ
  set μ := xCondMean A S_x b c lam δ
  have hP := posDef_xCondPrecision A hS c hlam hδ
  have hCinv : (xCondCov A S_x c lam δ)⁻¹ = P := xCondCov_inv A hS c hlam hδ
  have hPPinv : P * P⁻¹ = 1 := P.mul_nonsing_inv (isUnit_iff_ne_zero.mpr hP.det_pos.ne')
  have hPμ : P.toEuclideanLin μ = lam • (A c)ᵀ.toEuclideanLin b := by
    change (Matrix.toLpLin 2 2 P) ((Matrix.toLpLin 2 2 P⁻¹) (lam • (A c)ᵀ.toEuclideanLin b)) = _
    rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, hPPinv, Matrix.toLpLin_one,
      LinearMap.id_apply]
  have hPsym : ∀ u v : EuclideanSpace ℝ (Fin n),
      ⟪u, P.toEuclideanLin v⟫ = ⟪P.toEuclideanLin u, v⟫ := fun u v ↦ by
    have hPconj : Pᴴ = P := hP.isHermitian.eq
    rw [← LinearMap.adjoint_inner_left, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hPconj]
  have hgram : ‖(A c).toEuclideanLin x‖ ^ 2 = ⟪x, ((A c)ᵀ * A c).toEuclideanLin x⟫ := by
    rw [← real_inner_self_eq_norm_sq, ← Matrix.conjTranspose_eq_transpose_of_trivial (A c)]
    simpa [Matrix.mul_one, toEuclideanLin_one_apply'] using
      Matrix.inner_toEuclideanLin_toEuclideanLin (A c) 1 x
  have hcross : ⟪(A c).toEuclideanLin x, b⟫ = ⟪x, (A c)ᵀ.toEuclideanLin b⟫ := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial (A c),
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]
  have hPquad : ⟪x, P.toEuclideanLin x⟫ =
      lam * ⟪x, ((A c)ᵀ * A c).toEuclideanLin x⟫ + δ * weightedNormSq S_x x := by
    simp only [P, xCondPrecision_apply, map_add, map_smul, LinearMap.add_apply,
      LinearMap.smul_apply, inner_add_right, inner_smul_right, weightedNormSq_def]
  have hL : lam * ‖(A c).toEuclideanLin x - b‖ ^ 2 + δ * weightedNormSq S_x x =
      ⟪x, P.toEuclideanLin x⟫ - 2 * ⟪x, lam • (A c)ᵀ.toEuclideanLin b⟫ + lam * ‖b‖ ^ 2 := by
    rw [norm_sub_sq_real, hgram, hcross]
    simp only [inner_smul_right]
    rw [hPquad]; ring
  have hR : ⟪x - μ, (xCondCov A S_x c lam δ)⁻¹.toEuclideanLin (x - μ)⟫ +
        (lam * ‖b‖ ^ 2 - ⟪μ, P.toEuclideanLin μ⟫) =
      ⟪x, P.toEuclideanLin x⟫ - 2 * ⟪x, lam • (A c)ᵀ.toEuclideanLin b⟫ + lam * ‖b‖ ^ 2 := by
    rw [hCinv, map_sub, inner_sub_left, inner_sub_right, inner_sub_right, hPμ,
      hPsym μ x, hPμ, real_inner_comm (lam • (A c)ᵀ.toEuclideanLin b) x]
    ring
  rw [hL, hR]

/-- Exact proportionality of the `x`-slice of `posteriorKernel` to
`multivariateGaussianPDFReal (xCondMean ...) (xCondCov ...)`. -/
theorem posteriorKernel_x_eq_mul_multivariateGaussianPDFReal {m n : ℕ}
    (A : ℝ → Matrix (Fin m) (Fin n) ℝ) {S_x : Matrix (Fin n) (Fin n) ℝ} (hS : S_x.PosDef)
    (b : EuclideanSpace ℝ (Fin m)) (μ_c σ_c α_lam β_lam α_δ β_δ : ℝ)
    (c : ℝ) {lam δ : ℝ} (hlam : 0 < lam) (hδ : 0 < δ) (x : EuclideanSpace ℝ (Fin n)) :
    posteriorKernel A S_x b μ_c σ_c α_lam β_lam α_δ β_δ (x, c, lam, δ) =
      (lam ^ ((m : ℝ) / 2 + α_lam - 1) * δ ^ ((n : ℝ) / 2 + α_δ - 1) *
        (2 * Real.pi) ^ ((n : ℝ) / 2) * (xCondCov A S_x c lam δ).det ^ ((1 : ℝ) / 2) *
        Real.exp (-(1 / 2) * (lam * ‖b‖ ^ 2 -
          ⟪xCondMean A S_x b c lam δ,
            (xCondPrecision A S_x c lam δ).toEuclideanLin (xCondMean A S_x b c lam δ)⟫) -
          lam * β_lam - δ * β_δ - (c - μ_c) ^ 2 / (2 * σ_c ^ 2))) *
      TauCeti.Probability.multivariateGaussianPDFReal
        (xCondMean A S_x b c lam δ) (xCondCov A S_x c lam δ) x := by
  have hC := posDef_xCondCov A hS c hlam hδ
  have hdetC : 0 < (xCondCov A S_x c lam δ).det := hC.det_pos
  have hpi : 0 < 2 * Real.pi := by positivity
  have hp1 : (2 * Real.pi) ^ ((n : ℝ) / 2) * (2 * Real.pi) ^ (-(n : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add hpi, show (n : ℝ) / 2 + -(n : ℝ) / 2 = 0 by ring, Real.rpow_zero]
  have hp2 : (xCondCov A S_x c lam δ).det ^ ((1 : ℝ) / 2) *
      (xCondCov A S_x c lam δ).det ^ (-(1 : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add hdetC, show (1 : ℝ) / 2 + -(1 : ℝ) / 2 = 0 by ring, Real.rpow_zero]
  rw [posteriorKernel_of_pos A S_x b μ_c σ_c α_lam β_lam α_δ β_δ hlam hδ,
    TauCeti.Probability.multivariateGaussianPDFReal_def]
  dsimp only
  rw [Fintype.card_fin]
  have hcs := x_conditional_completion_of_square A hS b c hlam hδ x
  have hexp : -lam * ((1 / 2) * ‖(A c).toEuclideanLin x - b‖ ^ 2 + β_lam) -
        δ * ((1 / 2) * weightedNormSq S_x x + β_δ) - (c - μ_c) ^ 2 / (2 * σ_c ^ 2) =
      (-(1 / 2) * (lam * ‖b‖ ^ 2 -
          ⟪xCondMean A S_x b c lam δ,
            (xCondPrecision A S_x c lam δ).toEuclideanLin (xCondMean A S_x b c lam δ)⟫) -
          lam * β_lam - δ * β_δ - (c - μ_c) ^ 2 / (2 * σ_c ^ 2)) +
        (-⟪x - xCondMean A S_x b c lam δ,
          (xCondCov A S_x c lam δ)⁻¹.toEuclideanLin (x - xCondMean A S_x b c lam δ)⟫ / 2) := by
    linarith
  rw [hexp, Real.exp_add]
  set E1 : ℝ := Real.exp (-(1 / 2) * (lam * ‖b‖ ^ 2 -
      ⟪xCondMean A S_x b c lam δ,
        (xCondPrecision A S_x c lam δ).toEuclideanLin (xCondMean A S_x b c lam δ)⟫) -
      lam * β_lam - δ * β_δ - (c - μ_c) ^ 2 / (2 * σ_c ^ 2))
  set E2 : ℝ := Real.exp (-⟪x - xCondMean A S_x b c lam δ,
      (xCondCov A S_x c lam δ)⁻¹.toEuclideanLin (x - xCondMean A S_x b c lam δ)⟫ / 2)
  have h1c : ((2 * Real.pi) ^ ((n : ℝ) / 2) * (xCondCov A S_x c lam δ).det ^ ((1 : ℝ) / 2)) *
      ((2 * Real.pi) ^ (-(n : ℝ) / 2) * (xCondCov A S_x c lam δ).det ^ (-(1 : ℝ) / 2)) = 1 := by
    calc ((2 * Real.pi) ^ ((n : ℝ) / 2) * (xCondCov A S_x c lam δ).det ^ ((1 : ℝ) / 2)) *
          ((2 * Real.pi) ^ (-(n : ℝ) / 2) * (xCondCov A S_x c lam δ).det ^ (-(1 : ℝ) / 2))
        = ((2 * Real.pi) ^ ((n : ℝ) / 2) * (2 * Real.pi) ^ (-(n : ℝ) / 2)) *
            ((xCondCov A S_x c lam δ).det ^ ((1 : ℝ) / 2) *
              (xCondCov A S_x c lam δ).det ^ (-(1 : ℝ) / 2)) := by ring
      _ = 1 := by rw [hp1, hp2, mul_one]
  calc lam ^ ((m : ℝ) / 2 + α_lam - 1) * δ ^ ((n : ℝ) / 2 + α_δ - 1) * (E1 * E2)
      = lam ^ ((m : ℝ) / 2 + α_lam - 1) * δ ^ ((n : ℝ) / 2 + α_δ - 1) * 1 * E1 * E2 := by
        ring
    _ = lam ^ ((m : ℝ) / 2 + α_lam - 1) * δ ^ ((n : ℝ) / 2 + α_δ - 1) *
          (((2 * Real.pi) ^ ((n : ℝ) / 2) * (xCondCov A S_x c lam δ).det ^ ((1 : ℝ) / 2)) *
            ((2 * Real.pi) ^ (-(n : ℝ) / 2) * (xCondCov A S_x c lam δ).det ^ (-(1 : ℝ) / 2))) *
          E1 * E2 := by rw [h1c]
    _ = (lam ^ ((m : ℝ) / 2 + α_lam - 1) * δ ^ ((n : ℝ) / 2 + α_δ - 1) *
          (2 * Real.pi) ^ ((n : ℝ) / 2) * (xCondCov A S_x c lam δ).det ^ ((1 : ℝ) / 2) * E1) *
          ((2 * Real.pi) ^ (-(n : ℝ) / 2) *
            (xCondCov A S_x c lam δ).det ^ (-(1 : ℝ) / 2) * E2) := by
        ring

/-- Normalizing the `x`-slice of `posteriorKernel` recovers `xCondMeasure`. -/
theorem normalizedDensityMeasure_posteriorKernel_x {m n : ℕ}
    (A : ℝ → Matrix (Fin m) (Fin n) ℝ) {S_x : Matrix (Fin n) (Fin n) ℝ} (hS : S_x.PosDef)
    (b : EuclideanSpace ℝ (Fin m)) (μ_c σ_c α_lam β_lam α_δ β_δ : ℝ)
    (c : ℝ) {lam δ : ℝ} (hlam : 0 < lam) (hδ : 0 < δ) :
    normalizedDensityMeasure volume (fun x ↦ ENNReal.ofReal
      (posteriorKernel A S_x b μ_c σ_c α_lam β_lam α_δ β_δ (x, c, lam, δ))) =
      xCondMeasure A S_x b c lam δ := by
  have hC := posDef_xCondCov A hS c hlam hδ
  have hdetC : 0 < (xCondCov A S_x c lam δ).det := hC.det_pos
  set const_x : ℝ := lam ^ ((m : ℝ) / 2 + α_lam - 1) * δ ^ ((n : ℝ) / 2 + α_δ - 1) *
    (2 * Real.pi) ^ ((n : ℝ) / 2) * (xCondCov A S_x c lam δ).det ^ ((1 : ℝ) / 2) *
    Real.exp (-(1 / 2) * (lam * ‖b‖ ^ 2 -
      ⟪xCondMean A S_x b c lam δ,
        (xCondPrecision A S_x c lam δ).toEuclideanLin (xCondMean A S_x b c lam δ)⟫) -
      lam * β_lam - δ * β_δ - (c - μ_c) ^ 2 / (2 * σ_c ^ 2))
  have hc_pos : 0 < const_x := by positivity
  have hpdf_int : ∫⁻ x, ENNReal.ofReal (TauCeti.Probability.multivariateGaussianPDFReal
      (xCondMean A S_x b c lam δ) (xCondCov A S_x c lam δ) x) ∂volume = 1 := by
    have hmp : (volume : Measure (EuclideanSpace ℝ (Fin n))).withDensity
        (fun x ↦ ENNReal.ofReal (TauCeti.Probability.multivariateGaussianPDFReal
          (xCondMean A S_x b c lam δ) (xCondCov A S_x c lam δ) x)) =
        multivariateGaussian (xCondMean A S_x b c lam δ) (xCondCov A S_x c lam δ) := by
      simpa only [TauCeti.Probability.multivariateGaussianPDF_def] using
        (TauCeti.Probability.multivariateGaussian_eq_withDensity
          hC (xCondMean A S_x b c lam δ)).symm
    rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, hmp, measure_univ]
  rw [xCondMeasure_def, TauCeti.Probability.multivariateGaussian_eq_withDensity hC]
  simpa only [TauCeti.Probability.multivariateGaussianPDF_def] using
    normalizedDensityMeasure_ofReal_eq_withDensity hc_pos
      (TauCeti.Probability.measurable_multivariateGaussianPDFReal _ _) hpdf_int
      (ae_of_all _ (posteriorKernel_x_eq_mul_multivariateGaussianPDFReal
        A hS b μ_c σ_c α_lam β_lam α_δ β_δ c hlam hδ))

/-! #### 3d. Nonnegative-Prior `δ` Conditional  & Errata Witnesses -/

/-- Support cardinality `n̄` of nonzero entries of `x : EuclideanSpace ℝ (Fin n)`. -/
def supportCard {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : ℕ :=
  (Finset.univ.filter fun i ↦ x i ≠ 0).card

/-- Definitional unfolding of `ProbabilityTheory.BayesianCT.supportCard`. -/
theorem supportCard_def {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    supportCard x = (Finset.univ.filter fun i ↦ x i ≠ 0).card := rfl

@[simp, grind =]
theorem supportCard_zero (n : ℕ) : supportCard (0 : EuclideanSpace ℝ (Fin n)) = 0 := by
  simp [supportCard_def]

/-- For an everywhere nonzero vector `x`, `supportCard x = n`. -/
theorem supportCard_eq_of_forall_ne_zero {n : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : ∀ i, x i ≠ 0) : supportCard x = n := by
  rw [supportCard_def, Finset.filter_true_of_mem (fun i _ ↦ hx i), Finset.card_fin]

/-- Shape parameter `n̄ / 2 + α_δ` of the repaired Gamma conditional for `δ` under the implicit
nonnegativity prior. -/
def deltaNonnegCondShape {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (α_δ : ℝ) : ℝ :=
  (supportCard x : ℝ) / 2 + α_δ

/-- Definitional unfolding of `ProbabilityTheory.BayesianCT.deltaNonnegCondShape`. -/
theorem deltaNonnegCondShape_def {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (α_δ : ℝ) :
    deltaNonnegCondShape x α_δ = (supportCard x : ℝ) / 2 + α_δ := rfl

/-- Evaluation form of `ProbabilityTheory.BayesianCT.deltaNonnegCondShape`. -/
@[simp, grind =]
theorem deltaNonnegCondShape_apply {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (α_δ : ℝ) :
    deltaNonnegCondShape x α_δ = (supportCard x : ℝ) / 2 + α_δ := rfl

/-- Positivity of `deltaNonnegCondShape x α_δ` for `0 < α_δ`. -/
theorem deltaNonnegCondShape_pos {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) {α_δ : ℝ} (hα : 0 < α_δ) :
    0 < deltaNonnegCondShape x α_δ := by rw [deltaNonnegCondShape_apply]; positivity

/-- Repaired Gamma conditional `Gamma(n̄ / 2 + α_δ, (1 / 2) ‖x‖²_{S_x⁻¹} + β_δ)` under the
implicit nonnegativity prior. -/
def deltaNonnegCondMeasure {n : ℕ} (S_x : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (α_δ β_δ : ℝ) : Measure ℝ :=
  gammaMeasure (deltaNonnegCondShape x α_δ) (deltaCondRate S_x x β_δ)

/-- Definitional unfolding of `ProbabilityTheory.BayesianCT.deltaNonnegCondMeasure`. -/
theorem deltaNonnegCondMeasure_def {n : ℕ} (S_x : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (α_δ β_δ : ℝ) :
    deltaNonnegCondMeasure S_x x α_δ β_δ =
      gammaMeasure (deltaNonnegCondShape x α_δ) (deltaCondRate S_x x β_δ) := rfl

/-- `deltaNonnegCondMeasure` is a probability measure for `S_x.PosDef`, `0 < α_δ`, `0 < β_δ`. -/
theorem isProbabilityMeasure_deltaNonnegCondMeasure {n : ℕ} {S_x : Matrix (Fin n) (Fin n) ℝ}
    (hS : S_x.PosDef) (x : EuclideanSpace ℝ (Fin n)) {α_δ β_δ : ℝ}
    (hα : 0 < α_δ) (hβ : 0 < β_δ) :
    IsProbabilityMeasure (deltaNonnegCondMeasure S_x x α_δ β_δ) :=
  isProbabilityMeasure_gammaMeasure (deltaNonnegCondShape_pos x hα) (deltaCondRate_pos hS x hβ)

/-- On vectors with full support (`∀ i, x i ≠ 0`), `deltaNonnegCondMeasure` agrees with
`deltaCondMeasure`. -/
theorem deltaNonnegCondMeasure_eq_deltaCondMeasure {n : ℕ} (S_x : Matrix (Fin n) (Fin n) ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : ∀ i, x i ≠ 0) (α_δ β_δ : ℝ) :
    deltaNonnegCondMeasure S_x x α_δ β_δ = deltaCondMeasure S_x x α_δ β_δ := by
  rw [deltaNonnegCondMeasure_def, deltaCondMeasure_def, deltaNonnegCondShape_apply,
    deltaCondShape_apply, supportCard_eq_of_forall_ne_zero hx]

/-- Normalization counterexample for the unnormalized nonnegative-prior `δ` kernel: at `S_x = 1`,
`α_δ = 1`, `β_δ = 10⁻⁴`, and `x = 0`, the unnormalized kernel integrates over `(0, ∞)` to
`10000 ≠ 1`. -/
theorem integral_deltaNonnegKernel_zero_eq_ten_thousand :
    (∫ δ in Set.Ioi (0 : ℝ),
      δ ^ ((0 : ℝ) / 2 + 1 - 1) * Real.exp (-δ * ((1 / 2) * (0 : ℝ) + (10 : ℝ)⁻¹ ^ 4))) =
      10000 ∧
    (∫ δ in Set.Ioi (0 : ℝ),
      δ ^ ((0 : ℝ) / 2 + 1 - 1) * Real.exp (-δ * ((1 / 2) * (0 : ℝ) + (10 : ℝ)⁻¹ ^ 4))) ≠ 1 := by
  have hint :
      (∫ δ in Set.Ioi (0 : ℝ),
        δ ^ ((0 : ℝ) / 2 + 1 - 1) * Real.exp (-δ * ((1 / 2) * (0 : ℝ) + (10 : ℝ)⁻¹ ^ 4))) =
      10000 := by
    have hfun : (fun δ : ℝ ↦
        δ ^ ((0 : ℝ) / 2 + 1 - 1) * Real.exp (-δ * ((1 / 2) * (0 : ℝ) + (10 : ℝ)⁻¹ ^ 4))) =
        fun δ : ℝ ↦ δ ^ ((1 : ℝ) - 1) * Real.exp (-((10 : ℝ)⁻¹ ^ 4 * δ)) := by
      ext δ; ring_nf
    rw [hfun, Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 1) (r := (10 : ℝ)⁻¹ ^ 4)
      one_pos (by positivity), Real.Gamma_one]
    norm_num
  exact ⟨hint, by rw [hint]; norm_num⟩

/-- Rate counterexample on `EuclideanSpace ℝ (Fin 1)` at `x = (2)` (`S_x = 1`, `β_δ = 10⁻⁴`):
the unsquared-norm rate `(1 / 2) ‖x‖ + β_δ` differs strictly from `deltaCondRate 1 x (10⁻⁴)`. -/
theorem deltaNonnegUnsquaredRate_ne_deltaCondRate :
    let x : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (2 : ℝ))
    (∀ i, 0 < x i) ∧
      supportCard x = 1 ∧
      (1 / 2 : ℝ) * Real.sqrt (weightedNormSq (1 : Matrix (Fin 1) (Fin 1) ℝ) x) + (10 : ℝ)⁻¹ ^ 4 ≠
        deltaCondRate (1 : Matrix (Fin 1) (Fin 1) ℝ) x ((10 : ℝ)⁻¹ ^ 4) := by
  intro x
  have hx_pos : ∀ i, 0 < x i := fun i ↦ by simp [x]
  have hcard : supportCard x = 1 := supportCard_eq_of_forall_ne_zero fun i ↦ (hx_pos i).ne'
  have hwn : weightedNormSq (1 : Matrix (Fin 1) (Fin 1) ℝ) x = 4 := by
    rw [weightedNormSq_one, EuclideanSpace.real_norm_sq_eq]; simp [x]; norm_num
  have hsqrt : Real.sqrt (weightedNormSq (1 : Matrix (Fin 1) (Fin 1) ℝ) x) = 2 := by
    rw [hwn, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨hx_pos, hcard, ?_⟩
  rw [deltaCondRate_apply, hsqrt, hwn]; norm_num

/-- Measure counterexample on `EuclideanSpace ℝ (Fin 1)` at `x = (2)` (`S_x = 1`, `α_δ = 1`,
`β_δ = 10⁻⁴`): the Gamma measure with unsquared-norm rate differs from `deltaNonnegCondMeasure`. -/
theorem gammaMeasure_deltaNonnegUnsquaredRate_ne_deltaNonnegCondMeasure :
    let x : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (2 : ℝ))
    gammaMeasure (deltaNonnegCondShape x 1)
      ((1 / 2 : ℝ) * Real.sqrt (weightedNormSq (1 : Matrix (Fin 1) (Fin 1) ℝ) x) + (10 : ℝ)⁻¹ ^ 4) ≠
      deltaNonnegCondMeasure (1 : Matrix (Fin 1) (Fin 1) ℝ) x 1 ((10 : ℝ)⁻¹ ^ 4) := by
  intro x h_eq
  have ha : 0 < deltaNonnegCondShape x 1 := deltaNonnegCondShape_pos x one_pos
  have hr₁ : 0 < (1 / 2 : ℝ) * Real.sqrt (weightedNormSq (1 : Matrix (Fin 1) (Fin 1) ℝ) x) +
      (10 : ℝ)⁻¹ ^ 4 := by positivity
  have hr₂ : 0 < deltaCondRate (1 : Matrix (Fin 1) (Fin 1) ℝ) x ((10 : ℝ)⁻¹ ^ 4) :=
    deltaCondRate_pos Matrix.PosDef.one x (by positivity)
  have hint := congrArg (fun μ : Measure ℝ ↦ ∫ t, t ∂μ) h_eq
  rw [deltaNonnegCondMeasure_def, TauCeti.Probability.integral_id_gammaMeasure ha hr₁,
    TauCeti.Probability.integral_id_gammaMeasure ha hr₂] at hint
  have hrate :
      (1 / 2 : ℝ) * Real.sqrt (weightedNormSq (1 : Matrix (Fin 1) (Fin 1) ℝ) x) + (10 : ℝ)⁻¹ ^ 4 =
      deltaCondRate (1 : Matrix (Fin 1) (Fin 1) ℝ) x ((10 : ℝ)⁻¹ ^ 4) := by
    rw [div_eq_mul_inv, div_eq_mul_inv] at hint
    exact inv_injective (mul_left_cancel₀ ha.ne' hint)
  exact deltaNonnegUnsquaredRate_ne_deltaCondRate.2.2 hrate

/-! #### 3e. Center-of-Rotation Conditional  -/

/-- Unnormalized conditional posterior density for the center-of-rotation offset `c` given
`(x, λ, b)`. -/
def corCondUnnormDensity {m n : ℕ} (A : ℝ → Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (μ_c σ_c : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (lam c : ℝ) : ℝ :=
  Real.exp (-(lam / 2) * ‖(A c).toEuclideanLin x - b‖ ^ 2 - (c - μ_c) ^ 2 / (2 * σ_c ^ 2))

/-- Definitional unfolding of `ProbabilityTheory.BayesianCT.corCondUnnormDensity`. -/
theorem corCondUnnormDensity_def {m n : ℕ} (A : ℝ → Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (μ_c σ_c : ℝ) (x : EuclideanSpace ℝ (Fin n)) (lam : ℝ) :
    corCondUnnormDensity A b μ_c σ_c x lam = fun c ↦
      Real.exp (-(lam / 2) * ‖(A c).toEuclideanLin x - b‖ ^ 2 -
        (c - μ_c) ^ 2 / (2 * σ_c ^ 2)) := rfl

/-- Evaluation form of `ProbabilityTheory.BayesianCT.corCondUnnormDensity`. -/
@[simp, grind =]
theorem corCondUnnormDensity_apply {m n : ℕ} (A : ℝ → Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (μ_c σ_c : ℝ) (x : EuclideanSpace ℝ (Fin n)) (lam c : ℝ) :
    corCondUnnormDensity A b μ_c σ_c x lam c =
      Real.exp (-(lam / 2) * ‖(A c).toEuclideanLin x - b‖ ^ 2 -
        (c - μ_c) ^ 2 / (2 * σ_c ^ 2)) := rfl

/-- Everywhere positivity of `corCondUnnormDensity`. -/
theorem corCondUnnormDensity_pos {m n : ℕ} (A : ℝ → Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (μ_c σ_c : ℝ) (x : EuclideanSpace ℝ (Fin n)) (lam c : ℝ) :
    0 < corCondUnnormDensity A b μ_c σ_c x lam c := by
  rw [corCondUnnormDensity_apply]; exact Real.exp_pos _

/-- Measurability of `c ↦ corCondUnnormDensity ... c` for any measurable `A`. -/
theorem measurable_corCondUnnormDensity {m n : ℕ} {A : ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hA : Measurable A) (b : EuclideanSpace ℝ (Fin m)) (μ_c σ_c : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (lam : ℝ) :
    Measurable (corCondUnnormDensity A b μ_c σ_c x lam) := by
  have hAx := measurable_toEuclideanLin_apply hA (measurable_const (a := x))
  refine Real.measurable_exp.comp ?_
  exact ((((hAx.sub measurable_const).norm.pow_const 2).const_mul (-(lam / 2)))).sub
    (((measurable_id.sub measurable_const).pow_const 2).div_const _)

/-- Exact proportionality of the `c`-slice of `posteriorKernel` to `corCondUnnormDensity`. -/
theorem posteriorKernel_cor_eq_mul_corCondUnnormDensity {m n : ℕ}
    (A : ℝ → Matrix (Fin m) (Fin n) ℝ) (S_x : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (μ_c σ_c α_lam β_lam α_δ β_δ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) {lam δ : ℝ} (hlam : 0 < lam) (hδ : 0 < δ) (c : ℝ) :
    posteriorKernel A S_x b μ_c σ_c α_lam β_lam α_δ β_δ (x, c, lam, δ) =
      (lam ^ ((m : ℝ) / 2 + α_lam - 1) * δ ^ ((n : ℝ) / 2 + α_δ - 1) *
        Real.exp (-lam * β_lam - δ * ((1 / 2) * weightedNormSq S_x x + β_δ))) *
      corCondUnnormDensity A b μ_c σ_c x lam c := by
  rw [posteriorKernel_of_pos A S_x b μ_c σ_c α_lam β_lam α_δ β_δ hlam hδ,
    corCondUnnormDensity_apply]
  dsimp only
  rw [mul_assoc (lam ^ _ * δ ^ _), ← Real.exp_add]
  congr 2; ring

/-- Pointwise domination of `corCondUnnormDensity` by the prior Gaussian density for `0 ≤ λ`. -/
theorem corCondUnnormDensity_le_gaussianPDFReal {m n : ℕ} (A : ℝ → Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (μ_c : ℝ) {σ_c : ℝ} (hσ : 0 < σ_c)
    (x : EuclideanSpace ℝ (Fin n)) {lam : ℝ} (hlam : 0 ≤ lam) (c : ℝ) :
    corCondUnnormDensity A b μ_c σ_c x lam c ≤
      (Real.sqrt (2 * Real.pi) * σ_c) *
        ProbabilityTheory.gaussianPDFReal μ_c ⟨σ_c ^ 2, sq_nonneg σ_c⟩ c := by
  have hpi : 0 < 2 * Real.pi := by positivity
  have hg : (Real.sqrt (2 * Real.pi) * σ_c) *
      ProbabilityTheory.gaussianPDFReal μ_c ⟨σ_c ^ 2, sq_nonneg σ_c⟩ c =
      Real.exp (-(c - μ_c) ^ 2 / (2 * σ_c ^ 2)) := by
    change (Real.sqrt (2 * Real.pi) * σ_c) * ((Real.sqrt (2 * Real.pi * σ_c ^ 2))⁻¹ *
      Real.exp (-(c - μ_c) ^ 2 / (2 * σ_c ^ 2))) = _
    rw [Real.sqrt_mul hpi.le, Real.sqrt_sq hσ.le, ← mul_assoc,
      mul_inv_cancel₀ (by positivity), one_mul]
  rw [corCondUnnormDensity_apply, hg, Real.exp_le_exp]
  have hsq : 0 ≤ (lam / 2) * ‖(A c).toEuclideanLin x - b‖ ^ 2 := by positivity
  rw [neg_mul, sub_eq_add_neg, add_comm, ← sub_eq_add_neg, neg_div]
  exact sub_le_self _ hsq

/-- Bochner integrability of `corCondUnnormDensity` for any measurable `A`, `0 ≤ λ`, `0 < σ_c`. -/
theorem integrable_corCondUnnormDensity {m n : ℕ} {A : ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hA : Measurable A) (b : EuclideanSpace ℝ (Fin m)) (μ_c : ℝ) {σ_c : ℝ} (hσ : 0 < σ_c)
    (x : EuclideanSpace ℝ (Fin n)) {lam : ℝ} (hlam : 0 ≤ lam) :
    Integrable (corCondUnnormDensity A b μ_c σ_c x lam) volume := by
  refine Integrable.mono'
    ((ProbabilityTheory.integrable_gaussianPDFReal μ_c ⟨σ_c ^ 2, sq_nonneg σ_c⟩).const_mul
      (Real.sqrt (2 * Real.pi) * σ_c))
    (measurable_corCondUnnormDensity hA b μ_c σ_c x lam).aestronglyMeasurable
    (ae_of_all _ fun c ↦ ?_)
  rw [Real.norm_of_nonneg (corCondUnnormDensity_pos A b μ_c σ_c x lam c).le]
  exact corCondUnnormDensity_le_gaussianPDFReal A b μ_c hσ x hlam c

/-- Normalizing partition constant `Z_c = ∫ corCondUnnormDensity ... c dc` for `c | x, λ, b`. -/
def corCondPartitionZ {m n : ℕ} (A : ℝ → Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (μ_c σ_c : ℝ) (x : EuclideanSpace ℝ (Fin n)) (lam : ℝ) : ℝ :=
  ∫ c, corCondUnnormDensity A b μ_c σ_c x lam c

/-- Definitional unfolding of `ProbabilityTheory.BayesianCT.corCondPartitionZ`. -/
theorem corCondPartitionZ_def {m n : ℕ} (A : ℝ → Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (μ_c σ_c : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    corCondPartitionZ A b μ_c σ_c x = fun lam ↦
      ∫ c, corCondUnnormDensity A b μ_c σ_c x lam c := rfl

/-- Evaluation form of `ProbabilityTheory.BayesianCT.corCondPartitionZ`. -/
@[simp, grind =]
theorem corCondPartitionZ_apply {m n : ℕ} (A : ℝ → Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (μ_c σ_c : ℝ) (x : EuclideanSpace ℝ (Fin n)) (lam : ℝ) :
    corCondPartitionZ A b μ_c σ_c x lam = ∫ c, corCondUnnormDensity A b μ_c σ_c x lam c := rfl

/-- Strict positivity of the lower Lebesgue integral of `corCondUnnormDensity`. -/
theorem lintegral_corCondUnnormDensity_pos {m n : ℕ} {A : ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hA : Measurable A) (b : EuclideanSpace ℝ (Fin m)) (μ_c σ_c : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (lam : ℝ) :
    0 < ∫⁻ c, ENNReal.ofReal (corCondUnnormDensity A b μ_c σ_c x lam c) ∂volume := by
  rw [lintegral_pos_iff_support
    (measurable_corCondUnnormDensity hA b μ_c σ_c x lam).ennreal_ofReal]
  have hsupp : Function.support (fun c ↦ ENNReal.ofReal
      (corCondUnnormDensity A b μ_c σ_c x lam c)) = Set.univ := by
    ext c
    simp only [Function.mem_support, ne_eq, ENNReal.ofReal_eq_zero, not_le, Set.mem_univ, iff_true]
    exact corCondUnnormDensity_pos A b μ_c σ_c x lam c
  rw [hsupp]
  exact isOpen_univ.measure_pos volume Set.univ_nonempty

/-- Strict positivity of `corCondPartitionZ` for any measurable `A`, `0 ≤ λ`, and `0 < σ_c`. -/
theorem corCondPartitionZ_pos {m n : ℕ} {A : ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hA : Measurable A) (b : EuclideanSpace ℝ (Fin m)) (μ_c : ℝ) {σ_c : ℝ} (hσ : 0 < σ_c)
    (x : EuclideanSpace ℝ (Fin n)) {lam : ℝ} (hlam : 0 ≤ lam) :
    0 < corCondPartitionZ A b μ_c σ_c x lam := by
  rw [← ENNReal.ofReal_pos, corCondPartitionZ_apply, ofReal_integral_eq_lintegral_ofReal
    (integrable_corCondUnnormDensity hA b μ_c hσ x hlam)
    (ae_of_all _ fun c ↦ (corCondUnnormDensity_pos A b μ_c σ_c x lam c).le)]
  exact lintegral_corCondUnnormDensity_pos hA b μ_c σ_c x lam

/-- Prior-Gaussian upper bound `corCondPartitionZ ≤ √(2π) σ_c`. -/
theorem corCondPartitionZ_le {m n : ℕ} {A : ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hA : Measurable A) (b : EuclideanSpace ℝ (Fin m)) (μ_c : ℝ) {σ_c : ℝ} (hσ : 0 < σ_c)
    (x : EuclideanSpace ℝ (Fin n)) {lam : ℝ} (hlam : 0 ≤ lam) :
    corCondPartitionZ A b μ_c σ_c x lam ≤ Real.sqrt (2 * Real.pi) * σ_c := by
  set v_c : ℝ≥0 := ⟨σ_c ^ 2, sq_nonneg σ_c⟩
  have hv_c : v_c ≠ 0 := fun h0 ↦ (pow_ne_zero 2 hσ.ne') (congrArg NNReal.toReal h0)
  calc corCondPartitionZ A b μ_c σ_c x lam
      ≤ ∫ c, (Real.sqrt (2 * Real.pi) * σ_c) * gaussianPDFReal μ_c v_c c :=
        integral_mono (integrable_corCondUnnormDensity hA b μ_c hσ x hlam)
          ((integrable_gaussianPDFReal μ_c v_c).const_mul _)
          (corCondUnnormDensity_le_gaussianPDFReal A b μ_c hσ x hlam)
    _ = (Real.sqrt (2 * Real.pi) * σ_c) * ∫ c, gaussianPDFReal μ_c v_c c :=
        integral_const_mul _ _
    _ = Real.sqrt (2 * Real.pi) * σ_c := by
        rw [integral_gaussianPDFReal_eq_one μ_c hv_c, mul_one]

/-- Normalized conditional density `corCondPDF` for `c | x, λ, b`. -/
def corCondPDF {m n : ℕ} (A : ℝ → Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (μ_c σ_c : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (lam c : ℝ) : ℝ :=
  corCondUnnormDensity A b μ_c σ_c x lam c / corCondPartitionZ A b μ_c σ_c x lam

/-- Definitional unfolding of `ProbabilityTheory.BayesianCT.corCondPDF`. -/
theorem corCondPDF_def {m n : ℕ} (A : ℝ → Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (μ_c σ_c : ℝ) (x : EuclideanSpace ℝ (Fin n)) (lam : ℝ) :
    corCondPDF A b μ_c σ_c x lam = fun c ↦
      corCondUnnormDensity A b μ_c σ_c x lam c / corCondPartitionZ A b μ_c σ_c x lam := rfl

/-- Evaluation form of `ProbabilityTheory.BayesianCT.corCondPDF`. -/
@[simp, grind =]
theorem corCondPDF_apply {m n : ℕ} (A : ℝ → Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (μ_c σ_c : ℝ) (x : EuclideanSpace ℝ (Fin n)) (lam c : ℝ) :
    corCondPDF A b μ_c σ_c x lam c =
      corCondUnnormDensity A b μ_c σ_c x lam c / corCondPartitionZ A b μ_c σ_c x lam := rfl

/-- Strict positivity of `corCondPDF` for any measurable `A`, `0 ≤ λ`, `0 < σ_c`. -/
theorem corCondPDF_pos {m n : ℕ} {A : ℝ → Matrix (Fin m) (Fin n) ℝ} (hA : Measurable A)
    (b : EuclideanSpace ℝ (Fin m)) (μ_c : ℝ) {σ_c : ℝ} (hσ : 0 < σ_c)
    (x : EuclideanSpace ℝ (Fin n)) {lam : ℝ} (hlam : 0 ≤ lam) (c : ℝ) :
    0 < corCondPDF A b μ_c σ_c x lam c :=
  div_pos (corCondUnnormDensity_pos A b μ_c σ_c x lam c)
    (corCondPartitionZ_pos hA b μ_c hσ x hlam)

/-- Exact normalization `∫ corCondPDF ... c dc = 1`. -/
theorem integral_corCondPDF_eq_one {m n : ℕ} {A : ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hA : Measurable A) (b : EuclideanSpace ℝ (Fin m)) (μ_c : ℝ) {σ_c : ℝ} (hσ : 0 < σ_c)
    (x : EuclideanSpace ℝ (Fin n)) {lam : ℝ} (hlam : 0 ≤ lam) :
    ∫ c, corCondPDF A b μ_c σ_c x lam c = 1 := by
  have hZ := corCondPartitionZ_pos hA b μ_c hσ x hlam
  simp_rw [corCondPDF_apply, div_eq_mul_inv, integral_mul_const,
    ← corCondPartitionZ_apply A b μ_c σ_c x lam]
  exact mul_inv_cancel₀ hZ.ne'

/-- Conditional posterior probability measure of the center-of-rotation offset `c | x, λ, b`. -/
def corCondMeasure {m n : ℕ} (A : ℝ → Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (μ_c σ_c : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (lam : ℝ) : Measure ℝ :=
  normalizedDensityMeasure volume
    (fun c ↦ ENNReal.ofReal (corCondUnnormDensity A b μ_c σ_c x lam c))

/-- Definitional unfolding of `ProbabilityTheory.BayesianCT.corCondMeasure`. -/
theorem corCondMeasure_def {m n : ℕ} (A : ℝ → Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (μ_c σ_c : ℝ) (x : EuclideanSpace ℝ (Fin n)) (lam : ℝ) :
    corCondMeasure A b μ_c σ_c x lam = normalizedDensityMeasure volume
      (fun c ↦ ENNReal.ofReal (corCondUnnormDensity A b μ_c σ_c x lam c)) := rfl

/-- Density presentation `corCondMeasure = volume.withDensity (ENNReal.ofReal ∘ corCondPDF)`. -/
theorem corCondMeasure_eq_withDensity {m n : ℕ} {A : ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hA : Measurable A) (b : EuclideanSpace ℝ (Fin m)) (μ_c : ℝ) {σ_c : ℝ} (hσ : 0 < σ_c)
    (x : EuclideanSpace ℝ (Fin n)) {lam : ℝ} (hlam : 0 ≤ lam) :
    corCondMeasure A b μ_c σ_c x lam =
      volume.withDensity (fun c ↦ ENNReal.ofReal (corCondPDF A b μ_c σ_c x lam c)) := by
  have hZ := corCondPartitionZ_pos hA b μ_c hσ x hlam
  have hmeas_pdf : Measurable (corCondPDF A b μ_c σ_c x lam) :=
    (measurable_corCondUnnormDensity hA b μ_c σ_c x lam).div_const _
  have hint_pdf : ∫⁻ c, ENNReal.ofReal (corCondPDF A b μ_c σ_c x lam c) ∂volume = 1 := by
    have hint_div : Integrable (corCondPDF A b μ_c σ_c x lam) volume :=
      (integrable_corCondUnnormDensity hA b μ_c hσ x hlam).div_const
        (corCondPartitionZ A b μ_c σ_c x lam)
    rw [← ofReal_integral_eq_lintegral_ofReal hint_div
      (ae_of_all _ fun c ↦ (corCondPDF_pos hA b μ_c hσ x hlam c).le),
      integral_corCondPDF_eq_one hA b μ_c hσ x hlam, ENNReal.ofReal_one]
  exact normalizedDensityMeasure_ofReal_eq_withDensity hZ hmeas_pdf hint_pdf
    (ae_of_all _ fun c ↦ by dsimp only; rw [corCondPDF_apply, mul_div_cancel₀ _ hZ.ne'])

/-- `corCondMeasure` is a probability measure for any measurable `A`, `0 ≤ λ`, and `0 < σ_c`. -/
theorem isProbabilityMeasure_corCondMeasure {m n : ℕ} {A : ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hA : Measurable A) (b : EuclideanSpace ℝ (Fin m)) (μ_c : ℝ) {σ_c : ℝ} (hσ : 0 < σ_c)
    (x : EuclideanSpace ℝ (Fin n)) {lam : ℝ} (hlam : 0 ≤ lam) :
    IsProbabilityMeasure (corCondMeasure A b μ_c σ_c x lam) := by
  rw [corCondMeasure_def]
  exact isProbabilityMeasure_normalizedDensityMeasure_ofReal
    (Measure.measure_univ_pos.mp (isOpen_univ.measure_pos volume Set.univ_nonempty))
    (measurable_corCondUnnormDensity hA b μ_c σ_c x lam)
    (corCondUnnormDensity_pos A b μ_c σ_c x lam)
    (integrable_corCondUnnormDensity hA b μ_c hσ x hlam)

/-- Normalizing the `c`-slice of `posteriorKernel` recovers `corCondMeasure`. -/
theorem normalizedDensityMeasure_posteriorKernel_cor {m n : ℕ}
    (A : ℝ → Matrix (Fin m) (Fin n) ℝ) (S_x : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (μ_c σ_c α_lam β_lam α_δ β_δ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) {lam δ : ℝ} (hlam : 0 < lam) (hδ : 0 < δ) :
    normalizedDensityMeasure volume (fun c ↦ ENNReal.ofReal
      (posteriorKernel A S_x b μ_c σ_c α_lam β_lam α_δ β_δ (x, c, lam, δ))) =
      corCondMeasure A b μ_c σ_c x lam := by
  rw [corCondMeasure_def]
  exact normalizedDensityMeasure_ofReal_const_mul (by positivity)
    (posteriorKernel_cor_eq_mul_corCondUnnormDensity
      A S_x b μ_c σ_c α_lam β_lam α_δ β_δ x hlam hδ)

/-! #### 3f. Section 5.1 MAP Equivalence (`main.tex` line 262) -/

/-- Constrained MAP equivalence for `S_x = 1`: maximizing the `x`-conditional posterior density
over the nonnegative orthant is equivalent to minimizing the Tikhonov objective with regularization
parameter `δ / lam`. -/
theorem isMaxOn_xCondPDF_iff_isMinOn_tikhonov {m n : ℕ}
    (A : ℝ → Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (c : ℝ) {lam δ : ℝ} (hlam : 0 < lam) (hδ : 0 < δ) (xstar : EuclideanSpace ℝ (Fin n)) :
    IsMaxOn (fun x ↦ TauCeti.Probability.multivariateGaussianPDFReal
        (xCondMean A (1 : Matrix (Fin n) (Fin n) ℝ) b c lam δ)
        (xCondCov A (1 : Matrix (Fin n) (Fin n) ℝ) c lam δ) x)
      {x : EuclideanSpace ℝ (Fin n) | ∀ i, 0 ≤ x i} xstar ↔
      IsMinOn (fun x ↦ ‖(A c).toEuclideanLin x - b‖ ^ 2 + (δ / lam) * ‖x‖ ^ 2)
        {x : EuclideanSpace ℝ (Fin n) | ∀ i, 0 ≤ x i} xstar := by
  set S_x : Matrix (Fin n) (Fin n) ℝ := 1
  have hC := posDef_xCondCov A Matrix.PosDef.one c hlam hδ
  have hdetC : 0 < (xCondCov A S_x c lam δ).det := hC.det_pos
  set C₀ : ℝ := (2 * Real.pi) ^ (-(n : ℝ) / 2) * (xCondCov A S_x c lam δ).det ^ (-(1 : ℝ) / 2) *
    Real.exp ((1 / 2) * (lam * ‖b‖ ^ 2 -
      ⟪xCondMean A S_x b c lam δ,
        (xCondPrecision A S_x c lam δ).toEuclideanLin (xCondMean A S_x b c lam δ)⟫))
  have hC₀ : 0 < C₀ := by positivity
  have hfn : (fun x ↦ TauCeti.Probability.multivariateGaussianPDFReal
      (xCondMean A S_x b c lam δ) (xCondCov A S_x c lam δ) x) =
      fun x ↦ C₀ * Real.exp (-(lam / 2) *
        (‖(A c).toEuclideanLin x - b‖ ^ 2 + (δ / lam) * ‖x‖ ^ 2)) := by
    ext x
    rw [TauCeti.Probability.multivariateGaussianPDFReal_def]
    dsimp only
    rw [Fintype.card_fin]
    have hcs := x_conditional_completion_of_square A Matrix.PosDef.one b c hlam hδ x
    rw [weightedNormSq_one] at hcs
    have hexp : -⟪x - xCondMean A S_x b c lam δ,
          (xCondCov A S_x c lam δ)⁻¹.toEuclideanLin (x - xCondMean A S_x b c lam δ)⟫ / 2 =
        (1 / 2) * (lam * ‖b‖ ^ 2 -
          ⟪xCondMean A S_x b c lam δ,
            (xCondPrecision A S_x c lam δ).toEuclideanLin (xCondMean A S_x b c lam δ)⟫) +
          (-(lam / 2) * (‖(A c).toEuclideanLin x - b‖ ^ 2 + (δ / lam) * ‖x‖ ^ 2)) := by
      have hdiv : lam * ((δ / lam) * ‖x‖ ^ 2) = δ * ‖x‖ ^ 2 := by
        rw [← mul_assoc, mul_div_cancel₀ _ hlam.ne']
      linarith
    rw [hexp, Real.exp_add]; simp only [C₀]; ring
  rw [hfn]
  exact isMaxOn_const_mul_exp_neg_mul_iff_isMinOn hC₀ (by positivity) _ _ xstar

/-- Constrained MAP equivalence directly on the `x`-slice of `posteriorKernel` with `S_x = 1`. -/
theorem isMaxOn_posteriorKernel_x_iff_isMinOn_tikhonov {m n : ℕ}
    (A : ℝ → Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (μ_c σ_c α_lam β_lam α_δ β_δ c : ℝ) {lam δ : ℝ} (hlam : 0 < lam) (hδ : 0 < δ)
    (xstar : EuclideanSpace ℝ (Fin n)) :
    IsMaxOn (fun x ↦ posteriorKernel A (1 : Matrix (Fin n) (Fin n) ℝ) b
        μ_c σ_c α_lam β_lam α_δ β_δ (x, c, lam, δ))
      {x : EuclideanSpace ℝ (Fin n) | ∀ i, 0 ≤ x i} xstar ↔
      IsMinOn (fun x ↦ ‖(A c).toEuclideanLin x - b‖ ^ 2 + (δ / lam) * ‖x‖ ^ 2)
        {x : EuclideanSpace ℝ (Fin n) | ∀ i, 0 ≤ x i} xstar := by
  set C₁ : ℝ := lam ^ ((m : ℝ) / 2 + α_lam - 1) * δ ^ ((n : ℝ) / 2 + α_δ - 1) *
    Real.exp (-lam * β_lam - δ * β_δ - (c - μ_c) ^ 2 / (2 * σ_c ^ 2))
  have hC₁ : 0 < C₁ := by positivity
  have hfn : (fun x ↦ posteriorKernel A (1 : Matrix (Fin n) (Fin n) ℝ) b
      μ_c σ_c α_lam β_lam α_δ β_δ (x, c, lam, δ)) =
      fun x ↦ C₁ * Real.exp (-(lam / 2) *
        (‖(A c).toEuclideanLin x - b‖ ^ 2 + (δ / lam) * ‖x‖ ^ 2)) := by
    ext x
    rw [posteriorKernel_of_pos A 1 b μ_c σ_c α_lam β_lam α_δ β_δ hlam hδ, weightedNormSq_one]
    have hdiv : lam * ((δ / lam) * ‖x‖ ^ 2) = δ * ‖x‖ ^ 2 := by
      rw [← mul_assoc, mul_div_cancel₀ _ hlam.ne']
    have hexp : -lam * ((1 / 2) * ‖(A c).toEuclideanLin x - b‖ ^ 2 + β_lam) -
          δ * ((1 / 2) * ‖x‖ ^ 2 + β_δ) - (c - μ_c) ^ 2 / (2 * σ_c ^ 2) =
        (-lam * β_lam - δ * β_δ - (c - μ_c) ^ 2 / (2 * σ_c ^ 2)) +
          (-(lam / 2) * (‖(A c).toEuclideanLin x - b‖ ^ 2 + (δ / lam) * ‖x‖ ^ 2)) := by
      linarith
    rw [hexp, Real.exp_add]; simp only [C₁]; ring
  rw [hfn]
  exact isMaxOn_const_mul_exp_neg_mul_iff_isMinOn hC₁ (by positivity) _ _ xstar

end ConditionalDistributions

end ProbabilityTheory.BayesianCT

