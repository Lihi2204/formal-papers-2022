module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shalosh B. Ekhad, Doron Zeilberger,
   "Automated Counting and Statistical Analysis of Labeled Trees with Degree Restrictions",
   arXiv:2201.07326, https://arxiv.org/abs/2201.07326. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2201_07326.MomentAnalysis

import PaperLib.Probability.CentralLimitTheorem.LatticeLocal.Basic
import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.CentralLimitTheorem
import Mathlib.Tactic.FinCases
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Multinomial.Sampling

/-!
# Univariate and Joint Bivariate Asymptotic Normality of Tree Vertex Degrees

This module establishes univariate and joint bivariate asymptotic normality for the vertex
degree-count random variables $X_d(T)$ on uniformly random labeled trees on $n$ vertices, under
standard Lean axioms:

1. **Limiting covariance and correlation matrices**: `bivariateCovMatrix d₁ d₂` and
   `bivariateCorrMatrix d₁ d₂` on `Fin 2`, entry evaluation APIs, strict positive definiteness for
   all `1 ≤ d₁`, `1 ≤ d₂` with `d₁ ≠ d₂`, and diagonal congruence between `bivariateCovMatrix` and
   `bivariateCorrMatrix`.
2. **Conditioned Poisson Fourier bridge and joint central limit theorem**: via `pruferTreeEquiv`,
   vertex degree counts on `LabeledTree (n + 2)` have the joint law of independent rate-`1` Poisson
   multiplicities conditioned on total sum `n`. Compact Fourier inversion on `[-π, π]`, Stirling's
   asymptotic formula, Mathlib's characteristic-function quadratic limit, and a uniform two-atom
   spectral gap yield Cramér--Wold convergence of `centeredDegreeVec`, `stdDegreeVec`, and
   empirically standardized `empStdDegreeVec` to bivariate Gaussian laws.
3. **Univariate asymptotic normality and leaf specialization**: coordinate projection yields
   asymptotic normality for every `1 ≤ d` under theoretical centering, theoretical standardization,
   and empirical standardization, specializing at `d = 1` to Rényi's central limit theorem for the
   number of leaves.
4. **Intended-domain non-vacuity witness**: explicit verification at `(d₁, d₂) = (2, 3)`
   (`1 < d₁ < d₂`) confirming strict positive definiteness, nonzero limiting correlation, and
   nontrivial tree sample spaces.

## Main declarations

* `Papers.arxiv_2201_07326.bivariateCovMatrix`,
  `Papers.arxiv_2201_07326.posDef_bivariateCovMatrix`,
  `Papers.arxiv_2201_07326.bivariateCorrMatrix`,
  `Papers.arxiv_2201_07326.posDef_bivariateCorrMatrix`,
  `Papers.arxiv_2201_07326.bivariateCorrMatrix_eq_diagonal_mul_bivariateCovMatrix`
* `Papers.arxiv_2201_07326.centeredDegreeVec`, `Papers.arxiv_2201_07326.stdDegreeVec`,
  `Papers.arxiv_2201_07326.empStdDegreeVec`
* `Papers.arxiv_2201_07326.tendstoInDistribution_centeredDegreeVec`,
  `Papers.arxiv_2201_07326.tendstoInDistribution_centeredDegreeVec_of_one_lt_lt`,
  `Papers.arxiv_2201_07326.tendstoInDistribution_stdDegreeVec`,
  `Papers.arxiv_2201_07326.tendstoInDistribution_empStdDegreeVec`,
  `Papers.arxiv_2201_07326.tendstoInDistribution_empStdDegreeVec_of_one_lt_lt`
* `Papers.arxiv_2201_07326.tendstoInDistribution_centeredDegreeRV`,
  `Papers.arxiv_2201_07326.tendstoInDistribution_stdDegreeRV`,
  `Papers.arxiv_2201_07326.tendstoInDistribution_empStdDegreeRV`,
  `Papers.arxiv_2201_07326.tendstoInDistribution_empStdDegreeRV_one`
* `Papers.arxiv_2201_07326.bivariateCovMatrix_posDef_witness_two_three`

## Source correspondence

Source file: `main.tex` (`arXiv:2201.07326v2`, Part III):

* `main.tex:172`: `tendstoInDistribution_centeredDegreeRV`, `tendstoInDistribution_stdDegreeRV`,
  `tendstoInDistribution_empStdDegreeRV`, `tendstoInDistribution_empStdDegreeRV_one`.
* `main.tex:179-192`: `bivariateCovMatrix`, `posDef_bivariateCovMatrix`, `bivariateCorrMatrix`,
  `posDef_bivariateCorrMatrix`, `centeredDegreeVec`, `stdDegreeVec`, `empStdDegreeVec`,
  `tendstoInDistribution_centeredDegreeVec`, `tendstoInDistribution_centeredDegreeVec_of_one_lt_lt`,
  `tendstoInDistribution_stdDegreeVec`, `tendstoInDistribution_empStdDegreeVec`,
  `tendstoInDistribution_empStdDegreeVec_of_one_lt_lt`,
  `covariance_eval_multivariateGaussian_bivariateCorrMatrix`. For `main.tex:181-191`, joint
  asymptotic normality holds with the true limiting correlation matrix `bivariateCorrMatrix d₁ d₂`
  built from `degreeLimitingCorr d₁ d₂` (see `MomentAnalysis.lean` and `README.md` for
  `degreeLimitingCorr_eq` and the `(d₁, d₂) = (2, 3)` counterexample to the printed denominator).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set WithLp
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2201_07326

/-! ### 1. Limiting Bivariate Covariance and Correlation Matrices -/

/-- Limiting `2 × 2` covariance matrix of $n^{-1/2}(X_{d_1} - \mu_{d_1} n, X_{d_2} - \mu_{d_2} n)$
as $n \to \infty$. -/
noncomputable def bivariateCovMatrix (d₁ d₂ : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then degreeVarCoeff d₁ else degreeCovCoeff d₁ d₂)
    else (if j = 0 then degreeCovCoeff d₁ d₂ else degreeVarCoeff d₂)

/-- Definitional unfolding of `bivariateCovMatrix`. -/
theorem bivariateCovMatrix_def (d₁ d₂ : ℕ) :
    bivariateCovMatrix d₁ d₂ =
      Matrix.of fun i j ↦
        if i = 0 then (if j = 0 then degreeVarCoeff d₁ else degreeCovCoeff d₁ d₂)
        else (if j = 0 then degreeCovCoeff d₁ d₂ else degreeVarCoeff d₂) := by rfl

/-- `(0, 0)` entry of `bivariateCovMatrix d₁ d₂`. -/
@[simp, grind =]
theorem bivariateCovMatrix_apply_zero_zero (d₁ d₂ : ℕ) :
    bivariateCovMatrix d₁ d₂ 0 0 = degreeVarCoeff d₁ := by rfl

/-- `(0, 1)` entry of `bivariateCovMatrix d₁ d₂`. -/
@[simp, grind =]
theorem bivariateCovMatrix_apply_zero_one (d₁ d₂ : ℕ) :
    bivariateCovMatrix d₁ d₂ 0 1 = degreeCovCoeff d₁ d₂ := by rfl

/-- `(1, 0)` entry of `bivariateCovMatrix d₁ d₂`. -/
@[simp, grind =]
theorem bivariateCovMatrix_apply_one_zero (d₁ d₂ : ℕ) :
    bivariateCovMatrix d₁ d₂ 1 0 = degreeCovCoeff d₁ d₂ := by rfl

/-- `(1, 1)` entry of `bivariateCovMatrix d₁ d₂`. -/
@[simp, grind =]
theorem bivariateCovMatrix_apply_one_one (d₁ d₂ : ℕ) :
    bivariateCovMatrix d₁ d₂ 1 1 = degreeVarCoeff d₂ := by rfl

private lemma symm_matrix_fin_two (a b c : ℝ) :
    (Matrix.of fun i j : Fin 2 ↦
      if i = 0 then (if j = 0 then a else b) else (if j = 0 then b else c)).IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

private lemma dotProduct_mulVec_symm_fin_two (a b c : ℝ) (x : Fin 2 → ℝ) :
    x ⬝ᵥ (Matrix.of fun i j : Fin 2 ↦
        if i = 0 then (if j = 0 then a else b) else (if j = 0 then b else c)).mulVec x =
      a * x 0 ^ 2 + 2 * b * x 0 * x 1 + c * x 1 ^ 2 := by
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Fin.isValue, Matrix.of_apply, ↓reduceIte,
    one_ne_zero]
  ring

private lemma posDef_symm_fin_two {a b c : ℝ} (ha : 0 < a) (hdet : b ^ 2 < a * c) :
    (Matrix.of fun i j : Fin 2 ↦
      if i = 0 then (if j = 0 then a else b) else (if j = 0 then b else c)).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (symm_matrix_fin_two a b c) fun x hx ↦ ?_
  change 0 < x ⬝ᵥ _
  rw [dotProduct_mulVec_symm_fin_two]
  have hident : a * (a * x 0 ^ 2 + 2 * b * x 0 * x 1 + c * x 1 ^ 2) =
      (a * x 0 + b * x 1) ^ 2 + (a * c - b ^ 2) * x 1 ^ 2 := by ring
  have hpos_prod : 0 < a * (a * x 0 ^ 2 + 2 * b * x 0 * x 1 + c * x 1 ^ 2) := by
    rw [hident]
    by_cases hx1 : x 1 = 0
    · have hx0 : x 0 ≠ 0 := fun hx0 ↦ hx (by ext i; fin_cases i <;> assumption)
      simp only [hx1, mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      exact sq_pos_of_ne_zero (mul_ne_zero ha.ne' hx0)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _)
        (mul_pos (sub_pos.mpr hdet) (sq_pos_of_ne_zero hx1))
  exact (mul_pos_iff_of_pos_left ha).mp hpos_prod

/-- Explicit quadratic form evaluation of `bivariateCovMatrix d₁ d₂`. -/
theorem dotProduct_mulVec_bivariateCovMatrix (d₁ d₂ : ℕ) (x : Fin 2 → ℝ) :
    x ⬝ᵥ (bivariateCovMatrix d₁ d₂).mulVec x =
      degreeVarCoeff d₁ * x 0 ^ 2 + 2 * degreeCovCoeff d₁ d₂ * x 0 * x 1 +
        degreeVarCoeff d₂ * x 1 ^ 2 :=
  dotProduct_mulVec_symm_fin_two _ _ _ x

/-- For distinct positive degrees `1 ≤ d₁`, `1 ≤ d₂`, `d₁ ≠ d₂`, `bivariateCovMatrix d₁ d₂` is
strictly positive definite. -/
theorem posDef_bivariateCovMatrix {d₁ d₂ : ℕ} (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂) (hne : d₁ ≠ d₂) :
    (bivariateCovMatrix d₁ d₂).PosDef :=
  posDef_symm_fin_two (degreeVarCoeff_pos hd₁)
    (sq_degreeCovCoeff_lt_mul_degreeVarCoeff hd₁ hd₂ hne)

/-- Positive semidefiniteness of `bivariateCovMatrix d₁ d₂` for `1 ≤ d₁`, `1 ≤ d₂`, `d₁ ≠ d₂`. -/
theorem posSemidef_bivariateCovMatrix {d₁ d₂ : ℕ} (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂)
    (hne : d₁ ≠ d₂) : (bivariateCovMatrix d₁ d₂).PosSemidef :=
  (posDef_bivariateCovMatrix hd₁ hd₂ hne).posSemidef

/-- Limiting `2 × 2` correlation matrix of $(X_{d_1}, X_{d_2})$ with unit diagonal and off-diagonal
entries `degreeLimitingCorr d₁ d₂`. -/
noncomputable def bivariateCorrMatrix (d₁ d₂ : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 1 else degreeLimitingCorr d₁ d₂

/-- Definitional unfolding of `bivariateCorrMatrix`. -/
theorem bivariateCorrMatrix_def (d₁ d₂ : ℕ) :
    bivariateCorrMatrix d₁ d₂ =
      Matrix.of fun i j ↦ if i = j then 1 else degreeLimitingCorr d₁ d₂ := by rfl

/-- `(0, 0)` entry of `bivariateCorrMatrix d₁ d₂`. -/
@[simp, grind =]
theorem bivariateCorrMatrix_apply_zero_zero (d₁ d₂ : ℕ) :
    bivariateCorrMatrix d₁ d₂ 0 0 = 1 := by rfl

/-- `(0, 1)` entry of `bivariateCorrMatrix d₁ d₂`. -/
@[simp, grind =]
theorem bivariateCorrMatrix_apply_zero_one (d₁ d₂ : ℕ) :
    bivariateCorrMatrix d₁ d₂ 0 1 = degreeLimitingCorr d₁ d₂ := by rfl

/-- `(1, 0)` entry of `bivariateCorrMatrix d₁ d₂`. -/
@[simp, grind =]
theorem bivariateCorrMatrix_apply_one_zero (d₁ d₂ : ℕ) :
    bivariateCorrMatrix d₁ d₂ 1 0 = degreeLimitingCorr d₁ d₂ := by rfl

/-- `(1, 1)` entry of `bivariateCorrMatrix d₁ d₂`. -/
@[simp, grind =]
theorem bivariateCorrMatrix_apply_one_one (d₁ d₂ : ℕ) :
    bivariateCorrMatrix d₁ d₂ 1 1 = 1 := by rfl

/-- For distinct positive degrees `1 ≤ d₁`, `1 ≤ d₂`, `d₁ ≠ d₂`, `bivariateCorrMatrix d₁ d₂` is
strictly positive definite. -/
theorem posDef_bivariateCorrMatrix {d₁ d₂ : ℕ} (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂) (hne : d₁ ≠ d₂) :
    (bivariateCorrMatrix d₁ d₂).PosDef := by
  have heq : bivariateCorrMatrix d₁ d₂ = Matrix.of fun i j : Fin 2 ↦
      if i = 0 then (if j = 0 then 1 else degreeLimitingCorr d₁ d₂)
      else (if j = 0 then degreeLimitingCorr d₁ d₂ else 1) := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [heq]
  refine posDef_symm_fin_two zero_lt_one ?_
  rw [one_mul, ← sq_abs]
  exact pow_lt_one₀ (abs_nonneg _) (abs_degreeLimitingCorr_lt_one hd₁ hd₂ hne) two_ne_zero

/-- Positive semidefiniteness of `bivariateCorrMatrix d₁ d₂` for `1 ≤ d₁`, `1 ≤ d₂`, `d₁ ≠ d₂`. -/
theorem posSemidef_bivariateCorrMatrix {d₁ d₂ : ℕ} (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂)
    (hne : d₁ ≠ d₂) : (bivariateCorrMatrix d₁ d₂).PosSemidef :=
  (posDef_bivariateCorrMatrix hd₁ hd₂ hne).posSemidef

/-- Diagonal congruence transforming `bivariateCovMatrix d₁ d₂` into `bivariateCorrMatrix d₁ d₂`
for `1 ≤ d₁` and `1 ≤ d₂`. -/
theorem bivariateCorrMatrix_eq_diagonal_mul_bivariateCovMatrix {d₁ d₂ : ℕ}
    (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂) :
    (Matrix.diagonal fun i : Fin 2 ↦
        if i = 0 then (Real.sqrt (degreeVarCoeff d₁))⁻¹
        else (Real.sqrt (degreeVarCoeff d₂))⁻¹) *
      bivariateCovMatrix d₁ d₂ *
      (Matrix.diagonal fun i : Fin 2 ↦
        if i = 0 then (Real.sqrt (degreeVarCoeff d₁))⁻¹
        else (Real.sqrt (degreeVarCoeff d₂))⁻¹).transpose =
      bivariateCorrMatrix d₁ d₂ := by
  have hv₁ : 0 < degreeVarCoeff d₁ := degreeVarCoeff_pos hd₁
  have hv₂ : 0 < degreeVarCoeff d₂ := degreeVarCoeff_pos hd₂
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, Matrix.diagonal_apply,
      Matrix.transpose_apply, Fin.zero_eta, Fin.mk_one, one_ne_zero, zero_ne_one, ↓reduceIte,
      zero_mul, mul_zero, add_zero, zero_add, bivariateCovMatrix_apply_zero_zero,
      bivariateCovMatrix_apply_zero_one, bivariateCovMatrix_apply_one_zero,
      bivariateCovMatrix_apply_one_one, bivariateCorrMatrix_apply_zero_zero,
      bivariateCorrMatrix_apply_zero_one, bivariateCorrMatrix_apply_one_zero,
      bivariateCorrMatrix_apply_one_one, degreeLimitingCorr_def]
  · rw [mul_comm (Real.sqrt (degreeVarCoeff d₁))⁻¹, mul_assoc, ← mul_inv_rev,
      Real.mul_self_sqrt hv₁.le, mul_inv_cancel₀ hv₁.ne']
  · rw [Real.sqrt_mul hv₁.le]; ring
  · rw [Real.sqrt_mul hv₁.le]; ring
  · rw [mul_comm (Real.sqrt (degreeVarCoeff d₂))⁻¹, mul_assoc, ← mul_inv_rev,
      Real.mul_self_sqrt hv₂.le, mul_inv_cancel₀ hv₂.ne']

/-- Off-diagonal coordinate covariance of `multivariateGaussian 0 (bivariateCorrMatrix d₁ d₂)`
equals `degreeLimitingCorr d₁ d₂`. -/
theorem covariance_eval_multivariateGaussian_bivariateCorrMatrix {d₁ d₂ : ℕ}
    (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂) (hne : d₁ ≠ d₂) :
    ProbabilityTheory.covariance (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) (fun z ↦ z 1)
      (ProbabilityTheory.multivariateGaussian 0 (bivariateCorrMatrix d₁ d₂)) =
    degreeLimitingCorr d₁ d₂ := by
  rw [ProbabilityTheory.covariance_eval_multivariateGaussian
      (posSemidef_bivariateCorrMatrix hd₁ hd₂ hne) 0 1,
    bivariateCorrMatrix_apply_zero_one]

/-! ### 2. Prüfer--Multinomial--Conditioned Poisson Bridge and Fourier Asymptotics -/

private noncomputable def uniformFinSimplex {n : ℕ} (hn : 1 ≤ n) :
    Convexity.StdSimplex ℝ≥0 (Fin n) where
  weights := Finsupp.equivFunOnFinite.symm fun _ ↦ (n : ℝ≥0)⁻¹
  nonneg _ := bot_le
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simp only [Finsupp.coe_equivFunOnFinite_symm, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega))

private lemma uniformFinSimplex_weights_apply {n : ℕ} (hn : 1 ≤ n) (v : Fin n) :
    (uniformFinSimplex hn).weights v = (n : ℝ≥0)⁻¹ := by
  simp [uniformFinSimplex]

private lemma uniformOn_univ_eq_categoricalMeasure {n : ℕ} (hn : 1 ≤ n) :
    ProbabilityTheory.uniformOn (Set.univ : Set (Fin n)) =
      TauCeti.Probability.categoricalMeasure (uniformFinSimplex hn) := by
  apply Measure.ext_of_singleton
  intro v
  rw [ProbabilityTheory.uniformOn_univ, Measure.count_singleton, Fintype.card_fin,
    TauCeti.Probability.categoricalMeasure_singleton, uniformFinSimplex_weights_apply,
    one_div, ENNReal.coe_inv (Nat.cast_ne_zero.mpr (by omega)), ENNReal.coe_natCast]

private noncomputable def pruferCountVec {n : ℕ} (hn : 2 ≤ n) (T : LabeledTree n) : Fin n → ℕ :=
  fun v ↦ (Finset.univ.filter fun i : Fin (n - 2) ↦ pruferTreeEquiv hn T i = v).card

private lemma map_pruferCountVec_uniformTreeMeasure {n : ℕ} (hn : 2 ≤ n) :
    (uniformTreeMeasure n).map (pruferCountVec hn) =
      ProbabilityTheory.cond (Measure.pi fun _ : Fin n ↦ poissonMeasure 1)
        {k : Fin n → ℕ | ∑ v, k v = n - 2} := by
  have hn1 : 1 ≤ n := by omega
  let cnt : (Fin (n - 2) → Fin n) → (Fin n → ℕ) :=
    fun x v ↦ (Finset.univ.filter fun i : Fin (n - 2) ↦ x i = v).card
  have hcomp : pruferCountVec hn = cnt ∘ pruferTreeEquiv hn := rfl
  rw [hcomp, ← Measure.map_map Measurable.of_discrete Measurable.of_discrete,
    (measurePreserving_pruferTreeEquiv hn).map_eq]
  simp_rw [uniformOn_univ_eq_categoricalMeasure hn1]
  rw [TauCeti.Probability.map_card_filter_pi_categoricalMeasure, Fintype.card_fin]
  symm
  refine TauCeti.Probability.cond_pi_poissonMeasure (r := fun _ : Fin n ↦ (1 : ℝ≥0))
    (uniformFinSimplex hn1) (fun v ↦ ?_) (n - 2)
  rw [uniformFinSimplex_weights_apply hn1, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_one, one_div]

private lemma pi_poissonMeasure_one_apply_sum_eq {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    (Measure.pi fun _ : Fin n ↦ poissonMeasure 1) {k : Fin n → ℕ | ∑ v, k v = m} =
      poissonMeasure (n : ℝ≥0) {m} := by
  have hrate : ∀ v : Fin n, (n : ℝ≥0) * (uniformFinSimplex hn).weights v = 1 := fun v ↦ by
    rw [uniformFinSimplex_weights_apply hn, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega))]
  have hrest := congrArg (fun μ : Measure (Fin n → ℕ) ↦ μ Set.univ)
    (TauCeti.Probability.restrict_pi_poissonMeasure_mul_weights (n : ℝ≥0) (uniformFinSimplex hn) m)
  simp_rw [hrate] at hrest
  have : IsProbabilityMeasure (TauCeti.Probability.multinomialMeasure m (uniformFinSimplex hn)) :=
    TauCeti.Probability.isProbabilityMeasure_multinomialMeasure m (uniformFinSimplex hn)
  simpa [Measure.restrict_apply_univ, smul_eq_mul] using hrest

private lemma pi_poissonMeasure_one_real_sum_eq {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    (Measure.pi fun _ : Fin n ↦ poissonMeasure 1).real {k : Fin n → ℕ | ∑ v, k v = m} =
      (poissonMeasure (n : ℝ≥0)).real {m} := by
  rw [measureReal_def, measureReal_def, pi_poissonMeasure_one_apply_sum_eq hn m]

private lemma tendsto_sqrt_two_pi_mul_poissonMeasure_real_sub_two :
    Tendsto (fun m : ℕ ↦ Real.sqrt (2 * Real.pi * ((m + 2 : ℕ) : ℝ)) *
      (poissonMeasure ((m + 2 : ℕ) : ℝ≥0)).real {m}) atTop (𝓝 1) := by
  have hratio : Tendsto (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ)) atTop (𝓝 1) := by
    have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1))
    rw [sub_zero] at h1
    refine h1.congr fun m ↦ ?_
    dsimp only [Function.comp_def]
    have hm2 : ((m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    push_cast at hm2 ⊢; field_simp; ring
  have hstirling : Tendsto (fun m : ℕ ↦ Real.sqrt Real.pi / Stirling.stirlingSeq (m + 2))
      atTop (𝓝 1) := by
    have hs := Stirling.tendsto_stirlingSeq_sqrt_pi.comp (tendsto_add_atTop_nat 2)
    have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hq := (tendsto_const_nhds (x := Real.sqrt Real.pi)).div hs hpi
    rwa [div_self hpi] at hq
  have hmul := hratio.mul hstirling; rw [mul_one] at hmul
  refine hmul.congr fun m ↦ ?_
  set N : ℕ := m + 2
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hfac_pos : (0 : ℝ) < (m.factorial : ℝ) := by positivity
  have he_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  rw [poissonMeasure_real_singleton, NNReal.coe_natCast, Stirling.stirlingSeq]
  have hN_fac : (N.factorial : ℝ) = (N : ℝ) * ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) := by
    dsimp only [N]; rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
  have hN_pow : ((N : ℝ) / Real.exp 1) ^ N =
      Real.exp (-(N : ℝ)) * (N : ℝ) ^ m * (N : ℝ) ^ 2 := by
    rw [div_pow, Real.exp_neg, ← Real.exp_nat_mul, mul_one,
      show (N : ℝ) ^ N = (N : ℝ) ^ m * (N : ℝ) ^ 2 by dsimp only [N]; rw [pow_add]]
    field_simp
  rw [hN_fac, hN_pow, show 2 * Real.pi * (N : ℝ) = Real.pi * (2 * (N : ℝ)) by ring,
    Real.sqrt_mul Real.pi_pos.le]
  have hsqrt2N : Real.sqrt (2 * (N : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hexpN : Real.exp (-(N : ℝ)) ≠ 0 := (Real.exp_pos _).ne'
  have hNm : (N : ℝ) ^ m ≠ 0 := pow_ne_zero m hN_pos.ne'
  field_simp

private lemma norm_cexp_I_mul_real (a : ℝ) : ‖Complex.exp (Complex.I * (a : ℂ))‖ = 1 := by
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

private noncomputable def tiltedPoissonChar (Z : ℕ → ℝ) (N : ℕ) (s : ℝ) : ℂ :=
  ∫ y : ℕ, Complex.exp (Complex.I * ((Z y / Real.sqrt (N : ℝ) + s * ((y : ℝ) - 1) : ℝ) : ℂ))
    ∂poissonMeasure 1

private lemma cond_integral_cexp_eq_fourier_integral (Z : ℕ → ℝ) (m : ℕ) :
    let N := m + 2
    let r := Real.sqrt (N : ℝ)
    let P_N : Measure (Fin N → ℕ) := Measure.pi fun _ : Fin N ↦ poissonMeasure 1
    let A_N : Set (Fin N → ℕ) := {k : Fin N → ℕ | ∑ v, k v = m}
    (∫ k, Complex.exp (Complex.I * (((∑ v : Fin N, Z (k v)) / r : ℝ) : ℂ))
        ∂ProbabilityTheory.cond P_N A_N) =
      (((Real.sqrt (2 * Real.pi * (N : ℝ)) * (poissonMeasure (N : ℝ≥0)).real {m})⁻¹ *
          (Real.sqrt (2 * Real.pi))⁻¹ : ℝ) : ℂ) *
        ∫ u : ℝ,
          (Set.Icc (-Real.pi * r) (Real.pi * r)).indicator
            (fun u ↦
              Complex.exp (2 * Complex.I * ((u / r : ℝ) : ℂ)) *
                (tiltedPoissonChar Z N (u / r)) ^ N)
            u := by
  intro N r P_N A_N
  have hN1 : 1 ≤ N := by omega
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
  let μI : Measure ℝ := volume.restrict (Set.Icc (-Real.pi) Real.pi)
  have : IsFiniteMeasure μI := isFiniteMeasure_restrict.mpr measure_Icc_lt_top.ne
  let g : (Fin N → ℕ) → ℂ :=
    fun k ↦ Complex.exp (Complex.I * (((∑ v : Fin N, Z (k v)) / r : ℝ) : ℂ))
  let Δ : (Fin N → ℕ) → ℤ := fun k ↦ (∑ v : Fin N, (k v : ℤ)) - (m : ℤ)
  let F : ℝ → (Fin N → ℕ) → ℂ :=
    fun s k ↦ g k * Complex.exp (Complex.I * (s : ℂ) * (Δ k : ℂ))
  have hF_meas : Measurable (Function.uncurry F) := by
    have hg_meas : Measurable (fun p : ℝ × (Fin N → ℕ) ↦ g p.2) :=
      (measurable_of_countable g).comp measurable_snd
    have hs_meas : Measurable (fun p : ℝ × (Fin N → ℕ) ↦ (p.1 : ℂ)) :=
      Complex.continuous_ofReal.measurable.comp measurable_fst
    have hΔ_meas : Measurable (fun p : ℝ × (Fin N → ℕ) ↦ (Δ p.2 : ℂ)) :=
      (measurable_of_countable fun k ↦ (Δ k : ℂ)).comp measurable_snd
    exact hg_meas.mul (Complex.continuous_exp.measurable.comp ((measurable_const.mul hs_meas).mul
      hΔ_meas))
  have hF_int : Integrable (Function.uncurry F) (μI.prod P_N) := by
    refine Integrable.of_bound hF_meas.aestronglyMeasurable 1 (ae_of_all _ fun p ↦ ?_)
    dsimp only [Function.uncurry, F, g]
    rw [norm_mul, norm_cexp_I_mul_real, one_mul,
      show Complex.I * (p.1 : ℂ) * (Δ p.2 : ℂ) =
        Complex.I * ((p.1 * (Δ p.2 : ℝ) : ℝ) : ℂ) by push_cast; ring,
      norm_cexp_I_mul_real]
  have hswap := MeasureTheory.integral_integral_swap hF_int
  have hinner_s : ∀ k : Fin N → ℕ,
      ∫ s, F s k ∂μI = A_N.indicator (fun k ↦ g k * (2 * Real.pi : ℂ)) k := fun k ↦ by
    change ∫ s in Set.Icc (-Real.pi) Real.pi,
      g k * Complex.exp (Complex.I * (s : ℂ) * (Δ k : ℂ)) = _
    rw [integral_const_mul, ProbabilityTheory.setIntegral_Icc_cexp_I_mul_intCast (Δ k)]
    have hΔ0 : Δ k = 0 ↔ k ∈ A_N := by
      simp only [Δ, A_N, Set.mem_ofPred_eq, sub_eq_zero]
      rw [← Nat.cast_sum, Nat.cast_inj]
    by_cases hk : k ∈ A_N
    · rw [ite_eq_left (hΔ0.mpr hk), Set.indicator_of_mem hk]
    · rw [ite_eq_right (mt hΔ0.mp hk), mul_zero, Set.indicator_of_notMem hk]
  have hA_meas : MeasurableSet A_N := measurable_of_countable (fun k : Fin N → ℕ ↦ ∑ v, k v)
    (measurableSet_singleton m)
  have h_lhs_swap : ∫ k, ∫ s, F s k ∂μI ∂P_N = (∫ k in A_N, g k ∂P_N) * (2 * Real.pi : ℂ) := by
    simp_rw [hinner_s]
    rw [integral_indicator hA_meas, integral_mul_const]
  have hinner_k : ∀ s : ℝ,
      ∫ k, F s k ∂P_N =
        Complex.exp (2 * Complex.I * (s : ℂ)) * (tiltedPoissonChar Z N s) ^ N := fun s ↦ by
    let h : ℝ → ℕ → ℂ := fun s y ↦
      Complex.exp (Complex.I * ((Z y / r + s * ((y : ℝ) - 1) : ℝ) : ℂ))
    have hfact : ∀ k : Fin N → ℕ,
        F s k = Complex.exp (2 * Complex.I * (s : ℂ)) * ∏ v : Fin N, h s (k v) := fun k ↦ by
      dsimp only [F, g, h, Δ]
      rw [← Complex.exp_add, ← Complex.exp_sum, ← Complex.exp_add]
      congr 1
      have hcard : ∑ _v : Fin N, (1 : ℂ) = (m : ℂ) + 2 := by simp [N]
      push_cast
      rw [Finset.sum_div]
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum, sub_eq_add_neg,
        Finset.sum_add_distrib, Finset.sum_neg_distrib, hcard]
      ring
    simp_rw [hfact]
    rw [integral_const_mul,
      MeasureTheory.integral_fintype_prod_eq_prod (f := fun _ : Fin N ↦ h s),
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rfl
  have hset_eq : ∫ k in A_N, g k ∂P_N =
      (2 * (Real.pi : ℂ))⁻¹ *
        ∫ s in Set.Icc (-Real.pi) Real.pi,
          Complex.exp (2 * Complex.I * (s : ℂ)) * (tiltedPoissonChar Z N s) ^ N := by
    have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 :=
      mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    have heq : (∫ k in A_N, g k ∂P_N) * (2 * Real.pi : ℂ) =
        ∫ s in Set.Icc (-Real.pi) Real.pi,
          Complex.exp (2 * Complex.I * (s : ℂ)) * (tiltedPoissonChar Z N s) ^ N := by
      rw [← h_lhs_swap, ← hswap]
      simp_rw [hinner_k]; rfl
    rw [← heq, mul_comm _ (2 * (Real.pi : ℂ)), inv_mul_cancel_left₀ h2pi]
  have hcond : ∫ k, g k ∂ProbabilityTheory.cond P_N A_N =
      ((P_N.real A_N)⁻¹ : ℂ) * ∫ k in A_N, g k ∂P_N := by
    rw [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, ← measureReal_def,
      Complex.real_smul]
    push_cast; rfl
  let H : ℝ → ℂ := fun s ↦ Complex.exp (2 * Complex.I * (s : ℂ)) * (tiltedPoissonChar Z N s) ^ N
  have hcov : ∫ s in Set.Icc (-Real.pi) Real.pi, H s =
      ((r⁻¹ : ℝ) : ℂ) *
        ∫ u : ℝ, (Set.Icc (-Real.pi * r) (Real.pi * r)).indicator (fun u ↦ H (u / r)) u := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
    have hdiv := intervalIntegral.inv_smul_integral_comp_div (f := H)
      (a := -Real.pi * r) (b := Real.pi * r) r
    rw [mul_div_cancel_right₀ _ hr_pos.ne', mul_div_cancel_right₀ _ hr_pos.ne'] at hdiv
    rw [← hdiv, Complex.real_smul,
      intervalIntegral.integral_of_le (by nlinarith [Real.pi_pos, hr_pos]),
      ← MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← MeasureTheory.integral_indicator measurableSet_Icc]
  rw [hcond, pi_poissonMeasure_one_real_sum_eq hN1 m, hset_eq, hcov, ← mul_assoc, ← mul_assoc]
  congr 1
  set p := (poissonMeasure (N : ℝ≥0)).real {m}
  have hp_pos : 0 < p := poissonMeasure_real_singleton_pos m (by positivity)
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have hsqrt_split : Real.sqrt (2 * Real.pi * (N : ℝ)) = Real.sqrt (2 * Real.pi) * r :=
    Real.sqrt_mul h2pi_pos.le (N : ℝ)
  push_cast
  have hreal : p⁻¹ * (2 * Real.pi)⁻¹ * r⁻¹ =
      (Real.sqrt (2 * Real.pi * (N : ℝ)) * p)⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ := by
    rw [hsqrt_split]
    have hs2pi : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr h2pi_pos).ne'
    field_simp
    exact Real.sq_sqrt h2pi_pos.le
  exact_mod_cast hreal

/-! ### 3. Poisson Indicator Moments, Uniform Two-Atom Tail, and Bivariate CLT -/

private lemma integral_ite_eq_poissonMeasure_one (k : ℕ) (f : ℕ → ℝ) :
    ∫ y : ℕ, (if y = k then (1 : ℝ) else 0) * f y ∂poissonMeasure 1 =
      (Real.exp (-1) / (k.factorial : ℝ)) * f k := by
  have heq : (fun y : ℕ ↦ (if y = k then (1 : ℝ) else 0) * f y) =
      ({k} : Set ℕ).indicator (fun _ ↦ f k) := by
    ext y; by_cases hy : y = k <;> simp [hy]
  rw [heq, integral_indicator (measurableSet_singleton k), setIntegral_const, smul_eq_mul,
    poissonMeasure_real_singleton, NNReal.coe_one, one_pow, mul_one]

private lemma integrable_linear_poissonMeasure_one (Z : ℕ → ℝ) (hZ_bdd : ∃ B, ∀ y, |Z y| ≤ B)
    (u : ℝ) :
    Integrable (fun y : ℕ ↦ Z y + u * ((y : ℝ) - 1)) (poissonMeasure 1) ∧
      Integrable (fun y : ℕ ↦ (Z y + u * ((y : ℝ) - 1)) ^ 2) (poissonMeasure 1) := by
  obtain ⟨B, hB⟩ := hZ_bdd
  have hZ_int : Integrable Z (poissonMeasure 1) :=
    Integrable.of_bound (measurable_of_countable Z).aestronglyMeasurable B
      (ae_of_all _ fun y ↦ by simpa [Real.norm_eq_abs] using hB y)
  have hy1 : Integrable (fun y : ℕ ↦ (y : ℝ)) (poissonMeasure 1) := by
    simpa using TauCeti.Probability.integrable_natCast_rpow_poissonMeasure 1 zero_le_one
  have hy2 : Integrable (fun y : ℕ ↦ (y : ℝ) ^ 2) (poissonMeasure 1) := by
    simpa using TauCeti.Probability.integrable_natCast_rpow_poissonMeasure 1
      (by norm_num : (0 : ℝ) ≤ 2)
  have hlin : Integrable (fun y : ℕ ↦ Z y + u * ((y : ℝ) - 1)) (poissonMeasure 1) :=
    hZ_int.add ((hy1.sub (integrable_const 1)).const_mul u)
  refine ⟨hlin, ?_⟩
  have hdom : Integrable
      (fun y : ℕ ↦ 2 * B ^ 2 + 4 * u ^ 2 * (y : ℝ) ^ 2 + 4 * u ^ 2) (poissonMeasure 1) :=
    ((integrable_const (2 * B ^ 2)).add (hy2.const_mul (4 * u ^ 2))).add
      (integrable_const (4 * u ^ 2))
  refine hdom.mono' ((measurable_of_countable _).aestronglyMeasurable) (ae_of_all _ fun y ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have hZy_sq : Z y ^ 2 ≤ B ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hB y) 2
  nlinarith [sq_nonneg (Z y - u * ((y : ℝ) - 1)), sq_nonneg ((y : ℝ) + 1)]

private lemma integral_sub_one_poissonMeasure_one :
    ∫ y : ℕ, ((y : ℝ) - 1) ∂poissonMeasure 1 = 0 := by
  have hy1 : Integrable (fun y : ℕ ↦ (y : ℝ)) (poissonMeasure 1) := by
    simpa using TauCeti.Probability.integrable_natCast_rpow_poissonMeasure 1 zero_le_one
  rw [integral_sub hy1 (integrable_const 1), TauCeti.Probability.integral_natCast_poissonMeasure 1]
  simp

private lemma integral_sq_sub_one_poissonMeasure_one :
    ∫ y : ℕ, ((y : ℝ) - 1) ^ 2 ∂poissonMeasure 1 = 1 := by
  have hy1 : Integrable (fun y : ℕ ↦ (y : ℝ)) (poissonMeasure 1) := by
    simpa using TauCeti.Probability.integrable_natCast_rpow_poissonMeasure 1 zero_le_one
  have hy2 : Integrable (fun y : ℕ ↦ (y : ℝ) ^ 2) (poissonMeasure 1) := by
    simpa using TauCeti.Probability.integrable_natCast_rpow_poissonMeasure 1
      (by norm_num : (0 : ℝ) ≤ 2)
  have hsq2 : ∫ y : ℕ, (y : ℝ) ^ 2 ∂poissonMeasure 1 = 2 := by
    have h := TauCeti.Probability.integral_sq_map_cast_poissonMeasure 1
    rw [integral_map (by fun_prop) (by fun_prop)] at h; norm_num at h; exact h
  have hexp : (fun y : ℕ ↦ ((y : ℝ) - 1) ^ 2) = fun y : ℕ ↦ (y : ℝ) ^ 2 - 2 * (y : ℝ) + 1 := by
    ext y; ring
  have hsub_int : Integrable (fun y : ℕ ↦ (y : ℝ) ^ 2 - 2 * (y : ℝ)) (poissonMeasure 1) :=
    hy2.sub (hy1.const_mul 2)
  rw [hexp, integral_add (f := fun y : ℕ ↦ (y : ℝ) ^ 2 - 2 * (y : ℝ)) hsub_int
      (integrable_const 1),
    integral_sub hy2 (hy1.const_mul 2), integral_const_mul, hsq2,
    TauCeti.Probability.integral_natCast_poissonMeasure 1]
  simp

private lemma moments_degreeLinearZ {d₁ d₂ : ℕ} (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂) (hne : d₁ ≠ d₂)
    (c₁ c₂ u : ℝ) :
    let μW : ℝ := c₁ * degreeMeanCoeff d₁ + c₂ * degreeMeanCoeff d₂
    let Z : ℕ → ℝ := fun y ↦ (c₁ * (if y = d₁ - 1 then 1 else 0) +
      c₂ * (if y = d₂ - 1 then 1 else 0)) - μW
    let β : ℝ := c₁ * degreeMeanCoeff d₁ * (((d₁ - 1 : ℕ) : ℝ) - 1) +
      c₂ * degreeMeanCoeff d₂ * (((d₂ - 1 : ℕ) : ℝ) - 1)
    let q : ℝ := degreeVarCoeff d₁ * c₁ ^ 2 + 2 * degreeCovCoeff d₁ d₂ * c₁ * c₂ +
      degreeVarCoeff d₂ * c₂ ^ 2
    (∫ y : ℕ, (Z y + u * ((y : ℝ) - 1)) ∂poissonMeasure 1 = 0) ∧
      (∫ y : ℕ, (Z y + u * ((y : ℝ) - 1)) ^ 2 ∂poissonMeasure 1 = q + (u + β) ^ 2) := by
  intro μW Z β q
  let W : ℕ → ℝ := fun y ↦
    c₁ * (if y = d₁ - 1 then 1 else 0) + c₂ * (if y = d₂ - 1 then 1 else 0)
  set ρ := poissonMeasure 1
  have hk_ne : d₁ - 1 ≠ d₂ - 1 := by omega
  have hind_int (k : ℕ) : Integrable (fun y : ℕ ↦ if y = k then (1 : ℝ) else 0) ρ :=
    Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable 1
      (ae_of_all _ fun y ↦ by split_ifs <;> simp)
  have hind_eval (d : ℕ) :
      ∫ y : ℕ, (if y = d - 1 then (1 : ℝ) else 0) ∂ρ = degreeMeanCoeff d := by
    simpa [degreeMeanCoeff_def] using integral_ite_eq_poissonMeasure_one (d - 1) (fun _ ↦ 1)
  have hW_int : Integrable W ρ :=
    ((hind_int (d₁ - 1)).const_mul c₁).add ((hind_int (d₂ - 1)).const_mul c₂)
  have hW_mean : ∫ y : ℕ, W y ∂ρ = μW := by
    dsimp only [W, μW]
    rw [integral_add ((hind_int _).const_mul c₁) ((hind_int _).const_mul c₂),
      integral_const_mul, integral_const_mul, hind_eval d₁, hind_eval d₂]
  have hZ_int : Integrable Z ρ := hW_int.sub (integrable_const μW)
  have hZ_mean : ∫ y : ℕ, Z y ∂ρ = 0 := by
    change ∫ y : ℕ, (W y - μW) ∂ρ = 0
    rw [integral_sub hW_int (integrable_const μW), hW_mean, integral_const, probReal_univ,
      one_smul, sub_self]
  have hy1 : Integrable (fun y : ℕ ↦ (y : ℝ)) ρ := by
    simpa using TauCeti.Probability.integrable_natCast_rpow_poissonMeasure 1 zero_le_one
  have hy_sub_int : Integrable (fun y : ℕ ↦ (y : ℝ) - 1) ρ := hy1.sub (integrable_const 1)
  refine ⟨by
    rw [integral_add hZ_int (hy_sub_int.const_mul u), hZ_mean, integral_const_mul,
      integral_sub_one_poissonMeasure_one, mul_zero, add_zero], ?_⟩
  have hW_sq_eq : ∀ y : ℕ,
      W y ^ 2 = c₁ ^ 2 * (if y = d₁ - 1 then (1 : ℝ) else 0) +
        c₂ ^ 2 * (if y = d₂ - 1 then (1 : ℝ) else 0) := fun y ↦ by
    dsimp only [W]; split_ifs with h1 h2 <;> first | omega | ring
  have hW_sq_int : Integrable (fun y : ℕ ↦ W y ^ 2) ρ := by
    simp_rw [hW_sq_eq]
    exact ((hind_int _).const_mul (c₁ ^ 2)).add ((hind_int _).const_mul (c₂ ^ 2))
  have hW_sq_eval : ∫ y : ℕ, W y ^ 2 ∂ρ =
      c₁ ^ 2 * degreeMeanCoeff d₁ + c₂ ^ 2 * degreeMeanCoeff d₂ := by
    simp_rw [hW_sq_eq]
    rw [integral_add ((hind_int _).const_mul _) ((hind_int _).const_mul _),
      integral_const_mul, integral_const_mul, hind_eval d₁, hind_eval d₂]
  have hZ_sq_eq : (fun y : ℕ ↦ Z y ^ 2) = fun y : ℕ ↦ (W y ^ 2 - 2 * μW * W y) + μW ^ 2 := by
    ext y; dsimp only [Z, W]; ring
  have hW_sub_int : Integrable (fun y : ℕ ↦ W y ^ 2 - 2 * μW * W y) ρ :=
    hW_sq_int.sub (hW_int.const_mul (2 * μW))
  have hZ_sq_int : Integrable (fun y : ℕ ↦ Z y ^ 2) ρ := by
    rw [hZ_sq_eq]; exact hW_sub_int.add (integrable_const (μW ^ 2))
  have hZ_sq_eval : ∫ y : ℕ, Z y ^ 2 ∂ρ =
      c₁ ^ 2 * degreeMeanCoeff d₁ + c₂ ^ 2 * degreeMeanCoeff d₂ - μW ^ 2 := by
    rw [hZ_sq_eq, integral_add (f := fun y : ℕ ↦ W y ^ 2 - 2 * μW * W y) hW_sub_int
        (integrable_const _),
      integral_sub hW_sq_int (hW_int.const_mul (2 * μW)), integral_const_mul, hW_sq_eval, hW_mean,
      integral_const, probReal_univ, one_smul]; ring
  have hind_mul_int (k : ℕ) :
      Integrable (fun y : ℕ ↦ (if y = k then (1 : ℝ) else 0) * ((y : ℝ) - 1)) ρ :=
    Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable (|(k : ℝ) - 1|)
      (ae_of_all _ fun y ↦ by split_ifs with hy <;> simp [hy])
  let C_sum : ℕ → ℝ := fun y ↦
    c₁ * ((if y = d₁ - 1 then (1 : ℝ) else 0) * ((y : ℝ) - 1)) +
      c₂ * ((if y = d₂ - 1 then (1 : ℝ) else 0) * ((y : ℝ) - 1))
  have hC_sum_int : Integrable C_sum ρ :=
    ((hind_mul_int _).const_mul c₁).add ((hind_mul_int _).const_mul c₂)
  have hZ_cross_eq : (fun y : ℕ ↦ Z y * ((y : ℝ) - 1)) =
      fun y : ℕ ↦ C_sum y - μW * ((y : ℝ) - 1) := by ext y; dsimp only [Z, C_sum]; ring
  have hZ_cross_int : Integrable (fun y : ℕ ↦ Z y * ((y : ℝ) - 1)) ρ := by
    rw [hZ_cross_eq]; exact hC_sum_int.sub (hy_sub_int.const_mul μW)
  have hZ_cross_eval : ∫ y : ℕ, Z y * ((y : ℝ) - 1) ∂ρ = β := by
    rw [hZ_cross_eq, integral_sub hC_sum_int (hy_sub_int.const_mul μW)]; dsimp only [C_sum]
    rw [integral_add ((hind_mul_int _).const_mul c₁) ((hind_mul_int _).const_mul c₂),
      integral_const_mul, integral_const_mul, integral_const_mul,
      integral_ite_eq_poissonMeasure_one (d₁ - 1), integral_ite_eq_poissonMeasure_one (d₂ - 1),
      integral_sub_one_poissonMeasure_one, mul_zero, sub_zero,
      ← degreeMeanCoeff_def, ← degreeMeanCoeff_def]; dsimp only [β]; ring
  have hy_sq_int : Integrable (fun y : ℕ ↦ ((y : ℝ) - 1) ^ 2) ρ := by
    have hy2 : Integrable (fun y : ℕ ↦ (y : ℝ) ^ 2) ρ := by
      simpa using TauCeti.Probability.integrable_natCast_rpow_poissonMeasure 1
        (by norm_num : (0 : ℝ) ≤ 2)
    have hexp : (fun y : ℕ ↦ ((y : ℝ) - 1) ^ 2) =
        fun y : ℕ ↦ (y : ℝ) ^ 2 - 2 * ((y : ℝ) - 1) - 1 := by ext y; ring
    rw [hexp]; exact (hy2.sub (hy_sub_int.const_mul 2)).sub (integrable_const 1)
  let Q₁₂ : ℕ → ℝ := fun y ↦ Z y ^ 2 + (2 * u) * (Z y * ((y : ℝ) - 1))
  have hQ₁₂_int : Integrable Q₁₂ ρ := hZ_sq_int.add (hZ_cross_int.const_mul (2 * u))
  have hexpand : (fun y : ℕ ↦ (Z y + u * ((y : ℝ) - 1)) ^ 2) =
      fun y : ℕ ↦ Q₁₂ y + u ^ 2 * ((y : ℝ) - 1) ^ 2 := by ext y; dsimp only [Q₁₂]; ring
  rw [hexpand, integral_add hQ₁₂_int (hy_sq_int.const_mul (u ^ 2))]; dsimp only [Q₁₂]
  rw [integral_add hZ_sq_int (hZ_cross_int.const_mul (2 * u)),
    integral_const_mul, integral_const_mul, hZ_sq_eval, hZ_cross_eval,
    integral_sq_sub_one_poissonMeasure_one]
  suffices hvar_id : c₁ ^ 2 * degreeMeanCoeff d₁ + c₂ ^ 2 * degreeMeanCoeff d₂ - μW ^ 2 =
      q + β ^ 2 by rw [hvar_id]; ring
  dsimp only [μW, q, β]
  rw [degreeVarCoeff_def, degreeVarCoeff_def, degreeCovCoeff_def, degreeMeanCoeff_def,
    degreeMeanCoeff_def, Nat.cast_sub hd₁, Nat.cast_sub hd₂, Nat.cast_one, Real.exp_neg 2,
    Real.exp_neg 1, show Real.exp 2 = Real.exp (1 + 1) by norm_num, Real.exp_add]
  have hf1 : ((d₁ - 1).factorial : ℝ) ≠ 0 := by positivity
  have hf2 : ((d₂ - 1).factorial : ℝ) ≠ 0 := by positivity
  have he1 : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
  field_simp; ring

private lemma tendsto_tiltedPoissonChar_pow {Z : ℕ → ℝ} (hZ_bdd : ∃ B, ∀ y, |Z y| ≤ B)
    {u V : ℝ} (hV_nn : 0 ≤ V)
    (hmean : ∫ y : ℕ, (Z y + u * ((y : ℝ) - 1)) ∂poissonMeasure 1 = 0)
    (hsq : ∫ y : ℕ, (Z y + u * ((y : ℝ) - 1)) ^ 2 ∂poissonMeasure 1 = V) :
    Tendsto
      (fun m : ℕ ↦
        tiltedPoissonChar Z (m + 2) (u / Real.sqrt ((m + 2 : ℕ) : ℝ)) ^ (m + 2))
      atTop (𝓝 (Complex.exp (-((V / 2 : ℝ) : ℂ)))) := by
  set ρ := poissonMeasure 1
  let ξ : ℕ → ℝ := fun y ↦ Z y + u * ((y : ℝ) - 1)
  have hξ_int := integrable_linear_poissonMeasure_one Z hZ_bdd u
  rcases eq_or_lt_of_le hV_nn with rfl | hV_pos
  · have hae_sq : ∀ᵐ y ∂ρ, ξ y ^ 2 = 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _) hξ_int.2).mp hsq
    have hae : ∀ᵐ y ∂ρ, ξ y = 0 := hae_sq.mono fun _ hy ↦ sq_eq_zero_iff.mp hy
    have hφ1 : ∀ N : ℕ, 1 ≤ N → tiltedPoissonChar Z N (u / Real.sqrt (N : ℝ)) = 1 := fun N hN ↦ by
      have hr : Real.sqrt (N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      rw [tiltedPoissonChar]
      have hcongr : ∀ᵐ y ∂ρ,
          Complex.exp (Complex.I * ((Z y / Real.sqrt (N : ℝ) +
              (u / Real.sqrt (N : ℝ)) * ((y : ℝ) - 1) : ℝ) : ℂ)) = 1 := by
        filter_upwards [hae] with y hy
        have hlin : Z y / Real.sqrt (N : ℝ) + (u / Real.sqrt (N : ℝ)) * ((y : ℝ) - 1) =
            ξ y / Real.sqrt (N : ℝ) := by dsimp only [ξ]; ring
        rw [hlin, hy, zero_div, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
      rw [integral_congr_ae hcongr, integral_const, probReal_univ, one_smul]
    simp only [zero_div, Complex.ofReal_zero, neg_zero, Complex.exp_zero]
    exact tendsto_const_nhds.congr fun m ↦ by rw [hφ1 (m + 2) (by omega), one_pow]
  · let X : ℕ → ℝ := fun y ↦ ξ y / Real.sqrt V
    have hsV_ne : Real.sqrt V ≠ 0 := (Real.sqrt_pos.mpr hV_pos).ne'
    have hX_aem : AEMeasurable X ρ := (measurable_of_countable X).aemeasurable
    have hX_mean : ρ[X] = 0 := by dsimp only [X]; rw [integral_div, hmean, zero_div]
    have hX_sq : ρ[X ^ 2] = 1 := by
      have heq : X ^ 2 = fun y : ℕ ↦ ξ y ^ 2 / V := by
        ext y; simp only [Pi.pow_apply, X, div_pow, Real.sq_sqrt hV_pos.le]
      rw [heq, integral_div, hsq, div_self hV_pos.ne']
    have hlim := (ProbabilityTheory.tendsto_charFun_inv_sqrt_mul_pow hX_aem hX_mean hX_sq
      (Real.sqrt V)).comp (tendsto_add_atTop_nat 2)
    have htarget : Complex.exp (-(Real.sqrt V : ℂ) ^ 2 / 2) =
        Complex.exp (-((V / 2 : ℝ) : ℂ)) := by
      congr 1; rw [← Complex.ofReal_pow, Real.sq_sqrt hV_pos.le]; push_cast; ring
    rw [htarget] at hlim
    refine hlim.congr fun m ↦ ?_
    dsimp only [Function.comp_def]
    congr 1
    set N := m + 2
    have hr_ne : Real.sqrt (N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    rw [charFun_apply_real, integral_map hX_aem (by fun_prop), tiltedPoissonChar]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only [X, ξ]
    congr 1
    have hreal : ((Real.sqrt (N : ℝ))⁻¹ * Real.sqrt V) *
        ((Z y + u * ((y : ℝ) - 1)) / Real.sqrt V) =
        Z y / Real.sqrt (N : ℝ) + (u / Real.sqrt (N : ℝ)) * ((y : ℝ) - 1) := by field_simp
    rw [← Complex.ofReal_mul, hreal]; ring

private lemma norm_tiltedPoissonChar_le_exp_neg_mul_sq {Z : ℕ → ℝ} {m₀ : ℕ} {μW : ℝ}
    (hm₀ : Z m₀ = -μW) (hm₁ : Z (m₀ + 1) = -μW) :
    let p₁ := (poissonMeasure 1).real {m₀}
    let p₂ := (poissonMeasure 1).real {m₀ + 1}
    let c₀ := 2 * p₁ * p₂ / (Real.pi ^ 2 * (p₁ + p₂))
    0 < c₀ ∧ ∀ {N : ℕ}, 1 ≤ N → ∀ {s : ℝ}, |s| ≤ Real.pi →
      ‖tiltedPoissonChar Z N s‖ ≤ Real.exp (-(c₀ * s ^ 2)) := by
  intro p₁ p₂ c₀
  set ρ := poissonMeasure 1
  have hp₁ : 0 < p₁ := poissonMeasure_real_singleton_pos m₀ zero_lt_one
  have hp₂ : 0 < p₂ := poissonMeasure_real_singleton_pos (m₀ + 1) zero_lt_one
  have hc₀ : 0 < c₀ := by dsimp only [c₀]; positivity
  refine ⟨hc₀, fun {N} _ {s} hs ↦ ?_⟩
  set r := Real.sqrt (N : ℝ)
  set A₁ : Set ℕ := {m₀}
  set A₂ : Set ℕ := {m₀ + 1}
  have hA₁ : MeasurableSet A₁ := measurableSet_singleton m₀
  have hA₂ : MeasurableSet A₂ := measurableSet_singleton (m₀ + 1)
  have hdisj : Disjoint A₁ A₂ := Set.disjoint_singleton.mpr (by omega)
  set A₁₂ : Set ℕ := A₁ ∪ A₂
  have hA₁₂ : MeasurableSet A₁₂ := hA₁.union hA₂
  let f : ℕ → ℂ :=
    fun y ↦ Complex.exp (Complex.I * ((Z y / r + s * ((y : ℝ) - 1) : ℝ) : ℂ))
  have hf_int : Integrable f ρ :=
    Integrable.of_bound (measurable_of_countable f).aestronglyMeasurable 1
      (ae_of_all _ fun y ↦ (norm_cexp_I_mul_real _).le)
  have hsplit : tiltedPoissonChar Z N s =
      (∫ y in A₁, f y ∂ρ) + (∫ y in A₂, f y ∂ρ) + ∫ y in A₁₂ᶜ, f y ∂ρ := by
    rw [tiltedPoissonChar, ← setIntegral_union hdisj hA₂ hf_int.integrableOn hf_int.integrableOn,
      integral_add_compl hA₁₂ hf_int]
  set θ₀ : ℝ := -μW / r + s * ((m₀ : ℝ) - 1)
  have hI₁ : ∫ y in A₁, f y ∂ρ = (p₁ : ℂ) * Complex.exp (Complex.I * (θ₀ : ℂ)) := by
    have hfg := setIntegral_congr_fun (μ := ρ) (f := f)
      (g := fun _ ↦ Complex.exp (Complex.I * (θ₀ : ℂ))) hA₁ fun y hy ↦ by
        rw [Set.mem_singleton_iff.mp hy]; dsimp only [f, θ₀]; rw [hm₀]
    rw [hfg, setIntegral_const, Complex.real_smul]
  have hI₂ : ∫ y in A₂, f y ∂ρ =
      (p₂ : ℂ) * (Complex.exp (Complex.I * (θ₀ : ℂ)) * Complex.exp (Complex.I * (s : ℂ))) := by
    have hfg := setIntegral_congr_fun (μ := ρ) (f := f)
      (g := fun _ ↦ Complex.exp (Complex.I * (θ₀ : ℂ)) * Complex.exp (Complex.I * (s : ℂ))) hA₂
      fun y hy ↦ by
        rw [Set.mem_singleton_iff.mp hy]
        dsimp only [f, θ₀]; rw [hm₁, ← Complex.exp_add]; congr 1; push_cast; ring
    rw [hfg, setIntegral_const, Complex.real_smul]
  have hrest : ‖∫ y in A₁₂ᶜ, f y ∂ρ‖ ≤ 1 - (p₁ + p₂) := by
    have hle : ‖∫ y in A₁₂ᶜ, f y ∂ρ‖ ≤ ∫ _ in A₁₂ᶜ, (1 : ℝ) ∂ρ :=
      (norm_integral_le_integral_norm _).trans_eq
        (setIntegral_congr_fun hA₁₂.compl fun y _ ↦ norm_cexp_I_mul_real _)
    have hu : ρ.real A₁₂ = p₁ + p₂ := measureReal_union hdisj hA₂
    have huniv : ρ.real A₁₂ + ρ.real A₁₂ᶜ = ρ.real Set.univ := by
      rw [measureReal_def, measureReal_def, measureReal_def,
        ← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
        measure_add_measure_compl hA₁₂]
    have hcompl : ρ.real A₁₂ᶜ = 1 - (p₁ + p₂) := by linarith [probReal_univ (μ := ρ), huniv, hu]
    simpa [setIntegral_const, smul_eq_mul, hcompl] using hle
  have hsum₁₂ : ‖(∫ y in A₁, f y ∂ρ) + ∫ y in A₂, f y ∂ρ‖ ≤
      (p₁ + p₂) - (p₁ * p₂ / (p₁ + p₂)) * (1 - Real.cos s) := by
    rw [hI₁, hI₂, show (p₁ : ℂ) * Complex.exp (Complex.I * (θ₀ : ℂ)) +
          (p₂ : ℂ) * (Complex.exp (Complex.I * (θ₀ : ℂ)) * Complex.exp (Complex.I * (s : ℂ))) =
        Complex.exp (Complex.I * (θ₀ : ℂ)) *
          ((p₁ : ℂ) + (p₂ : ℂ) * Complex.exp (Complex.I * (s : ℂ))) by ring,
      norm_mul, norm_cexp_I_mul_real, one_mul]
    set z : ℂ := (p₁ : ℂ) + (p₂ : ℂ) * Complex.exp (Complex.I * (s : ℂ))
    have hz_sq : ‖z‖ ^ 2 = (p₁ + p₂) ^ 2 - 2 * p₁ * p₂ * (1 - Real.cos s) := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      have hre : z.re = p₁ + p₂ * Real.cos s := by
        simp [z, mul_comm Complex.I (s : ℂ), Complex.exp_ofReal_mul_I_re]
      have him : z.im = p₂ * Real.sin s := by
        simp [z, mul_comm Complex.I (s : ℂ), Complex.exp_ofReal_mul_I_im]
      rw [hre, him]
      linear_combination p₂ ^ 2 * Real.cos_sq_add_sin_sq s
    have hu_pos : 0 < p₁ + p₂ := add_pos hp₁ hp₂
    have hrhs_nn : 0 ≤ (p₁ + p₂) - (p₁ * p₂ / (p₁ + p₂)) * (1 - Real.cos s) := by
      have hcos : 1 - Real.cos s ≤ 2 := by linarith [Real.neg_one_le_cos s]
      have h4 : 4 * p₁ * p₂ ≤ (p₁ + p₂) ^ 2 := by nlinarith [sq_nonneg (p₁ - p₂)]
      have hfrac : (p₁ * p₂ / (p₁ + p₂)) * (1 - Real.cos s) ≤ (p₁ + p₂) / 2 := by
        calc (p₁ * p₂ / (p₁ + p₂)) * (1 - Real.cos s) ≤ (p₁ * p₂ / (p₁ + p₂)) * 2 := by gcongr
          _ = (4 * p₁ * p₂) / (2 * (p₁ + p₂)) := by field_simp [hu_pos.ne']; ring
          _ ≤ (p₁ + p₂) ^ 2 / (2 * (p₁ + p₂)) := by gcongr
          _ = (p₁ + p₂) / 2 := by field_simp [hu_pos.ne']
      linarith
    have hsq_le : ‖z‖ ^ 2 ≤ ((p₁ + p₂) - (p₁ * p₂ / (p₁ + p₂)) * (1 - Real.cos s)) ^ 2 := by
      rw [hz_sq]
      have hdiff : ((p₁ + p₂) - (p₁ * p₂ / (p₁ + p₂)) * (1 - Real.cos s)) ^ 2 -
          ((p₁ + p₂) ^ 2 - 2 * p₁ * p₂ * (1 - Real.cos s)) =
          ((p₁ * p₂ / (p₁ + p₂)) * (1 - Real.cos s)) ^ 2 := by field_simp [hu_pos.ne']; ring
      nlinarith [sq_nonneg ((p₁ * p₂ / (p₁ + p₂)) * (1 - Real.cos s)), hdiff]
    exact (abs_le_of_sq_le_sq' hsq_le hrhs_nn).2
  have hlin_le : ‖tiltedPoissonChar Z N s‖ ≤ 1 - c₀ * s ^ 2 := by
    calc ‖tiltedPoissonChar Z N s‖
        ≤ ‖(∫ y in A₁, f y ∂ρ) + ∫ y in A₂, f y ∂ρ‖ + ‖∫ y in A₁₂ᶜ, f y ∂ρ‖ := by
          rw [hsplit]; exact norm_add_le _ _
      _ ≤ ((p₁ + p₂) - (p₁ * p₂ / (p₁ + p₂)) * (1 - Real.cos s)) + (1 - (p₁ + p₂)) :=
          add_le_add hsum₁₂ hrest
      _ = 1 - (p₁ * p₂ / (p₁ + p₂)) * (1 - Real.cos s) := by ring
      _ ≤ 1 - (p₁ * p₂ / (p₁ + p₂)) * (2 / Real.pi ^ 2 * s ^ 2) := by
          have hp_pos : 0 < p₁ * p₂ / (p₁ + p₂) := by positivity
          nlinarith [Real.cos_le_one_sub_mul_cos_sq hs]
      _ = 1 - c₀ * s ^ 2 := by dsimp only [c₀]; field_simp
  exact hlin_le.trans <| by
    simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-(c₀ * s ^ 2))

private lemma tendsto_cond_charFun_degreeLinear {d₁ d₂ : ℕ} (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂)
    (hne : d₁ ≠ d₂) (c₁ c₂ : ℝ) :
    Tendsto
      (fun m : ℕ ↦
        ∫ k, Complex.exp
            (Complex.I * (((∑ v : Fin (m + 2),
                ((c₁ * (if k v = d₁ - 1 then 1 else 0) + c₂ * (if k v = d₂ - 1 then 1 else 0)) -
                  (c₁ * degreeMeanCoeff d₁ + c₂ * degreeMeanCoeff d₂))) /
              Real.sqrt ((m + 2 : ℕ) : ℝ) : ℝ) : ℂ))
          ∂ProbabilityTheory.cond (Measure.pi fun _ : Fin (m + 2) ↦ poissonMeasure 1)
            {k : Fin (m + 2) → ℕ | ∑ v, k v = m})
      atTop
      (𝓝 (Complex.exp (-(((degreeVarCoeff d₁ * c₁ ^ 2 + 2 * degreeCovCoeff d₁ d₂ * c₁ * c₂ +
        degreeVarCoeff d₂ * c₂ ^ 2) / 2 : ℝ) : ℂ)))) := by
  let W : ℕ → ℝ := fun y ↦
    c₁ * (if y = d₁ - 1 then 1 else 0) + c₂ * (if y = d₂ - 1 then 1 else 0)
  let μW : ℝ := c₁ * degreeMeanCoeff d₁ + c₂ * degreeMeanCoeff d₂
  let Z : ℕ → ℝ := fun y ↦ W y - μW
  let q : ℝ := degreeVarCoeff d₁ * c₁ ^ 2 + 2 * degreeCovCoeff d₁ d₂ * c₁ * c₂ +
    degreeVarCoeff d₂ * c₂ ^ 2
  let β : ℝ := c₁ * degreeMeanCoeff d₁ * (((d₁ - 1 : ℕ) : ℝ) - 1) +
    c₂ * degreeMeanCoeff d₂ * (((d₂ - 1 : ℕ) : ℝ) - 1)
  have hq_nn : 0 ≤ q := by
    let cv : Fin 2 → ℝ := fun i ↦ if i = 0 then c₁ else c₂
    have hpsd := (posSemidef_bivariateCovMatrix hd₁ hd₂ hne).dotProduct_mulVec_nonneg cv
    simpa only [star_trivial, dotProduct_mulVec_bivariateCovMatrix, cv, Fin.isValue, ↓reduceIte,
      one_ne_zero] using hpsd
  have hZ_bdd : ∃ B, ∀ y, |Z y| ≤ B :=
    ⟨|c₁| + |c₂| + |μW|, fun y ↦ by
      dsimp only [Z, W]
      refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;>
        · rw [abs_mul]; split_ifs <;> simp⟩
  let m₀ : ℕ := max d₁ d₂ + 1
  have hm₀ : Z m₀ = -μW := by
    have h1 : m₀ ≠ d₁ - 1 := by dsimp only [m₀]; omega
    have h2 : m₀ ≠ d₂ - 1 := by dsimp only [m₀]; omega
    simp [Z, W, h1, h2]
  have hm₁ : Z (m₀ + 1) = -μW := by
    have h1 : m₀ + 1 ≠ d₁ - 1 := by dsimp only [m₀]; omega
    have h2 : m₀ + 1 ≠ d₂ - 1 := by dsimp only [m₀]; omega
    simp [Z, W, h1, h2]
  obtain ⟨hc₀, htail⟩ := norm_tiltedPoissonChar_le_exp_neg_mul_sq hm₀ hm₁
  set c₀ := 2 * (poissonMeasure 1).real {m₀} * (poissonMeasure 1).real {m₀ + 1} /
    (Real.pi ^ 2 * ((poissonMeasure 1).real {m₀} + (poissonMeasure 1).real {m₀ + 1}))
  let Φ : ℕ → ℝ → ℂ := fun m u ↦
    (Set.Icc (-Real.pi * Real.sqrt ((m + 2 : ℕ) : ℝ))
        (Real.pi * Real.sqrt ((m + 2 : ℕ) : ℝ))).indicator
      (fun u ↦
        Complex.exp (2 * Complex.I * ((u / Real.sqrt ((m + 2 : ℕ) : ℝ) : ℝ) : ℂ)) *
          (tiltedPoissonChar Z (m + 2) (u / Real.sqrt ((m + 2 : ℕ) : ℝ))) ^ (m + 2)) u
  let G : ℝ → ℂ := fun u ↦ Complex.exp (-(((q + (u + β) ^ 2) / 2 : ℝ) : ℂ))
  have hφ_cont (N : ℕ) : Continuous (tiltedPoissonChar Z N) := by
    unfold tiltedPoissonChar
    exact MeasureTheory.continuous_of_dominated
      (fun s ↦ (measurable_of_countable _).aestronglyMeasurable)
      (fun s ↦ ae_of_all _ fun y ↦ (norm_cexp_I_mul_real _).le)
      (integrable_const (1 : ℝ))
      (ae_of_all _ fun y ↦ by fun_prop)
  have hΦ_meas : ∀ m : ℕ, AEStronglyMeasurable (Φ m) volume := fun m ↦ by
    have hcont : Continuous (fun u : ℝ ↦
        Complex.exp (2 * Complex.I * ((u / Real.sqrt ((m + 2 : ℕ) : ℝ) : ℝ) : ℂ)) *
          (tiltedPoissonChar Z (m + 2) (u / Real.sqrt ((m + 2 : ℕ) : ℝ))) ^ (m + 2)) := by
      have := hφ_cont (m + 2)
      fun_prop
    exact hcont.aestronglyMeasurable.indicator measurableSet_Icc
  have hΦ_bound : ∀ m : ℕ, ∀ᵐ u : ℝ ∂volume, ‖Φ m u‖ ≤ Real.exp (-c₀ * u ^ 2) := fun m ↦
    ae_of_all _ fun u ↦ by
      dsimp only [Φ]
      by_cases hu : u ∈ Set.Icc (-Real.pi * Real.sqrt ((m + 2 : ℕ) : ℝ))
          (Real.pi * Real.sqrt ((m + 2 : ℕ) : ℝ))
      · rw [Set.indicator_of_mem hu, norm_mul,
          show 2 * Complex.I * ((u / Real.sqrt ((m + 2 : ℕ) : ℝ) : ℝ) : ℂ) =
            Complex.I * ((2 * (u / Real.sqrt ((m + 2 : ℕ) : ℝ)) : ℝ) : ℂ) by push_cast; ring,
          norm_cexp_I_mul_real, one_mul, norm_pow]
        set r := Real.sqrt ((m + 2 : ℕ) : ℝ)
        have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
        have hs_le : |u / r| ≤ Real.pi := by
          rw [abs_div, abs_of_pos hr_pos, div_le_iff₀ hr_pos]
          exact abs_le.mpr ⟨by linarith [hu.1], hu.2⟩
        calc ‖tiltedPoissonChar Z (m + 2) (u / r)‖ ^ (m + 2)
            ≤ (Real.exp (-(c₀ * (u / r) ^ 2))) ^ (m + 2) :=
              pow_le_pow_left₀ (norm_nonneg _) (htail (by omega) hs_le) (m + 2)
          _ = Real.exp (-((m + 2 : ℕ) : ℝ) * (c₀ * (u / r) ^ 2)) := by
              rw [← Real.exp_nat_mul]; ring_nf
          _ = Real.exp (-c₀ * u ^ 2) := by
              congr 1; rw [div_pow, Real.sq_sqrt (by positivity)]; field_simp
      · rw [Set.indicator_of_notMem hu, norm_zero]
        exact (Real.exp_pos _).le
  have hΦ_lim : ∀ᵐ u : ℝ ∂volume, Tendsto (fun m : ℕ ↦ Φ m u) atTop (𝓝 (G u)) :=
    ae_of_all _ fun u ↦ by
      obtain ⟨hm_u, hsq_u⟩ := moments_degreeLinearZ hd₁ hd₂ hne c₁ c₂ u
      have hpow := tendsto_tiltedPoissonChar_pow hZ_bdd
        (add_nonneg hq_nn (sq_nonneg (u + β))) hm_u hsq_u
      have h0 : Tendsto (fun m : ℕ ↦ u / Real.sqrt ((m + 2 : ℕ) : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop <| Real.tendsto_sqrt_atTop.comp
          (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2))
      have hphase : Tendsto
          (fun m : ℕ ↦ Complex.exp (2 * Complex.I * ((u / Real.sqrt ((m + 2 : ℕ) : ℝ) : ℝ) : ℂ)))
          atTop (𝓝 1) := by
        have hc : Continuous (fun x : ℝ ↦ Complex.exp (2 * Complex.I * (x : ℂ))) := by fun_prop
        have hcomp := (hc.tendsto 0).comp h0
        rwa [Complex.ofReal_zero, mul_zero, Complex.exp_zero] at hcomp
      have hprod : Tendsto
          (fun m : ℕ ↦
            Complex.exp (2 * Complex.I * ((u / Real.sqrt ((m + 2 : ℕ) : ℝ) : ℝ) : ℂ)) *
              (tiltedPoissonChar Z (m + 2) (u / Real.sqrt ((m + 2 : ℕ) : ℝ))) ^ (m + 2))
          atTop (𝓝 (G u)) := by simpa only [one_mul, G] using hphase.mul hpow
      have hev_mem : ∀ᶠ m : ℕ in atTop,
          u ∈ Set.Icc (-Real.pi * Real.sqrt ((m + 2 : ℕ) : ℝ))
            (Real.pi * Real.sqrt ((m + 2 : ℕ) : ℝ)) := by
        have hatTop : Tendsto (fun m : ℕ ↦ Real.pi * Real.sqrt ((m + 2 : ℕ) : ℝ)) atTop atTop :=
          Tendsto.const_mul_atTop Real.pi_pos <| Real.tendsto_sqrt_atTop.comp
            (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2))
        filter_upwards [hatTop.eventually_ge_atTop |u|] with m hm
        exact ⟨by linarith [(abs_le.mp hm).1], (abs_le.mp hm).2⟩
      exact hprod.congr' (hev_mem.mono fun m hm ↦ (Set.indicator_of_mem hm _).symm)
  have hdct : Tendsto (fun m : ℕ ↦ ∫ u : ℝ, Φ m u) atTop (𝓝 (∫ u : ℝ, G u)) :=
    tendsto_integral_of_dominated_convergence (fun u : ℝ ↦ Real.exp (-c₀ * u ^ 2))
      hΦ_meas (integrable_exp_neg_mul_sq hc₀) hΦ_bound hΦ_lim
  have hG_int : ∫ u : ℝ, G u =
      Complex.exp (-((q / 2 : ℝ) : ℂ)) * (Real.sqrt (2 * Real.pi) : ℂ) := by
    have hsplit_G : (fun u : ℝ ↦ G u) = fun u : ℝ ↦
        Complex.exp (-((q / 2 : ℝ) : ℂ)) *
          Complex.ofRealLI (Real.exp (-(1 / 2 : ℝ) * (u + β) ^ 2)) := by
      ext u; dsimp only [G, Complex.ofRealLI_apply]
      rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1; push_cast; ring
    rw [hsplit_G, integral_const_mul,
      Complex.ofRealLI.integral_comp_comm (fun u : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * (u + β) ^ 2)),
      Complex.ofRealLI_apply,
      MeasureTheory.integral_add_right_eq_self (fun u : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * u ^ 2)) β,
      integral_gaussian (1 / 2 : ℝ), show Real.pi / (1 / 2 : ℝ) = 2 * Real.pi by ring]
  have hpref : Tendsto
      (fun m : ℕ ↦
        (((Real.sqrt (2 * Real.pi * ((m + 2 : ℕ) : ℝ)) *
            (poissonMeasure ((m + 2 : ℕ) : ℝ≥0)).real {m})⁻¹ *
          (Real.sqrt (2 * Real.pi))⁻¹ : ℝ) : ℂ))
      atTop (𝓝 (((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) : ℂ)) := by
    have h1 := (tendsto_sqrt_two_pi_mul_poissonMeasure_real_sub_two.inv₀ one_ne_zero).mul_const
      (Real.sqrt (2 * Real.pi))⁻¹
    rw [inv_one, one_mul] at h1
    exact (Complex.continuous_ofReal.tendsto _).comp h1
  have hcomb := hpref.mul hdct
  have hlim_simp : (((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) : ℂ) * (∫ u : ℝ, G u) =
      Complex.exp (-((q / 2 : ℝ) : ℂ)) := by
    rw [hG_int]
    have hs : (Real.sqrt (2 * Real.pi) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
    push_cast; field_simp
  rw [hlim_simp] at hcomb
  exact hcomb.congr fun m ↦ (cond_integral_cexp_eq_fourier_integral Z m).symm

/-! ### 4. Joint Bivariate Asymptotic Normality -/

/-- Centered and $n^{-1/2}$-scaled degree-count vector
$n^{-1/2}(X_{d_1}(T) - \mu_{d_1} n, X_{d_2}(T) - \mu_{d_2} n)$ in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def centeredDegreeVec (n d₁ d₂ : ℕ) (T : LabeledTree n) :
    EuclideanSpace ℝ (Fin 2) :=
  (Real.sqrt (n : ℝ))⁻¹ •
    WithLp.toLp 2 fun i : Fin 2 ↦
      if i = 0 then degreeCountRV n d₁ T - degreeMeanCoeff d₁ * (n : ℝ)
      else degreeCountRV n d₂ T - degreeMeanCoeff d₂ * (n : ℝ)

/-- Definitional unfolding of `centeredDegreeVec`. -/
theorem centeredDegreeVec_def (n d₁ d₂ : ℕ) (T : LabeledTree n) :
    centeredDegreeVec n d₁ d₂ T =
      (Real.sqrt (n : ℝ))⁻¹ •
        WithLp.toLp 2 fun i : Fin 2 ↦
          if i = 0 then degreeCountRV n d₁ T - degreeMeanCoeff d₁ * (n : ℝ)
          else degreeCountRV n d₂ T - degreeMeanCoeff d₂ * (n : ℝ) := by rfl

/-- Coordinate `0` of `centeredDegreeVec n d₁ d₂ T`. -/
@[simp, grind =]
theorem centeredDegreeVec_apply_zero (n d₁ d₂ : ℕ) (T : LabeledTree n) :
    centeredDegreeVec n d₁ d₂ T 0 =
      (Real.sqrt (n : ℝ))⁻¹ * (degreeCountRV n d₁ T - degreeMeanCoeff d₁ * (n : ℝ)) := by rfl

/-- Coordinate `1` of `centeredDegreeVec n d₁ d₂ T`. -/
@[simp, grind =]
theorem centeredDegreeVec_apply_one (n d₁ d₂ : ℕ) (T : LabeledTree n) :
    centeredDegreeVec n d₁ d₂ T 1 =
      (Real.sqrt (n : ℝ))⁻¹ * (degreeCountRV n d₂ T - degreeMeanCoeff d₂ * (n : ℝ)) := by rfl

/-- Theoretically standardized degree-count vector in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def stdDegreeVec (n d₁ d₂ : ℕ) (T : LabeledTree n) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun i : Fin 2 ↦
    if i = 0 then
      (degreeCountRV n d₁ T - degreeMeanCoeff d₁ * (n : ℝ)) /
        Real.sqrt (degreeVarCoeff d₁ * (n : ℝ))
    else
      (degreeCountRV n d₂ T - degreeMeanCoeff d₂ * (n : ℝ)) /
        Real.sqrt (degreeVarCoeff d₂ * (n : ℝ))

/-- Definitional unfolding of `stdDegreeVec`. -/
theorem stdDegreeVec_def (n d₁ d₂ : ℕ) (T : LabeledTree n) :
    stdDegreeVec n d₁ d₂ T =
      WithLp.toLp 2 fun i : Fin 2 ↦
        if i = 0 then
          (degreeCountRV n d₁ T - degreeMeanCoeff d₁ * (n : ℝ)) /
            Real.sqrt (degreeVarCoeff d₁ * (n : ℝ))
        else
          (degreeCountRV n d₂ T - degreeMeanCoeff d₂ * (n : ℝ)) /
            Real.sqrt (degreeVarCoeff d₂ * (n : ℝ)) := by rfl

/-- Coordinate `0` of `stdDegreeVec n d₁ d₂ T`. -/
@[simp, grind =]
theorem stdDegreeVec_apply_zero (n d₁ d₂ : ℕ) (T : LabeledTree n) :
    stdDegreeVec n d₁ d₂ T 0 =
      (degreeCountRV n d₁ T - degreeMeanCoeff d₁ * (n : ℝ)) /
        Real.sqrt (degreeVarCoeff d₁ * (n : ℝ)) := by rfl

/-- Coordinate `1` of `stdDegreeVec n d₁ d₂ T`. -/
@[simp, grind =]
theorem stdDegreeVec_apply_one (n d₁ d₂ : ℕ) (T : LabeledTree n) :
    stdDegreeVec n d₁ d₂ T 1 =
      (degreeCountRV n d₂ T - degreeMeanCoeff d₂ * (n : ℝ)) /
        Real.sqrt (degreeVarCoeff d₂ * (n : ℝ)) := by rfl

/-- Empirically standardized degree-count vector
$((X_{d_1} - \mathbb{E}[X_{d_1}]) / \sqrt{\mathrm{Var}(X_{d_1})},
  (X_{d_2} - \mathbb{E}[X_{d_2}]) / \sqrt{\mathrm{Var}(X_{d_2})})$
in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def empStdDegreeVec (n d₁ d₂ : ℕ) (T : LabeledTree n) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun i : Fin 2 ↦
    if i = 0 then
      (degreeCountRV n d₁ T - ∫ S, degreeCountRV n d₁ S ∂uniformTreeMeasure n) /
        Real.sqrt (ProbabilityTheory.variance (degreeCountRV n d₁) (uniformTreeMeasure n))
    else
      (degreeCountRV n d₂ T - ∫ S, degreeCountRV n d₂ S ∂uniformTreeMeasure n) /
        Real.sqrt (ProbabilityTheory.variance (degreeCountRV n d₂) (uniformTreeMeasure n))

/-- Definitional unfolding of `empStdDegreeVec`. -/
theorem empStdDegreeVec_def (n d₁ d₂ : ℕ) (T : LabeledTree n) :
    empStdDegreeVec n d₁ d₂ T =
      WithLp.toLp 2 fun i : Fin 2 ↦
        if i = 0 then
          (degreeCountRV n d₁ T - ∫ S, degreeCountRV n d₁ S ∂uniformTreeMeasure n) /
            Real.sqrt (ProbabilityTheory.variance (degreeCountRV n d₁) (uniformTreeMeasure n))
        else
          (degreeCountRV n d₂ T - ∫ S, degreeCountRV n d₂ S ∂uniformTreeMeasure n) /
            Real.sqrt (ProbabilityTheory.variance (degreeCountRV n d₂) (uniformTreeMeasure n)) := by
  rfl

/-- Coordinate `0` of `empStdDegreeVec n d₁ d₂ T`. -/
@[simp, grind =]
theorem empStdDegreeVec_apply_zero (n d₁ d₂ : ℕ) (T : LabeledTree n) :
    empStdDegreeVec n d₁ d₂ T 0 =
      (degreeCountRV n d₁ T - ∫ S, degreeCountRV n d₁ S ∂uniformTreeMeasure n) /
        Real.sqrt (ProbabilityTheory.variance (degreeCountRV n d₁) (uniformTreeMeasure n)) := by rfl

/-- Coordinate `1` of `empStdDegreeVec n d₁ d₂ T`. -/
@[simp, grind =]
theorem empStdDegreeVec_apply_one (n d₁ d₂ : ℕ) (T : LabeledTree n) :
    empStdDegreeVec n d₁ d₂ T 1 =
      (degreeCountRV n d₂ T - ∫ S, degreeCountRV n d₂ S ∂uniformTreeMeasure n) /
        Real.sqrt (ProbabilityTheory.variance (degreeCountRV n d₂) (uniformTreeMeasure n)) := by rfl

/-- **Joint bivariate central limit theorem (`centeredDegreeVec`)**: for all `1 ≤ d₁`, `1 ≤ d₂`
with `d₁ ≠ d₂`, `centeredDegreeVec (n + 2) d₁ d₂` converges in distribution under
`uniformTreeMeasure (n + 2)` to `multivariateGaussian 0 (bivariateCovMatrix d₁ d₂)`. -/
theorem tendstoInDistribution_centeredDegreeVec {d₁ d₂ : ℕ} (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂)
    (hne : d₁ ≠ d₂) :
    TendstoInDistribution (fun n T ↦ centeredDegreeVec (n + 2) d₁ d₂ T) atTop
      (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (fun n ↦ uniformTreeMeasure (n + 2))
      (ProbabilityTheory.multivariateGaussian 0 (bivariateCovMatrix d₁ d₂)) := by
  have hS := posSemidef_bivariateCovMatrix hd₁ hd₂ hne
  rw [ProbabilityTheory.tendstoInDistribution_multivariateGaussian_iff hS
    (fun _ ↦ Measurable.of_discrete.aemeasurable) HasLaw.id]
  intro u
  rw [inner_zero_left]
  refine TendstoInDistribution.of_tendsto_charFun
    (fun _ ↦ Measurable.of_discrete.aemeasurable) aemeasurable_id fun t ↦ ?_
  rw [Measure.map_id, charFun_gaussianReal]
  set q₀ : ℝ := u.ofLp ⬝ᵥ (bivariateCovMatrix d₁ d₂).mulVec u.ofLp
  set c₁ : ℝ := t * u 0
  set c₂ : ℝ := t * u 1
  let Z : ℕ → ℝ := fun y ↦
    (c₁ * (if y = d₁ - 1 then 1 else 0) + c₂ * (if y = d₂ - 1 then 1 else 0)) -
      (c₁ * degreeMeanCoeff d₁ + c₂ * degreeMeanCoeff d₂)
  set q : ℝ := degreeVarCoeff d₁ * c₁ ^ 2 + 2 * degreeCovCoeff d₁ d₂ * c₁ * c₂ +
    degreeVarCoeff d₂ * c₂ ^ 2
  have hlim := tendsto_cond_charFun_degreeLinear hd₁ hd₂ hne c₁ c₂
  have htarget_eq : Complex.exp (-((q / 2 : ℝ) : ℂ)) =
      Complex.exp ((t : ℂ) * (0 : ℂ) * Complex.I -
        ((NNReal.mk q₀ (hS.dotProduct_mulVec_nonneg u.ofLp) : ℝ≥0) : ℂ) * (t : ℂ) ^ 2 / 2) := by
    have hqq₀ : q = q₀ * t ^ 2 := by
      dsimp only [q, q₀, c₁, c₂]
      rw [dotProduct_mulVec_bivariateCovMatrix]; ring
    congr 1; simp only [NNReal.coe_mk, mul_zero, zero_mul, zero_sub]
    rw [hqq₀]; push_cast; ring
  rw [htarget_eq] at hlim
  refine hlim.congr fun m ↦ ?_
  set N := m + 2
  have hN2 : 2 ≤ N := by omega
  have hcond_set : {k : Fin N → ℕ | ∑ v, k v = m} = {k : Fin N → ℕ | ∑ v, k v = N - 2} := rfl
  rw [hcond_set, ← map_pruferCountVec_uniformTreeMeasure hN2,
    integral_map Measurable.of_discrete.aemeasurable
      (measurable_of_countable _).aestronglyMeasurable,
    charFun_apply_real, integral_map Measurable.of_discrete.aemeasurable (by fun_prop)]
  refine integral_congr_ae (ae_of_all _ fun T ↦ ?_)
  have hsum_Z : ∑ v : Fin N, Z (pruferCountVec hN2 T v) =
      c₁ * (degreeCountRV N d₁ T - degreeMeanCoeff d₁ * (N : ℝ)) +
        c₂ * (degreeCountRV N d₂ T - degreeMeanCoeff d₂ * (N : ℝ)) := by
    have hd_sum {d : ℕ} (hd : 1 ≤ d) : degreeCountRV N d T =
        ∑ v : Fin N, if pruferCountVec hN2 T v = d - 1 then (1 : ℝ) else 0 := by
      rw [degreeCountRV_eq_sum_ite]
      exact Finset.sum_congr rfl fun v _ ↦
        if_congr (ncard_neighborSet_eq_iff_card_pruferTreeEquiv hN2 hd T v) rfl rfl
    rw [hd_sum hd₁, hd_sum hd₂]; dsimp only [Z]
    simp_rw [sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]; ring
  have hinner_eq : t * ⟪centeredDegreeVec N d₁ d₂ T, u⟫ =
      (∑ v : Fin N, Z (pruferCountVec hN2 T v)) / Real.sqrt (N : ℝ) := by
    rw [hsum_Z]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two, Fin.isValue,
      centeredDegreeVec_apply_zero, centeredDegreeVec_apply_one, c₁, c₂]
    ring
  dsimp only [Function.comp_def]
  congr 1
  have hmul : (t : ℂ) * (⟪centeredDegreeVec N d₁ d₂ T, u⟫ : ℂ) * Complex.I =
      Complex.I * (((t * ⟪centeredDegreeVec N d₁ d₂ T, u⟫) : ℝ) : ℂ) := by push_cast; ring
  rw [hmul, hinner_eq]

/-- **Joint bivariate central limit theorem (`centeredDegreeVec`)** specialized to `1 < d₁ < d₂`. -/
theorem tendstoInDistribution_centeredDegreeVec_of_one_lt_lt {d₁ d₂ : ℕ} (hd₁ : 1 < d₁)
    (hd₁₂ : d₁ < d₂) :
    TendstoInDistribution (fun n T ↦ centeredDegreeVec (n + 2) d₁ d₂ T) atTop
      (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (fun n ↦ uniformTreeMeasure (n + 2))
      (ProbabilityTheory.multivariateGaussian 0 (bivariateCovMatrix d₁ d₂)) :=
  tendstoInDistribution_centeredDegreeVec (by omega) (by omega) hd₁₂.ne

/-- **Standardized joint bivariate central limit theorem (`stdDegreeVec`)**: for all `1 ≤ d₁`,
`1 ≤ d₂` with `d₁ ≠ d₂`, `stdDegreeVec (n + 2) d₁ d₂` converges in distribution under
`uniformTreeMeasure (n + 2)` to `multivariateGaussian 0 (bivariateCorrMatrix d₁ d₂)`. -/
theorem tendstoInDistribution_stdDegreeVec {d₁ d₂ : ℕ} (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂)
    (hne : d₁ ≠ d₂) :
    TendstoInDistribution (fun n T ↦ stdDegreeVec (n + 2) d₁ d₂ T) atTop
      (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (fun n ↦ uniformTreeMeasure (n + 2))
      (ProbabilityTheory.multivariateGaussian 0 (bivariateCorrMatrix d₁ d₂)) := by
  let D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal fun i : Fin 2 ↦
    if i = 0 then (Real.sqrt (degreeVarCoeff d₁))⁻¹ else (Real.sqrt (degreeVarCoeff d₂))⁻¹
  have hlin_cont : Continuous (fun z : EuclideanSpace ℝ (Fin 2) ↦ D.toEuclideanLin z + 0) :=
    D.toEuclideanLin.toContinuousLinearMap.continuous.add continuous_const
  have hcomp := (tendstoInDistribution_centeredDegreeVec hd₁ hd₂ hne).continuous_comp hlin_cont
  have hseq : (fun n ↦ (fun z ↦ D.toEuclideanLin z + 0) ∘
        fun T ↦ centeredDegreeVec (n + 2) d₁ d₂ T) =
      fun n T ↦ stdDegreeVec (n + 2) d₁ d₂ T := by
    ext n T i
    fin_cases i
    · simp only [Function.comp_def, add_zero, Fin.zero_eta, Fin.isValue, Matrix.toLpLin_apply,
        Matrix.mulVec_diagonal, D, ↓reduceIte, centeredDegreeVec_apply_zero,
        stdDegreeVec_apply_zero, Real.sqrt_mul (degreeVarCoeff_pos hd₁).le]
      ring
    · simp only [Function.comp_def, add_zero, Fin.mk_one, Fin.isValue, Matrix.toLpLin_apply,
        Matrix.mulVec_diagonal, D, one_ne_zero, ↓reduceIte, centeredDegreeVec_apply_one,
        stdDegreeVec_apply_one, Real.sqrt_mul (degreeVarCoeff_pos hd₂).le]
      ring
  rw [hseq] at hcomp
  have hmap := TauCeti.Probability.map_affine_multivariateGaussian 0
    (posSemidef_bivariateCovMatrix hd₁ hd₂ hne) D 0
  rw [map_zero, add_zero, bivariateCorrMatrix_eq_diagonal_mul_bivariateCovMatrix hd₁ hd₂] at hmap
  have hpm : (⟨(ProbabilityTheory.multivariateGaussian 0 (bivariateCovMatrix d₁ d₂)).map
        ((fun z ↦ D.toEuclideanLin z + 0) ∘ id), inferInstance⟩ :
        ProbabilityMeasure (EuclideanSpace ℝ (Fin 2))) =
      ⟨(ProbabilityTheory.multivariateGaussian 0 (bivariateCorrMatrix d₁ d₂)).map id,
        inferInstance⟩ :=
    ProbabilityMeasure.toMeasure_injective
      (by simpa only [ProbabilityMeasure.coe_mk, Function.comp_id, Measure.map_id] using hmap)
  exact ⟨hcomp.forall_aemeasurable, aemeasurable_id, hpm ▸ hcomp.tendsto⟩

/-- **Standardized joint bivariate central limit theorem (`stdDegreeVec`)** specialized to
`1 < d₁ < d₂`. -/
theorem tendstoInDistribution_stdDegreeVec_of_one_lt_lt {d₁ d₂ : ℕ} (hd₁ : 1 < d₁)
    (hd₁₂ : d₁ < d₂) :
    TendstoInDistribution (fun n T ↦ stdDegreeVec (n + 2) d₁ d₂ T) atTop
      (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (fun n ↦ uniformTreeMeasure (n + 2))
      (ProbabilityTheory.multivariateGaussian 0 (bivariateCorrMatrix d₁ d₂)) :=
  tendstoInDistribution_stdDegreeVec (by omega) (by omega) hd₁₂.ne

private lemma tendsto_empScale_and_shift {d : ℕ} (hd : 1 ≤ d) :
    Tendsto
      (fun n : ℕ ↦
        Real.sqrt (degreeVarCoeff d * ((n + 2 : ℕ) : ℝ)) /
          Real.sqrt (ProbabilityTheory.variance (degreeCountRV (n + 2) d)
            (uniformTreeMeasure (n + 2))))
      atTop (𝓝 1) ∧
    Tendsto
      (fun n : ℕ ↦
        (degreeMeanCoeff d * ((n + 2 : ℕ) : ℝ) -
            ∫ S, degreeCountRV (n + 2) d S ∂uniformTreeMeasure (n + 2)) /
          Real.sqrt (ProbabilityTheory.variance (degreeCountRV (n + 2) d)
            (uniformTreeMeasure (n + 2))))
      atTop (𝓝 0) := by
  have hv_pos : 0 < degreeVarCoeff d := degreeVarCoeff_pos hd
  have hs_ne : Real.sqrt (degreeVarCoeff d) ≠ 0 := (Real.sqrt_pos.mpr hv_pos).ne'
  have hvar_lim := ((tendsto_variance_degreeCountRV_div_n hd).comp (tendsto_add_atTop_nat 2)).sqrt
  have hscale_raw := (tendsto_const_nhds (x := Real.sqrt (degreeVarCoeff d))).div hvar_lim hs_ne
  rw [div_self hs_ne] at hscale_raw
  refine ⟨hscale_raw.congr fun n ↦ ?_, ?_⟩
  · dsimp only [Pi.div_apply, Function.comp_def]
    rw [Real.sqrt_div (ProbabilityTheory.variance_nonneg _ _), div_div_eq_mul_div,
      ← Real.sqrt_mul hv_pos.le]
  · obtain ⟨M, hM⟩ := Asymptotics.isBigO_iff.mp (isBigO_integral_degreeCountRV_sub hd)
    obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hM
    have hnum_zero : Tendsto
        (fun n : ℕ ↦
          (degreeMeanCoeff d * ((n + 2 : ℕ) : ℝ) -
              ∫ S, degreeCountRV (n + 2) d S ∂uniformTreeMeasure (n + 2)) /
            Real.sqrt ((n + 2 : ℕ) : ℝ))
        atTop (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun n : ℕ ↦ |M| / Real.sqrt ((n + 2 : ℕ) : ℝ))
        (Filter.eventually_atTop.mpr ⟨N₀, fun n hn ↦ ?_⟩)
        (tendsto_const_nhds.div_atTop
          (Real.tendsto_sqrt_atTop.comp
            (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2))))
      have hb := hN₀ (n + 2) (by omega)
      simp only [Real.norm_eq_abs, abs_one, mul_one] at hb ⊢
      have hr_pos : 0 < Real.sqrt ((n + 2 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
      rw [abs_div, abs_of_pos hr_pos, abs_sub_comm]
      exact div_le_div_of_nonneg_right (hb.trans (le_abs_self M)) hr_pos.le
    have hquot := hnum_zero.div hvar_lim hs_ne
    rw [zero_div] at hquot
    refine hquot.congr fun n ↦ ?_
    dsimp only [Pi.div_apply, Function.comp_def]
    have hr_ne : Real.sqrt ((n + 2 : ℕ) : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    rw [Real.sqrt_div (ProbabilityTheory.variance_nonneg _ _), div_div_div_cancel_right₀ hr_ne]

/-- **Empirically standardized joint bivariate central limit theorem (`empStdDegreeVec`)**: for all
`1 ≤ d₁`, `1 ≤ d₂` with `d₁ ≠ d₂`, `empStdDegreeVec (n + 2) d₁ d₂` converges in distribution under
`uniformTreeMeasure (n + 2)` to `multivariateGaussian 0 (bivariateCorrMatrix d₁ d₂)`. -/
theorem tendstoInDistribution_empStdDegreeVec {d₁ d₂ : ℕ} (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂)
    (hne : d₁ ≠ d₂) :
    TendstoInDistribution (fun n T ↦ empStdDegreeVec (n + 2) d₁ d₂ T) atTop
      (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (fun n ↦ uniformTreeMeasure (n + 2))
      (ProbabilityTheory.multivariateGaussian 0 (bivariateCorrMatrix d₁ d₂)) := by
  obtain ⟨ha₁, hb₁⟩ := tendsto_empScale_and_shift hd₁
  obtain ⟨ha₂, hb₂⟩ := tendsto_empScale_and_shift hd₂
  let pseq : ℕ → (ℝ × ℝ) × (ℝ × ℝ) := fun n ↦
    ((Real.sqrt (degreeVarCoeff d₁ * ((n + 2 : ℕ) : ℝ)) /
        Real.sqrt (ProbabilityTheory.variance (degreeCountRV (n + 2) d₁)
          (uniformTreeMeasure (n + 2))),
      Real.sqrt (degreeVarCoeff d₂ * ((n + 2 : ℕ) : ℝ)) /
        Real.sqrt (ProbabilityTheory.variance (degreeCountRV (n + 2) d₂)
          (uniformTreeMeasure (n + 2)))),
     ((degreeMeanCoeff d₁ * ((n + 2 : ℕ) : ℝ) -
        ∫ S, degreeCountRV (n + 2) d₁ S ∂uniformTreeMeasure (n + 2)) /
        Real.sqrt (ProbabilityTheory.variance (degreeCountRV (n + 2) d₁)
          (uniformTreeMeasure (n + 2))),
      (degreeMeanCoeff d₂ * ((n + 2 : ℕ) : ℝ) -
        ∫ S, degreeCountRV (n + 2) d₂ S ∂uniformTreeMeasure (n + 2)) /
        Real.sqrt (ProbabilityTheory.variance (degreeCountRV (n + 2) d₂)
          (uniformTreeMeasure (n + 2)))))
  let c₀ : (ℝ × ℝ) × (ℝ × ℝ) := ((1, 1), (0, 0))
  have hp_lim : Tendsto pseq atTop (𝓝 c₀) :=
    (ha₁.prodMk_nhds ha₂).prodMk_nhds (hb₁.prodMk_nhds hb₂)
  let g : EuclideanSpace ℝ (Fin 2) × ((ℝ × ℝ) × (ℝ × ℝ)) → EuclideanSpace ℝ (Fin 2) :=
    fun q ↦ WithLp.toLp 2 fun i : Fin 2 ↦
      if i = 0 then q.2.1.1 * q.1 0 + q.2.2.1 else q.2.1.2 * q.1 1 + q.2.2.2
  have hg_cont : Continuous g :=
    (PiLp.continuous_toLp 2 _).comp <| continuous_pi fun i ↦ by
      fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte]
        exact ((continuous_fst.comp (continuous_fst.comp continuous_snd)).mul
          ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp continuous_fst)).add
          (continuous_fst.comp (continuous_snd.comp continuous_snd))
      · simp only [Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte]
        exact ((continuous_snd.comp (continuous_fst.comp continuous_snd)).mul
          ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp continuous_fst)).add
          (continuous_snd.comp (continuous_snd.comp continuous_snd))
  have hslut := (tendstoInDistribution_stdDegreeVec hd₁ hd₂ hne)
      |>.continuous_comp_prodMk_of_tendsto_measure_dist_ge
    (W := fun n (_ : LabeledTree (n + 2)) ↦ pseq n) (c := c₀) hg_cont
    (fun _ ↦ aemeasurable_const) fun ε hε ↦ tendsto_const_nhds.congr' <| by
      filter_upwards [hp_lim.eventually (Metric.ball_mem_nhds c₀ hε)] with n hn
      rw [Set.eq_empty_of_forall_notMem (s := {ω : LabeledTree (n + 2) | ε ≤ dist (pseq n) c₀})
        (fun _ hge ↦ not_lt_of_ge hge hn), measureReal_empty]
  have hgc₀ : (fun z : EuclideanSpace ℝ (Fin 2) ↦ g (id z, c₀)) = id := by
    ext z i; fin_cases i <;> simp [g, c₀]
  rw [hgc₀] at hslut
  refine MeasureTheory.tendstoInDistribution_of_tendsto_measure_dist_ge hslut
    (fun _ ↦ Measurable.of_discrete.aemeasurable) fun ε hε ↦ tendsto_const_nhds.congr' ?_
  have hev₁ := (tendsto_add_atTop_nat 2).eventually (eventually_variance_degreeCountRV_pos hd₁)
  have hev₂ := (tendsto_add_atTop_nat 2).eventually (eventually_variance_degreeCountRV_pos hd₂)
  filter_upwards [hev₁, hev₂] with n hv₁ hv₂
  change 0 = (uniformTreeMeasure (n + 2)).real
    {T : LabeledTree (n + 2) |
      ε ≤ dist (empStdDegreeVec (n + 2) d₁ d₂ T) (g (stdDegreeVec (n + 2) d₁ d₂ T, pseq n))}
  have heq : ∀ T : LabeledTree (n + 2),
      empStdDegreeVec (n + 2) d₁ d₂ T = g (stdDegreeVec (n + 2) d₁ d₂ T, pseq n) := fun T ↦ by
    have hs₁ : Real.sqrt (degreeVarCoeff d₁ * ((n + 2 : ℕ) : ℝ)) ≠ 0 :=
      (Real.sqrt_pos.mpr (mul_pos (degreeVarCoeff_pos hd₁) (by positivity))).ne'
    have hs₂ : Real.sqrt (degreeVarCoeff d₂ * ((n + 2 : ℕ) : ℝ)) ≠ 0 :=
      (Real.sqrt_pos.mpr (mul_pos (degreeVarCoeff_pos hd₂) (by positivity))).ne'
    have hsv₁ : Real.sqrt (ProbabilityTheory.variance (degreeCountRV (n + 2) d₁)
        (uniformTreeMeasure (n + 2))) ≠ 0 := (Real.sqrt_pos.mpr hv₁).ne'
    have hsv₂ : Real.sqrt (ProbabilityTheory.variance (degreeCountRV (n + 2) d₂)
        (uniformTreeMeasure (n + 2))) ≠ 0 := (Real.sqrt_pos.mpr hv₂).ne'
    ext i; fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, empStdDegreeVec_apply_zero, g, ↓reduceIte,
        stdDegreeVec_apply_zero, pseq]; field_simp; ring
    · simp only [Fin.mk_one, Fin.isValue, empStdDegreeVec_apply_one, g, one_ne_zero, ↓reduceIte,
        stdDegreeVec_apply_one, pseq]; field_simp; ring
  rw [Set.eq_empty_of_forall_notMem
      (s := {T : LabeledTree (n + 2) |
        ε ≤ dist (empStdDegreeVec (n + 2) d₁ d₂ T) (g (stdDegreeVec (n + 2) d₁ d₂ T, pseq n))})
      (fun T hge ↦ by simp only [Set.mem_ofPred_eq, heq T, dist_self] at hge; linarith),
    measureReal_empty]

/-- **Empirically standardized joint bivariate central limit theorem (`empStdDegreeVec`)**
specialized to `1 < d₁ < d₂`. -/
theorem tendstoInDistribution_empStdDegreeVec_of_one_lt_lt {d₁ d₂ : ℕ} (hd₁ : 1 < d₁)
    (hd₁₂ : d₁ < d₂) :
    TendstoInDistribution (fun n T ↦ empStdDegreeVec (n + 2) d₁ d₂ T) atTop
      (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (fun n ↦ uniformTreeMeasure (n + 2))
      (ProbabilityTheory.multivariateGaussian 0 (bivariateCorrMatrix d₁ d₂)) :=
  tendstoInDistribution_empStdDegreeVec (by omega) (by omega) hd₁₂.ne

/-! ### 5. Univariate Asymptotic Normality and Leaf Specialization -/

private lemma tendstoInDistribution_proj_zero_multivariateGaussian
    {Y : (n : ℕ) → LabeledTree (n + 2) → EuclideanSpace ℝ (Fin 2)}
    {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.PosSemidef) {v : ℝ≥0} (hv : (S 0 0).toNNReal = v)
    (hY : TendstoInDistribution Y atTop
      (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (fun n ↦ uniformTreeMeasure (n + 2)) (ProbabilityTheory.multivariateGaussian 0 S)) :
    TendstoInDistribution (fun n T ↦ Y n T 0) atTop (id : ℝ → ℝ)
      (fun n ↦ uniformTreeMeasure (n + 2)) (ProbabilityTheory.gaussianReal 0 v) := by
  have hproj := hY.continuous_comp (g := fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0)
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
  have hmap := (ProbabilityTheory.measurePreserving_eval_multivariateGaussian
    (μ := (0 : EuclideanSpace ℝ (Fin 2))) hS (i := (0 : Fin 2))).map_eq
  rw [WithLp.ofLp_zero, Pi.zero_apply, hv] at hmap
  have hpm : (⟨(ProbabilityTheory.multivariateGaussian 0 S).map
        ((fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) ∘ id), inferInstance⟩ : ProbabilityMeasure ℝ) =
      ⟨(ProbabilityTheory.gaussianReal 0 v).map id, inferInstance⟩ :=
    ProbabilityMeasure.toMeasure_injective
      (by simpa only [ProbabilityMeasure.coe_mk, Function.comp_id, Measure.map_id] using hmap)
  exact ⟨hproj.forall_aemeasurable, aemeasurable_id, hpm ▸ hproj.tendsto⟩

/-- **Univariate central limit theorem (centered form)**: for every `1 ≤ d`,
$n^{-1/2}(X_d(T) - \mu_d n)$ on `LabeledTree (n + 2)` converges in distribution to
`gaussianReal 0 (NNReal.mk (degreeVarCoeff d) (degreeVarCoeff_pos hd).le)`. -/
theorem tendstoInDistribution_centeredDegreeRV {d : ℕ} (hd : 1 ≤ d) :
    TendstoInDistribution
      (fun n T ↦ (Real.sqrt ((n + 2 : ℕ) : ℝ))⁻¹ *
        (degreeCountRV (n + 2) d T - degreeMeanCoeff d * ((n + 2 : ℕ) : ℝ)))
      atTop (id : ℝ → ℝ) (fun n ↦ uniformTreeMeasure (n + 2))
      (ProbabilityTheory.gaussianReal 0
        (NNReal.mk (degreeVarCoeff d) (degreeVarCoeff_pos hd).le)) :=
  tendstoInDistribution_proj_zero_multivariateGaussian
    (posSemidef_bivariateCovMatrix hd (by omega : 1 ≤ d + 1) (by omega : d ≠ d + 1))
    (NNReal.coe_injective (by simp [Real.coe_toNNReal _ (degreeVarCoeff_pos hd).le]))
    (tendstoInDistribution_centeredDegreeVec hd (by omega : 1 ≤ d + 1) (by omega : d ≠ d + 1))

/-- **Univariate central limit theorem (theoretically standardized form)**: for every `1 ≤ d`,
$(X_d(T) - \mu_d n) / \sqrt{\sigma_d^2 n}$ on `LabeledTree (n + 2)` converges in distribution to
`gaussianReal 0 1`. -/
theorem tendstoInDistribution_stdDegreeRV {d : ℕ} (hd : 1 ≤ d) :
    TendstoInDistribution
      (fun n T ↦ (degreeCountRV (n + 2) d T - degreeMeanCoeff d * ((n + 2 : ℕ) : ℝ)) /
        Real.sqrt (degreeVarCoeff d * ((n + 2 : ℕ) : ℝ)))
      atTop (id : ℝ → ℝ) (fun n ↦ uniformTreeMeasure (n + 2))
      (ProbabilityTheory.gaussianReal 0 1) :=
  tendstoInDistribution_proj_zero_multivariateGaussian
    (posSemidef_bivariateCorrMatrix hd (by omega : 1 ≤ d + 1) (by omega : d ≠ d + 1))
    (by simp)
    (tendstoInDistribution_stdDegreeVec hd (by omega : 1 ≤ d + 1) (by omega : d ≠ d + 1))

/-- **Univariate central limit theorem (empirically standardized form)**: for every `1 ≤ d`,
$(X_d(T) - \mathbb{E}[X_d]) / \sqrt{\mathrm{Var}(X_d)}$ on `LabeledTree (n + 2)` converges in
distribution to `gaussianReal 0 1`. -/
theorem tendstoInDistribution_empStdDegreeRV {d : ℕ} (hd : 1 ≤ d) :
    TendstoInDistribution
      (fun n T ↦
        (degreeCountRV (n + 2) d T -
            ∫ S, degreeCountRV (n + 2) d S ∂uniformTreeMeasure (n + 2)) /
          Real.sqrt (ProbabilityTheory.variance (degreeCountRV (n + 2) d)
            (uniformTreeMeasure (n + 2))))
      atTop (id : ℝ → ℝ) (fun n ↦ uniformTreeMeasure (n + 2))
      (ProbabilityTheory.gaussianReal 0 1) :=
  tendstoInDistribution_proj_zero_multivariateGaussian
    (posSemidef_bivariateCorrMatrix hd (by omega : 1 ≤ d + 1) (by omega : d ≠ d + 1))
    (by simp)
    (tendstoInDistribution_empStdDegreeVec hd (by omega : 1 ≤ d + 1) (by omega : d ≠ d + 1))

/-- **Rényi's leaf-count central limit theorem (`d = 1`)**: the empirically standardized leaf count
`{v : Fin (n + 2) | ∃! w : Fin (n + 2), T.1.Adj v w}.ncard` on uniformly random labeled trees
converges in distribution to `gaussianReal 0 1`. -/
theorem tendstoInDistribution_empStdDegreeRV_one :
    TendstoInDistribution
      (fun n (T : LabeledTree (n + 2)) ↦
        (({v : Fin (n + 2) | ∃! w : Fin (n + 2), T.1.Adj v w}.ncard : ℝ) -
            ∫ S : LabeledTree (n + 2),
              ({v : Fin (n + 2) | ∃! w : Fin (n + 2), S.1.Adj v w}.ncard : ℝ)
              ∂uniformTreeMeasure (n + 2)) /
          Real.sqrt
            (ProbabilityTheory.variance
              (fun S : LabeledTree (n + 2) ↦
                ({v : Fin (n + 2) | ∃! w : Fin (n + 2), S.1.Adj v w}.ncard : ℝ))
              (uniformTreeMeasure (n + 2))))
      atTop (id : ℝ → ℝ) (fun n ↦ uniformTreeMeasure (n + 2))
      (ProbabilityTheory.gaussianReal 0 1) := by
  have hleaf : ∀ m : ℕ, ∀ S : LabeledTree m,
      ({v : Fin m | ∃! w : Fin m, S.1.Adj v w}.ncard : ℝ) = degreeCountRV m 1 S := fun m S ↦ by
    rw [degreeCountRV_apply, degreeCountNat_one_eq_ncard_leaves]
  simp_rw [hleaf]
  exact tendstoInDistribution_empStdDegreeRV (le_rfl : 1 ≤ 1)

/-! ### 6. Concrete Non-Vacuity Witness on Intended Carriers -/

/-- Active intended-domain witness at `(d₁, d₂) = (2, 3)` (`1 < 2 < 3`), verifying strict positive
definiteness of `bivariateCovMatrix 2 3` and `bivariateCorrMatrix 2 3`, nonzero limiting
correlation, probability-measure sample spaces `uniformTreeMeasure (n + 2)`, and nonemptiness of
`LabeledTree 3`. -/
theorem bivariateCovMatrix_posDef_witness_two_three :
    (bivariateCovMatrix 2 3).PosDef ∧
      (bivariateCorrMatrix 2 3).PosDef ∧
      degreeLimitingCorr 2 3 ≠ 0 ∧
      (∀ n, IsProbabilityMeasure (uniformTreeMeasure (n + 2))) ∧
      Nonempty (LabeledTree 3) := by
  refine ⟨posDef_bivariateCovMatrix (by decide) (by decide) (by decide),
    posDef_bivariateCorrMatrix (by decide) (by decide) (by decide), ?_,
    fun _ ↦ inferInstance, inferInstance⟩
  rw [degreeLimitingCorr_def, degreeCovCoeff_def]
  have hnum :
      (2 * ((2 : ℕ) : ℝ) + 2 * ((3 : ℕ) : ℝ) - ((2 : ℕ) : ℝ) * ((3 : ℕ) : ℝ) - 5) = -1 := by
    norm_num
  have hden1 : (((2 - 1).factorial : ℝ) * ((3 - 1).factorial : ℝ) * Real.exp 2) ≠ 0 := by
    positivity
  have hden2 : Real.sqrt (degreeVarCoeff 2 * degreeVarCoeff 3) ≠ 0 :=
    (Real.sqrt_pos.mpr
      (mul_pos (degreeVarCoeff_pos (by decide)) (degreeVarCoeff_pos (by decide)))).ne'
  rw [hnum]
  exact div_ne_zero (div_ne_zero (by norm_num) hden1) hden2

end Papers.arxiv_2201_07326
