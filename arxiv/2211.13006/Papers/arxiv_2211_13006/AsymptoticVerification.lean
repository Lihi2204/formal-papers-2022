module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiangming Meng, Yoshiyuki Kabashima,
   "Quantized Compressed Sensing with Score-based Generative Models", arXiv:2211.13006 (v4),
   https://arxiv.org/abs/2211.13006. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Mul
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Probability.Distributions.ChiSquared.Basic

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Covariance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.Sqrt

/-!
# Asymptotic Verification of the Uninformative Prior and Row-Orthogonality Assumptions

This module formalizes Appendices A and B of Meng and Kabashima (2022):
* **Appendix A (Scalar Gaussian Conjugate Verification of Assumption 1)**:
  For a scalar Gaussian prior `p(x) = N(x; 0, σ₀²)` and Gaussian perturbation likelihood
  `p(x̃ ∣ x) = N(x̃; x, β²)`, we prove the exact Bayesian posterior formula
  `p(x ∣ x̃) = N(x; m_exact, v_exact)` with `m_exact = (σ₀² / (σ₀² + β²)) x̃` and
  `v_exact = (σ₀² β²) / (σ₀² + β²)`, and show that as `β → 0` both `m_exact → m_pseudo = x̃`
  and `v_exact / v_pseudo → 1` (with `v_exact - v_pseudo → 0`).
* **Appendix B (Moment and Chi-Squared / Gamma Verification of Assumption 2 for i.i.d. Gaussian
  Matrices)**:
  For an `M × N` random sensing matrix `A` with i.i.d. entries `A_{in} ~ N(0, σ_A²)` and Gram
  matrix `C = A Aᵀ`, we prove that:
  1. Each rescaled diagonal entry `C_{ii} / σ_A²` follows `χ²(N)` (equivalently `C_{ii}` follows
     `Gamma(N / 2, 2 σ_A²)`), with exact mean `N σ_A²` and variance `2 N σ_A⁴`.
  2. Each off-diagonal entry `C_{ij}` (`i ≠ j`) has mean `0` and variance `N σ_A⁴`.
  3. Under the standard compressed-sensing scaling `σ_A² = 1 / M` with `M = α N` (`α > 0`),
     the diagonal mean remains constant `1 / α` while the diagonal variance `2 / (α² N)` and
     off-diagonal variance `1 / (α² N)` both vanish as `O(1 / N)`, yielding Chebyshev
     convergence in probability `P(|C_{ij}| ≥ ε) ≤ 1 / (α² N ε²) → 0` as `N → ∞`.

## Main declarations

* `Papers.arxiv_2211_13006.exactPosteriorMean`, `exactPosteriorVar`, `pseudoPosteriorMean`,
  `pseudoPosteriorVar`: exact and uninformative-prior posterior moments (Appendix A, eqs. (22) and
  (24)).
* `Papers.arxiv_2211_13006.gaussian_conjugate_density` and
  `exactPosterior_eq_gaussianPDF`: exact Bayesian conjugate Gaussian posterior identity (eqs.
  (20)–(22)).
* `Papers.arxiv_2211_13006.exactPosteriorMean_sub_pseudoPosteriorMean`,
  `exactPosteriorVar_div_pseudoPosteriorVar`, `tendsto_exactPosteriorMean`, and
  `tendsto_exactPosteriorVar_ratio`: closed-form approximation error/ratio and asymptotic
  convergence as `β → 0`.
* `Papers.arxiv_2211_13006.gramMatrix`: Gram matrix `C = A Aᵀ`.
* `Papers.arxiv_2211_13006.diag_gram_hasLaw_rescaled_chiSquared`,
  `diag_gram_hasLaw_gamma`, `diag_gram_integral`, `diag_gram_variance`,
  `diag_gram_mean_scaled`, and `diag_gram_variance_scaled`: chi-squared / gamma law, mean
  `N σ_A²`, variance `2 N σ_A⁴`, and compressed-sensing scaling of `C_{ii}` (Appendix B, eq. (25)).
* `Papers.arxiv_2211_13006.offDiag_gram_integral`, `offDiag_gram_variance`,
  `offDiag_gram_variance_scaled`, `offDiag_gram_variance_tendsto_zero`,
  `offDiag_gram_meas_ge_le`, `offDiag_gram_chebyshev_tendsto_zero`,
  `offDiag_gram_tendsto_inProbability`, and `offDiag_gram_tendsto_inProbability_seq`: zero mean,
  variance `N σ_A⁴`, `O(1/N)` scaling, Chebyshev tail bound, and convergence in probability of
  off-diagonal entries `C_{ij}` (`i ≠ j`, Appendix B, eq. (26)).
* `Papers.arxiv_2211_13006.example_appendixB_gaussian_gram_nonvacuity` and
  `example_appendixB_inProbability_nonvacuity`: concrete product-Gaussian non-vacuity witnesses for
  the Appendix B hypotheses (including the compressed-sensing regime `α = 1 / 2`).

## Source correspondence

* `iclr2023_conference.tex` (`arXiv:2211.13006v4`):
  Appendix A (eqs. (19)–(24)) and Appendix B (eqs. (25)–(26)).
-/

public section

open MeasureTheory ProbabilityTheory Real Matrix Set Filter
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2211_13006

section AppendixA

/-- Exact posterior mean `m_exact = (σ₀² / (σ₀² + β²)) x̃` for the scalar Gaussian prior
`N(0, σ₀²)` under perturbation `x̃ ∣ x ~ N(x, β²)`. -/
noncomputable def exactPosteriorMean (σ₀ β xTilde : ℝ) : ℝ :=
  σ₀ ^ 2 / (σ₀ ^ 2 + β ^ 2) * xTilde

/-- Unfolding lemma for `exactPosteriorMean`. -/
theorem exactPosteriorMean_def (σ₀ β xTilde : ℝ) :
    exactPosteriorMean σ₀ β xTilde = σ₀ ^ 2 / (σ₀ ^ 2 + β ^ 2) * xTilde := by
  rfl

/-- Exact posterior variance `v_exact = (σ₀² β²) / (σ₀² + β²)` for the scalar Gaussian prior
`N(0, σ₀²)` under perturbation `x̃ ∣ x ~ N(x, β²)`. -/
noncomputable def exactPosteriorVar (σ₀ β : ℝ) : ℝ :=
  σ₀ ^ 2 * β ^ 2 / (σ₀ ^ 2 + β ^ 2)

/-- Unfolding lemma for `exactPosteriorVar`. -/
theorem exactPosteriorVar_def (σ₀ β : ℝ) :
    exactPosteriorVar σ₀ β = σ₀ ^ 2 * β ^ 2 / (σ₀ ^ 2 + β ^ 2) := by
  rfl

/-- Pseudo posterior mean `m_pseudo = x̃` under the uninformative-prior approximation
`p(x ∣ x̃) ∝ p(x̃ ∣ x)`. -/
def pseudoPosteriorMean (xTilde : ℝ) : ℝ :=
  xTilde

/-- Unfolding lemma for `pseudoPosteriorMean`. -/
theorem pseudoPosteriorMean_def (xTilde : ℝ) :
    pseudoPosteriorMean xTilde = xTilde := by
  rfl

/-- Pseudo posterior variance `v_pseudo = β²` under the uninformative-prior approximation
`p(x ∣ x̃) ∝ p(x̃ ∣ x)`. -/
def pseudoPosteriorVar (β : ℝ) : ℝ :=
  β ^ 2

/-- Unfolding lemma for `pseudoPosteriorVar`. -/
theorem pseudoPosteriorVar_def (β : ℝ) :
    pseudoPosteriorVar β = β ^ 2 := by
  rfl

/-- Nonnegative-real wrapper for `exactPosteriorVar`. -/
noncomputable def exactPosteriorVarNNReal (σ₀ β : ℝ) : ℝ≥0 :=
  ⟨exactPosteriorVar σ₀ β, by rw [exactPosteriorVar]; positivity⟩

@[simp]
theorem coe_exactPosteriorVarNNReal (σ₀ β : ℝ) :
    (exactPosteriorVarNNReal σ₀ β : ℝ) = exactPosteriorVar σ₀ β := by
  rfl

/-- **Gaussian conjugate product factorization**:
`N(x̃; x, β²) N(x; 0, σ₀²) = N(x̃; 0, σ₀² + β²) N(x; m_exact, v_exact)`. -/
theorem gaussian_conjugate_density {σ₀ β : ℝ} (hσ₀ : σ₀ ≠ 0) (hβ : β ≠ 0) (xTilde x : ℝ) :
    gaussianPDFReal x ⟨β ^ 2, sq_nonneg β⟩ xTilde *
        gaussianPDFReal 0 ⟨σ₀ ^ 2, sq_nonneg σ₀⟩ x =
      gaussianPDFReal 0 ⟨σ₀ ^ 2 + β ^ 2, by positivity⟩ xTilde *
        gaussianPDFReal (exactPosteriorMean σ₀ β xTilde)
          (exactPosteriorVarNNReal σ₀ β) x := by
  have hσ₀_pos : 0 < σ₀ ^ 2 := sq_pos_of_ne_zero hσ₀
  have hβ_pos : 0 < β ^ 2 := sq_pos_of_ne_zero hβ
  have hsum_pos : 0 < σ₀ ^ 2 + β ^ 2 := by linarith
  have hv_pos : 0 < exactPosteriorVar σ₀ β := by
    rw [exactPosteriorVar]
    positivity
  rw [gaussianPDFReal_def x (⟨β ^ 2, sq_nonneg β⟩ : ℝ≥0),
    gaussianPDFReal_def 0 (⟨σ₀ ^ 2, sq_nonneg σ₀⟩ : ℝ≥0),
    gaussianPDFReal_def 0 (⟨σ₀ ^ 2 + β ^ 2, by positivity⟩ : ℝ≥0),
    gaussianPDFReal_def (exactPosteriorMean σ₀ β xTilde) (exactPosteriorVarNNReal σ₀ β)]
  simp only [exactPosteriorMean, exactPosteriorVarNNReal, exactPosteriorVar, sub_zero]
  have hsqrt1 : Real.sqrt (2 * π * β ^ 2) * Real.sqrt (2 * π * σ₀ ^ 2) =
      Real.sqrt (2 * π * (σ₀ ^ 2 + β ^ 2)) *
        Real.sqrt (2 * π * (σ₀ ^ 2 * β ^ 2 / (σ₀ ^ 2 + β ^ 2))) := by
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
    congr 1
    field_simp
  have hexp_arg : -(xTilde - x) ^ 2 / (2 * β ^ 2) + -x ^ 2 / (2 * σ₀ ^ 2) =
      -xTilde ^ 2 / (2 * (σ₀ ^ 2 + β ^ 2)) +
        -(x - σ₀ ^ 2 / (σ₀ ^ 2 + β ^ 2) * xTilde) ^ 2 /
          (2 * (σ₀ ^ 2 * β ^ 2 / (σ₀ ^ 2 + β ^ 2))) := by
    field_simp
    ring
  calc
    (√(2 * π * β ^ 2))⁻¹ * Real.exp (-(xTilde - x) ^ 2 / (2 * β ^ 2)) *
        ((√(2 * π * σ₀ ^ 2))⁻¹ * Real.exp (-x ^ 2 / (2 * σ₀ ^ 2)))
      = ((√(2 * π * β ^ 2) * √(2 * π * σ₀ ^ 2))⁻¹) *
          Real.exp (-(xTilde - x) ^ 2 / (2 * β ^ 2) + -x ^ 2 / (2 * σ₀ ^ 2)) := by
        rw [mul_inv, Real.exp_add]
        ring
    _ = ((√(2 * π * (σ₀ ^ 2 + β ^ 2)) *
          √(2 * π * (σ₀ ^ 2 * β ^ 2 / (σ₀ ^ 2 + β ^ 2))))⁻¹) *
          Real.exp (-xTilde ^ 2 / (2 * (σ₀ ^ 2 + β ^ 2)) +
            -(x - σ₀ ^ 2 / (σ₀ ^ 2 + β ^ 2) * xTilde) ^ 2 /
              (2 * (σ₀ ^ 2 * β ^ 2 / (σ₀ ^ 2 + β ^ 2)))) := by
        rw [hsqrt1, hexp_arg]
    _ = (√(2 * π * (σ₀ ^ 2 + β ^ 2)))⁻¹ * Real.exp (-xTilde ^ 2 / (2 * (σ₀ ^ 2 + β ^ 2))) *
          ((√(2 * π * (σ₀ ^ 2 * β ^ 2 / (σ₀ ^ 2 + β ^ 2))))⁻¹ *
            Real.exp (-(x - σ₀ ^ 2 / (σ₀ ^ 2 + β ^ 2) * xTilde) ^ 2 /
              (2 * (σ₀ ^ 2 * β ^ 2 / (σ₀ ^ 2 + β ^ 2))))) := by
        rw [mul_inv, Real.exp_add]
        ring

/-- **Exact Bayesian posterior density**:
Normalizing the joint product `p(x̃ ∣ x) p(x)` by its marginal integral over `x ∈ ℝ` yields the
exact Gaussian posterior density `N(x; m_exact, v_exact)`. -/
theorem exactPosterior_eq_gaussianPDF {σ₀ β : ℝ} (hσ₀ : σ₀ ≠ 0) (hβ : β ≠ 0) (xTilde x : ℝ) :
    (gaussianPDFReal x ⟨β ^ 2, sq_nonneg β⟩ xTilde *
        gaussianPDFReal 0 ⟨σ₀ ^ 2, sq_nonneg σ₀⟩ x) /
      (∫ u : ℝ, gaussianPDFReal u ⟨β ^ 2, sq_nonneg β⟩ xTilde *
        gaussianPDFReal 0 ⟨σ₀ ^ 2, sq_nonneg σ₀⟩ u) =
      gaussianPDFReal (exactPosteriorMean σ₀ β xTilde)
        (exactPosteriorVarNNReal σ₀ β) x := by
  have hσ₀_pos : 0 < σ₀ ^ 2 := sq_pos_of_ne_zero hσ₀
  have hβ_pos : 0 < β ^ 2 := sq_pos_of_ne_zero hβ
  have hv_ne : exactPosteriorVarNNReal σ₀ β ≠ 0 := by
    intro h
    have hv0 : exactPosteriorVar σ₀ β = 0 := congrArg Subtype.val h
    have hv_pos : 0 < exactPosteriorVar σ₀ β := by
      rw [exactPosteriorVar]
      positivity
    linarith
  have hm_ne : (⟨σ₀ ^ 2 + β ^ 2, by positivity⟩ : ℝ≥0) ≠ 0 := by
    intro h
    have h0 : σ₀ ^ 2 + β ^ 2 = 0 := congrArg Subtype.val h
    linarith
  have hint : (∫ u : ℝ, gaussianPDFReal u ⟨β ^ 2, sq_nonneg β⟩ xTilde *
        gaussianPDFReal 0 ⟨σ₀ ^ 2, sq_nonneg σ₀⟩ u) =
      gaussianPDFReal 0 ⟨σ₀ ^ 2 + β ^ 2, by positivity⟩ xTilde := by
    simp_rw [gaussian_conjugate_density hσ₀ hβ xTilde]
    rw [integral_const_mul, integral_gaussianPDFReal_eq_one _ hv_ne, mul_one]
  rw [gaussian_conjugate_density hσ₀ hβ xTilde x, hint]
  have hm_pos : 0 < gaussianPDFReal 0 ⟨σ₀ ^ 2 + β ^ 2, by positivity⟩ xTilde :=
    gaussianPDFReal_pos 0 _ xTilde hm_ne
  exact mul_div_cancel_left₀ _ hm_pos.ne'

/-- **Asymptotic convergence of the posterior mean as `β → 0`**:
For any fixed prior standard deviation `σ₀ ≠ 0`, `m_exact(β) → m_pseudo = x̃` as `β → 0`. -/
theorem tendsto_exactPosteriorMean {σ₀ : ℝ} (hσ₀ : σ₀ ≠ 0) (xTilde : ℝ) :
    Tendsto (fun β : ℝ ↦ exactPosteriorMean σ₀ β xTilde) (𝓝 0)
      (𝓝 (pseudoPosteriorMean xTilde)) := by
  have hσ₀_pos : 0 < σ₀ ^ 2 := sq_pos_of_ne_zero hσ₀
  have hcont : Continuous (fun β : ℝ ↦ exactPosteriorMean σ₀ β xTilde) := by
    unfold exactPosteriorMean
    fun_prop (disch := intro β; positivity)
  have h0 : exactPosteriorMean σ₀ 0 xTilde = pseudoPosteriorMean xTilde := by
    simp [exactPosteriorMean, pseudoPosteriorMean, div_self hσ₀_pos.ne']
  rw [← h0]
  exact hcont.continuousAt

/-- **Asymptotic additive convergence of the posterior variance as `β → 0`**:
`v_exact(β) - v_pseudo(β) → 0` as `β → 0`. -/
theorem tendsto_exactPosteriorVar_sub (σ₀ : ℝ) :
    Tendsto (fun β : ℝ ↦ exactPosteriorVar σ₀ β - pseudoPosteriorVar β) (𝓝 0) (𝓝 0) := by
  by_cases hσ₀ : σ₀ = 0
  · subst hσ₀
    have heq : (fun β : ℝ ↦ exactPosteriorVar 0 β - pseudoPosteriorVar β) =
        fun β : ℝ ↦ -β ^ 2 := by
      funext β
      simp [exactPosteriorVar, pseudoPosteriorVar]
    rw [heq]
    have hcont : Continuous (fun β : ℝ ↦ -β ^ 2) := by fun_prop
    simpa using hcont.tendsto 0
  · have hσ₀_pos : 0 < σ₀ ^ 2 := sq_pos_of_ne_zero hσ₀
    have hcont : Continuous (fun β : ℝ ↦ exactPosteriorVar σ₀ β - pseudoPosteriorVar β) := by
      unfold exactPosteriorVar pseudoPosteriorVar
      fun_prop (disch := intro β; positivity)
    have h0 : exactPosteriorVar σ₀ 0 - pseudoPosteriorVar 0 = 0 := by
      simp [exactPosteriorVar, pseudoPosteriorVar]
    simpa [h0] using hcont.tendsto 0

/-- **Asymptotic relative convergence of the posterior variance as `β → 0`**:
For any fixed `σ₀ ≠ 0`, `v_exact(β) / v_pseudo(β) → 1` as `β → 0` (`β ≠ 0`). -/
theorem tendsto_exactPosteriorVar_ratio {σ₀ : ℝ} (hσ₀ : σ₀ ≠ 0) :
    Tendsto (fun β : ℝ ↦ exactPosteriorVar σ₀ β / pseudoPosteriorVar β) (𝓝[≠] 0) (𝓝 1) := by
  have hσ₀_pos : 0 < σ₀ ^ 2 := sq_pos_of_ne_zero hσ₀
  have hev : (fun β : ℝ ↦ exactPosteriorVar σ₀ β / pseudoPosteriorVar β) =ᶠ[𝓝[≠] 0]
      (fun β : ℝ ↦ σ₀ ^ 2 / (σ₀ ^ 2 + β ^ 2)) := by
    rw [eventuallyEq_nhdsWithin_iff]
    refine Filter.Eventually.of_forall fun β (hβ : β ≠ 0) ↦ ?_
    have hβ2 : β ^ 2 ≠ 0 := pow_ne_zero 2 hβ
    have hsum : σ₀ ^ 2 + β ^ 2 ≠ 0 := by positivity
    simp only [exactPosteriorVar, pseudoPosteriorVar]
    field_simp
  rw [tendsto_congr' hev]
  have hcont : Continuous (fun β : ℝ ↦ σ₀ ^ 2 / (σ₀ ^ 2 + β ^ 2)) := by
    fun_prop (disch := intro β; positivity)
  have h0 : σ₀ ^ 2 / (σ₀ ^ 2 + (0 : ℝ) ^ 2) = 1 := by
    simp [div_self hσ₀_pos.ne']
  rw [← h0]
  exact (hcont.tendsto 0).mono_left nhdsWithin_le_nhds

/-- **Closed-form posterior mean approximation error**:
For `σ₀² + β² ≠ 0`, `m_exact - m_pseudo = -(β² / (σ₀² + β²)) x̃`
(Appendix A, eqs. (22) and (24)). -/
theorem exactPosteriorMean_sub_pseudoPosteriorMean (σ₀ β xTilde : ℝ) (h : σ₀ ^ 2 + β ^ 2 ≠ 0) :
    exactPosteriorMean σ₀ β xTilde - pseudoPosteriorMean xTilde =
      -(β ^ 2 / (σ₀ ^ 2 + β ^ 2)) * xTilde := by
  rw [exactPosteriorMean, pseudoPosteriorMean]
  field_simp
  ring

/-- **Closed-form relative posterior variance ratio**:
For `β ≠ 0`, `v_exact / v_pseudo = σ₀² / (σ₀² + β²)` (Appendix A, eqs. (22) and (24)). -/
theorem exactPosteriorVar_div_pseudoPosteriorVar (σ₀ : ℝ) {β : ℝ} (hβ : β ≠ 0) :
    exactPosteriorVar σ₀ β / pseudoPosteriorVar β = σ₀ ^ 2 / (σ₀ ^ 2 + β ^ 2) := by
  have hβ2 : β ^ 2 ≠ 0 := pow_ne_zero 2 hβ
  have hsum : σ₀ ^ 2 + β ^ 2 ≠ 0 := by positivity
  rw [exactPosteriorVar, pseudoPosteriorVar]
  field_simp

end AppendixA

section AppendixB

/-- Gram matrix `C = A Aᵀ` of a sensing matrix `A : Matrix M N ℝ`. -/
def gramMatrix {M N : Type*} [Fintype N] (A : Matrix M N ℝ) : Matrix M M ℝ :=
  A * Aᵀ

/-- Unfolding lemma for `gramMatrix`. -/
theorem gramMatrix_def {M N : Type*} [Fintype N] (A : Matrix M N ℝ) :
    gramMatrix A = A * Aᵀ := by
  rfl

@[simp]
theorem gramMatrix_apply {M N : Type*} [Fintype N] (A : Matrix M N ℝ) (i j : M) :
    gramMatrix A i j = ∑ n : N, A i n * A j n := by
  simp [gramMatrix, Matrix.mul_apply]

/-- **Standard normal square has the chi-squared law `χ²(1)`**:
If `Z ~ N(0, 1)`, then `Z² ~ χ²(1)`. -/
theorem hasLaw_sq_chiSquaredMeasure_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P) :
    HasLaw (fun ω ↦ Z ω ^ 2) (TauCeti.Probability.chiSquaredMeasure 1) P := by
  have hmeas_sq : Measurable (fun t : ℝ ↦ t ^ 2) := by fun_prop
  have hmeas_abs : Measurable (fun t : ℝ ↦ |t|) := by fun_prop
  refine ⟨hmeas_sq.aemeasurable.comp_aemeasurable hZ.aemeasurable, ?_⟩
  have hcomp : (fun ω ↦ Z ω ^ 2) = (fun t : ℝ ↦ t ^ 2) ∘ Z := by rfl
  rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable hmeas_sq.aemeasurable hZ.aemeasurable,
    hZ.map_eq]
  have habs_sq : (fun t : ℝ ↦ t ^ 2) = (fun t : ℝ ↦ t ^ 2) ∘ (fun t : ℝ ↦ |t|) :=
    funext fun t ↦ (sq_abs t).symm
  rw [habs_sq, ← Measure.map_map hmeas_sq hmeas_abs]
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
    TauCeti.Probability.map_abs_withDensity (measurable_gaussianPDF 0 1)]
  have hdens : volume.withDensity ((Ioi (0 : ℝ)).indicator
        fun x ↦ gaussianPDF 0 1 x + gaussianPDF 0 1 (-x)) =
      (volume.restrict (Ioi (0 : ℝ))).withDensity fun t ↦ ENNReal.ofReal
        ((2 : ℝ) ^ (1 - (1 : ℝ) / 2) / Real.Gamma ((1 : ℝ) / 2) *
          t ^ ((1 : ℝ) - 1) * Real.exp (-t ^ 2 / 2)) := by
    rw [withDensity_indicator measurableSet_Ioi]
    refine withDensity_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht_pos : (0 : ℝ) < t := ht
    simp only [gaussianPDF, gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero, neg_sq]
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    rw [Real.Gamma_one_half_eq]
    have hpow0 : t ^ ((1 : ℝ) - 1) = 1 := by simp
    have hpow2 : (2 : ℝ) ^ (1 - (1 : ℝ) / 2) = Real.sqrt 2 := by
      rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, Real.sqrt_eq_rpow]
    rw [hpow0, hpow2, Real.sqrt_mul (by positivity)]
    have hpi : Real.sqrt π ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have h2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by positivity)
    field_simp
    rw [hsq2]
    ring
  rw [hdens, TauCeti.Probability.map_sq_withDensity_eq_chiSquaredMeasure one_pos]

/-- **Rescaled diagonal Gram entry follows `χ²(N)`**:
If the entries `A_{in}` (`n : N`) of row `i` are mutually independent `N(0, σ_A²)` random variables
with `σ_A ≠ 0`, then `C_{ii} / σ_A² = ∑_n (A_{in} / σ_A)²` follows `χ²(N)`. -/
theorem diag_gram_hasLaw_rescaled_chiSquared {Ω M N : Type*} [MeasurableSpace Ω] [Fintype N]
    {P : Measure Ω} {A : Ω → Matrix M N ℝ} {σA : ℝ} (hσA : σA ≠ 0) (i : M)
    (hindep : iIndepFun (fun n : N ↦ fun ω ↦ A ω i n) P)
    (hlaw : ∀ n : N, HasLaw (fun ω ↦ A ω i n) (gaussianReal 0 ⟨σA ^ 2, sq_nonneg σA⟩) P) :
    HasLaw (fun ω ↦ gramMatrix (A ω) i i / σA ^ 2)
      (TauCeti.Probability.chiSquaredMeasure (Fintype.card N)) P := by
  have hσA2 : σA ^ 2 ≠ 0 := pow_ne_zero 2 hσA
  have hsum_eq : (fun ω ↦ gramMatrix (A ω) i i / σA ^ 2) =
      fun ω ↦ ∑ n : N, (A ω i n / σA) ^ 2 := by
    funext ω
    rw [gramMatrix_apply, Finset.sum_div]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    field_simp
  rw [hsum_eq]
  have hindep_sq : iIndepFun (fun n : N ↦ fun ω ↦ (A ω i n / σA) ^ 2) P :=
    ProbabilityTheory.iIndepFun.comp hindep (fun _ x ↦ (x / σA) ^ 2) fun _ ↦ by fun_prop
  have hlaw_sq : ∀ n : N,
      HasLaw (fun ω ↦ (A ω i n / σA) ^ 2) (TauCeti.Probability.chiSquaredMeasure 1) P := by
    intro n
    have hstd : HasLaw (fun ω ↦ A ω i n / σA) (gaussianReal 0 1) P := by
      have hd := gaussianReal_div_const (hlaw n) σA
      have hmeas_eq : gaussianReal (0 / σA)
          (NNReal.mk (σA ^ 2) (sq_nonneg σA) / NNReal.mk (σA ^ 2) (sq_nonneg σA)) =
          gaussianReal 0 1 := by
        rw [zero_div,
          div_self ((@NNReal.coe_ne_zero (NNReal.mk (σA ^ 2) (sq_nonneg σA))).mp hσA2)]
      exact hmeas_eq ▸ hd
    exact hasLaw_sq_chiSquaredMeasure_one hstd
  have hchi := TauCeti.Probability.iIndepFun.hasLaw_sum_chiSquared hindep_sq hlaw_sq
  simpa using hchi

/-- **Diagonal Gram entry follows a Gamma law**:
When `N` is nonempty and `σ_A ≠ 0`, each diagonal Gram entry `C_{ii} = ∑_n A_{in}²` follows
`gammaMeasure ((Fintype.card N : ℝ) / 2) (1 / (2 * σ_A²))` (shape `N / 2`, scale `2 σ_A²`). -/
theorem diag_gram_hasLaw_gamma {Ω M N : Type*} [MeasurableSpace Ω] [Fintype N] [Nonempty N]
    {P : Measure Ω} {A : Ω → Matrix M N ℝ} {σA : ℝ} (hσA : σA ≠ 0) (i : M)
    (hindep : iIndepFun (fun n : N ↦ fun ω ↦ A ω i n) P)
    (hlaw : ∀ n : N, HasLaw (fun ω ↦ A ω i n) (gaussianReal 0 ⟨σA ^ 2, sq_nonneg σA⟩) P) :
    HasLaw (fun ω ↦ gramMatrix (A ω) i i)
      (gammaMeasure ((Fintype.card N : ℝ) / 2) (1 / (2 * σA ^ 2))) P := by
  have hchi := diag_gram_hasLaw_rescaled_chiSquared hσA i hindep hlaw
  have hcard : (0 : ℝ) < (Fintype.card N : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hσA2 : 0 < σA ^ 2 := sq_pos_of_ne_zero hσA
  have hgamma : HasLaw (fun ω ↦ gramMatrix (A ω) i i / σA ^ 2)
      (gammaMeasure ((Fintype.card N : ℝ) / 2) (1 / 2)) P := by
    rwa [TauCeti.Probability.chiSquaredMeasure_eq_gammaMeasure hcard] at hchi
  have hscale : (fun ω ↦ gramMatrix (A ω) i i) =
      (fun t : ℝ ↦ σA ^ 2 * t) ∘ fun ω ↦ gramMatrix (A ω) i i / σA ^ 2 := by
    funext ω
    simp only [Function.comp_apply, mul_div_cancel₀ _ hσA2.ne']
  have hmul : HasLaw (fun t : ℝ ↦ σA ^ 2 * t)
      ((gammaMeasure ((Fintype.card N : ℝ) / 2) (1 / 2)).map (σA ^ 2 * ·))
      (gammaMeasure ((Fintype.card N : ℝ) / 2) (1 / 2)) :=
    ⟨(measurable_const_mul (σA ^ 2)).aemeasurable, rfl⟩
  have hmapped := hmul.comp hgamma
  have hrate : (1 / 2 : ℝ) / σA ^ 2 = 1 / (2 * σA ^ 2) := by ring
  rw [TauCeti.Probability.gammaMeasure_map_const_mul hσA2, hrate, ← hscale] at hmapped
  exact hmapped

/-- **Mean of a diagonal Gram entry**:
`𝔼[C_{ii}] = N σ_A²`. -/
theorem diag_gram_integral {Ω M N : Type*} [MeasurableSpace Ω] [Fintype N]
    {P : Measure Ω} {A : Ω → Matrix M N ℝ} {σA : ℝ} (hσA : σA ≠ 0) (i : M)
    (hindep : iIndepFun (fun n : N ↦ fun ω ↦ A ω i n) P)
    (hlaw : ∀ n : N, HasLaw (fun ω ↦ A ω i n) (gaussianReal 0 ⟨σA ^ 2, sq_nonneg σA⟩) P) :
    ∫ ω, gramMatrix (A ω) i i ∂P = (Fintype.card N : ℝ) * σA ^ 2 := by
  have hchi := diag_gram_hasLaw_rescaled_chiSquared hσA i hindep hlaw
  have hmean_div : ∫ ω, gramMatrix (A ω) i i / σA ^ 2 ∂P = (Fintype.card N : ℝ) :=
    hchi.integral_eq.trans
      (TauCeti.Probability.integral_id_chiSquaredMeasure (Nat.cast_nonneg _))
  have heq : (fun ω ↦ gramMatrix (A ω) i i) =
      fun ω ↦ σA ^ 2 * (gramMatrix (A ω) i i / σA ^ 2) := by
    funext ω
    rw [mul_div_cancel₀ _ (pow_ne_zero 2 hσA)]
  rw [heq, integral_const_mul, hmean_div, mul_comm]

/-- **Variance of a diagonal Gram entry**:
`Var(C_{ii}) = 2 N σ_A⁴`. -/
theorem diag_gram_variance {Ω M N : Type*} [MeasurableSpace Ω] [Fintype N]
    {P : Measure Ω} {A : Ω → Matrix M N ℝ} {σA : ℝ} (hσA : σA ≠ 0) (i : M)
    (hindep : iIndepFun (fun n : N ↦ fun ω ↦ A ω i n) P)
    (hlaw : ∀ n : N, HasLaw (fun ω ↦ A ω i n) (gaussianReal 0 ⟨σA ^ 2, sq_nonneg σA⟩) P) :
    Var[fun ω ↦ gramMatrix (A ω) i i; P] = 2 * (Fintype.card N : ℝ) * σA ^ 4 := by
  have hchi := diag_gram_hasLaw_rescaled_chiSquared hσA i hindep hlaw
  have hvar_div : Var[fun ω ↦ gramMatrix (A ω) i i / σA ^ 2; P] =
      2 * (Fintype.card N : ℝ) :=
    hchi.variance_eq.trans
      (TauCeti.Probability.variance_id_chiSquaredMeasure (Nat.cast_nonneg _))
  have heq : (fun ω ↦ gramMatrix (A ω) i i) =
      fun ω ↦ σA ^ 2 * (gramMatrix (A ω) i i / σA ^ 2) := by
    funext ω
    rw [mul_div_cancel₀ _ (pow_ne_zero 2 hσA)]
  rw [heq, variance_const_mul, hvar_div]
  ring

/-- **Mean of an off-diagonal Gram entry**:
For `i ≠ j`, `𝔼[C_{ij}] = 0`. -/
theorem offDiag_gram_integral {Ω M N : Type*} [MeasurableSpace Ω] [Fintype N]
    {P : Measure Ω} {A : Ω → Matrix M N ℝ} {σA : ℝ}
    {i j : M} (hij : i ≠ j)
    (hindep : iIndepFun (fun p : M × N ↦ fun ω ↦ A ω p.1 p.2) P)
    (hlaw : ∀ m n, HasLaw (fun ω ↦ A ω m n) (gaussianReal 0 ⟨σA ^ 2, sq_nonneg σA⟩) P) :
    ∫ ω, gramMatrix (A ω) i j ∂P = 0 := by
  have h_int1 : ∀ m n, Integrable (fun ω ↦ A ω m n) P := by
    intro m n
    refine (hlaw m n).integrable ?_
    rw [← memLp_one_iff_integrable]
    exact memLp_id_gaussianReal 1
  have hint_prod : ∀ n : N, ∫ ω, A ω i n * A ω j n ∂P = 0 := by
    intro n
    have hij_pair : (i, n) ≠ (j, n) := fun h ↦ hij (Prod.mk.inj h).1
    have hind_ij : (fun ω ↦ A ω i n) ⟂ᵢ[P] (fun ω ↦ A ω j n) :=
      ProbabilityTheory.iIndepFun.indepFun hindep hij_pair
    have hmul := ProbabilityTheory.IndepFun.integral_mul_eq_mul_integral hind_ij
      (hlaw i n).aemeasurable.aestronglyMeasurable (hlaw j n).aemeasurable.aestronglyMeasurable
    have hmean_i : ∫ ω, A ω i n ∂P = 0 :=
      (hlaw i n).integral_eq.trans integral_id_gaussianReal
    simpa [Pi.mul_apply, hmean_i] using hmul
  have hint_all : ∀ n ∈ (Finset.univ : Finset N),
      Integrable (fun ω ↦ A ω i n * A ω j n) P := by
    intro n _
    have hij_pair : (i, n) ≠ (j, n) := fun h ↦ hij (Prod.mk.inj h).1
    exact ProbabilityTheory.IndepFun.integrable_mul
      (ProbabilityTheory.iIndepFun.indepFun hindep hij_pair) (h_int1 i n) (h_int1 j n)
  simp_rw [gramMatrix_apply]
  rw [integral_finsetSum _ hint_all]
  simp [hint_prod]

/-- **Variance of an off-diagonal Gram entry**:
For `i ≠ j`, `Var(C_{ij}) = N σ_A⁴`. -/
theorem offDiag_gram_variance {Ω M N : Type*} [MeasurableSpace Ω] [Fintype N]
    {P : Measure Ω} [IsProbabilityMeasure P] {A : Ω → Matrix M N ℝ} {σA : ℝ}
    {i j : M} (hij : i ≠ j)
    (hindep : iIndepFun (fun p : M × N ↦ fun ω ↦ A ω p.1 p.2) P)
    (hlaw : ∀ m n, HasLaw (fun ω ↦ A ω m n) (gaussianReal 0 ⟨σA ^ 2, sq_nonneg σA⟩) P) :
    Var[fun ω ↦ gramMatrix (A ω) i j; P] = (Fintype.card N : ℝ) * σA ^ 4 := by
  classical
  let Y : N → Ω → ℝ := fun n ω ↦ A ω i n * A ω j n
  have hY_aesm : ∀ n : N, AEStronglyMeasurable (Y n) P :=
    fun n ↦ (hlaw i n).aemeasurable.aestronglyMeasurable.mul
      (hlaw j n).aemeasurable.aestronglyMeasurable
  have h_mem2 : ∀ m n, MemLp (fun ω ↦ A ω m n) 2 P :=
    fun m n ↦ (hlaw m n).memLp (memLp_id_gaussianReal 2)
  have hsq_int : ∀ m n, ∫ ω, A ω m n ^ 2 ∂P = σA ^ 2 := by
    intro m n
    have hvar : Var[fun ω ↦ A ω m n; P] = σA ^ 2 :=
      (hlaw m n).variance_eq.trans variance_fun_id_gaussianReal
    have hmean : ∫ ω, A ω m n ∂P = 0 :=
      (hlaw m n).integral_eq.trans integral_id_gaussianReal
    rw [variance_eq_sub (h_mem2 m n), hmean] at hvar
    simpa using hvar
  have hY_mem2 : ∀ n : N, MemLp (Y n) 2 P := by
    intro n
    rw [memLp_two_iff_integrable_sq (hY_aesm n)]
    have hij_pair : (i, n) ≠ (j, n) := fun h ↦ hij (Prod.mk.inj h).1
    have hind_sq : (fun ω ↦ A ω i n ^ 2) ⟂ᵢ[P] (fun ω ↦ A ω j n ^ 2) :=
      ProbabilityTheory.IndepFun.comp (ProbabilityTheory.iIndepFun.indepFun hindep hij_pair)
        (φ := fun x : ℝ ↦ x ^ 2) (ψ := fun x : ℝ ↦ x ^ 2) (by fun_prop) (by fun_prop)
    have hprod_eq : (fun ω ↦ Y n ω ^ 2) =
        fun ω ↦ A ω i n ^ 2 * A ω j n ^ 2 :=
      funext fun ω ↦ mul_pow (A ω i n) (A ω j n) 2
    rw [hprod_eq]
    exact ProbabilityTheory.IndepFun.integrable_mul hind_sq
      (h_mem2 i n).integrable_sq (h_mem2 j n).integrable_sq
  have hY_mean : ∀ n : N, ∫ ω, Y n ω ∂P = 0 := by
    intro n
    have hij_pair : (i, n) ≠ (j, n) := fun h ↦ hij (Prod.mk.inj h).1
    have hind_ij : (fun ω ↦ A ω i n) ⟂ᵢ[P] (fun ω ↦ A ω j n) :=
      ProbabilityTheory.iIndepFun.indepFun hindep hij_pair
    have hmul := ProbabilityTheory.IndepFun.integral_mul_eq_mul_integral hind_ij
      (hlaw i n).aemeasurable.aestronglyMeasurable (hlaw j n).aemeasurable.aestronglyMeasurable
    have hmean_i : ∫ ω, A ω i n ∂P = 0 :=
      (hlaw i n).integral_eq.trans integral_id_gaussianReal
    simpa [Y, Pi.mul_apply, hmean_i] using hmul
  have hY_var : ∀ n : N, Var[Y n; P] = σA ^ 4 := by
    intro n
    rw [variance_eq_sub (hY_mem2 n), hY_mean n]
    have hij_pair : (i, n) ≠ (j, n) := fun h ↦ hij (Prod.mk.inj h).1
    have hind_sq : (fun ω ↦ A ω i n ^ 2) ⟂ᵢ[P] (fun ω ↦ A ω j n ^ 2) :=
      ProbabilityTheory.IndepFun.comp (ProbabilityTheory.iIndepFun.indepFun hindep hij_pair)
        (φ := fun x : ℝ ↦ x ^ 2) (ψ := fun x : ℝ ↦ x ^ 2) (by fun_prop) (by fun_prop)
    have hprod_eq : (Y n ^ 2) =
        (fun ω ↦ A ω i n ^ 2) * (fun ω ↦ A ω j n ^ 2) :=
      funext fun ω ↦ mul_pow (A ω i n) (A ω j n) 2
    rw [hprod_eq, ProbabilityTheory.IndepFun.integral_mul_eq_mul_integral hind_sq
      ((hlaw i n).aemeasurable.aestronglyMeasurable.pow 2)
      ((hlaw j n).aemeasurable.aestronglyMeasurable.pow 2),
      hsq_int i n, hsq_int j n]
    ring
  have hY_indep : Pairwise (fun n m : N ↦ Y n ⟂ᵢ[P] Y m) := by
    intro n m hnm
    have h_pairs := ProbabilityTheory.iIndepFun.indepFun_prodMk_prodMk₀ hindep
      (fun p ↦ (hlaw p.1 p.2).aemeasurable) (i, n) (j, n) (i, m) (j, m)
      (fun h ↦ hnm (Prod.mk.inj h).2)
      (fun h ↦ hnm (Prod.mk.inj h).2)
      (fun h ↦ hnm (Prod.mk.inj h).2)
      (fun h ↦ hnm (Prod.mk.inj h).2)
    exact ProbabilityTheory.IndepFun.comp h_pairs
      (φ := fun p : ℝ × ℝ ↦ p.1 * p.2) (ψ := fun p : ℝ × ℝ ↦ p.1 * p.2)
      measurable_mul measurable_mul
  have hgram_eq : (fun ω ↦ gramMatrix (A ω) i j) = ∑ n : N, Y n := by
    funext ω
    simp [Y, gramMatrix_apply]
  rw [hgram_eq, variance_sum hY_mem2]
  have hcov : ∀ n m : N, cov[Y n, Y m; P] = if n = m then σA ^ 4 else 0 := by
    intro n m
    by_cases hnm : n = m
    · subst hnm
      rw [ite_eq_left rfl, covariance_self (hY_aesm n).aemeasurable, hY_var n]
    · rw [ite_eq_right hnm,
        ProbabilityTheory.IndepFun.covariance_eq_zero (hY_indep hnm) (hY_mem2 n) (hY_mem2 m)]
  simp [hcov]

/-- **Compressed-sensing scaling of diagonal Gram mean**:
When `σ_A² = 1 / M` and `M = α N` with `α ≠ 0` and `N ≠ 0`, the diagonal Gram mean `N σ_A²` stays
constant and equals `1 / α`. -/
theorem diag_gram_mean_scaled {M N : ℕ} (hN : N ≠ 0) {α σA : ℝ} (hα : α ≠ 0)
    (hM : (M : ℝ) = α * (N : ℝ)) (hσA : σA ^ 2 = 1 / (M : ℝ)) :
    (N : ℝ) * σA ^ 2 = 1 / α := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  rw [hσA, hM]
  field_simp

/-- **Compressed-sensing scaling of diagonal Gram variance**:
When `σ_A² = 1 / M` and `M = α N` with `α ≠ 0` and `N ≠ 0`, the diagonal Gram variance `2 N σ_A⁴`
equals `2 / (α² N)`. -/
theorem diag_gram_variance_scaled {M N : ℕ} (hN : N ≠ 0) {α σA : ℝ} (hα : α ≠ 0)
    (hM : (M : ℝ) = α * (N : ℝ)) (hσA : σA ^ 2 = 1 / (M : ℝ)) :
    2 * (N : ℝ) * σA ^ 4 = 2 / (α ^ 2 * (N : ℝ)) := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have h4 : σA ^ 4 = (σA ^ 2) ^ 2 := by ring
  rw [h4, hσA, hM]
  field_simp

/-- **Compressed-sensing scaling of off-diagonal Gram variance**:
When `σ_A² = 1 / M` and `M = α N` with `α ≠ 0` and `N ≠ 0`, the off-diagonal Gram variance
`N σ_A⁴` equals `1 / (α² N)`. -/
theorem offDiag_gram_variance_scaled {M N : ℕ} (hN : N ≠ 0) {α σA : ℝ} (hα : α ≠ 0)
    (hM : (M : ℝ) = α * (N : ℝ)) (hσA : σA ^ 2 = 1 / (M : ℝ)) :
    (N : ℝ) * σA ^ 4 = 1 / (α ^ 2 * (N : ℝ)) := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have hM_ne : (M : ℝ) ≠ 0 := by
    rw [hM]
    exact mul_ne_zero hα hN_ne
  have h4 : σA ^ 4 = (σA ^ 2) ^ 2 := by ring
  rw [h4, hσA, hM]
  field_simp

/-- **Asymptotic vanishing of off-diagonal Gram variance as `N → ∞`**:
For any fixed measurement ratio `α ≠ 0`, `1 / (α² N) → 0` as `N → ∞`. -/
theorem offDiag_gram_variance_tendsto_zero {α : ℝ} (hα : α ≠ 0) :
    Tendsto (fun N : ℕ ↦ 1 / (α ^ 2 * (N : ℝ))) atTop (𝓝 0) := by
  have hα2 : α ^ 2 ≠ 0 := pow_ne_zero 2 hα
  have heq : (fun N : ℕ ↦ 1 / (α ^ 2 * (N : ℝ))) =
      fun N : ℕ ↦ (α ^ 2)⁻¹ * ((N : ℝ)⁻¹) := by
    funext N
    rw [one_div, mul_inv]
  rw [heq]
  simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (α ^ 2)⁻¹

/-- **Chebyshev tail bound for off-diagonal Gram entries**:
For `i ≠ j` and any tolerance `ε > 0`,
`P(|C_{ij}| ≥ ε) ≤ ENNReal.ofReal (N σ_A⁴ / ε²)`. -/
theorem offDiag_gram_meas_ge_le {Ω M N : Type*} [MeasurableSpace Ω] [Fintype N]
    {P : Measure Ω} [IsProbabilityMeasure P] {A : Ω → Matrix M N ℝ} {σA : ℝ}
    {i j : M} (hij : i ≠ j)
    (hindep : iIndepFun (fun p : M × N ↦ fun ω ↦ A ω p.1 p.2) P)
    (hlaw : ∀ m n, HasLaw (fun ω ↦ A ω m n) (gaussianReal 0 ⟨σA ^ 2, sq_nonneg σA⟩) P)
    {ε : ℝ} (hε : 0 < ε) :
    P {ω | ε ≤ |gramMatrix (A ω) i j|} ≤
      ENNReal.ofReal ((Fintype.card N : ℝ) * σA ^ 4 / ε ^ 2) := by
  have h_mem2 : ∀ m n, MemLp (fun ω ↦ A ω m n) 2 P :=
    fun m n ↦ (hlaw m n).memLp (memLp_id_gaussianReal 2)
  have hterm_mem2 : ∀ n : N, MemLp (fun ω ↦ A ω i n * A ω j n) 2 P := by
    intro n
    have haesm : AEStronglyMeasurable (fun ω ↦ A ω i n * A ω j n) P :=
      (hlaw i n).aemeasurable.aestronglyMeasurable.mul
        (hlaw j n).aemeasurable.aestronglyMeasurable
    rw [memLp_two_iff_integrable_sq haesm]
    have hij_pair : (i, n) ≠ (j, n) := fun h ↦ hij (Prod.mk.inj h).1
    have hind_sq : (fun ω ↦ A ω i n ^ 2) ⟂ᵢ[P] (fun ω ↦ A ω j n ^ 2) :=
      ProbabilityTheory.IndepFun.comp (ProbabilityTheory.iIndepFun.indepFun hindep hij_pair)
        (φ := fun x : ℝ ↦ x ^ 2) (ψ := fun x : ℝ ↦ x ^ 2) (by fun_prop) (by fun_prop)
    have hprod_eq : (fun ω ↦ (A ω i n * A ω j n) ^ 2) =
        fun ω ↦ A ω i n ^ 2 * A ω j n ^ 2 :=
      funext fun ω ↦ mul_pow (A ω i n) (A ω j n) 2
    rw [hprod_eq]
    exact ProbabilityTheory.IndepFun.integrable_mul hind_sq
      (h_mem2 i n).integrable_sq (h_mem2 j n).integrable_sq
  have hgram_mem2 : MemLp (fun ω ↦ gramMatrix (A ω) i j) 2 P := by
    have hsum_eq : (fun ω ↦ gramMatrix (A ω) i j) =
        ∑ n : N, fun ω ↦ A ω i n * A ω j n := by
      funext ω
      simp [gramMatrix_apply]
    rw [hsum_eq]
    exact memLp_finsetSum' Finset.univ fun n _ ↦ hterm_mem2 n
  have hcheb := ProbabilityTheory.meas_ge_le_variance_div_sq hgram_mem2 hε
  rw [offDiag_gram_integral hij hindep hlaw, offDiag_gram_variance hij hindep hlaw] at hcheb
  simpa only [sub_zero] using hcheb

/-- **Asymptotic convergence in probability of off-diagonal Gram entries as `N → ∞`**:
For any fixed measurement ratio `α ≠ 0` and real tolerance `ε`, the Chebyshev tail bound
`ENNReal.ofReal (1 / (α² N ε²))` tends to `0` as `N → ∞`. -/
theorem offDiag_gram_chebyshev_tendsto_zero {α : ℝ} (hα : α ≠ 0) (ε : ℝ) :
    Tendsto (fun N : ℕ ↦ ENNReal.ofReal (1 / (α ^ 2 * (N : ℝ) * ε ^ 2))) atTop (𝓝 0) := by
  have hreal : Tendsto (fun N : ℕ ↦ 1 / (α ^ 2 * (N : ℝ) * ε ^ 2)) atTop (𝓝 0) := by
    have heq : (fun N : ℕ ↦ 1 / (α ^ 2 * (N : ℝ) * ε ^ 2)) =
        fun N : ℕ ↦ (1 / (α ^ 2 * (N : ℝ))) / ε ^ 2 := by
      funext N
      rw [div_div]
    rw [heq]
    simpa [zero_div] using (offDiag_gram_variance_tendsto_zero hα).div_const (ε ^ 2)
  simpa using ENNReal.tendsto_ofReal hreal

/-- **Convergence in probability of off-diagonal Gram entries as `N → ∞`**:
Under the compressed-sensing scaling `σ_A² = 1 / M` with asymptotic measurement ratio
`M N / N → α` (`α > 0`, covering both `0 < α < 1` and `α ≥ 1`), for any sequence of
eventually off-diagonal index pairs `i N ≠ j N` and tolerance `ε > 0`,
`P(|C_{i N, j N}| ≥ ε) → 0` as `N → ∞`. -/
theorem offDiag_gram_tendsto_inProbability {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {P : ∀ N, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    (M : ℕ → ℕ) (A : ∀ N, Ω N → Matrix (Fin (M N)) (Fin N) ℝ) (σA : ℕ → ℝ)
    {α : ℝ} (hα : 0 < α)
    (hM : Tendsto (fun N : ℕ ↦ (M N : ℝ) / (N : ℝ)) atTop (𝓝 α))
    (hσA : ∀ᶠ N in atTop, σA N ^ 2 = 1 / (M N : ℝ))
    (i j : ∀ N, Fin (M N)) (hij : ∀ᶠ N in atTop, i N ≠ j N)
    (hindep : ∀ᶠ N in atTop,
      iIndepFun (fun p : Fin (M N) × Fin N ↦ fun ω ↦ A N ω p.1 p.2) (P N))
    (hlaw : ∀ᶠ N in atTop, ∀ m n,
      HasLaw (fun ω ↦ A N ω m n) (gaussianReal 0 ⟨σA N ^ 2, sq_nonneg (σA N)⟩) (P N))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun N : ℕ ↦ P N {ω | ε ≤ |gramMatrix (A N ω) (i N) (j N)|}) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (offDiag_gram_chebyshev_tendsto_zero (half_pos hα).ne' ε)
    (Filter.Eventually.of_forall fun _ ↦ zero_le) ?_
  have hM_half : ∀ᶠ N in atTop, α / 2 < (M N : ℝ) / (N : ℝ) :=
    hM.eventually (Ioi_mem_nhds (half_lt_self hα))
  filter_upwards [eventually_ge_atTop 1, hM_half, hσA, hij, hindep, hlaw] with N hN hMN hσ h_ij
    h_ind h_law
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hMN_pos : 0 < (M N : ℝ) / (N : ℝ) := lt_trans (half_pos hα) hMN
  have hMpos : (0 : ℝ) < (M N : ℝ) := (div_pos_iff_of_pos_right hNpos).mp hMN_pos
  have hcheb := offDiag_gram_meas_ge_le h_ij h_ind h_law hε
  simp only [Fintype.card_fin] at hcheb
  refine hcheb.trans (ENNReal.ofReal_le_ofReal ?_)
  have hvar : (N : ℝ) * σA N ^ 4 = 1 / (((M N : ℝ) / (N : ℝ)) ^ 2 * (N : ℝ)) := by
    have h4 : σA N ^ 4 = (σA N ^ 2) ^ 2 := by ring
    rw [h4, hσ]
    field_simp [hNpos.ne', hMpos.ne']
  rw [hvar, div_div]
  refine div_le_div_of_nonneg_left zero_le_one (by positivity) ?_
  have hsq : (α / 2) ^ 2 ≤ ((M N : ℝ) / (N : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (half_pos hα).le hMN.le 2
  nlinarith [mul_le_mul_of_nonneg_right hsq hNpos.le]

/-- **Convergence in probability of off-diagonal Gram entries along an exact-ratio sequence**:
For any sequence of dimensions `(M k, N k)` with `N k → ∞`, exact measurement ratio
`(M k : ℝ) = α * (N k : ℝ)` (`α > 0`, e.g., `M k = k + 2`, `N k = 2 * (k + 2)` for `α = 0.5`),
`σ_A(k)² = 1 / M k`, and eventually off-diagonal indices `i k ≠ j k`,
`P_k(|C_{i k, j k}| ≥ ε) → 0` as `k → ∞`. -/
theorem offDiag_gram_tendsto_inProbability_seq {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    {P : ∀ k, Measure (Ω k)} [∀ k, IsProbabilityMeasure (P k)]
    (M N : ℕ → ℕ) (A : ∀ k, Ω k → Matrix (Fin (M k)) (Fin (N k)) ℝ) (σA : ℕ → ℝ)
    {α : ℝ} (hα : 0 < α)
    (hN : Tendsto N atTop atTop)
    (hM : ∀ᶠ k in atTop, (M k : ℝ) = α * (N k : ℝ))
    (hσA : ∀ᶠ k in atTop, σA k ^ 2 = 1 / (M k : ℝ))
    (i j : ∀ k, Fin (M k)) (hij : ∀ᶠ k in atTop, i k ≠ j k)
    (hindep : ∀ᶠ k in atTop,
      iIndepFun (fun p : Fin (M k) × Fin (N k) ↦ fun ω ↦ A k ω p.1 p.2) (P k))
    (hlaw : ∀ᶠ k in atTop, ∀ m n,
      HasLaw (fun ω ↦ A k ω m n) (gaussianReal 0 ⟨σA k ^ 2, sq_nonneg (σA k)⟩) (P k))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k : ℕ ↦ P k {ω | ε ≤ |gramMatrix (A k ω) (i k) (j k)|}) atTop (𝓝 0) := by
  have hupper : Tendsto (fun k : ℕ ↦ ENNReal.ofReal (1 / (α ^ 2 * (N k : ℝ) * ε ^ 2)))
      atTop (𝓝 0) :=
    (offDiag_gram_chebyshev_tendsto_zero hα.ne' ε).comp hN
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (Filter.Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [hN.eventually (eventually_ge_atTop 1), hM, hσA, hij, hindep, hlaw]
    with k hk hMk hσ h_ij h_ind h_law
  have hk0 : N k ≠ 0 := Nat.one_le_iff_ne_zero.mp hk
  have hcheb := offDiag_gram_meas_ge_le h_ij h_ind h_law hε
  simp only [Fintype.card_fin] at hcheb
  rw [offDiag_gram_variance_scaled hk0 hα.ne' hMk hσ, div_div] at hcheb
  exact hcheb

/-- **Non-vacuity witness for the Gaussian Gram-matrix hypotheses**:
On the product space `(Fin 2 × Fin 3) → ℝ` with i.i.d. `N(0, 1 / 2)` product Gaussian measure
(`M = 2`, `N = 3`, `σ_A = 1 / √2`, so `σ_A² = 1 / M = 1 / 2`), the coordinate sensing matrix
`A ω i n = ω (i, n)` is a probability space satisfying mutual independence and the Gaussian
entry-law hypotheses. -/
theorem example_appendixB_gaussian_gram_nonvacuity :
    let P : Measure ((Fin 2 × Fin 3) → ℝ) :=
      Measure.pi (fun _ : Fin 2 × Fin 3 ↦
        gaussianReal 0 ⟨(1 / 2 : ℝ), div_nonneg zero_le_one zero_le_two⟩)
    let A : ((Fin 2 × Fin 3) → ℝ) → Matrix (Fin 2) (Fin 3) ℝ := fun ω i n ↦ ω (i, n)
    IsProbabilityMeasure P ∧
      iIndepFun (fun p : Fin 2 × Fin 3 ↦ fun ω ↦ A ω p.1 p.2) P ∧
      ∀ m n, HasLaw (fun ω ↦ A ω m n)
        (gaussianReal 0 ⟨(1 / √2 : ℝ) ^ 2, sq_nonneg _⟩) P := by
  have hprob : ∀ _ : Fin 2 × Fin 3,
      IsProbabilityMeasure (gaussianReal 0 ⟨(1 / 2 : ℝ), div_nonneg zero_le_one zero_le_two⟩) :=
    fun _ ↦ ProbabilityTheory.instIsProbabilityMeasureGaussianReal _ _
  have hvar : (⟨(1 / 2 : ℝ), div_nonneg zero_le_one zero_le_two⟩ : ℝ≥0) =
      ⟨(1 / √2 : ℝ) ^ 2, sq_nonneg _⟩ := by
    ext
    simp [Real.sq_sqrt zero_le_two]
  refine ⟨@MeasureTheory.Measure.pi.instIsProbabilityMeasure _ _ _ _ _ hprob, ?_, ?_⟩
  · exact @ProbabilityTheory.iIndepFun_pi _ _ _ _
      (fun _ : Fin 2 × Fin 3 ↦
        gaussianReal 0 ⟨(1 / 2 : ℝ), div_nonneg zero_le_one zero_le_two⟩)
      hprob _ _ (fun _ (x : ℝ) ↦ x) (fun _ ↦ measurable_id.aemeasurable)
  · intro m n
    have hmp := @MeasureTheory.measurePreserving_eval _ _ _ _
      (fun _ : Fin 2 × Fin 3 ↦
        gaussianReal 0 ⟨(1 / 2 : ℝ), div_nonneg zero_le_one zero_le_two⟩)
      hprob (m, n)
    refine ⟨hmp.measurable.aemeasurable, ?_⟩
    simpa [hvar] using hmp.map_eq

/-- **Non-vacuity witness in the compressed-sensing regime `α = 1 / 2`**:
Constructs explicit product-Gaussian families for both `M N = max 1 (N / 2)` (with
`M N / N → 1 / 2`) and the exact-ratio sequence `M_seq k = k + 2`, `N_seq k = 2 * (k + 2)`
(with `M_seq k = (1 / 2) * N_seq k`), witnessing that all hypotheses of
`offDiag_gram_tendsto_inProbability` and `offDiag_gram_tendsto_inProbability_seq` hold
simultaneously at `α = 1 / 2` and `ε = 1 / 10`. -/
theorem example_appendixB_inProbability_nonvacuity :
    let M : ℕ → ℕ := fun N ↦ max 1 (N / 2)
    let P : ∀ N, Measure ((Fin (M N) × Fin N) → ℝ) := fun N ↦
      Measure.pi (fun _ : Fin (M N) × Fin N ↦
        gaussianReal 0 ⟨1 / (M N : ℝ), by positivity⟩)
    let A : ∀ N, ((Fin (M N) × Fin N) → ℝ) → Matrix (Fin (M N)) (Fin N) ℝ :=
      fun _ ω i n ↦ ω (i, n)
    let i : ∀ N, Fin (M N) := fun N ↦ ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)⟩
    let j : ∀ N, Fin (M N) := fun N ↦
      if h : 2 ≤ M N then ⟨1, lt_of_lt_of_le Nat.one_lt_two h⟩
      else ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)⟩
    let Mseq : ℕ → ℕ := fun k ↦ k + 2
    let Nseq : ℕ → ℕ := fun k ↦ 2 * (k + 2)
    let Pseq : ∀ k, Measure ((Fin (Mseq k) × Fin (Nseq k)) → ℝ) := fun k ↦
      Measure.pi (fun _ : Fin (Mseq k) × Fin (Nseq k) ↦
        gaussianReal 0 ⟨1 / (Mseq k : ℝ), by positivity⟩)
    let Aseq : ∀ k, ((Fin (Mseq k) × Fin (Nseq k)) → ℝ) →
        Matrix (Fin (Mseq k)) (Fin (Nseq k)) ℝ :=
      fun _ ω r c ↦ ω (r, c)
    let iseq : ∀ k, Fin (Mseq k) := fun k ↦ ⟨0, by dsimp [Mseq]; omega⟩
    let jseq : ∀ k, Fin (Mseq k) := fun k ↦ ⟨1, by dsimp [Mseq]; omega⟩
    Tendsto (fun N : ℕ ↦ P N {ω | (1 / 10 : ℝ) ≤ |gramMatrix (A N ω) (i N) (j N)|})
        atTop (𝓝 0) ∧
      Tendsto (fun k : ℕ ↦
          Pseq k {ω | (1 / 10 : ℝ) ≤ |gramMatrix (Aseq k ω) (iseq k) (jseq k)|})
        atTop (𝓝 0) := by
  intro M P A i j Mseq Nseq Pseq Aseq iseq jseq
  let σA : ℕ → ℝ := fun N ↦ 1 / √(M N : ℝ)
  let σAseq : ℕ → ℝ := fun k ↦ 1 / √(Mseq k : ℝ)
  have hprob : ∀ N, ∀ _ : Fin (M N) × Fin N,
      IsProbabilityMeasure (gaussianReal 0 ⟨1 / (M N : ℝ), by positivity⟩) :=
    fun _ _ ↦ ProbabilityTheory.instIsProbabilityMeasureGaussianReal _ _
  have instP : ∀ N, IsProbabilityMeasure (P N) := fun N ↦
    @MeasureTheory.Measure.pi.instIsProbabilityMeasure _ _ _ _ _ (hprob N)
  have hprob_seq : ∀ k, ∀ _ : Fin (Mseq k) × Fin (Nseq k),
      IsProbabilityMeasure (gaussianReal 0 ⟨1 / (Mseq k : ℝ), by positivity⟩) :=
    fun _ _ ↦ ProbabilityTheory.instIsProbabilityMeasureGaussianReal _ _
  have instPseq : ∀ k, IsProbabilityMeasure (Pseq k) := fun k ↦
    @MeasureTheory.Measure.pi.instIsProbabilityMeasure _ _ _ _ _ (hprob_seq k)
  refine ⟨?_, ?_⟩
  · refine @offDiag_gram_tendsto_inProbability _ (fun _ ↦ inferInstance) P instP
      M A σA (1 / 2) (by norm_num) ?_ ?_ i j ?_ ?_ ?_ _ (by norm_num)
    · have hlow : Tendsto (fun N : ℕ ↦ (1 / 2 : ℝ) - 1 / (N : ℝ)) atTop (𝓝 (1 / 2 : ℝ)) := by
        simpa using (tendsto_const_nhds (x := (1 / 2 : ℝ))).sub
          (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
      · filter_upwards [eventually_ge_atTop 2] with N hN
        have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
        have hM_eq : M N = N / 2 := Nat.max_eq_right (Nat.div_pos hN (by norm_num))
        have hdiv_ge : (N : ℝ) - 1 ≤ 2 * ((N / 2 : ℕ) : ℝ) := by
          have hmod : N = 2 * (N / 2) + N % 2 := (Nat.div_add_mod N 2).symm
          have hmod_le : N % 2 ≤ 1 := Nat.lt_succ_iff.mp (Nat.mod_lt N (by norm_num))
          have hcast : (N : ℝ) = 2 * ((N / 2 : ℕ) : ℝ) + ((N % 2 : ℕ) : ℝ) := by
            exact_mod_cast hmod
          have hmod_r : ((N % 2 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast hmod_le
          linarith
        have hmul : (1 / 2 - 1 / (N : ℝ)) * (N : ℝ) = (N : ℝ) / 2 - 1 := by
          field_simp [hNpos.ne']
        rw [hM_eq, le_div_iff₀ hNpos, hmul]
        linarith
      · filter_upwards [eventually_ge_atTop 2] with N hN
        have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
        have hM_eq : M N = N / 2 := Nat.max_eq_right (Nat.div_pos hN (by norm_num))
        have hdiv_le : 2 * ((N / 2 : ℕ) : ℝ) ≤ (N : ℝ) := by
          exact_mod_cast Nat.mul_div_le N 2
        rw [hM_eq, div_le_iff₀ hNpos]
        linarith
    · filter_upwards with N
      have hMpos : (0 : ℝ) < (M N : ℝ) :=
        Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _))
      simp [σA, Real.sq_sqrt hMpos.le]
    · filter_upwards [eventually_ge_atTop 4] with N hN
      have h2 : 2 ≤ M N := le_trans (by omega) (le_max_right 1 (N / 2))
      simp [i, j, h2]
    · filter_upwards with N
      exact @ProbabilityTheory.iIndepFun_pi _ _ _ _
        (fun _ : Fin (M N) × Fin N ↦
          gaussianReal 0 ⟨1 / (M N : ℝ), by positivity⟩)
        (hprob N) _ _ (fun _ (x : ℝ) ↦ x) (fun _ ↦ measurable_id.aemeasurable)
    · filter_upwards with N
      intro m n
      have hmp := @MeasureTheory.measurePreserving_eval _ _ _ _
        (fun _ : Fin (M N) × Fin N ↦
          gaussianReal 0 ⟨1 / (M N : ℝ), by positivity⟩)
        (hprob N) (m, n)
      have hvar : (⟨1 / (M N : ℝ), by positivity⟩ : ℝ≥0) =
          ⟨σA N ^ 2, sq_nonneg (σA N)⟩ := by
        ext
        have hMpos : (0 : ℝ) < (M N : ℝ) :=
          Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _))
        simp [σA, Real.sq_sqrt hMpos.le]
      refine ⟨hmp.measurable.aemeasurable, ?_⟩
      change Measure.map (Function.eval (m, n)) (P N) = _
      rw [← hvar]
      exact hmp.map_eq
  · refine @offDiag_gram_tendsto_inProbability_seq _ (fun _ ↦ inferInstance) Pseq instPseq
      Mseq Nseq Aseq σAseq (1 / 2) (by norm_num) ?_ ?_ ?_ iseq jseq ?_ ?_ ?_ _ (by norm_num)
    · refine Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun k hk ↦ by dsimp [Nseq]; omega⟩
    · filter_upwards with k
      dsimp [Mseq, Nseq]
      push_cast
      ring
    · filter_upwards with k
      have hMpos : (0 : ℝ) < (Mseq k : ℝ) := by dsimp [Mseq]; positivity
      simp [σAseq, Real.sq_sqrt hMpos.le]
    · filter_upwards with k
      simp [iseq, jseq]
    · filter_upwards with k
      exact @ProbabilityTheory.iIndepFun_pi _ _ _ _
        (fun _ : Fin (Mseq k) × Fin (Nseq k) ↦
          gaussianReal 0 ⟨1 / (Mseq k : ℝ), by positivity⟩)
        (hprob_seq k) _ _ (fun _ (x : ℝ) ↦ x) (fun _ ↦ measurable_id.aemeasurable)
    · filter_upwards with k
      intro m n
      have hmp := @MeasureTheory.measurePreserving_eval _ _ _ _
        (fun _ : Fin (Mseq k) × Fin (Nseq k) ↦
          gaussianReal 0 ⟨1 / (Mseq k : ℝ), by positivity⟩)
        (hprob_seq k) (m, n)
      have hvar : (⟨1 / (Mseq k : ℝ), by positivity⟩ : ℝ≥0) =
          ⟨σAseq k ^ 2, sq_nonneg (σAseq k)⟩ := by
        ext
        have hMpos : (0 : ℝ) < (Mseq k : ℝ) := by dsimp [Mseq]; positivity
        simp [σAseq, Real.sq_sqrt hMpos.le]
      refine ⟨hmp.measurable.aemeasurable, ?_⟩
      change Measure.map (Function.eval (m, n)) (Pseq k) = _
      rw [← hvar]
      exact hmp.map_eq

end AppendixB

end Papers.arxiv_2211_13006
