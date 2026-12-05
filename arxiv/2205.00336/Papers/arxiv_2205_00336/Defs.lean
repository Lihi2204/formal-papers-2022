module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alton Barbehenn, Sihai Dave Zhao, "A
   nonparametric regression alternative to empirical Bayes approaches to simultaneous
   estimation", arXiv:2205.00336, https://arxiv.org/abs/2205.00336. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Statistics.IsotonicRegression.Basic
public import PaperLib.Statistics.Nonparametric.KernelDensity
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.VectorMeasure.BoundedVariation
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.MeasureTheory.VectorMeasure.ScalarIntegral

import TauCeti.MeasureTheory.VectorMeasure.BoundedVariation
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Topology.EMetricSpace.BoundedVariation

/-!
# Core Definitions for Penalized Regression in the Gaussian Sequence Problem

Core objects, loss/risk functionals, kernel density estimator, function classes (`classD1`,
`classD0`, `classC0`, `classGnh`), and empirical-risk minimizer predicates for `arXiv:2205.00336`.

## Main declarations

- `Papers.arxiv_2205_00336.sigmaSq`, `Papers.arxiv_2205_00336.phiSigma`,
  `Papers.arxiv_2205_00336.mixtureDensity`, `Papers.arxiv_2205_00336.oracleEst`:
  normal variance parameter, Gaussian density $\phi_\sigma$, mixture density $f_\theta$, and
  Robbins's oracle separable estimator $d^*$.
- `Papers.arxiv_2205_00336.oracleLoss`, `Papers.arxiv_2205_00336.seqRisk`,
  `Papers.arxiv_2205_00336.sureLoss`, `Papers.arxiv_2205_00336.sureLossRight`,
  `Papers.arxiv_2205_00336.kdeEst`, `Papers.arxiv_2205_00336.stieltjesPenalty`,
  `Papers.arxiv_2205_00336.biasedRisk`, `Papers.arxiv_2205_00336.biasedRiskRaw`:
  squared-error oracle loss $R_n$, compound risk $R$, SURE $\hat{R}_1$, Gaussian KDE $\hat{f}_h$,
  and Lebesgue–Stieltjes / deriv-plus-jump biased risks $\hat{R}_0$.
- `Papers.arxiv_2205_00336.classD1`, `Papers.arxiv_2205_00336.classD0`,
  `Papers.arxiv_2205_00336.classC0`, `Papers.arxiv_2205_00336.classGnh`,
  `Papers.arxiv_2205_00336.jamesSteinHat`, `Papers.arxiv_2205_00336.IsSUREMinimizer`,
  `Papers.arxiv_2205_00336.IsBiasedD0Minimizer`, `Papers.arxiv_2205_00336.IsBiasedC0Minimizer`:
  shape-constrained function classes, James–Stein linear rule, and ERM characterizations.
- Non-vacuity checks: `Papers.arxiv_2205_00336.exists_nonempty_classD1`,
  `Papers.arxiv_2205_00336.exists_nontrivial_gaussian_seq_sample`.

## Source correspondence

Corresponds to `paper.tex` (`\eqref{Tweedie}`, `\eqref{oracle}`,
`\eqref{oracle-loss}`, `\eqref{risk-sum}`, `\eqref{SURE}`, `\eqref{JamesStein}`, `\eqref{eq-D1}`,
`\eqref{eq-estimator1}`, `\eqref{eq-kde}`, `\eqref{eq-D0}`, `\eqref{risk-biasedEstimate}`,
`\eqref{eq-estimator0}`, and Corollary `\ref{corollary-pwc-rate}`).

## Formalization notes

See `Papers/arxiv_2205_00336/README.md#formalization-notes` and
`Papers/arxiv_2205_00336/Errata.lean` for why `biasedRisk` uses the full Lebesgue–Stieltjes
integral `stieltjesPenalty` while `biasedRiskRaw` records the paper's literal deriv-plus-jump
expression.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2205_00336

/-! ### 1. Gaussian Density, Mixture Density, and Oracle Estimator -/

section GaussianAndOracle

/-- Nonnegative variance parameter $\sigma^2$ associated with $\sigma : \mathbb{R}$. -/
def sigmaSq (σ : ℝ) : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩

/-- Definitional expansion of `sigmaSq`. -/
lemma sigmaSq_def (σ : ℝ) : sigmaSq σ = ⟨σ ^ 2, sq_nonneg σ⟩ := rfl

@[simp, grind =]
theorem coe_sigmaSq (σ : ℝ) : ((sigmaSq σ : ℝ≥0) : ℝ) = σ ^ 2 := rfl

@[simp]
theorem sigmaSq_pos_iff {σ : ℝ} : 0 < sigmaSq σ ↔ σ ≠ 0 := by
  rw [← NNReal.coe_pos, coe_sigmaSq]; exact sq_pos_iff

@[simp]
theorem sigmaSq_ne_zero_iff {σ : ℝ} : sigmaSq σ ≠ 0 ↔ σ ≠ 0 := by
  rw [← NNReal.coe_ne_zero, coe_sigmaSq]; exact sq_eq_zero_iff.not

/-- Density $\phi_\sigma(x)$ of a centered normal random variable $N(0, \sigma^2)$. -/
def phiSigma (σ x : ℝ) : ℝ := ProbabilityTheory.gaussianPDFReal 0 (sigmaSq σ) x

/-- Definitional expansion of `phiSigma`. -/
lemma phiSigma_def (σ x : ℝ) : phiSigma σ x = ProbabilityTheory.gaussianPDFReal 0 (sigmaSq σ) x :=
  rfl

theorem phiSigma_eq (σ x : ℝ) :
    phiSigma σ x = (√(2 * π * σ ^ 2))⁻¹ * Real.exp (-x ^ 2 / (2 * σ ^ 2)) := by
  simp [phiSigma, ProbabilityTheory.gaussianPDFReal_def]

@[simp, grind =]
theorem phiSigma_neg (σ x : ℝ) : phiSigma σ (-x) = phiSigma σ x := by
  simp [phiSigma_eq]

theorem phiSigma_pos {σ : ℝ} (hσ : 0 < σ) (x : ℝ) : 0 < phiSigma σ x := by
  rw [phiSigma_eq]
  exact mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))) (Real.exp_pos _)

theorem phiSigma_nonneg (σ x : ℝ) : 0 ≤ phiSigma σ x :=
  ProbabilityTheory.gaussianPDFReal_nonneg _ _ _

theorem phiSigma_le_inv_sqrt {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    phiSigma σ x ≤ (√(2 * π * σ ^ 2))⁻¹ := by
  rw [phiSigma_eq]
  refine mul_le_of_le_one_right (inv_nonneg.mpr (Real.sqrt_nonneg _)) ?_
  exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg x))
    (by positivity))

/-- Continuous regularity of `phiSigma σ` for all `σ : ℝ`. -/
theorem continuous_phiSigma (σ : ℝ) : Continuous (phiSigma σ) := by
  rw [show phiSigma σ = fun x ↦ (√(2 * π * σ ^ 2))⁻¹ * Real.exp (-x ^ 2 / (2 * σ ^ 2)) from
    funext (phiSigma_eq σ)]
  fun_prop

theorem measurable_phiSigma (σ : ℝ) : Measurable (phiSigma σ) :=
  (continuous_phiSigma σ).measurable

/-- Empirical Gaussian mixture density $f_\theta(x) = n^{-1} \sum_{i=1}^n \phi_\sigma(x - \theta_i)$
from \eqref{risk-integral}. -/
def mixtureDensity (σ : ℝ) {n : ℕ} (θ : Fin n → ℝ) (x : ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, phiSigma σ (x - θ i)

/-- Definitional expansion of `mixtureDensity`. -/
lemma mixtureDensity_def (σ : ℝ) {n : ℕ} (θ : Fin n → ℝ) (x : ℝ) :
    mixtureDensity σ θ x = (n : ℝ)⁻¹ * ∑ i : Fin n, phiSigma σ (x - θ i) := rfl

@[simp, grind =]
theorem mixtureDensity_apply (σ : ℝ) {n : ℕ} (θ : Fin n → ℝ) (x : ℝ) :
    mixtureDensity σ θ x = (n : ℝ)⁻¹ * ∑ i : Fin n, phiSigma σ (x - θ i) := rfl

private lemma fin_univ_nonempty {n : ℕ} (hn : 0 < n) : (Finset.univ : Finset (Fin n)).Nonempty :=
  ⟨⟨0, hn⟩, Finset.mem_univ _⟩

theorem mixtureDensity_pos {σ : ℝ} (hσ : 0 < σ) {n : ℕ} (hn : 0 < n) (θ : Fin n → ℝ)
    (x : ℝ) : 0 < mixtureDensity σ θ x := by
  rw [mixtureDensity_apply]
  refine mul_pos (inv_pos.mpr (Nat.cast_pos.mpr hn)) ?_
  exact Finset.sum_pos (fun i _ ↦ phiSigma_pos hσ _) (fin_univ_nonempty hn)

/-- Optimal separable estimator $d^*(x)$ from \eqref{oracle}. -/
def oracleEst (σ : ℝ) {n : ℕ} (θ : Fin n → ℝ) (x : ℝ) : ℝ :=
  (∑ i : Fin n, θ i * phiSigma σ (θ i - x)) / ∑ i : Fin n, phiSigma σ (θ i - x)

/-- Definitional expansion of `oracleEst`. -/
lemma oracleEst_def (σ : ℝ) {n : ℕ} (θ : Fin n → ℝ) (x : ℝ) :
    oracleEst σ θ x =
      (∑ i : Fin n, θ i * phiSigma σ (θ i - x)) / ∑ i : Fin n, phiSigma σ (θ i - x) := rfl

@[simp, grind =]
theorem oracleEst_apply (σ : ℝ) {n : ℕ} (θ : Fin n → ℝ) (x : ℝ) :
    oracleEst σ θ x =
      (∑ i : Fin n, θ i * phiSigma σ (θ i - x)) / ∑ i : Fin n, phiSigma σ (θ i - x) := rfl

/-- Posterior weights $w_i(x)$ associated with `oracleEst`. -/
def oracleWeight (σ : ℝ) {n : ℕ} (θ : Fin n → ℝ) (x : ℝ) (i : Fin n) : ℝ :=
  phiSigma σ (x - θ i) / ∑ j : Fin n, phiSigma σ (x - θ j)

lemma oracleWeight_def (σ : ℝ) {n : ℕ} (θ : Fin n → ℝ) (x : ℝ) (i : Fin n) :
    oracleWeight σ θ x i = phiSigma σ (x - θ i) / ∑ j : Fin n, phiSigma σ (x - θ j) := rfl

theorem oracleWeight_nonneg (σ : ℝ) {n : ℕ} (θ : Fin n → ℝ) (x : ℝ) (i : Fin n) :
    0 ≤ oracleWeight σ θ x i :=
  div_nonneg (phiSigma_nonneg _ _) (Finset.sum_nonneg fun _ _ ↦ phiSigma_nonneg _ _)

/-- Posterior weights `oracleWeight σ θ x` sum to `1` when `σ > 0` and `n > 0`. -/
theorem sum_oracleWeight_eq_one {σ : ℝ} (hσ : 0 < σ) {n : ℕ} (hn : 0 < n) (θ : Fin n → ℝ)
    (x : ℝ) : ∑ i : Fin n, oracleWeight σ θ x i = 1 := by
  have hden : 0 < ∑ j : Fin n, phiSigma σ (x - θ j) :=
    Finset.sum_pos (fun j _ ↦ phiSigma_pos hσ _) (fin_univ_nonempty hn)
  simp_rw [oracleWeight_def, ← Finset.sum_div]
  exact div_self hden.ne'

/-- Express `oracleEst σ θ x` as the posterior-weighted average $\sum_i w_i(x) \theta_i$. -/
theorem oracleEst_eq_sum_oracleWeight {n : ℕ} (σ : ℝ) (θ : Fin n → ℝ) (x : ℝ) :
    oracleEst σ θ x = ∑ i : Fin n, oracleWeight σ θ x i * θ i := by
  rw [oracleEst_apply]
  have hsym : ∀ i : Fin n, phiSigma σ (θ i - x) = phiSigma σ (x - θ i) := fun i ↦ by
    rw [← neg_sub (x) (θ i), phiSigma_neg]
  simp_rw [hsym, oracleWeight_def, div_mul_eq_mul_div, ← Finset.sum_div]
  congr 1; exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

end GaussianAndOracle

/-! ### 2. Sample Extrema, Losses, KDE, and Risk Functionals -/

section LossesAndRisks

/-- Sample minimum $\min_{i} x_i$ for $n > 0$. -/
def sampleMin {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) : ℝ :=
  Finset.univ.inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ x

/-- Sample maximum $\max_{i} x_i$ for $n > 0$. -/
def sampleMax {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) : ℝ :=
  Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ x

lemma sampleMin_le {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) (i : Fin n) :
    sampleMin hn x ≤ x i :=
  Finset.inf'_le x (Finset.mem_univ i)

lemma le_sampleMax {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) (i : Fin n) :
    x i ≤ sampleMax hn x :=
  Finset.le_sup' x (Finset.mem_univ i)

lemma sampleMin_le_sampleMax {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) :
    sampleMin hn x ≤ sampleMax hn x :=
  (sampleMin_le hn x ⟨0, hn⟩).trans (le_sampleMax hn x ⟨0, hn⟩)

/-- Measurability of the coordinatewise sample maximum `sampleMax hn`. -/
theorem measurable_sampleMax {n : ℕ} (hn : 0 < n) :
    Measurable (sampleMax hn : (Fin n → ℝ) → ℝ) := by
  have h : (sampleMax hn : (Fin n → ℝ) → ℝ) =
      Finset.univ.sup' (fin_univ_nonempty hn) (fun i (y : Fin n → ℝ) ↦ y i) := by
    ext x
    refine le_antisymm ?_ ?_
    · exact Finset.sup'_le (fin_univ_nonempty hn) x fun i _ ↦
        Finset.le_sup' (fun j (y : Fin n → ℝ) ↦ y j) (Finset.mem_univ i) x
    · exact (Finset.sup'_le (fin_univ_nonempty hn) (fun i (y : Fin n → ℝ) ↦ y i)
        fun i _ y ↦ le_sampleMax hn y i) x
  rw [h]
  exact Finset.measurable_sup' (fin_univ_nonempty hn) fun i _ ↦ measurable_pi_apply i

/-- Measurability of the coordinatewise sample minimum `sampleMin hn`. -/
theorem measurable_sampleMin {n : ℕ} (hn : 0 < n) :
    Measurable (sampleMin hn : (Fin n → ℝ) → ℝ) := by
  have h : (sampleMin hn : (Fin n → ℝ) → ℝ) = fun x ↦ -sampleMax hn (-x) := by
    ext x
    refine le_antisymm ?_ ?_
    · rw [le_neg]
      exact Finset.sup'_le (fin_univ_nonempty hn) (-x) fun i _ ↦
        neg_le_neg (sampleMin_le hn x i)
    · exact Finset.le_inf' (fin_univ_nonempty hn) x fun i _ ↦
        neg_le.mp (le_sampleMax hn (-x) i)
  rw [h]
  exact ((measurable_sampleMax hn).comp measurable_neg).neg

/-- Right derivative $d'_+(x) = \lim_{h \downarrow 0} \frac{d(x+h) - d(x)}{h}$ modeled via
Mathlib's `derivWithin d (Set.Ici x) x`. -/
def rightDeriv (d : ℝ → ℝ) (x : ℝ) : ℝ := derivWithin d (Set.Ici x) x

lemma rightDeriv_def (d : ℝ → ℝ) (x : ℝ) :
    rightDeriv d x = derivWithin d (Set.Ici x) x := rfl

theorem rightDeriv_eq_deriv_of_differentiableAt {d : ℝ → ℝ} {x : ℝ}
    (hd : DifferentiableAt ℝ d x) : rightDeriv d x = deriv d x :=
  hd.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici x)

/-- Oracle squared-error loss $R_n(d; \theta) = n^{-1} \sum_{i=1}^n (\theta_i - d(x_i))^2$
from \eqref{oracle-loss}. -/
def oracleLoss {n : ℕ} (θ : Fin n → ℝ) (d : ℝ → ℝ) (x : Fin n → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, (θ i - d (x i)) ^ 2

lemma oracleLoss_def {n : ℕ} (θ : Fin n → ℝ) (d : ℝ → ℝ) (x : Fin n → ℝ) :
    oracleLoss θ d x = (n : ℝ)⁻¹ * ∑ i : Fin n, (θ i - d (x i)) ^ 2 := rfl

@[simp, grind =]
theorem oracleLoss_apply {n : ℕ} (θ : Fin n → ℝ) (d : ℝ → ℝ) (x : Fin n → ℝ) :
    oracleLoss θ d x = (n : ℝ)⁻¹ * ∑ i : Fin n, (θ i - d (x i)) ^ 2 := rfl

theorem oracleLoss_nonneg {n : ℕ} (θ : Fin n → ℝ) (d : ℝ → ℝ) (x : Fin n → ℝ) :
    0 ≤ oracleLoss θ d x :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Compound risk $R(d; \theta) = \mathbb{E}[R_n(d(\cdot, \cdot); \theta)]$ for a data-dependent
estimator $d : \Omega \to (\mathbb{R} \to \mathbb{R})$. -/
def seqRisk {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (P : Measure Ω) (θ : Fin n → ℝ)
    (X : Fin n → Ω → ℝ) (d : Ω → ℝ → ℝ) : ℝ :=
  ∫ ω, oracleLoss θ (d ω) (fun i ↦ X i ω) ∂P

lemma seqRisk_def {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (P : Measure Ω) (θ : Fin n → ℝ)
    (X : Fin n → Ω → ℝ) (d : Ω → ℝ → ℝ) :
    seqRisk P θ X d = ∫ ω, oracleLoss θ (d ω) (fun i ↦ X i ω) ∂P := rfl

/-- Compound risk $R(d; \theta)$ for a fixed deterministic rule $d : \mathbb{R} \to \mathbb{R}$. -/
def seqRiskFixed {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (P : Measure Ω) (θ : Fin n → ℝ)
    (X : Fin n → Ω → ℝ) (d : ℝ → ℝ) : ℝ :=
  seqRisk P θ X (fun _ ↦ d)

lemma seqRiskFixed_def {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (P : Measure Ω) (θ : Fin n → ℝ)
    (X : Fin n → Ω → ℝ) (d : ℝ → ℝ) :
    seqRiskFixed P θ X d = ∫ ω, oracleLoss θ d (fun i ↦ X i ω) ∂P := rfl

/-- Stein's unbiased risk estimate $\hat{R}_1(d)$ from \eqref{SURE} using Mathlib's `deriv d`. -/
def sureLoss (σ : ℝ) {n : ℕ} (d : ℝ → ℝ) (x : Fin n → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, (x i - d (x i)) ^ 2 +
    2 * σ ^ 2 * (n : ℝ)⁻¹ * ∑ i : Fin n, deriv d (x i) - σ ^ 2

lemma sureLoss_def (σ : ℝ) {n : ℕ} (d : ℝ → ℝ) (x : Fin n → ℝ) :
    sureLoss σ d x = (n : ℝ)⁻¹ * ∑ i : Fin n, (x i - d (x i)) ^ 2 +
      2 * σ ^ 2 * (n : ℝ)⁻¹ * ∑ i : Fin n, deriv d (x i) - σ ^ 2 := rfl

/-- Right-derivative SURE loss $\hat{R}_{1,+}(d)$ matching the piecewise-linear parametrization
in \eqref{eq-estimator1} / `paper.tex:195`. -/
def sureLossRight (σ : ℝ) {n : ℕ} (d : ℝ → ℝ) (x : Fin n → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, (x i - d (x i)) ^ 2 +
    2 * σ ^ 2 * (n : ℝ)⁻¹ * ∑ i : Fin n, rightDeriv d (x i) - σ ^ 2

lemma sureLossRight_def (σ : ℝ) {n : ℕ} (d : ℝ → ℝ) (x : Fin n → ℝ) :
    sureLossRight σ d x = (n : ℝ)⁻¹ * ∑ i : Fin n, (x i - d (x i)) ^ 2 +
      2 * σ ^ 2 * (n : ℝ)⁻¹ * ∑ i : Fin n, rightDeriv d (x i) - σ ^ 2 := rfl

theorem sureLossRight_eq_sureLoss_of_differentiable {σ : ℝ} {n : ℕ} {d : ℝ → ℝ}
    {x : Fin n → ℝ} (hd : ∀ i, DifferentiableAt ℝ d (x i)) :
    sureLossRight σ d x = sureLoss σ d x := by
  simp only [sureLossRight_def, sureLoss_def]
  congr 3
  exact Finset.sum_congr rfl fun i _ ↦ rightDeriv_eq_deriv_of_differentiableAt (hd i)

/-- Gaussian Parzen–Rosenblatt KDE $\hat{f}_h(t) = n^{-1} \sum_{i=1}^n \phi_h(t - x_i)$ from
\eqref{eq-kde}, defined via `ProbabilityTheory.parzenRosenblattKDE`. -/
def kdeEst {n : ℕ} (h : ℝ) (x : Fin n → ℝ) (t : ℝ) : ℝ :=
  ProbabilityTheory.parzenRosenblattKDE (ProbabilityTheory.gaussianPDFReal 0 1) h x t

lemma kdeEst_def {n : ℕ} (h : ℝ) (x : Fin n → ℝ) (t : ℝ) :
    kdeEst h x t =
      ProbabilityTheory.parzenRosenblattKDE (ProbabilityTheory.gaussianPDFReal 0 1) h x t := rfl

theorem kdeEst_eq_sum_phiSigma {n : ℕ} {h : ℝ} (hh : 0 < h) (x : Fin n → ℝ) (t : ℝ) :
    kdeEst h x t = (n : ℝ)⁻¹ * ∑ i : Fin n, phiSigma h (t - x i) := by
  simp only [kdeEst, ProbabilityTheory.parzenRosenblattKDE_apply, Fintype.card_fin,
    ProbabilityTheory.scaledKernel_apply, ProbabilityTheory.gaussianPDFReal_def, NNReal.coe_one,
    mul_one, sub_zero, phiSigma_eq]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h1 : √(2 * π * h ^ 2) = h * √(2 * π) := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hh.le, mul_comm]
  rw [h1, mul_inv, mul_assoc]
  congr 2
  have hh0 : h ≠ 0 := hh.ne'
  field_simp

theorem kdeEst_pos {n : ℕ} (hn : 0 < n) {h : ℝ} (hh : 0 < h) (x : Fin n → ℝ) (t : ℝ) :
    0 < kdeEst h x t := by
  rw [kdeEst_eq_sum_phiSigma hh]
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact mul_pos (inv_pos.mpr (Nat.cast_pos.mpr hn))
    (Finset.sum_pos (fun i _ ↦ phiSigma_pos hh _) Finset.univ_nonempty)

theorem continuous_kdeEst {n : ℕ} (h : ℝ) (x : Fin n → ℝ) : Continuous (kdeEst h x) := by
  unfold kdeEst
  simp_rw [ProbabilityTheory.parzenRosenblattKDE_apply, ProbabilityTheory.scaledKernel_apply,
    ProbabilityTheory.gaussianPDFReal_def]
  fun_prop

/-- Lebesgue–Stieltjes penalty functional $\int_{\mathbb{R}} \varphi(t)\,d\mu_d(t)$ for a
function $d : \mathbb{R} \to \mathbb{R}$ of bounded variation on $\mathbb{R}$, guarded to $0$
when `¬ BoundedVariationOn d Set.univ`. -/
def stieltjesPenalty (φ d : ℝ → ℝ) : ℝ := by
  classical
  exact if hd : BoundedVariationOn d Set.univ then
    ∫ᵛ t, φ t ∂[ContinuousLinearMap.mul ℝ ℝ; hd.vectorMeasure]
  else 0

theorem stieltjesPenalty_of_boundedVariationOn (φ : ℝ → ℝ) {d : ℝ → ℝ}
    (hd : BoundedVariationOn d Set.univ) :
    stieltjesPenalty φ d = ∫ᵛ t, φ t ∂[ContinuousLinearMap.mul ℝ ℝ; hd.vectorMeasure] := by
  classical
  unfold stieltjesPenalty
  exact dite_eq_left hd

/-- Repaired biased KDE risk $\hat{R}_0(d; h)$ using the full Lebesgue–Stieltjes integral
$\int \hat{f}_h(t)\,d\mu_d(t)$ (`stieltjesPenalty`). -/
def biasedRisk (σ h : ℝ) {n : ℕ} (d : ℝ → ℝ) (x : Fin n → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, (x i - d (x i)) ^ 2 +
    2 * σ ^ 2 * stieltjesPenalty (kdeEst h x) d - σ ^ 2

lemma biasedRisk_def (σ h : ℝ) {n : ℕ} (d : ℝ → ℝ) (x : Fin n → ℝ) :
    biasedRisk σ h d x = (n : ℝ)⁻¹ * ∑ i : Fin n, (x i - d (x i)) ^ 2 +
      2 * σ ^ 2 * stieltjesPenalty (kdeEst h x) d - σ ^ 2 := rfl

/-- Raw biased KDE risk $\hat{R}_{0,\mathrm{raw}}(d; h)$ literally as written in
\eqref{risk-biasedEstimate} (`deriv` integral plus jump sum, omitting singular continuous
measures). -/
def biasedRiskRaw (σ h : ℝ) {n : ℕ} (d : ℝ → ℝ) (x : Fin n → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, (x i - d (x i)) ^ 2 +
    2 * σ ^ 2 * ((∫ t, deriv d t * kdeEst h x t) +
      ∑' t : ℝ, kdeEst h x t * (Function.rightLim d t - Function.leftLim d t)) - σ ^ 2

lemma biasedRiskRaw_def (σ h : ℝ) {n : ℕ} (d : ℝ → ℝ) (x : Fin n → ℝ) :
    biasedRiskRaw σ h d x = (n : ℝ)⁻¹ * ∑ i : Fin n, (x i - d (x i)) ^ 2 +
      2 * σ ^ 2 * ((∫ t, deriv d t * kdeEst h x t) +
        ∑' t : ℝ, kdeEst h x t * (Function.rightLim d t - Function.leftLim d t)) - σ ^ 2 := rfl

end LossesAndRisks

/-! ### 3. Function Classes, James–Stein Linear Rule, and ERM Predicates -/

section FunctionClassesAndEstimators

/-- Data-dependent total-variation threshold $\tau_n = \sigma^{-2}(\max_i x_i - \min_i x_i + 2 b)^2$
used in \eqref{eq-D1}. -/
def tauBound (σ : ℝ) {n : ℕ} (hn : 0 < n) (b : ℝ) (x : Fin n → ℝ) : ℝ :=
  σ⁻¹ ^ 2 * (sampleMax hn x - sampleMin hn x + 2 * b) ^ 2

lemma tauBound_def (σ : ℝ) {n : ℕ} (hn : 0 < n) (b : ℝ) (x : Fin n → ℝ) :
    tauBound σ hn b x = σ⁻¹ ^ 2 * (sampleMax hn x - sampleMin hn x + 2 * b) ^ 2 := rfl

theorem tauBound_nonneg (σ : ℝ) {n : ℕ} (hn : 0 < n) (b : ℝ) (x : Fin n → ℝ) :
    0 ≤ tauBound σ hn b x :=
  mul_nonneg (sq_nonneg _) (sq_nonneg _)

/-- Function class $\mathcal{D}_{1,n}$ from \eqref{eq-D1}: monotone functions mapping into
$[\min_i x_i - b, \max_i x_i + b]$ that are locally absolutely continuous and have right-derivative
total variation at most $\tau_n$. -/
def classD1 (σ : ℝ) {n : ℕ} (hn : 0 < n) (b : ℝ) (x : Fin n → ℝ) : Set (ℝ → ℝ) :=
  {d | (∀ t, d t ∈ Set.Icc (sampleMin hn x - b) (sampleMax hn x + b)) ∧
    Monotone d ∧ (∀ a c, AbsolutelyContinuousOnInterval d a c) ∧
    eVariationOn (rightDeriv d) Set.univ ≤ ENNReal.ofReal (tauBound σ hn b x)}

@[simp, grind =]
theorem mem_classD1_iff {σ : ℝ} {n : ℕ} {hn : 0 < n} {b : ℝ} {x : Fin n → ℝ} {d : ℝ → ℝ} :
    d ∈ classD1 σ hn b x ↔
      (∀ t, d t ∈ Set.Icc (sampleMin hn x - b) (sampleMax hn x + b)) ∧
      Monotone d ∧ (∀ a c, AbsolutelyContinuousOnInterval d a c) ∧
      eVariationOn (rightDeriv d) Set.univ ≤ ENNReal.ofReal (tauBound σ hn b x) := Iff.rfl

/-- Function class $\mathcal{D}_{0,n}$ from \eqref{eq-D0}: monotone non-decreasing functions
mapping into $[\min_i x_i - b, \max_i x_i + b]$. -/
def classD0 {n : ℕ} (hn : 0 < n) (b : ℝ) (x : Fin n → ℝ) : Set (ℝ → ℝ) :=
  {d | (∀ t, d t ∈ Set.Icc (sampleMin hn x - b) (sampleMax hn x + b)) ∧ Monotone d}

@[simp, grind =]
theorem mem_classD0_iff {n : ℕ} {hn : 0 < n} {b : ℝ} {x : Fin n → ℝ} {d : ℝ → ℝ} :
    d ∈ classD0 hn b x ↔
      (∀ t, d t ∈ Set.Icc (sampleMin hn x - b) (sampleMax hn x + b)) ∧ Monotone d := Iff.rfl

theorem classD1_subset_classD0 (σ : ℝ) {n : ℕ} (hn : 0 < n) (b : ℝ) (x : Fin n → ℝ) :
    classD1 σ hn b x ⊆ classD0 hn b x := fun _ hd ↦ ⟨hd.1, hd.2.1⟩

/-- Total-variation threshold $\lambda_n = \max_i x_i - \min_i x_i + 2 b$ for $\mathcal{C}_{0,n}$
in Corollary `\ref{corollary-pwc-rate}`. -/
def lambdaBound {n : ℕ} (hn : 0 < n) (b : ℝ) (x : Fin n → ℝ) : ℝ :=
  sampleMax hn x - sampleMin hn x + 2 * b

lemma lambdaBound_def {n : ℕ} (hn : 0 < n) (b : ℝ) (x : Fin n → ℝ) :
    lambdaBound hn b x = sampleMax hn x - sampleMin hn x + 2 * b := rfl

/-- Bounded total variation class $\mathcal{C}_{0,n}$ from Corollary `\ref{corollary-pwc-rate}`. -/
def classC0 {n : ℕ} (hn : 0 < n) (b : ℝ) (x : Fin n → ℝ) : Set (ℝ → ℝ) :=
  {d | (∀ t, d t ∈ Set.Icc (sampleMin hn x - b) (sampleMax hn x + b)) ∧
    eVariationOn d Set.univ ≤ ENNReal.ofReal (lambdaBound hn b x)}

@[simp, grind =]
theorem mem_classC0_iff {n : ℕ} {hn : 0 < n} {b : ℝ} {x : Fin n → ℝ} {d : ℝ → ℝ} :
    d ∈ classC0 hn b x ↔
      (∀ t, d t ∈ Set.Icc (sampleMin hn x - b) (sampleMax hn x + b)) ∧
      eVariationOn d Set.univ ≤ ENNReal.ofReal (lambdaBound hn b x) := Iff.rfl

theorem classD0_subset_classC0 {n : ℕ} (hn : 0 < n) (b : ℝ) (x : Fin n → ℝ) :
    classD0 hn b x ⊆ classC0 hn b x := by
  intro d hd
  refine ⟨hd.1, ?_⟩
  have hmono : MonotoneOn d Set.univ := hd.2.monotoneOn Set.univ
  rw [eVariationOn.eq_biSup_inter_Icc]
  refine iSup₂_le fun p hp ↦ ?_
  rw [Set.univ_inter]
  have h1 : d p.2 - d p.1 ≤ lambdaBound hn b x := by
    have hlo := (hd.1 p.1).1
    have hhi := (hd.1 p.2).2
    rw [lambdaBound_def]
    linarith
  calc eVariationOn d (Set.Icc p.1 p.2)
      = ENNReal.ofReal (d p.2 - d p.1) := by
        simpa [dist_eq_norm, Real.norm_of_nonneg (sub_nonneg.mpr (hd.2 hp.2.2))] using
          (hmono.mono (Set.subset_univ _)).eVariationOn_eq (Set.left_mem_Icc.mpr hp.2.2)
            (Set.right_mem_Icc.mpr hp.2.2)
    _ ≤ ENNReal.ofReal (lambdaBound hn b x) := ENNReal.ofReal_le_ofReal h1

theorem boundedVariationOn_of_mem_classC0 {n : ℕ} {hn : 0 < n} {b : ℝ} {x : Fin n → ℝ}
    {d : ℝ → ℝ} (hd : d ∈ classC0 hn b x) : BoundedVariationOn d Set.univ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top hd.2

theorem boundedVariationOn_of_mem_classD0 {n : ℕ} {hn : 0 < n} {b : ℝ}
    {x : Fin n → ℝ} {d : ℝ → ℝ} (hd : d ∈ classD0 hn b x) : BoundedVariationOn d Set.univ :=
  boundedVariationOn_of_mem_classC0 (classD0_subset_classC0 hn b x hd)

/-- Smoothed penalty class $\mathcal{G}_{n,h}$ induced by $\mathcal{C}_{0,n}$ (hence also covering
$\mathcal{D}_{0,n}$ when $b \ge 0$). -/
def classGnh {n : ℕ} (hn : 0 < n) (b h : ℝ) (x : Fin n → ℝ) : Set (ℝ → ℝ) :=
  {g | ∃ d ∈ classC0 hn b x, ∀ y, g y = stieltjesPenalty (fun t ↦ phiSigma h (t - y)) d}

/-- Sample mean $\bar{x}_n = n^{-1} \sum_{i=1}^n x_i$. -/
def sampleMean {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, x i

/-- Sum of squared deviations $S^2 = \sum_{i=1}^n (x_i - \bar{x}_n)^2$ in \eqref{JamesStein}. -/
def sampleSS {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, (x i - sampleMean x) ^ 2

/-- James–Stein shrinkage slope $\hat{b} = 1 - n \sigma^2 S^{-2}$ from \eqref{JamesStein}. -/
def jamesSteinB (σ : ℝ) {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  1 - (n : ℝ) * σ ^ 2 / sampleSS x

/-- James–Stein intercept $\hat{a} = (1 - \hat{b}) \bar{x}_n$ from \eqref{JamesStein}. -/
def jamesSteinA (σ : ℝ) {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  (1 - jamesSteinB σ x) * sampleMean x

/-- Penalized-regression James–Stein linear estimator $\hat{d}_{a,b}(t) = \hat{a} + \hat{b} t$ from
\eqref{JamesStein}. -/
def jamesSteinHat (σ : ℝ) {n : ℕ} (x : Fin n → ℝ) (t : ℝ) : ℝ :=
  jamesSteinA σ x + jamesSteinB σ x * t

/-- Empirical-risk-minimizer predicate on $\mathcal{D}_{1,n}$ with tolerance $\varepsilon \ge 0$
(exact ERM when $\varepsilon = 0$). -/
def IsSUREMinimizer (σ : ℝ) {n : ℕ} (hn : 0 < n) (b : ℝ) (x : Fin n → ℝ) (dhat : ℝ → ℝ)
    (ε : ℝ := 0) : Prop :=
  dhat ∈ classD1 σ hn b x ∧ ∀ d ∈ classD1 σ hn b x, sureLossRight σ dhat x ≤ sureLossRight σ d x + ε

/-- Empirical-risk-minimizer predicate on $\mathcal{D}_{0,n}$ for the biased risk $\hat{R}_0$. -/
def IsBiasedD0Minimizer (σ h : ℝ) {n : ℕ} (hn : 0 < n) (b : ℝ) (x : Fin n → ℝ)
    (dhat : ℝ → ℝ) : Prop :=
  dhat ∈ classD0 hn b x ∧ ∀ d ∈ classD0 hn b x, biasedRisk σ h dhat x ≤ biasedRisk σ h d x

/-- Empirical-risk-minimizer predicate on $\mathcal{C}_{0,n}$ for the biased risk $\hat{R}_0$. -/
def IsBiasedC0Minimizer (σ h : ℝ) {n : ℕ} (hn : 0 < n) (b : ℝ) (x : Fin n → ℝ)
    (dhat : ℝ → ℝ) : Prop :=
  dhat ∈ classC0 hn b x ∧ ∀ d ∈ classC0 hn b x, biasedRisk σ h dhat x ≤ biasedRisk σ h d x

end FunctionClassesAndEstimators

/-! ### 4. Intended-Domain Non-Vacuity Checks -/

section NonVacuity

private lemma rightDeriv_const (c x : ℝ) : rightDeriv (fun _ : ℝ ↦ c) x = 0 :=
  (hasDerivWithinAt_const x (Set.Ici x) c).derivWithin (uniqueDiffWithinAt_Ici x)

/-- Constant functions equal to the sample mean lie inside `classD1` whenever `0 ≤ b`. -/
theorem const_sampleMean_mem_classD1 (σ : ℝ) {n : ℕ} (hn : 0 < n) {b : ℝ} (hb : 0 ≤ b)
    (x : Fin n → ℝ) : (fun _ : ℝ ↦ sampleMean x) ∈ classD1 σ hn b x := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hmean_ge : sampleMin hn x ≤ sampleMean x := by
    rw [sampleMean, ← div_eq_inv_mul, le_div_iff₀ hn_pos]
    calc sampleMin hn x * (n : ℝ) = ∑ _i : Fin n, sampleMin hn x := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ i : Fin n, x i := Finset.sum_le_sum fun i _ ↦ sampleMin_le hn x i
  have hmean_le : sampleMean x ≤ sampleMax hn x := by
    rw [sampleMean, ← div_eq_inv_mul, div_le_iff₀ hn_pos]
    calc ∑ i : Fin n, x i ≤ ∑ _i : Fin n, sampleMax hn x :=
          Finset.sum_le_sum fun i _ ↦ le_sampleMax hn x i
      _ = sampleMax hn x * (n : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
  refine ⟨fun _ ↦ ⟨by linarith, by linarith⟩, monotone_const, fun a c ↦ ?_, ?_⟩
  · exact (LipschitzWith.const (sampleMean x)).lipschitzOnWith.absolutelyContinuousOnInterval
  · have hzero : rightDeriv (fun _ : ℝ ↦ sampleMean x) = 0 :=
      funext (rightDeriv_const (sampleMean x))
    rw [hzero, (eVariationOn.eq_zero_iff _).mpr fun _ _ _ _ ↦ by simp]
    exact zero_le

/-- Joint non-vacuity: `classD1`, `classD0`, and `classC0` are all nonempty for `0 < n` and
`0 ≤ b`. -/
theorem exists_nonempty_classD1 (σ : ℝ) {n : ℕ} (hn : 0 < n) {b : ℝ} (hb : 0 ≤ b)
    (x : Fin n → ℝ) : ∃ d : ℝ → ℝ, d ∈ classD1 σ hn b x :=
  ⟨fun _ ↦ sampleMean x, const_sampleMean_mem_classD1 σ hn hb x⟩

/-- Non-vacuity witness of an independent Gaussian sequence model with $n = 3$, $\sigma = 1$,
and non-constant means $\theta = (-1, 0, 1)$. -/
theorem exists_nontrivial_gaussian_seq_sample :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (θ : Fin 3 → ℝ) (X : Fin 3 → Ω → ℝ),
      iIndepFun X P ∧ (∀ i, HasLaw (X i) (gaussianReal (θ i) (sigmaSq 1)) P) ∧
      θ 0 < θ 1 ∧ θ 1 < θ 2 := by
  let θ : Fin 3 → ℝ := ![(-1 : ℝ), 0, 1]
  let P : Measure (Fin 3 → ℝ) := Measure.pi fun i ↦ gaussianReal (θ i) (sigmaSq 1)
  have : IsProbabilityMeasure P := Measure.pi.instIsProbabilityMeasure _
  refine ⟨Fin 3 → ℝ, inferInstance, P, inferInstance, θ, fun i ω ↦ ω i, ?_, fun i ↦ ?_,
    by norm_num [θ], by norm_num [θ]⟩
  · exact iIndepFun_pi fun _ ↦ aemeasurable_id
  · exact (measurePreserving_eval (fun j ↦ gaussianReal (θ j) (sigmaSq 1)) i).hasLaw

end NonVacuity

end Papers.arxiv_2205_00336
