module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ionut-Gabriel Farcas, Benjamin
   Peherstorfer, Tobias Neckel, Frank Jenko, Hans-Joachim Bungartz, "Context-aware learning of
   hierarchies of low-fidelity models for multi-fidelity uncertainty quantification",
   arXiv:2211.10835v1, https://arxiv.org/abs/2211.10835. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.MonteCarlo.Multilevel.Basic
public import PaperLib.Statistics.Dependence.Correlation
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.InfinitePi

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Static Multi-Fidelity Monte Carlo Estimators, Sample Reuse, and Optimal Allocation

This module formalizes static multi-fidelity Monte Carlo (MFMC) estimation, sample-reuse variance
and covariance algebra on probability spaces, optimal control-variate coefficients and continuous
sample allocations, standard Monte Carlo baseline comparison, and context-aware bi-fidelity and
multi-model MSE formulas under standard Lean axioms:

1. **Static MFMC Estimators and Unbiasedness**:
   Deterministic and probability-space MFMC estimators (`mfmcEstimator`, `randomMFMCEstimator`)
   built over `ProbabilityTheory.mcSampleMean`, reductions at `k = 0` and `k = 1`, Bochner
   integrability and $L^p$ closure, and unbiasedness (`integral_randomMFMCEstimator_eq`,
   `estimatorBias_randomMFMCEstimator_eq_zero`, `integral_randomMFMCEstimator_eq_of_identDistrib`).
2. **Sample-Reuse Orthogonality, Variance, and MSE on Probability Spaces**:
   Covariance and variance identities for nested sample-mean differences
   (`variance_mcSampleMean_sub`, `covariance_mcSampleMean_sub`,
   `covariance_sub_mcSampleMean_eq_zero`), proving cross-level orthogonality of sample-reuse
   differences for $1 \le j < \ell \le k$ without Markov assumptions, exact probability-space
   variance and MSE formulas (`variance_randomMFMCEstimator_eq`,
   `meanSquaredError_randomMFMCEstimator_eq`, `variance_randomMFMCEstimator_eq_of_iid`,
   `meanSquaredError_randomMFMCEstimator_eq_of_iid`), and optimal-coefficient specialization
   `α_j^* = ρ_j σ_0 / σ_j` (`mfmcOptCoeff`).
3. **MFMC Hierarchy Ordering, Optimal Allocation, and Global Optimality**:
   Cost--correlation ordering (`MFMCHierarchyOrdered`, `paddedCorr`), computational cost
   (`mfmcCost`), continuous variance (`mfmcVarianceReal`), optimal allocation (`mfmcOptSampleReal`),
   and minimum MSE (`mfmcOptimalMSE`), proving strict monotonicity `0 < m_0^* < m_1^* < ⋯ < m_k^*`,
   exact budget and variance attainment, global optimality over all coefficients and monotone
   positive sample allocations, and standard Monte Carlo MSE (`meanSquaredError_standardMC_eq`).
4. **Context-Aware Multi-Model and Bi-Fidelity MSE and Algebraic Rate Bound**:
   Multi-model CA-MFMC MSE (`caMFMCMSE`), bi-fidelity specialization (`caBiFidelityMSE`), algebraic
   rate bound (`caBiFidelityMSE_le_algebraic`), and a concrete probability-space `k = 2` witness.

## Main declarations

- `mfmcEstimator`, `randomMFMCEstimator`, `integral_randomMFMCEstimator_eq`,
  `integral_randomMFMCEstimator_eq_of_identDistrib`, `estimatorBias_randomMFMCEstimator_eq_zero`.
- `variance_mcSampleMean_sub`, `covariance_mcSampleMean_sub`,
  `covariance_sub_mcSampleMean_eq_zero`, `variance_randomMFMCEstimator_eq`,
  `meanSquaredError_randomMFMCEstimator_eq`, `variance_randomMFMCEstimator_eq_of_iid`,
  `meanSquaredError_randomMFMCEstimator_eq_of_iid`.
- `mfmcOptCoeff`, `MFMCHierarchyOrdered`, `mfmcCost`, `mfmcVarianceReal`, `mfmcOptSampleReal`,
  `mfmcOptimalMSE`, `mfmcOptSampleReal_strictMono`, `mfmcCost_mfmcOptSampleReal_eq`,
  `mfmcVarianceReal_mfmcOptSampleReal_eq`, `mfmcOptimalMSE_le_mfmcVarianceFull`,
  `mfmcOptimalMSE_le_meanSquaredError_randomMFMCEstimator`.
- `meanSquaredError_standardMC_eq`, `caMFMCMSE`, `caBiFidelityMSE`, `caBiFidelityMSE_le_algebraic`,
  `mfmcHierarchyOrdered_witness`, `witness_meanSquaredError_eq_mfmcOptimalMSE`.

## Source correspondence

- `sections/02_background.tex`, Section 2.1:
  - Eq. (2.1) (MFMC ordering): `MFMCHierarchyOrdered`, `paddedCorr`,
    `mfmcOptSampleReal_strictMono`, `mfmcOptSampleReal_monotoneOn`.
  - Eq. (2.2) and static MFMC estimator: `mfmcEstimator`,
    `randomMFMCEstimator`, `integral_randomMFMCEstimator_eq`,
    `variance_randomMFMCEstimator_eq`, `meanSquaredError_randomMFMCEstimator_eq`.
  - Eq. (2.3) (MFMC MSE): `mfmcCost`, `mfmcOptCoeff`, `mfmcVarianceReal`, `mfmcOptSampleReal`,
    `mfmcOptimalMSE`, `mfmcVarianceReal_mfmcOptSampleReal_eq`,
    `mfmcOptimalMSE_le_mfmcVarianceFull`,
    `mfmcOptimalMSE_le_meanSquaredError_randomMFMCEstimator`.
  - Eqs. (2.4)–(2.5) (standard MC): `randomMFMCEstimator_zero`,
    `mfmcCost_standardMC_eq`, `meanSquaredError_standardMC_eq`, `mfmcOptimalMSE_zero`.
- `sections/02_background.tex`, Section 2.2, Eq. (2.6): `caBiFidelityMSE`,
  `caMFMCMSE_one_eq_caBiFidelityMSE`, `caBiFidelityMSE_le_two_mul_one_sub_sq_add_cost`,
  `caBiFidelityMSE_le_algebraic`.
- `sections/03_ca_mfmc.tex`, Section 3.1, Eq. (3.1): `caMFMCMSE`,
  `caMFMCMSE_eq_mfmcOptimalMSE`.

## Formalization Notes

None in Section 2 or Section 3.1; the display for $\hat{E}_{m_0}^{(0)}$ on line 48 of
`sections/02_background.tex` omits the $\sum_{i=1}^{m_0}$ symbol present in Eq. (2.4)
on line 67, formalized via `ProbabilityTheory.mcSampleMean`.
-/

public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2211_10835

/-! ### 1. Static MFMC Estimators and Unbiasedness on Probability Spaces -/

section Estimators

/-- Deterministic multi-fidelity Monte Carlo (MFMC) estimator combining a high-fidelity sample mean
at sample count $m_0$ with $k$ control-variate differences of low-fidelity sample means at sample
counts $m_j$ and $m_{j-1}$ weighted by $\alpha_1, \dots, \alpha_k \in \mathbb{R}$. -/
@[nolint defsWithUnderscore]
def mfmcEstimator (k : ℕ) (m : ℕ → ℕ) (α : ℕ → ℝ) (Y : ℕ → ℕ → ℝ) : ℝ :=
  mcSampleMean (m 0) (Y 0) +
    ∑ j ∈ Icc 1 k, α j * (mcSampleMean (m j) (Y j) - mcSampleMean (m (j - 1)) (Y j))

/-- Definitional expansion of `mfmcEstimator`. -/
lemma mfmcEstimator_def (k : ℕ) (m : ℕ → ℕ) (α : ℕ → ℝ) (Y : ℕ → ℕ → ℝ) :
    mfmcEstimator k m α Y = mcSampleMean (m 0) (Y 0) +
      ∑ j ∈ Icc 1 k, α j * (mcSampleMean (m j) (Y j) - mcSampleMean (m (j - 1)) (Y j)) := by
  rfl

/-- Simp evaluation rule for `mfmcEstimator`. -/
@[simp, grind =]
lemma mfmcEstimator_apply (k : ℕ) (m : ℕ → ℕ) (α : ℕ → ℝ) (Y : ℕ → ℕ → ℝ) :
    mfmcEstimator k m α Y = mcSampleMean (m 0) (Y 0) +
      ∑ j ∈ Icc 1 k, α j * (mcSampleMean (m j) (Y j) - mcSampleMean (m (j - 1)) (Y j)) := by
  rfl

/-- With $k = 0$ low-fidelity models, `mfmcEstimator` reduces to `mcSampleMean (m 0) (Y 0)`. -/
lemma mfmcEstimator_zero (m : ℕ → ℕ) (α : ℕ → ℝ) (Y : ℕ → ℕ → ℝ) :
    mfmcEstimator 0 m α Y = mcSampleMean (m 0) (Y 0) := by simp

/-- With $k = 1$ low-fidelity model, `mfmcEstimator` reduces to the bi-fidelity estimator. -/
lemma mfmcEstimator_one (m : ℕ → ℕ) (α : ℕ → ℝ) (Y : ℕ → ℕ → ℝ) :
    mfmcEstimator 1 m α Y =
      mcSampleMean (m 0) (Y 0) + α 1 * (mcSampleMean (m 1) (Y 1) - mcSampleMean (m 0) (Y 1)) := by
  simp

/-- Random multi-fidelity Monte Carlo estimator on a sample space $\Omega$, evaluating model
$f^{(j)} : X \to \mathbb{R}$ on random input realizations $\Theta_i : \Omega \to X$. -/
@[nolint defsWithUnderscore]
def randomMFMCEstimator {Ω X : Type*} (k : ℕ) (m : ℕ → ℕ) (α : ℕ → ℝ) (f : ℕ → X → ℝ)
    (Θ : ℕ → Ω → X) (ω : Ω) : ℝ :=
  mfmcEstimator k m α (fun j i ↦ f j (Θ i ω))

/-- Definitional expansion of `randomMFMCEstimator` in terms of `mfmcEstimator`. -/
lemma randomMFMCEstimator_def {Ω X : Type*} (k : ℕ) (m : ℕ → ℕ) (α : ℕ → ℝ) (f : ℕ → X → ℝ)
    (Θ : ℕ → Ω → X) (ω : Ω) :
    randomMFMCEstimator k m α f Θ ω = mfmcEstimator k m α (fun j i ↦ f j (Θ i ω)) := by rfl

/-- Pointwise evaluation formula for `randomMFMCEstimator` via `mcSampleMean`. -/
@[simp, grind =]
lemma randomMFMCEstimator_apply {Ω X : Type*} (k : ℕ) (m : ℕ → ℕ) (α : ℕ → ℝ) (f : ℕ → X → ℝ)
    (Θ : ℕ → Ω → X) (ω : Ω) :
    randomMFMCEstimator k m α f Θ ω = mcSampleMean (m 0) (fun i ↦ f 0 (Θ i ω)) +
      ∑ j ∈ Icc 1 k, α j * (mcSampleMean (m j) (fun i ↦ f j (Θ i ω)) -
        mcSampleMean (m (j - 1)) (fun i ↦ f j (Θ i ω))) := by rfl

/-- At $k = 0$ low-fidelity models, `randomMFMCEstimator` is the standard Monte Carlo estimator. -/
lemma randomMFMCEstimator_zero {Ω X : Type*} (m : ℕ → ℕ) (α : ℕ → ℝ) (f : ℕ → X → ℝ)
    (Θ : ℕ → Ω → X) (ω : Ω) :
    randomMFMCEstimator 0 m α f Θ ω = mcSampleMean (m 0) (fun i ↦ f 0 (Θ i ω)) := by simp

/-- At $k = 1$ low-fidelity model, `randomMFMCEstimator` yields the bi-fidelity estimator. -/
lemma randomMFMCEstimator_one {Ω X : Type*} (m : ℕ → ℕ) (α : ℕ → ℝ) (f : ℕ → X → ℝ)
    (Θ : ℕ → Ω → X) (ω : Ω) :
    randomMFMCEstimator 1 m α f Θ ω = mcSampleMean (m 0) (fun i ↦ f 0 (Θ i ω)) +
      α 1 * (mcSampleMean (m 1) (fun i ↦ f 1 (Θ i ω)) -
        mcSampleMean (m 0) (fun i ↦ f 1 (Θ i ω))) := by simp

/-- Positive sample counts $1 \le m_j$ ($j \le k$) from $1 \le m_0$ and monotonicity. -/
lemma pos_of_mono_sampleCounts {k : ℕ} {m : ℕ → ℕ} (hm0 : 1 ≤ m 0)
    (hmono : ∀ j ∈ Icc 1 k, m (j - 1) ≤ m j) : ∀ j ≤ k, 1 ≤ m j := by
  intro j hj
  induction j with
  | zero => exact hm0
  | succ n ih =>
    have hn : 1 ≤ m n := ih (by omega)
    have hstep : m n ≤ m (n + 1) := hmono (n + 1) (mem_Icc.mpr ⟨by omega, hj⟩)
    omega

/-- Monotonicity $m_a \le m_b$ ($0 \le a \le b \le k$) from adjacent monotonicity. -/
lemma le_of_mono_sampleCounts {k : ℕ} {m : ℕ → ℕ}
    (hmono : ∀ j ∈ Icc 1 k, m (j - 1) ≤ m j) {a b : ℕ} (hab : a ≤ b) (hbk : b ≤ k) :
    m a ≤ m b := by
  induction b with
  | zero =>
    have ha0 : a = 0 := by omega
    rw [ha0]
  | succ n ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · exact (ih (by omega) (by omega)).trans (hmono (n + 1) (mem_Icc.mpr ⟨by omega, hbk⟩))

/-- Bochner integrability of `randomMFMCEstimator` for integrable model evaluations. -/
lemma integrable_randomMFMCEstimator {Ω X : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {k : ℕ}
    {m : ℕ → ℕ} {α : ℕ → ℝ} {f : ℕ → X → ℝ} {Θ : ℕ → Ω → X}
    (hint0 : ∀ i < m 0, Integrable (fun ω ↦ f 0 (Θ i ω)) μ)
    (hint_curr : ∀ j ∈ Icc 1 k, ∀ i < m j, Integrable (fun ω ↦ f j (Θ i ω)) μ)
    (hint_prev : ∀ j ∈ Icc 1 k, ∀ i < m (j - 1), Integrable (fun ω ↦ f j (Θ i ω)) μ) :
    Integrable (randomMFMCEstimator k m α f Θ) μ :=
  (integrable_mcSampleMean hint0).add <| integrable_finsetSum (Icc 1 k) fun j hj ↦
    ((integrable_mcSampleMean (hint_curr j hj)).sub
      (integrable_mcSampleMean (hint_prev j hj))).const_mul (α j)

/-- $L^p(\mu)$ closure of `randomMFMCEstimator` when all active evaluations lie in $L^p(\mu)$. -/
lemma memLp_randomMFMCEstimator {Ω X : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {k : ℕ}
    {m : ℕ → ℕ} {α : ℕ → ℝ} {f : ℕ → X → ℝ} {Θ : ℕ → Ω → X} {q : ℝ≥0∞}
    (hmem0 : ∀ i < m 0, MemLp (fun ω ↦ f 0 (Θ i ω)) q μ)
    (hmem_curr : ∀ j ∈ Icc 1 k, ∀ i < m j, MemLp (fun ω ↦ f j (Θ i ω)) q μ)
    (hmem_prev : ∀ j ∈ Icc 1 k, ∀ i < m (j - 1), MemLp (fun ω ↦ f j (Θ i ω)) q μ) :
    MemLp (randomMFMCEstimator k m α f Θ) q μ :=
  (memLp_mcSampleMean hmem0).add <| memLp_finsetSum (Icc 1 k) fun j hj ↦
    ((memLp_mcSampleMean (hmem_curr j hj)).sub
      (memLp_mcSampleMean (hmem_prev j hj))).const_mul (α j)

/-- **Unbiasedness of the static MFMC estimator** under equal-mean integrable evaluations. -/
theorem integral_randomMFMCEstimator_eq {Ω X : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {k : ℕ} {m : ℕ → ℕ} (α : ℕ → ℝ) {f : ℕ → X → ℝ} {Θ : ℕ → Ω → X} (hm0 : 1 ≤ m 0)
    (hm_curr : ∀ j ∈ Icc 1 k, 1 ≤ m j) (hm_prev : ∀ j ∈ Icc 1 k, 1 ≤ m (j - 1))
    (hint0 : ∀ i < m 0, Integrable (fun ω ↦ f 0 (Θ i ω)) μ)
    (hint_curr : ∀ j ∈ Icc 1 k, ∀ i < m j, Integrable (fun ω ↦ f j (Θ i ω)) μ)
    (hint_prev : ∀ j ∈ Icc 1 k, ∀ i < m (j - 1), Integrable (fun ω ↦ f j (Θ i ω)) μ)
    (hmean0 : ∀ i < m 0, ∫ ω, f 0 (Θ i ω) ∂μ = ∫ ω, f 0 (Θ 0 ω) ∂μ)
    (hmean_curr : ∀ j ∈ Icc 1 k, ∀ i < m j, ∫ ω, f j (Θ i ω) ∂μ = ∫ ω, f j (Θ 0 ω) ∂μ)
    (hmean_prev : ∀ j ∈ Icc 1 k, ∀ i < m (j - 1), ∫ ω, f j (Θ i ω) ∂μ = ∫ ω, f j (Θ 0 ω) ∂μ) :
    ∫ ω, randomMFMCEstimator k m α f Θ ω ∂μ = ∫ ω, f 0 (Θ 0 ω) ∂μ := by
  let term : ℕ → Ω → ℝ := fun j ω ↦ α j *
    (mcSampleMean (m j) (fun i ↦ f j (Θ i ω)) - mcSampleMean (m (j - 1)) (fun i ↦ f j (Θ i ω)))
  have hterm : ∀ j ∈ Icc 1 k, Integrable (term j) μ := fun j hj ↦
    ((integrable_mcSampleMean (hint_curr j hj)).sub
      (integrable_mcSampleMean (hint_prev j hj))).const_mul (α j)
  change ∫ ω, (mcSampleMean (m 0) (fun i ↦ f 0 (Θ i ω)) + ∑ j ∈ Icc 1 k, term j ω) ∂μ =
    ∫ ω, f 0 (Θ 0 ω) ∂μ
  rw [integral_add (integrable_mcSampleMean hint0) (integrable_finsetSum (Icc 1 k) hterm),
    integral_mcSampleMean_eq hm0 hint0 hmean0, integral_finsetSum (Icc 1 k) hterm]
  have hzero : ∑ j ∈ Icc 1 k, ∫ ω, term j ω ∂μ = 0 := sum_eq_zero fun j hj ↦ by
    change ∫ ω, α j * (mcSampleMean (m j) (fun i ↦ f j (Θ i ω)) -
      mcSampleMean (m (j - 1)) (fun i ↦ f j (Θ i ω))) ∂μ = 0
    rw [integral_const_mul, integral_sub (integrable_mcSampleMean (hint_curr j hj))
        (integrable_mcSampleMean (hint_prev j hj)),
      integral_mcSampleMean_eq (hm_curr j hj) (hint_curr j hj) (hmean_curr j hj),
      integral_mcSampleMean_eq (hm_prev j hj) (hint_prev j hj) (hmean_prev j hj),
      sub_self, mul_zero]
  rw [hzero, add_zero]

/-- Zero estimator bias of `randomMFMCEstimator` with respect to $\mathbb{E}[f^{(0)}(\Theta_0)]$. -/
theorem estimatorBias_randomMFMCEstimator_eq_zero {Ω X : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {k : ℕ} {m : ℕ → ℕ} (α : ℕ → ℝ) {f : ℕ → X → ℝ} {Θ : ℕ → Ω → X}
    (hm0 : 1 ≤ m 0) (hm_curr : ∀ j ∈ Icc 1 k, 1 ≤ m j) (hm_prev : ∀ j ∈ Icc 1 k, 1 ≤ m (j - 1))
    (hint0 : ∀ i < m 0, Integrable (fun ω ↦ f 0 (Θ i ω)) μ)
    (hint_curr : ∀ j ∈ Icc 1 k, ∀ i < m j, Integrable (fun ω ↦ f j (Θ i ω)) μ)
    (hint_prev : ∀ j ∈ Icc 1 k, ∀ i < m (j - 1), Integrable (fun ω ↦ f j (Θ i ω)) μ)
    (hmean0 : ∀ i < m 0, ∫ ω, f 0 (Θ i ω) ∂μ = ∫ ω, f 0 (Θ 0 ω) ∂μ)
    (hmean_curr : ∀ j ∈ Icc 1 k, ∀ i < m j, ∫ ω, f j (Θ i ω) ∂μ = ∫ ω, f j (Θ 0 ω) ∂μ)
    (hmean_prev : ∀ j ∈ Icc 1 k, ∀ i < m (j - 1), ∫ ω, f j (Θ i ω) ∂μ = ∫ ω, f j (Θ 0 ω) ∂μ) :
    estimatorBias (randomMFMCEstimator k m α f Θ) (∫ ω, f 0 (Θ 0 ω) ∂μ) μ = 0 := by
  rw [estimatorBias_apply, integral_randomMFMCEstimator_eq α hm0 hm_curr hm_prev
    hint0 hint_curr hint_prev hmean0 hmean_curr hmean_prev, sub_self]

/-- **Unbiasedness of the static MFMC estimator for identically distributed input draws**: if
$1 \le m_0$, $m_{j-1} \le m_j$ for $1 \le j \le k$, each measurable model $f^{(j)}$ is integrable
at $\Theta_0$, and $\Theta_i$ is identically distributed to $\Theta_0$ for $i < m_k$, then
$\mathbb{E}[\hat{E}^{\mathrm{MFMC}}] = \mathbb{E}[f^{(0)}(\Theta_0)]$. -/
theorem integral_randomMFMCEstimator_eq_of_identDistrib {Ω X : Type*} [MeasurableSpace Ω]
    [MeasurableSpace X] {μ : Measure Ω} {k : ℕ} {m : ℕ → ℕ} (α : ℕ → ℝ)
    {f : ℕ → X → ℝ} {Θ : ℕ → Ω → X}
    (hm0 : 1 ≤ m 0) (hmono : ∀ j ∈ Icc 1 k, m (j - 1) ≤ m j)
    (hf_meas : ∀ j ≤ k, Measurable (f j))
    (hf_int : ∀ j ≤ k, Integrable (fun ω ↦ f j (Θ 0 ω)) μ)
    (hident : ∀ i < m k, IdentDistrib (Θ i) (Θ 0) μ μ) :
    ∫ ω, randomMFMCEstimator k m α f Θ ω ∂μ = ∫ ω, f 0 (Θ 0 ω) ∂μ := by
  have hm_pos : ∀ j ≤ k, 1 ≤ m j := pos_of_mono_sampleCounts hm0 hmono
  have hid_eval : ∀ j ≤ k, ∀ i < m j,
      IdentDistrib (fun ω ↦ f j (Θ i ω)) (fun ω ↦ f j (Θ 0 ω)) μ μ := fun j hj i hi ↦
    (hident i (lt_of_lt_of_le hi (le_of_mono_sampleCounts hmono hj le_rfl))).comp (hf_meas j hj)
  exact integral_randomMFMCEstimator_eq α hm0
    (fun j hj ↦ hm_pos j (mem_Icc.mp hj).2)
    (fun j hj ↦ hm_pos (j - 1) (by have := (mem_Icc.mp hj).2; omega))
    (fun i hi ↦ (hid_eval 0 (Nat.zero_le k) i hi).symm.integrable_snd (hf_int 0 (Nat.zero_le k)))
    (fun j hj i hi ↦
      (hid_eval j (mem_Icc.mp hj).2 i hi).symm.integrable_snd (hf_int j (mem_Icc.mp hj).2))
    (fun j hj i hi ↦ (hid_eval j (mem_Icc.mp hj).2 i
      (lt_of_lt_of_le hi (hmono j hj))).symm.integrable_snd (hf_int j (mem_Icc.mp hj).2))
    (fun i hi ↦ (hid_eval 0 (Nat.zero_le k) i hi).integral_eq)
    (fun j hj i hi ↦ (hid_eval j (mem_Icc.mp hj).2 i hi).integral_eq)
    (fun j hj i hi ↦ (hid_eval j (mem_Icc.mp hj).2 i (lt_of_lt_of_le hi (hmono j hj))).integral_eq)

/-- Zero estimator bias of `randomMFMCEstimator` under identically distributed input draws. -/
theorem estimatorBias_randomMFMCEstimator_eq_zero_of_identDistrib {Ω X : Type*}
    [MeasurableSpace Ω] [MeasurableSpace X] {μ : Measure Ω} {k : ℕ} {m : ℕ → ℕ}
    (α : ℕ → ℝ) {f : ℕ → X → ℝ} {Θ : ℕ → Ω → X}
    (hm0 : 1 ≤ m 0) (hmono : ∀ j ∈ Icc 1 k, m (j - 1) ≤ m j)
    (hf_meas : ∀ j ≤ k, Measurable (f j))
    (hf_int : ∀ j ≤ k, Integrable (fun ω ↦ f j (Θ 0 ω)) μ)
    (hident : ∀ i < m k, IdentDistrib (Θ i) (Θ 0) μ μ) :
    estimatorBias (randomMFMCEstimator k m α f Θ) (∫ ω, f 0 (Θ 0 ω) ∂μ) μ = 0 := by
  rw [estimatorBias_apply,
    integral_randomMFMCEstimator_eq_of_identDistrib α hm0 hmono hf_meas hf_int hident, sub_self]

end Estimators

/-! ### 2. Sample-Reuse Orthogonality, Variance, and MSE on Probability Spaces -/

section SampleReuseVariance

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Covariance of two nested empirical sample means on $M_1 \le M_2$ pairwise-uncorrelated
observations with constant lag-0 covariance $C$:
$\mathrm{Cov}(\bar{U}_{M_1}, \bar{V}_{M_2}) = C / M_2$. -/
theorem covariance_mcSampleMean_of_le [IsFiniteMeasure μ] {M₁ M₂ : ℕ}
    (hM₁ : 1 ≤ M₁) (hle : M₁ ≤ M₂) {U V : ℕ → Ω → ℝ} {C : ℝ}
    (hU : ∀ i < M₁, MemLp (U i) 2 μ) (hV : ∀ i < M₂, MemLp (V i) 2 μ)
    (hdiag : ∀ i < M₁, cov[U i, V i; μ] = C)
    (hoff : ∀ i < M₁, ∀ i' < M₂, i ≠ i' → cov[U i, V i'; μ] = 0) :
    cov[fun ω ↦ mcSampleMean M₁ (fun i ↦ U i ω), fun ω ↦ mcSampleMean M₂ (fun i ↦ V i ω); μ] =
      (M₂ : ℝ)⁻¹ * C := by
  rw [covariance_mcSampleMean_mcSampleMean hU hV]
  have hsum : ∑ i ∈ range M₁, ∑ i' ∈ range M₂, cov[U i, V i'; μ] = (M₁ : ℝ) * C := by
    calc ∑ i ∈ range M₁, ∑ i' ∈ range M₂, cov[U i, V i'; μ]
        = ∑ i ∈ range M₁, C := sum_congr rfl fun i hi ↦ by
          have hi₁ : i < M₁ := mem_range.mp hi
          rw [← add_sum_erase _ _ (mem_range.mpr (lt_of_lt_of_le hi₁ hle)), hdiag i hi₁,
            sum_eq_zero fun i' hi' ↦ hoff i hi₁ i' (mem_range.mp (mem_erase.mp hi').2)
              (Ne.symm (mem_erase.mp hi').1), add_zero]
      _ = (M₁ : ℝ) * C := by rw [sum_const, card_range, nsmul_eq_mul]
  have hM₁_ne : (M₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [hsum]; field_simp [hM₁_ne]

/-- **Sample-reuse difference variance**: for $1 \le m_{\mathrm{prev}} \le m_{\mathrm{curr}}$ and
homoscedastic pairwise-uncorrelated observations in $L^2(\mu)$ with variance $V$,
$\mathrm{Var}(\bar{Y}_{m_{\mathrm{curr}}} - \bar{Y}_{m_{\mathrm{prev}}}) =
(m_{\mathrm{prev}}^{-1} - m_{\mathrm{curr}}^{-1}) V$. -/
theorem variance_mcSampleMean_sub [IsProbabilityMeasure μ] {mprev mcurr : ℕ}
    (hprev : 1 ≤ mprev) (hle : mprev ≤ mcurr) {Y : ℕ → Ω → ℝ} {V : ℝ}
    (hY : ∀ i < mcurr, MemLp (Y i) 2 μ) (hvar : ∀ i < mcurr, Var[Y i; μ] = V)
    (hcov : ∀ i < mcurr, ∀ i' < mcurr, i ≠ i' → cov[Y i, Y i'; μ] = 0) :
    Var[fun ω ↦ mcSampleMean mcurr (fun i ↦ Y i ω) - mcSampleMean mprev (fun i ↦ Y i ω); μ] =
      ((mprev : ℝ)⁻¹ - (mcurr : ℝ)⁻¹) * V := by
  have hYprev : ∀ i < mprev, MemLp (Y i) 2 μ := fun i hi ↦ hY i (lt_of_lt_of_le hi hle)
  rw [variance_fun_sub (memLp_mcSampleMean hY) (memLp_mcSampleMean hYprev),
    variance_mcSampleMean_of_cov_eq_zero (le_trans hprev hle) hY hvar hcov,
    variance_mcSampleMean_of_cov_eq_zero hprev hYprev
      (fun i hi ↦ hvar i (lt_of_lt_of_le hi hle))
      (fun i hi i' hi' hne ↦ hcov i (lt_of_lt_of_le hi hle) i' (lt_of_lt_of_le hi' hle) hne),
    covariance_comm,
    covariance_mcSampleMean_of_le hprev hle hYprev hY
      (fun i hi ↦ by
        rw [covariance_self (hYprev i hi).aemeasurable]; exact hvar i (lt_of_lt_of_le hi hle))
      (fun i hi i' hi' hne ↦ hcov i (lt_of_lt_of_le hi hle) i' hi' hne)]
  ring

/-- **Covariance between high-fidelity mean and sample-reuse difference**: when
$1 \le m_0 \le m_{\mathrm{prev}} \le m_{\mathrm{curr}}$, the covariance between $\bar{U}_{m_0}$ and
$\bar{V}_{m_{\mathrm{curr}}} - \bar{V}_{m_{\mathrm{prev}}}$ equals
$-(m_{\mathrm{prev}}^{-1} - m_{\mathrm{curr}}^{-1}) C$, where $C = \mathrm{Cov}(U_i, V_i)$. -/
theorem covariance_mcSampleMean_sub [IsFiniteMeasure μ] {m₀ mprev mcurr : ℕ}
    (hm₀ : 1 ≤ m₀) (h₀prev : m₀ ≤ mprev) (hprevcurr : mprev ≤ mcurr)
    {U V : ℕ → Ω → ℝ} {C : ℝ}
    (hU : ∀ i < m₀, MemLp (U i) 2 μ) (hV : ∀ i < mcurr, MemLp (V i) 2 μ)
    (hdiag : ∀ i < m₀, cov[U i, V i; μ] = C)
    (hoff : ∀ i < m₀, ∀ i' < mcurr, i ≠ i' → cov[U i, V i'; μ] = 0) :
    cov[fun ω ↦ mcSampleMean m₀ (fun i ↦ U i ω),
        fun ω ↦ mcSampleMean mcurr (fun i ↦ V i ω) - mcSampleMean mprev (fun i ↦ V i ω); μ] =
      -((mprev : ℝ)⁻¹ - (mcurr : ℝ)⁻¹) * C := by
  have hVprev : ∀ i < mprev, MemLp (V i) 2 μ := fun i hi ↦ hV i (lt_of_lt_of_le hi hprevcurr)
  rw [covariance_fun_sub_right (memLp_mcSampleMean hU) (memLp_mcSampleMean hV)
      (memLp_mcSampleMean hVprev),
    covariance_mcSampleMean_of_le hm₀ (h₀prev.trans hprevcurr) hU hV hdiag hoff,
    covariance_mcSampleMean_of_le hm₀ h₀prev hU hVprev hdiag
      (fun i hi i' hi' hne ↦ hoff i hi i' (lt_of_lt_of_le hi' hprevcurr) hne)]
  ring

/-- **Cross-level orthogonality of MFMC sample-reuse differences**: whenever
$1 \le m_1 \le m_2 \le m_3 \le m_4$ and observations are uncorrelated across distinct sample
indices $i \ne i'$, $\bar{U}_{m_2} - \bar{U}_{m_1}$ and $\bar{V}_{m_4} - \bar{V}_{m_3}$ have zero
covariance regardless of the same-sample covariance $C = \mathrm{Cov}(U_i, V_i)$. -/
theorem covariance_sub_mcSampleMean_eq_zero [IsFiniteMeasure μ] {m₁ m₂ m₃ m₄ : ℕ}
    (hm₁ : 1 ≤ m₁) (h₁₂ : m₁ ≤ m₂) (h₂₃ : m₂ ≤ m₃) (h₃₄ : m₃ ≤ m₄)
    {U V : ℕ → Ω → ℝ} {C : ℝ}
    (hU : ∀ i < m₂, MemLp (U i) 2 μ) (hV : ∀ i < m₄, MemLp (V i) 2 μ)
    (hdiag : ∀ i < m₂, cov[U i, V i; μ] = C)
    (hoff : ∀ i < m₂, ∀ i' < m₄, i ≠ i' → cov[U i, V i'; μ] = 0) :
    cov[fun ω ↦ mcSampleMean m₂ (fun i ↦ U i ω) - mcSampleMean m₁ (fun i ↦ U i ω),
        fun ω ↦ mcSampleMean m₄ (fun i ↦ V i ω) - mcSampleMean m₃ (fun i ↦ V i ω); μ] = 0 := by
  have hm₂ : 1 ≤ m₂ := le_trans hm₁ h₁₂
  have hU₁ : ∀ i < m₁, MemLp (U i) 2 μ := fun i hi ↦ hU i (lt_of_lt_of_le hi h₁₂)
  have hV₃ : ∀ i < m₃, MemLp (V i) 2 μ := fun i hi ↦ hV i (lt_of_lt_of_le hi h₃₄)
  rw [covariance_fun_sub_fun_sub (memLp_mcSampleMean hU) (memLp_mcSampleMean hU₁)
      (memLp_mcSampleMean hV) (memLp_mcSampleMean hV₃),
    covariance_mcSampleMean_of_le hm₂ (h₂₃.trans h₃₄) hU hV hdiag hoff,
    covariance_mcSampleMean_of_le hm₂ h₂₃ hU hV₃ hdiag
      (fun i hi i' hi' hne ↦ hoff i hi i' (lt_of_lt_of_le hi' h₃₄) hne),
    covariance_mcSampleMean_of_le hm₁ (h₁₂.trans (h₂₃.trans h₃₄)) hU₁ hV
      (fun i hi ↦ hdiag i (lt_of_lt_of_le hi h₁₂))
      (fun i hi i' hi' hne ↦ hoff i (lt_of_lt_of_le hi h₁₂) i' hi' hne),
    covariance_mcSampleMean_of_le hm₁ (h₁₂.trans h₂₃) hU₁ hV₃
      (fun i hi ↦ hdiag i (lt_of_lt_of_le hi h₁₂))
      (fun i hi i' hi' hne ↦ hoff i (lt_of_lt_of_le hi h₁₂) i' (lt_of_lt_of_le hi' h₃₄) hne)]
  ring

/-- Relation $\mathrm{Cov}(U, V) = \rho(U, V) \sqrt{\mathrm{Var}(U)} \sqrt{\mathrm{Var}(V)}$. -/
lemma covariance_eq_pearsonCorr_mul_sqrt [IsFiniteMeasure μ] {U V : Ω → ℝ}
    (hU : MemLp U 2 μ) (hV : MemLp V 2 μ) :
    cov[U, V; μ] = pearsonCorr U V μ * Real.sqrt Var[U; μ] * Real.sqrt Var[V; μ] := by
  by_cases hVU : Var[U; μ] = 0
  · have h0 : cov[U, V; μ] = 0 := by
      have hsq := covariance_sq_le_variance_mul hU hV
      rw [hVU, zero_mul] at hsq
      exact sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))
    rw [pearsonCorr_def, h0, zero_div, zero_mul, zero_mul]
  · by_cases hVV : Var[V; μ] = 0
    · have h0 : cov[U, V; μ] = 0 := by
        have hsq := covariance_sq_le_variance_mul hU hV
        rw [hVV, mul_zero] at hsq
        exact sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))
      rw [pearsonCorr_def, h0, zero_div, zero_mul, zero_mul]
    · have hd : Real.sqrt Var[U; μ] * Real.sqrt Var[V; μ] ≠ 0 :=
        mul_ne_zero (Real.sqrt_ne_zero'.mpr ((variance_nonneg U μ).lt_of_ne' hVU))
          (Real.sqrt_ne_zero'.mpr ((variance_nonneg V μ).lt_of_ne' hVV))
      rw [pearsonCorr_def, mul_assoc, div_mul_cancel₀ _ hd]

/-- **Exact probability-space variance of the static MFMC estimator**: for $1 \le m_0$ and
monotone sample counts $m_{j-1} \le m_j$ ($1 \le j \le k$), if the model evaluations lie in
$L^2(\mu)$, have stationary variances and same-sample covariances, and are uncorrelated across
distinct sample indices $i \ne i'$, then
$$\mathrm{Var}[\hat{E}^{\mathrm{MFMC}}] = \frac{\sigma_0^2}{m_0} +
\sum_{j=1}^k \left(\frac{1}{m_{j-1}} - \frac{1}{m_j}\right)
\left(\alpha_j^2 \sigma_j^2 - 2 \alpha_j \rho_j \sigma_0 \sigma_j\right).$$ -/
theorem variance_randomMFMCEstimator_eq {X : Type*} [IsProbabilityMeasure μ] {k : ℕ}
    {m : ℕ → ℕ} (α : ℕ → ℝ) {f : ℕ → X → ℝ} {Θ : ℕ → Ω → X}
    (hm0 : 1 ≤ m 0) (hmono : ∀ j ∈ Icc 1 k, m (j - 1) ≤ m j)
    (hL2 : ∀ j ≤ k, ∀ i < m k, MemLp (fun ω ↦ f j (Θ i ω)) 2 μ)
    (hvar : ∀ j ≤ k, ∀ i < m k, Var[fun ω ↦ f j (Θ i ω); μ] = Var[fun ω ↦ f j (Θ 0 ω); μ])
    (hcov_same : ∀ j ≤ k, ∀ ℓ ≤ k, ∀ i < m k,
      cov[fun ω ↦ f j (Θ i ω), fun ω ↦ f ℓ (Θ i ω); μ] =
        cov[fun ω ↦ f j (Θ 0 ω), fun ω ↦ f ℓ (Θ 0 ω); μ])
    (hcov_diff : ∀ j ≤ k, ∀ ℓ ≤ k, ∀ i < m k, ∀ i' < m k, i ≠ i' →
      cov[fun ω ↦ f j (Θ i ω), fun ω ↦ f ℓ (Θ i' ω); μ] = 0) :
    Var[randomMFMCEstimator k m α f Θ; μ] =
      Var[fun ω ↦ f 0 (Θ 0 ω); μ] / (m 0 : ℝ) +
        ∑ j ∈ Icc 1 k, ((m (j - 1) : ℝ)⁻¹ - (m j : ℝ)⁻¹) *
          (α j ^ 2 * Var[fun ω ↦ f j (Θ 0 ω); μ] -
            2 * α j * pearsonCorr (fun ω ↦ f 0 (Θ 0 ω)) (fun ω ↦ f j (Θ 0 ω)) μ *
              Real.sqrt Var[fun ω ↦ f 0 (Θ 0 ω); μ] *
              Real.sqrt Var[fun ω ↦ f j (Θ 0 ω); μ]) := by
  have hm_pos : ∀ j ≤ k, 1 ≤ m j := pos_of_mono_sampleCounts hm0 hmono
  have hm_le_k : ∀ j ≤ k, m j ≤ m k := fun j hj ↦ le_of_mono_sampleCounts hmono hj le_rfl
  have hmk_pos : 0 < m k := lt_of_lt_of_le Nat.zero_lt_one (hm_pos k le_rfl)
  let E0 : Ω → ℝ := fun ω ↦ mcSampleMean (m 0) (fun i ↦ f 0 (Θ i ω))
  let D : ℕ → Ω → ℝ := fun j ω ↦
    mcSampleMean (m j) (fun i ↦ f j (Θ i ω)) - mcSampleMean (m (j - 1)) (fun i ↦ f j (Θ i ω))
  let W : ℕ → Ω → ℝ := fun j ω ↦ α j * D j ω
  have hL2_sub : ∀ j ≤ k, ∀ M ≤ m k, ∀ i < M, MemLp (fun ω ↦ f j (Θ i ω)) 2 μ :=
    fun j hj M hM i hi ↦ hL2 j hj i (lt_of_lt_of_le hi hM)
  have hE0_L2 : MemLp E0 2 μ :=
    memLp_mcSampleMean (hL2_sub 0 (Nat.zero_le k) _ (hm_le_k 0 (Nat.zero_le k)))
  have hW_L2 : ∀ j ∈ Icc 1 k, MemLp (W j) 2 μ := fun j hj ↦
    ((memLp_mcSampleMean (hL2_sub j (mem_Icc.mp hj).2 _ (hm_le_k j (mem_Icc.mp hj).2))).sub
      (memLp_mcSampleMean (hL2_sub j (mem_Icc.mp hj).2 _
        ((hmono j hj).trans (hm_le_k j (mem_Icc.mp hj).2))))).const_mul (α j)
  have h_est_eq : randomMFMCEstimator k m α f Θ = fun ω ↦ E0 ω + ∑ j ∈ Icc 1 k, W j ω := rfl
  rw [h_est_eq, variance_fun_add hE0_L2 (memLp_finsetSum (Icc 1 k) hW_L2)]
  have hVarE0 : Var[E0; μ] = Var[fun ω ↦ f 0 (Θ 0 ω); μ] / (m 0 : ℝ) :=
    variance_mcSampleMean_of_cov_eq_zero hm0
      (hL2_sub 0 (Nat.zero_le k) _ (hm_le_k 0 (Nat.zero_le k)))
      (fun i hi ↦ hvar 0 (Nat.zero_le k) i (lt_of_lt_of_le hi (hm_le_k 0 (Nat.zero_le k))))
      (fun i hi i' hi' hne ↦ hcov_diff 0 (Nat.zero_le k) 0 (Nat.zero_le k)
        i (lt_of_lt_of_le hi (hm_le_k 0 (Nat.zero_le k)))
        i' (lt_of_lt_of_le hi' (hm_le_k 0 (Nat.zero_le k))) hne)
  have hCovE0 : cov[E0, fun ω ↦ ∑ j ∈ Icc 1 k, W j ω; μ] =
      ∑ j ∈ Icc 1 k, -((m (j - 1) : ℝ)⁻¹ - (m j : ℝ)⁻¹) * (α j *
        (pearsonCorr (fun ω ↦ f 0 (Θ 0 ω)) (fun ω ↦ f j (Θ 0 ω)) μ *
          Real.sqrt Var[fun ω ↦ f 0 (Θ 0 ω); μ] * Real.sqrt Var[fun ω ↦ f j (Θ 0 ω); μ])) := by
    rw [covariance_fun_sum_right' hW_L2 hE0_L2]
    refine sum_congr rfl fun j hj ↦ ?_
    have hj_b := mem_Icc.mp hj
    have hcovD := covariance_mcSampleMean_sub hm0
      (le_of_mono_sampleCounts hmono (Nat.zero_le _) (by omega)) (hmono j hj)
      (hL2_sub 0 (Nat.zero_le k) _ (hm_le_k 0 (Nat.zero_le k)))
      (hL2_sub j hj_b.2 _ (hm_le_k j hj_b.2))
      (fun i hi ↦ hcov_same 0 (Nat.zero_le k) j hj_b.2 i
        (lt_of_lt_of_le hi (hm_le_k 0 (Nat.zero_le k))))
      (fun i hi i' hi' hne ↦ hcov_diff 0 (Nat.zero_le k) j hj_b.2
        i (lt_of_lt_of_le hi (hm_le_k 0 (Nat.zero_le k)))
        i' (lt_of_lt_of_le hi' (hm_le_k j hj_b.2)) hne)
    change cov[E0, fun ω ↦ α j * D j ω; μ] = _
    rw [covariance_const_mul_right, hcovD,
      covariance_eq_pearsonCorr_mul_sqrt (hL2 0 (Nat.zero_le k) 0 hmk_pos)
        (hL2 j hj_b.2 0 hmk_pos)]
    ring
  have hD_orth_lt : ∀ a ∈ Icc 1 k, ∀ b ∈ Icc 1 k, a < b → cov[D a, D b; μ] = 0 := by
    intro a ha b hb hab
    have ha_b := mem_Icc.mp ha; have hb_b := mem_Icc.mp hb
    exact covariance_sub_mcSampleMean_eq_zero (hm_pos (a - 1) (by omega)) (hmono a ha)
      (le_of_mono_sampleCounts hmono (by omega) (by omega)) (hmono b hb)
      (hL2_sub a ha_b.2 _ (hm_le_k a ha_b.2)) (hL2_sub b hb_b.2 _ (hm_le_k b hb_b.2))
      (fun i hi ↦ hcov_same a ha_b.2 b hb_b.2 i (lt_of_lt_of_le hi (hm_le_k a ha_b.2)))
      (fun i hi i' hi' hii' ↦ hcov_diff a ha_b.2 b hb_b.2
        i (lt_of_lt_of_le hi (hm_le_k a ha_b.2)) i' (lt_of_lt_of_le hi' (hm_le_k b hb_b.2)) hii')
  have hVarSum : Var[fun ω ↦ ∑ j ∈ Icc 1 k, W j ω; μ] =
      ∑ j ∈ Icc 1 k, ((m (j - 1) : ℝ)⁻¹ - (m j : ℝ)⁻¹) *
        (α j ^ 2 * Var[fun ω ↦ f j (Θ 0 ω); μ]) := by
    rw [variance_fun_sum' hW_L2]
    refine sum_congr rfl fun j hj ↦ ?_
    have hj_b := mem_Icc.mp hj
    rw [← add_sum_erase _ _ hj, covariance_self (hW_L2 j hj).aemeasurable]
    have horth : ∑ ℓ ∈ (Icc 1 k).erase j, cov[W j, W ℓ; μ] = 0 := sum_eq_zero fun ℓ hℓ ↦ by
      have hne : ℓ ≠ j := (mem_erase.mp hℓ).1
      have hℓ_in : ℓ ∈ Icc 1 k := (mem_erase.mp hℓ).2
      change cov[fun ω ↦ α j * D j ω, fun ω ↦ α ℓ * D ℓ ω; μ] = 0
      rw [covariance_const_mul_left, covariance_const_mul_right]
      have h0 : cov[D j, D ℓ; μ] = 0 := by
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · rw [covariance_comm]; exact hD_orth_lt ℓ hℓ_in j hj hlt
        · exact hD_orth_lt j hj ℓ hℓ_in hgt
      rw [h0, mul_zero, mul_zero]
    rw [horth, add_zero]
    change Var[fun ω ↦ α j * D j ω; μ] = _
    rw [variance_const_mul, variance_mcSampleMean_sub (hm_pos (j - 1) (by omega)) (hmono j hj)
      (hL2_sub j hj_b.2 _ (hm_le_k j hj_b.2))
      (fun i hi ↦ hvar j hj_b.2 i (lt_of_lt_of_le hi (hm_le_k j hj_b.2)))
      (fun i hi i' hi' hii' ↦ hcov_diff j hj_b.2 j hj_b.2
        i (lt_of_lt_of_le hi (hm_le_k j hj_b.2)) i' (lt_of_lt_of_le hi' (hm_le_k j hj_b.2)) hii')]
    ring
  rw [hVarE0, hCovE0, hVarSum, mul_sum, add_assoc, ← sum_add_distrib]
  congr 1; exact sum_congr rfl fun _ _ ↦ by ring

/-- **Exact probability-space Mean Squared Error of the static MFMC estimator**: since the MFMC
estimator is unbiased for $\mu_0 = \mathbb{E}[f^{(0)}(\Theta_0)]$, its MSE equals the exact MFMC
variance formula. -/
theorem meanSquaredError_randomMFMCEstimator_eq {X : Type*} [IsProbabilityMeasure μ] {k : ℕ}
    {m : ℕ → ℕ} (α : ℕ → ℝ) {f : ℕ → X → ℝ} {Θ : ℕ → Ω → X}
    (hm0 : 1 ≤ m 0) (hmono : ∀ j ∈ Icc 1 k, m (j - 1) ≤ m j)
    (hL2 : ∀ j ≤ k, ∀ i < m k, MemLp (fun ω ↦ f j (Θ i ω)) 2 μ)
    (hmean : ∀ j ≤ k, ∀ i < m k, ∫ ω, f j (Θ i ω) ∂μ = ∫ ω, f j (Θ 0 ω) ∂μ)
    (hvar : ∀ j ≤ k, ∀ i < m k, Var[fun ω ↦ f j (Θ i ω); μ] = Var[fun ω ↦ f j (Θ 0 ω); μ])
    (hcov_same : ∀ j ≤ k, ∀ ℓ ≤ k, ∀ i < m k,
      cov[fun ω ↦ f j (Θ i ω), fun ω ↦ f ℓ (Θ i ω); μ] =
        cov[fun ω ↦ f j (Θ 0 ω), fun ω ↦ f ℓ (Θ 0 ω); μ])
    (hcov_diff : ∀ j ≤ k, ∀ ℓ ≤ k, ∀ i < m k, ∀ i' < m k, i ≠ i' →
      cov[fun ω ↦ f j (Θ i ω), fun ω ↦ f ℓ (Θ i' ω); μ] = 0) :
    meanSquaredError (randomMFMCEstimator k m α f Θ) (∫ ω, f 0 (Θ 0 ω) ∂μ) μ =
      Var[fun ω ↦ f 0 (Θ 0 ω); μ] / (m 0 : ℝ) +
        ∑ j ∈ Icc 1 k, ((m (j - 1) : ℝ)⁻¹ - (m j : ℝ)⁻¹) *
          (α j ^ 2 * Var[fun ω ↦ f j (Θ 0 ω); μ] -
            2 * α j * pearsonCorr (fun ω ↦ f 0 (Θ 0 ω)) (fun ω ↦ f j (Θ 0 ω)) μ *
              Real.sqrt Var[fun ω ↦ f 0 (Θ 0 ω); μ] *
              Real.sqrt Var[fun ω ↦ f j (Θ 0 ω); μ]) := by
  have hm_pos : ∀ j ≤ k, 1 ≤ m j := pos_of_mono_sampleCounts hm0 hmono
  have hm_le_k : ∀ j ≤ k, m j ≤ m k := fun j hj ↦ le_of_mono_sampleCounts hmono hj le_rfl
  have hmem : MemLp (randomMFMCEstimator k m α f Θ) 2 μ := memLp_randomMFMCEstimator
    (fun i hi ↦ hL2 0 (Nat.zero_le k) i (lt_of_lt_of_le hi (hm_le_k 0 (Nat.zero_le k))))
    (fun j hj i hi ↦ hL2 j (mem_Icc.mp hj).2 i (lt_of_lt_of_le hi (hm_le_k j (mem_Icc.mp hj).2)))
    (fun j hj i hi ↦ hL2 j (mem_Icc.mp hj).2 i
      (lt_of_lt_of_le hi ((hmono j hj).trans (hm_le_k j (mem_Icc.mp hj).2))))
  have hbias : estimatorBias (randomMFMCEstimator k m α f Θ) (∫ ω, f 0 (Θ 0 ω) ∂μ) μ = 0 :=
    estimatorBias_randomMFMCEstimator_eq_zero α hm0
      (fun j hj ↦ hm_pos j (mem_Icc.mp hj).2)
      (fun j hj ↦ hm_pos (j - 1) (by have := (mem_Icc.mp hj).2; omega))
      (fun i hi ↦ (hL2 0 (Nat.zero_le k) i
        (lt_of_lt_of_le hi (hm_le_k 0 (Nat.zero_le k)))).integrable one_le_two)
      (fun j hj i hi ↦ (hL2 j (mem_Icc.mp hj).2 i
        (lt_of_lt_of_le hi (hm_le_k j (mem_Icc.mp hj).2))).integrable one_le_two)
      (fun j hj i hi ↦ (hL2 j (mem_Icc.mp hj).2 i
        (lt_of_lt_of_le hi ((hmono j hj).trans (hm_le_k j (mem_Icc.mp hj).2)))).integrable
          one_le_two)
      (fun i hi ↦ hmean 0 (Nat.zero_le k) i (lt_of_lt_of_le hi (hm_le_k 0 (Nat.zero_le k))))
      (fun j hj i hi ↦ hmean j (mem_Icc.mp hj).2 i
        (lt_of_lt_of_le hi (hm_le_k j (mem_Icc.mp hj).2)))
      (fun j hj i hi ↦ hmean j (mem_Icc.mp hj).2 i
        (lt_of_lt_of_le hi ((hmono j hj).trans (hm_le_k j (mem_Icc.mp hj).2))))
  rw [meanSquaredError_eq_variance_add_estimatorBias_sq hmem, hbias, sq, zero_mul, add_zero]
  exact variance_randomMFMCEstimator_eq α hm0 hmono hL2 hvar hcov_same hcov_diff

private lemma covariance_comp_of_identDistrib {X : Type*} [MeasurableSpace X]
    [IsProbabilityMeasure μ] {Θ₁ Θ₀ : Ω → X}
    (hident : IdentDistrib Θ₁ Θ₀ μ μ) {g h : X → ℝ} (hg : Measurable g) (hh : Measurable h)
    (hg0 : MemLp (fun ω ↦ g (Θ₀ ω)) 2 μ) (hh0 : MemLp (fun ω ↦ h (Θ₀ ω)) 2 μ) :
    cov[fun ω ↦ g (Θ₁ ω), fun ω ↦ h (Θ₁ ω); μ] =
      cov[fun ω ↦ g (Θ₀ ω), fun ω ↦ h (Θ₀ ω); μ] := by
  have hg1 : MemLp (fun ω ↦ g (Θ₁ ω)) 2 μ := (hident.comp hg).symm.memLp_snd hg0
  have hh1 : MemLp (fun ω ↦ h (Θ₁ ω)) 2 μ := (hident.comp hh).symm.memLp_snd hh0
  rw [covariance_eq_sub hg1 hh1, covariance_eq_sub hg0 hh0]
  have heq_mul : μ[(fun ω ↦ g (Θ₁ ω)) * (fun ω ↦ h (Θ₁ ω))] =
      μ[(fun ω ↦ g (Θ₀ ω)) * (fun ω ↦ h (Θ₀ ω))] := (hident.comp (hg.mul hh)).integral_eq
  have heq_g : ∫ x, g (Θ₁ x) ∂μ = ∫ x, g (Θ₀ x) ∂μ := (hident.comp hg).integral_eq
  have heq_h : ∫ x, h (Θ₁ x) ∂μ = ∫ x, h (Θ₀ x) ∂μ := (hident.comp hh).integral_eq
  rw [heq_mul, heq_g, heq_h]

/-- **Exact MFMC variance under pairwise-independent identically distributed input draws**. -/
theorem variance_randomMFMCEstimator_eq_of_iid {X : Type*} [MeasurableSpace X]
    [IsProbabilityMeasure μ] {k : ℕ} {m : ℕ → ℕ} (α : ℕ → ℝ) {f : ℕ → X → ℝ} {Θ : ℕ → Ω → X}
    (hm0 : 1 ≤ m 0) (hmono : ∀ j ∈ Icc 1 k, m (j - 1) ≤ m j)
    (hf_meas : ∀ j ≤ k, Measurable (f j)) (hf_L2 : ∀ j ≤ k, MemLp (fun ω ↦ f j (Θ 0 ω)) 2 μ)
    (hident : ∀ i < m k, IdentDistrib (Θ i) (Θ 0) μ μ)
    (hindep : ∀ i < m k, ∀ i' < m k, i ≠ i' → IndepFun (Θ i) (Θ i') μ) :
    Var[randomMFMCEstimator k m α f Θ; μ] =
      Var[fun ω ↦ f 0 (Θ 0 ω); μ] / (m 0 : ℝ) +
        ∑ j ∈ Icc 1 k, ((m (j - 1) : ℝ)⁻¹ - (m j : ℝ)⁻¹) *
          (α j ^ 2 * Var[fun ω ↦ f j (Θ 0 ω); μ] -
            2 * α j * pearsonCorr (fun ω ↦ f 0 (Θ 0 ω)) (fun ω ↦ f j (Θ 0 ω)) μ *
              Real.sqrt Var[fun ω ↦ f 0 (Θ 0 ω); μ] *
              Real.sqrt Var[fun ω ↦ f j (Θ 0 ω); μ]) := by
  have hL2_all : ∀ j ≤ k, ∀ i < m k, MemLp (fun ω ↦ f j (Θ i ω)) 2 μ :=
    fun j hj i hi ↦ ((hident i hi).comp (hf_meas j hj)).symm.memLp_snd (hf_L2 j hj)
  refine variance_randomMFMCEstimator_eq α hm0 hmono hL2_all
    (fun j hj i hi ↦ ((hident i hi).comp (hf_meas j hj)).variance_eq)
    (fun j hj ℓ hℓ i hi ↦
      covariance_comp_of_identDistrib (hident i hi) (hf_meas j hj) (hf_meas ℓ hℓ)
        (hf_L2 j hj) (hf_L2 ℓ hℓ))
    (fun j hj ℓ hℓ i hi i' hi' hne ↦ ?_)
  exact ((hindep i hi i' hi' hne).comp (hf_meas j hj) (hf_meas ℓ hℓ)).covariance_eq_zero
    (hL2_all j hj i hi) (hL2_all ℓ hℓ i' hi')

/-- **Exact MFMC Mean Squared Error under pairwise-independent identically distributed input
draws** (including mutually independent i.i.d. draws `iIndepFun Θ μ`). -/
theorem meanSquaredError_randomMFMCEstimator_eq_of_iid {X : Type*} [MeasurableSpace X]
    [IsProbabilityMeasure μ] {k : ℕ} {m : ℕ → ℕ} (α : ℕ → ℝ) {f : ℕ → X → ℝ} {Θ : ℕ → Ω → X}
    (hm0 : 1 ≤ m 0) (hmono : ∀ j ∈ Icc 1 k, m (j - 1) ≤ m j)
    (hf_meas : ∀ j ≤ k, Measurable (f j)) (hf_L2 : ∀ j ≤ k, MemLp (fun ω ↦ f j (Θ 0 ω)) 2 μ)
    (hident : ∀ i < m k, IdentDistrib (Θ i) (Θ 0) μ μ)
    (hindep : ∀ i < m k, ∀ i' < m k, i ≠ i' → IndepFun (Θ i) (Θ i') μ) :
    meanSquaredError (randomMFMCEstimator k m α f Θ) (∫ ω, f 0 (Θ 0 ω) ∂μ) μ =
      Var[fun ω ↦ f 0 (Θ 0 ω); μ] / (m 0 : ℝ) +
        ∑ j ∈ Icc 1 k, ((m (j - 1) : ℝ)⁻¹ - (m j : ℝ)⁻¹) *
          (α j ^ 2 * Var[fun ω ↦ f j (Θ 0 ω); μ] -
            2 * α j * pearsonCorr (fun ω ↦ f 0 (Θ 0 ω)) (fun ω ↦ f j (Θ 0 ω)) μ *
              Real.sqrt Var[fun ω ↦ f 0 (Θ 0 ω); μ] *
              Real.sqrt Var[fun ω ↦ f j (Θ 0 ω); μ]) := by
  have hL2_all : ∀ j ≤ k, ∀ i < m k, MemLp (fun ω ↦ f j (Θ i ω)) 2 μ :=
    fun j hj i hi ↦ ((hident i hi).comp (hf_meas j hj)).symm.memLp_snd (hf_L2 j hj)
  refine meanSquaredError_randomMFMCEstimator_eq α hm0 hmono hL2_all
    (fun j hj i hi ↦ ((hident i hi).comp (hf_meas j hj)).integral_eq)
    (fun j hj i hi ↦ ((hident i hi).comp (hf_meas j hj)).variance_eq)
    (fun j hj ℓ hℓ i hi ↦
      covariance_comp_of_identDistrib (hident i hi) (hf_meas j hj) (hf_meas ℓ hℓ)
        (hf_L2 j hj) (hf_L2 ℓ hℓ))
    (fun j hj ℓ hℓ i hi i' hi' hne ↦ ?_)
  exact ((hindep i hi i' hi' hne).comp (hf_meas j hj) (hf_meas ℓ hℓ)).covariance_eq_zero
    (hL2_all j hj i hi) (hL2_all ℓ hℓ i' hi')

/-- **Standard Monte Carlo MSE on a probability space**: for $m \ge 1$ pairwise-independent
identically distributed draws of $f_0(\Theta_i)$ in $L^2(\mu)$,
$\mathrm{MSE}[\hat{E}_m^{(0)}] = \sigma_0^2 / m$. -/
theorem meanSquaredError_standardMC_eq {X : Type*} [MeasurableSpace X] [IsProbabilityMeasure μ]
    {m : ℕ} (hm : 1 ≤ m) {f₀ : X → ℝ} {Θ : ℕ → Ω → X}
    (hf₀_meas : Measurable f₀) (hf₀_L2 : MemLp (fun ω ↦ f₀ (Θ 0 ω)) 2 μ)
    (hident : ∀ i < m, IdentDistrib (Θ i) (Θ 0) μ μ)
    (hindep : ∀ i < m, ∀ i' < m, i ≠ i' → IndepFun (Θ i) (Θ i') μ) :
    meanSquaredError (fun ω ↦ mcSampleMean m (fun i ↦ f₀ (Θ i ω))) (∫ ω, f₀ (Θ 0 ω) ∂μ) μ =
      Var[fun ω ↦ f₀ (Θ 0 ω); μ] / (m : ℝ) := by
  simpa using meanSquaredError_randomMFMCEstimator_eq_of_iid (k := 0) (m := fun _ ↦ m)
    (fun _ ↦ 0) (f := fun _ ↦ f₀) hm (by simp) (fun _ _ ↦ hf₀_meas) (fun _ _ ↦ hf₀_L2)
    hident hindep

end SampleReuseVariance

/-! ### 3. Hierarchy Ordering, Continuous Optimal Allocation, and Global Optimality -/

section OptimalAllocation

/-- Optimal MFMC control-variate coefficient $\alpha_j^* = \rho_j \sigma_0 / \sigma_j$. -/
@[nolint defsWithUnderscore] def mfmcOptCoeff (σ₀ : ℝ) (σ ρ : ℕ → ℝ) (j : ℕ) : ℝ := ρ j * σ₀ / σ j

/-- Definitional expansion of `mfmcOptCoeff`. -/
lemma mfmcOptCoeff_def (σ₀ : ℝ) (σ ρ : ℕ → ℝ) (j : ℕ) :
    mfmcOptCoeff σ₀ σ ρ j = ρ j * σ₀ / σ j := by rfl

/-- Simp evaluation rule for `mfmcOptCoeff`. -/
@[simp, grind =]
lemma mfmcOptCoeff_apply (σ₀ : ℝ) (σ ρ : ℕ → ℝ) (j : ℕ) :
    mfmcOptCoeff σ₀ σ ρ j = ρ j * σ₀ / σ j := by rfl

/-- Completing the square for a single MFMC control-variate level when $\sigma_j \ne 0$. -/
lemma mfmc_coeff_complete_sq {σ₀ σj ρj αj : ℝ} (hσj : σj ≠ 0) :
    αj ^ 2 * σj ^ 2 - 2 * αj * ρj * σ₀ * σj =
      σj ^ 2 * (αj - (ρj * σ₀ / σj)) ^ 2 - ρj ^ 2 * σ₀ ^ 2 := by
  field_simp [hσj]; ring

/-- Lower bound $-\rho_j^2 \sigma_0^2 \le \alpha_j^2 \sigma_j^2 - 2 \alpha_j \rho_j \sigma_0
\sigma_j$ valid for all real $\sigma_0, \sigma_j, \rho_j, \alpha_j$. -/
lemma neg_corr_sq_mul_le_quad (σ₀ σj ρj αj : ℝ) :
    -(ρj ^ 2 * σ₀ ^ 2) ≤ αj ^ 2 * σj ^ 2 - 2 * αj * ρj * σ₀ * σj := by
  have hsq : 0 ≤ (αj * σj - ρj * σ₀) ^ 2 := sq_nonneg _
  linarith [show (αj * σj - ρj * σ₀) ^ 2 =
    αj ^ 2 * σj ^ 2 - 2 * αj * ρj * σ₀ * σj + ρj ^ 2 * σ₀ ^ 2 by ring]

/-- Zero-padded correlation sequence with $|\rho_0| = 1$ and $\rho_\ell = 0$ ($\ell > k$). -/
@[nolint defsWithUnderscore] def paddedCorr (k : ℕ) (ρ : ℕ → ℝ) (j : ℕ) : ℝ :=
  if j = 0 then 1 else if j ≤ k then ρ j else 0

/-- Definitional expansion of `paddedCorr`. -/
lemma paddedCorr_def (k : ℕ) (ρ : ℕ → ℝ) (j : ℕ) :
    paddedCorr k ρ j = if j = 0 then 1 else if j ≤ k then ρ j else 0 := by rfl

/-- Simp evaluation of `paddedCorr` at $j = 0$. -/
@[simp, grind =]
lemma paddedCorr_zero (k : ℕ) (ρ : ℕ → ℝ) : paddedCorr k ρ 0 = 1 := by rfl

/-- Evaluation of `paddedCorr` at $1 \le j \le k$. -/
lemma paddedCorr_of_mem_Icc {k j : ℕ} (hj : j ∈ Icc 1 k) (ρ : ℕ → ℝ) :
    paddedCorr k ρ j = ρ j := by
  rcases mem_Icc.mp hj with ⟨hj1, hjk⟩
  have hj0 : j ≠ 0 := by omega
  simp [paddedCorr_def, hj0, hjk]

/-- Evaluation of `paddedCorr` for $\ell > k$. -/
@[simp, grind =]
lemma paddedCorr_of_gt {k ℓ : ℕ} (hℓ : k < ℓ) (ρ : ℕ → ℝ) : paddedCorr k ρ ℓ = 0 := by
  have hℓ0 : ℓ ≠ 0 := by omega
  have hnot : ¬ ℓ ≤ k := by omega
  simp [paddedCorr_def, hℓ0, hnot]

/-- Total computational cost $\sum_{j=0}^k m_j w_j$ of static MFMC sampling. -/
@[nolint defsWithUnderscore]
def mfmcCost (k : ℕ) (m w : ℕ → ℝ) : ℝ := ∑ j ∈ range (k + 1), m j * w j

/-- Definitional expansion of `mfmcCost`. -/
lemma mfmcCost_def (k : ℕ) (m w : ℕ → ℝ) :
    mfmcCost k m w = ∑ j ∈ range (k + 1), m j * w j := by rfl

/-- Simp evaluation rule for `mfmcCost`. -/
@[simp, grind =]
lemma mfmcCost_apply (k : ℕ) (m w : ℕ → ℝ) :
    mfmcCost k m w = ∑ j ∈ range (k + 1), m j * w j := by rfl

/-- Standard Monte Carlo cost $p = m w_0 = m$ when $w_0 = 1$. -/
lemma mfmcCost_standardMC_eq (m : ℝ) {w : ℕ → ℝ} (hw₀ : w 0 = 1) :
    mfmcCost 0 (fun _ ↦ m) w = m := by simp [hw₀]

/-- Continuous MFMC variance functional at optimal control-variate coefficients:
$\sigma_0^2 \sum_{j=0}^k (\rho_j^2 - \rho_{j+1}^2) / m_j$. -/
@[nolint defsWithUnderscore] def mfmcVarianceReal (k : ℕ) (σ₀ : ℝ) (ρ m : ℕ → ℝ) : ℝ :=
  σ₀ ^ 2 * ∑ j ∈ range (k + 1), (ρ j ^ 2 - ρ (j + 1) ^ 2) / m j

/-- Definitional expansion of `mfmcVarianceReal`. -/
lemma mfmcVarianceReal_def (k : ℕ) (σ₀ : ℝ) (ρ m : ℕ → ℝ) :
    mfmcVarianceReal k σ₀ ρ m =
      σ₀ ^ 2 * ∑ j ∈ range (k + 1), (ρ j ^ 2 - ρ (j + 1) ^ 2) / m j := by
  rfl

/-- Simp evaluation rule for `mfmcVarianceReal`. -/
@[simp, grind =]
lemma mfmcVarianceReal_apply (k : ℕ) (σ₀ : ℝ) (ρ m : ℕ → ℝ) :
    mfmcVarianceReal k σ₀ ρ m =
      σ₀ ^ 2 * ∑ j ∈ range (k + 1), (ρ j ^ 2 - ρ (j + 1) ^ 2) / m j := by
  rfl

/-- Full continuous MFMC variance functional for arbitrary sample sizes $m$ and coefficients
$\alpha$: $\frac{\sigma_0^2}{m_0} + \sum_{j=1}^k (m_{j-1}^{-1} - m_j^{-1})
(\alpha_j^2 \sigma_j^2 - 2 \alpha_j \rho_j \sigma_0 \sigma_j)$. -/
@[nolint defsWithUnderscore] def mfmcVarianceFull (k : ℕ) (σ₀ : ℝ) (σ ρ m α : ℕ → ℝ) : ℝ :=
  σ₀ ^ 2 / m 0 + ∑ j ∈ Icc 1 k, ((m (j - 1))⁻¹ - (m j)⁻¹) *
    (α j ^ 2 * σ j ^ 2 - 2 * α j * ρ j * σ₀ * σ j)

/-- Definitional expansion of `mfmcVarianceFull`. -/
lemma mfmcVarianceFull_def (k : ℕ) (σ₀ : ℝ) (σ ρ m α : ℕ → ℝ) :
    mfmcVarianceFull k σ₀ σ ρ m α = σ₀ ^ 2 / m 0 + ∑ j ∈ Icc 1 k, ((m (j - 1))⁻¹ - (m j)⁻¹) *
      (α j ^ 2 * σ j ^ 2 - 2 * α j * ρ j * σ₀ * σ j) := by rfl

/-- Simp evaluation rule for `mfmcVarianceFull`. -/
@[simp, grind =]
lemma mfmcVarianceFull_apply (k : ℕ) (σ₀ : ℝ) (σ ρ m α : ℕ → ℝ) :
    mfmcVarianceFull k σ₀ σ ρ m α = σ₀ ^ 2 / m 0 + ∑ j ∈ Icc 1 k, ((m (j - 1))⁻¹ - (m j)⁻¹) *
      (α j ^ 2 * σ j ^ 2 - 2 * α j * ρ j * σ₀ * σ j) := by rfl

private lemma telescoping_corr_sum (k : ℕ) (ρ m : ℕ → ℝ) :
    ρ 0 ^ 2 / m 0 - ∑ j ∈ Icc 1 k, ((m (j - 1))⁻¹ - (m j)⁻¹) * ρ j ^ 2 =
      (∑ j ∈ range (k + 1), (ρ j ^ 2 - ρ (j + 1) ^ 2) / m j) + ρ (k + 1) ^ 2 / m k := by
  induction k with
  | zero =>
    simp only [Icc_eq_empty (by omega : ¬ 1 ≤ 0), sum_empty, sub_zero, range_one, sum_singleton,
      zero_add]
    rw [sub_div, sub_add_cancel]
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega : 1 ≤ n + 1), ← sub_sub, ih, sum_range_succ (n := n + 1)]
    simp only [Nat.add_sub_cancel, div_eq_mul_inv]
    ring

/-- Telescoped identity at optimal control-variate coefficients: when $|\rho_0| = 1$ (or
$\sigma_0 = 0$) and $\rho_{k+1} = 0$, `mfmcVarianceFull` at `mfmcOptCoeff` equals
`mfmcVarianceReal`. -/
theorem mfmcVarianceFull_mfmcOptCoeff_eq {k : ℕ} (σ₀ : ℝ) {σ ρ m : ℕ → ℝ}
    (hρ₀ : |ρ 0| = 1 ∨ σ₀ = 0) (hρk : ρ (k + 1) = 0)
    (hdeg : ∀ j ∈ Icc 1 k, σ j = 0 → ρ j * σ₀ = 0) :
    mfmcVarianceFull k σ₀ σ ρ m (mfmcOptCoeff σ₀ σ ρ) = mfmcVarianceReal k σ₀ ρ m := by
  rcases hρ₀ with hρ₀_abs | rfl
  · have hρ₀_sq : ρ 0 ^ 2 = 1 := by
      have h := congrArg (fun x : ℝ ↦ x ^ 2) hρ₀_abs
      rwa [sq_abs, one_pow] at h
    have hquad : ∀ j ∈ Icc 1 k, (mfmcOptCoeff σ₀ σ ρ j) ^ 2 * σ j ^ 2 -
        2 * mfmcOptCoeff σ₀ σ ρ j * ρ j * σ₀ * σ j = -(ρ j ^ 2 * σ₀ ^ 2) := by
      intro j hj
      have hmul : mfmcOptCoeff σ₀ σ ρ j * σ j = ρ j * σ₀ := by
        rw [mfmcOptCoeff_apply]
        by_cases hσ : σ j = 0
        · rw [hσ, mul_zero, hdeg j hj hσ]
        · exact div_mul_cancel₀ _ hσ
      calc (mfmcOptCoeff σ₀ σ ρ j) ^ 2 * σ j ^ 2 - 2 * mfmcOptCoeff σ₀ σ ρ j * ρ j * σ₀ * σ j
          = (mfmcOptCoeff σ₀ σ ρ j * σ j) ^ 2 -
              2 * (mfmcOptCoeff σ₀ σ ρ j * σ j) * (ρ j * σ₀) := by ring
        _ = -(ρ j ^ 2 * σ₀ ^ 2) := by rw [hmul]; ring
    rw [mfmcVarianceFull_apply, mfmcVarianceReal_apply]
    have hsum_eq : ∑ j ∈ Icc 1 k, ((m (j - 1))⁻¹ - (m j)⁻¹) *
        ((mfmcOptCoeff σ₀ σ ρ j) ^ 2 * σ j ^ 2 - 2 * mfmcOptCoeff σ₀ σ ρ j * ρ j * σ₀ * σ j) =
        -(σ₀ ^ 2 * ∑ j ∈ Icc 1 k, ((m (j - 1))⁻¹ - (m j)⁻¹) * ρ j ^ 2) := by
      rw [mul_sum, ← sum_neg_distrib]
      exact sum_congr rfl fun j hj ↦ by rw [hquad j hj]; ring
    rw [hsum_eq]
    have htel := congrArg (fun x ↦ σ₀ ^ 2 * x) (telescoping_corr_sum k ρ m)
    simp only [hρ₀_sq, hρk, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
      add_zero] at htel
    linarith [show σ₀ ^ 2 * (1 / m 0 - ∑ j ∈ Icc 1 k, ((m (j - 1))⁻¹ - (m j)⁻¹) * ρ j ^ 2) =
      σ₀ ^ 2 / m 0 - σ₀ ^ 2 * ∑ j ∈ Icc 1 k, ((m (j - 1))⁻¹ - (m j)⁻¹) * ρ j ^ 2 by ring]
  · simp [mfmcVarianceFull_apply, mfmcVarianceReal_apply]

/-- **Probability-space MFMC variance at optimal control-variate coefficients**: under
pairwise-independent identically distributed inputs in $L^2(\mu)$, choosing
$\alpha_j^* = \rho_j \sigma_0 / \sigma_j$ yields `mfmcVarianceReal`. -/
theorem variance_randomMFMCEstimator_mfmcOptCoeff_eq {Ω X : Type*} [MeasurableSpace Ω]
    [MeasurableSpace X] {μ : Measure Ω} [IsProbabilityMeasure μ] {k : ℕ} {m : ℕ → ℕ}
    {f : ℕ → X → ℝ} {Θ : ℕ → Ω → X}
    (hm0 : 1 ≤ m 0) (hmono : ∀ j ∈ Icc 1 k, m (j - 1) ≤ m j)
    (hf_meas : ∀ j ≤ k, Measurable (f j)) (hf_L2 : ∀ j ≤ k, MemLp (fun ω ↦ f j (Θ 0 ω)) 2 μ)
    (hident : ∀ i < m k, IdentDistrib (Θ i) (Θ 0) μ μ)
    (hindep : ∀ i < m k, ∀ i' < m k, i ≠ i' → IndepFun (Θ i) (Θ i') μ) :
    let σ₀ := Real.sqrt Var[fun ω ↦ f 0 (Θ 0 ω); μ]
    let σ := fun j ↦ Real.sqrt Var[fun ω ↦ f j (Θ 0 ω); μ]
    let ρ := paddedCorr k (fun j ↦ pearsonCorr (fun ω ↦ f 0 (Θ 0 ω)) (fun ω ↦ f j (Θ 0 ω)) μ)
    Var[randomMFMCEstimator k m (mfmcOptCoeff σ₀ σ ρ) f Θ; μ] =
      mfmcVarianceReal k σ₀ ρ (fun j ↦ (m j : ℝ)) := by
  intro σ₀ σ ρ
  rw [variance_randomMFMCEstimator_eq_of_iid (mfmcOptCoeff σ₀ σ ρ) hm0 hmono hf_meas hf_L2
    hident hindep]
  have h_match : Var[fun ω ↦ f 0 (Θ 0 ω); μ] / (m 0 : ℝ) +
      ∑ j ∈ Icc 1 k, ((m (j - 1) : ℝ)⁻¹ - (m j : ℝ)⁻¹) *
        ((mfmcOptCoeff σ₀ σ ρ j) ^ 2 * Var[fun ω ↦ f j (Θ 0 ω); μ] -
          2 * mfmcOptCoeff σ₀ σ ρ j * pearsonCorr (fun ω ↦ f 0 (Θ 0 ω)) (fun ω ↦ f j (Θ 0 ω)) μ *
            Real.sqrt Var[fun ω ↦ f 0 (Θ 0 ω); μ] * Real.sqrt Var[fun ω ↦ f j (Θ 0 ω); μ]) =
      mfmcVarianceFull k σ₀ σ ρ (fun j ↦ (m j : ℝ)) (mfmcOptCoeff σ₀ σ ρ) := by
    rw [mfmcVarianceFull_apply]; congr 1
    · simp only [σ₀, Real.sq_sqrt (variance_nonneg _ μ)]
    · refine sum_congr rfl fun j hj ↦ ?_
      have hρj : ρ j = pearsonCorr (fun ω ↦ f 0 (Θ 0 ω)) (fun ω ↦ f j (Θ 0 ω)) μ :=
        paddedCorr_of_mem_Icc hj _
      simp only [σ, σ₀, Real.sq_sqrt (variance_nonneg _ μ)]; rw [hρj]
  rw [h_match]
  refine mfmcVarianceFull_mfmcOptCoeff_eq σ₀ (Or.inl (by simp [ρ])) (by simp [ρ]) fun j hj hσj ↦ ?_
  have hρj : ρ j = pearsonCorr (fun ω ↦ f 0 (Θ 0 ω)) (fun ω ↦ f j (Θ 0 ω)) μ :=
    paddedCorr_of_mem_Icc hj _
  rw [hρj, pearsonCorr_def]
  change (cov[fun ω ↦ f 0 (Θ 0 ω), fun ω ↦ f j (Θ 0 ω); μ] / (σ₀ * σ j)) * σ₀ = 0
  rw [hσj, mul_zero, div_zero, zero_mul]

/-- **Probability-space MFMC Mean Squared Error at optimal control-variate coefficients**. -/
theorem meanSquaredError_randomMFMCEstimator_mfmcOptCoeff_eq {Ω X : Type*} [MeasurableSpace Ω]
    [MeasurableSpace X] {μ : Measure Ω} [IsProbabilityMeasure μ] {k : ℕ} {m : ℕ → ℕ}
    {f : ℕ → X → ℝ} {Θ : ℕ → Ω → X}
    (hm0 : 1 ≤ m 0) (hmono : ∀ j ∈ Icc 1 k, m (j - 1) ≤ m j)
    (hf_meas : ∀ j ≤ k, Measurable (f j)) (hf_L2 : ∀ j ≤ k, MemLp (fun ω ↦ f j (Θ 0 ω)) 2 μ)
    (hident : ∀ i < m k, IdentDistrib (Θ i) (Θ 0) μ μ)
    (hindep : ∀ i < m k, ∀ i' < m k, i ≠ i' → IndepFun (Θ i) (Θ i') μ) :
    let σ₀ := Real.sqrt Var[fun ω ↦ f 0 (Θ 0 ω); μ]
    let σ := fun j ↦ Real.sqrt Var[fun ω ↦ f j (Θ 0 ω); μ]
    let ρ := paddedCorr k (fun j ↦ pearsonCorr (fun ω ↦ f 0 (Θ 0 ω)) (fun ω ↦ f j (Θ 0 ω)) μ)
    meanSquaredError (randomMFMCEstimator k m (mfmcOptCoeff σ₀ σ ρ) f Θ)
        (∫ ω, f 0 (Θ 0 ω) ∂μ) μ =
      mfmcVarianceReal k σ₀ ρ (fun j ↦ (m j : ℝ)) := by
  intro σ₀ σ ρ
  rw [meanSquaredError_randomMFMCEstimator_eq_of_iid (mfmcOptCoeff σ₀ σ ρ) hm0 hmono hf_meas
      hf_L2 hident hindep,
    ← variance_randomMFMCEstimator_eq_of_iid (mfmcOptCoeff σ₀ σ ρ) hm0 hmono hf_meas hf_L2
      hident hindep]
  exact variance_randomMFMCEstimator_mfmcOptCoeff_eq hm0 hmono hf_meas hf_L2 hident hindep

/-- Lower bound over arbitrary control-variate weights $\alpha$: whenever $|\rho_0| = 1$ (or
$\sigma_0 = 0$), $\rho_{k+1} = 0$, $m_j > 0$, and $m_{j-1} \le m_j$ ($1 \le j \le k$),
`mfmcVarianceReal k σ₀ ρ m ≤ mfmcVarianceFull k σ₀ σ ρ m α`. -/
theorem mfmcVarianceReal_le_mfmcVarianceFull {k : ℕ} (σ₀ : ℝ) (σ : ℕ → ℝ) {ρ m : ℕ → ℝ}
    (α : ℕ → ℝ) (hρ₀ : |ρ 0| = 1 ∨ σ₀ = 0) (hρk : ρ (k + 1) = 0)
    (hm_pos : ∀ j ≤ k, 0 < m j) (hmono : ∀ j ∈ Icc 1 k, m (j - 1) ≤ m j) :
    mfmcVarianceReal k σ₀ ρ m ≤ mfmcVarianceFull k σ₀ σ ρ m α := by
  rcases hρ₀ with hρ₀_abs | rfl
  · rw [← mfmcVarianceFull_mfmcOptCoeff_eq σ₀ (Or.inl hρ₀_abs) hρk (σ := fun _ ↦ 1) (by simp),
      mfmcVarianceFull_apply, mfmcVarianceFull_apply]
    refine add_le_add le_rfl (sum_le_sum fun j hj ↦ ?_)
    have hj_bounds := mem_Icc.mp hj
    have hinv : 0 ≤ (m (j - 1))⁻¹ - (m j)⁻¹ :=
      sub_nonneg.mpr (inv_anti₀ (hm_pos (j - 1) (by omega)) (hmono j hj))
    refine mul_le_mul_of_nonneg_left ?_ hinv
    have h1 : (mfmcOptCoeff σ₀ (fun _ ↦ 1) ρ j) ^ 2 * (1 : ℝ) ^ 2 -
        2 * mfmcOptCoeff σ₀ (fun _ ↦ 1) ρ j * ρ j * σ₀ * 1 = -(ρ j ^ 2 * σ₀ ^ 2) := by
      rw [mfmcOptCoeff_apply]; ring
    rw [h1]; exact neg_corr_sq_mul_le_quad σ₀ (σ j) (ρ j) (α j)
  · simp only [mfmcVarianceReal_apply, mfmcVarianceFull_apply, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, zero_mul, zero_div, zero_add, mul_zero, sub_zero]
    refine sum_nonneg fun j hj ↦ ?_
    have hj_b := mem_Icc.mp hj
    exact mul_nonneg (sub_nonneg.mpr (inv_anti₀ (hm_pos (j - 1) (by omega)) (hmono j hj)))
      (mul_nonneg (sq_nonneg _) (sq_nonneg _))

/-- **MFMC cost--correlation hierarchy ordering**: normalized high-fidelity cost $w_0 = 1$,
positive low-fidelity costs $w_j > 0$ ($1 \le j \le k$), strictly decreasing nonzero correlations
$1 = |\rho_0| > |\rho_1| > \dots > |\rho_k| > 0$ with $\rho_\ell = 0$ for $\ell \ge k + 1$, and
$(\rho_{j-1}^2 - \rho_j^2) / (\rho_j^2 - \rho_{j+1}^2) < w_{j-1} / w_j$ ($1 \le j \le k$). -/
@[nolint defsWithUnderscore] def MFMCHierarchyOrdered (k : ℕ) (w ρ : ℕ → ℝ) : Prop :=
  w 0 = 1 ∧ (∀ j ∈ Icc 1 k, 0 < w j) ∧ |ρ 0| = 1 ∧
  (∀ j ∈ Icc 1 k, 0 < |ρ j| ∧ |ρ j| < |ρ (j - 1)|) ∧ (∀ ℓ, k + 1 ≤ ℓ → ρ ℓ = 0) ∧
  (∀ j ∈ Icc 1 k, (ρ (j - 1) ^ 2 - ρ j ^ 2) / (ρ j ^ 2 - ρ (j + 1) ^ 2) < w (j - 1) / w j)

/-- Definitional iff characterization of `MFMCHierarchyOrdered`. -/
lemma mfmcHierarchyOrdered_def (k : ℕ) (w ρ : ℕ → ℝ) :
    MFMCHierarchyOrdered k w ρ ↔
      w 0 = 1 ∧ (∀ j ∈ Icc 1 k, 0 < w j) ∧ |ρ 0| = 1 ∧
      (∀ j ∈ Icc 1 k, 0 < |ρ j| ∧ |ρ j| < |ρ (j - 1)|) ∧ (∀ ℓ, k + 1 ≤ ℓ → ρ ℓ = 0) ∧
      (∀ j ∈ Icc 1 k, (ρ (j - 1) ^ 2 - ρ j ^ 2) / (ρ j ^ 2 - ρ (j + 1) ^ 2) < w (j - 1) / w j) :=
  Iff.rfl

/-- Under `MFMCHierarchyOrdered k w ρ`, every model $0 \le j \le k$ has $w_j > 0$. -/
lemma MFMCHierarchyOrdered.cost_pos {k : ℕ} {w ρ : ℕ → ℝ}
    (h : MFMCHierarchyOrdered k w ρ) {j : ℕ} (hj : j ≤ k) : 0 < w j := by
  rcases eq_or_ne j 0 with rfl | hj0
  · rw [h.1]; exact zero_lt_one
  · exact h.2.1 j (mem_Icc.mpr ⟨by omega, hj⟩)

/-- Under `MFMCHierarchyOrdered k w ρ`, $\rho_j^2 - \rho_{j+1}^2 > 0$ for all $0 \le j \le k$. -/
lemma MFMCHierarchyOrdered.corr_sq_diff_pos {k : ℕ} {w ρ : ℕ → ℝ}
    (h : MFMCHierarchyOrdered k w ρ) {j : ℕ} (hj : j ≤ k) : 0 < ρ j ^ 2 - ρ (j + 1) ^ 2 := by
  rcases lt_or_eq_of_le hj with hlt | rfl
  · have hj1 : j + 1 ∈ Icc 1 k := mem_Icc.mpr ⟨by omega, hlt⟩
    have hanti : |ρ (j + 1)| < |ρ j| := by simpa using (h.2.2.2.1 (j + 1) hj1).2
    have hmul := mul_self_lt_mul_self (abs_nonneg _) hanti
    have ha : |ρ (j + 1)| * |ρ (j + 1)| = ρ (j + 1) ^ 2 := by rw [← sq, sq_abs]
    have hb : |ρ j| * |ρ j| = ρ j ^ 2 := by rw [← sq, sq_abs]
    linarith
  · rw [h.2.2.2.2.1 (j + 1) le_rfl]
    rcases eq_or_ne j 0 with rfl | hj0
    · have h0 : ρ 0 ^ 2 = 1 := by
        have hsq := congrArg (fun x : ℝ ↦ x ^ 2) h.2.2.1; rwa [sq_abs, one_pow] at hsq
      linarith
    · have hpos : 0 < |ρ j| := (h.2.2.2.1 j (mem_Icc.mpr ⟨by omega, le_rfl⟩)).1
      have hsq : 0 < ρ j ^ 2 := by rw [← sq_abs]; exact pow_pos hpos 2
      linarith

/-- Closed-form continuous optimal sample allocation $m_j^*$ for budget $p$. -/
@[nolint defsWithUnderscore] def mfmcOptSampleReal (k : ℕ) (p : ℝ) (w ρ : ℕ → ℝ) (j : ℕ) : ℝ :=
  (p / ∑ i ∈ range (k + 1), Real.sqrt (w i * (ρ i ^ 2 - ρ (i + 1) ^ 2))) *
    Real.sqrt ((ρ j ^ 2 - ρ (j + 1) ^ 2) / w j)

/-- Definitional expansion of `mfmcOptSampleReal`. -/
lemma mfmcOptSampleReal_def (k : ℕ) (p : ℝ) (w ρ : ℕ → ℝ) (j : ℕ) :
    mfmcOptSampleReal k p w ρ j =
      (p / ∑ i ∈ range (k + 1), Real.sqrt (w i * (ρ i ^ 2 - ρ (i + 1) ^ 2))) *
        Real.sqrt ((ρ j ^ 2 - ρ (j + 1) ^ 2) / w j) := by rfl

/-- Simp evaluation rule for `mfmcOptSampleReal`. -/
@[simp, grind =]
lemma mfmcOptSampleReal_apply (k : ℕ) (p : ℝ) (w ρ : ℕ → ℝ) (j : ℕ) :
    mfmcOptSampleReal k p w ρ j =
      (p / ∑ i ∈ range (k + 1), Real.sqrt (w i * (ρ i ^ 2 - ρ (i + 1) ^ 2))) *
        Real.sqrt ((ρ j ^ 2 - ρ (j + 1) ^ 2) / w j) := by rfl

/-- Closed-form minimum MFMC Mean Squared Error under budget $p$:
$\frac{\sigma_0^2}{p} \left(\sum_{j=0}^k \sqrt{w_j (\rho_j^2 - \rho_{j+1}^2)}\right)^2$. -/
@[nolint defsWithUnderscore] def mfmcOptimalMSE (k : ℕ) (σ₀ p : ℝ) (w ρ : ℕ → ℝ) : ℝ :=
  (σ₀ ^ 2 / p) * (∑ j ∈ range (k + 1), Real.sqrt (w j * (ρ j ^ 2 - ρ (j + 1) ^ 2))) ^ 2

/-- Definitional expansion of `mfmcOptimalMSE`. -/
lemma mfmcOptimalMSE_def (k : ℕ) (σ₀ p : ℝ) (w ρ : ℕ → ℝ) :
    mfmcOptimalMSE k σ₀ p w ρ =
      (σ₀ ^ 2 / p) * (∑ j ∈ range (k + 1), Real.sqrt (w j * (ρ j ^ 2 - ρ (j + 1) ^ 2))) ^ 2 := by
  rfl

/-- Simp evaluation rule for `mfmcOptimalMSE`. -/
@[simp, grind =]
lemma mfmcOptimalMSE_apply (k : ℕ) (σ₀ p : ℝ) (w ρ : ℕ → ℝ) :
    mfmcOptimalMSE k σ₀ p w ρ =
      (σ₀ ^ 2 / p) * (∑ j ∈ range (k + 1), Real.sqrt (w j * (ρ j ^ 2 - ρ (j + 1) ^ 2))) ^ 2 := by
  rfl

/-- At $k = 0$ with $w_0 = 1$, $|\rho_0| = 1$, and $\rho_1 = 0$, `mfmcOptimalMSE` equals
$\sigma_0^2 / p$. -/
lemma mfmcOptimalMSE_zero (σ₀ p : ℝ) {w ρ : ℕ → ℝ} (hw₀ : w 0 = 1) (hρ₀ : |ρ 0| = 1)
    (hρ₁ : ρ 1 = 0) : mfmcOptimalMSE 0 σ₀ p w ρ = σ₀ ^ 2 / p := by
  have hsq : ρ 0 ^ 2 = 1 := by
    have h := congrArg (fun x : ℝ ↦ x ^ 2) hρ₀; rwa [sq_abs, one_pow] at h
  simp [hw₀, hsq, hρ₁]

private lemma sum_sqrt_hierarchy_pos {k : ℕ} {w ρ : ℕ → ℝ} (h : MFMCHierarchyOrdered k w ρ) :
    0 < ∑ i ∈ range (k + 1), Real.sqrt (w i * (ρ i ^ 2 - ρ (i + 1) ^ 2)) := by
  refine sum_pos (fun i hi ↦ ?_) (nonempty_range_iff.mpr (by omega))
  have hik : i ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hi)
  exact Real.sqrt_pos.mpr (mul_pos (h.cost_pos hik) (h.corr_sq_diff_pos hik))

/-- **Strict positivity of optimal sample allocations**: under `MFMCHierarchyOrdered k w ρ` and
$p > 0$, $0 < m_j^*$ for every $0 \le j \le k$. -/
theorem mfmcOptSampleReal_pos {k : ℕ} {p : ℝ} {w ρ : ℕ → ℝ}
    (h : MFMCHierarchyOrdered k w ρ) (hp : 0 < p) {j : ℕ} (hj : j ≤ k) :
    0 < mfmcOptSampleReal k p w ρ j := by
  rw [mfmcOptSampleReal_apply]
  exact mul_pos (div_pos hp (sum_sqrt_hierarchy_pos h))
    (Real.sqrt_pos.mpr (div_pos (h.corr_sq_diff_pos hj) (h.cost_pos hj)))

/-- **Strict monotonicity of optimal MFMC sample allocations**: under `MFMCHierarchyOrdered k w ρ`
and $p > 0$, $m_{j-1}^* < m_j^*$ for all $1 \le j \le k$. -/
theorem mfmcOptSampleReal_strictMono {k : ℕ} {p : ℝ} {w ρ : ℕ → ℝ}
    (h : MFMCHierarchyOrdered k w ρ) (hp : 0 < p) {j : ℕ} (hj : j ∈ Icc 1 k) :
    mfmcOptSampleReal k p w ρ (j - 1) < mfmcOptSampleReal k p w ρ j := by
  have hj_b := mem_Icc.mp hj; have hj_prev : j - 1 ≤ k := by omega
  rw [mfmcOptSampleReal_apply, mfmcOptSampleReal_apply]
  refine mul_lt_mul_of_pos_left ?_ (div_pos hp (sum_sqrt_hierarchy_pos h))
  have hd₁ : 0 < ρ (j - 1) ^ 2 - ρ j ^ 2 := by
    simpa [show j - 1 + 1 = j by omega] using h.corr_sq_diff_pos hj_prev
  have hd₂ : 0 < ρ j ^ 2 - ρ (j + 1) ^ 2 := h.corr_sq_diff_pos hj_b.2
  have hw₁ : 0 < w (j - 1) := h.cost_pos hj_prev; have hw₂ : 0 < w j := h.cost_pos hj_b.2
  have hrat := (div_lt_div_iff₀ hd₂ hw₂).mp (h.2.2.2.2.2 j hj)
  have hdiv : (ρ (j - 1) ^ 2 - ρ j ^ 2) / w (j - 1) < (ρ j ^ 2 - ρ (j + 1) ^ 2) / w j :=
    (div_lt_div_iff₀ hw₁ hw₂).mpr (by linarith)
  rw [show j - 1 + 1 = j by omega]
  exact Real.sqrt_lt_sqrt (div_nonneg hd₁.le hw₁.le) hdiv

/-- **Monotonicity $0 \le m_0^* \le m_1^* \le \dots \le m_k^*$** of optimal MFMC sample counts on
$\{0, \dots, k\}$ as a consequence of `MFMCHierarchyOrdered`. -/
theorem mfmcOptSampleReal_monotoneOn {k : ℕ} {p : ℝ} {w ρ : ℕ → ℝ}
    (h : MFMCHierarchyOrdered k w ρ) (hp : 0 < p) {a b : ℕ} (hab : a ≤ b) (hbk : b ≤ k) :
    0 ≤ mfmcOptSampleReal k p w ρ a ∧
      mfmcOptSampleReal k p w ρ a ≤ mfmcOptSampleReal k p w ρ b := by
  refine ⟨(mfmcOptSampleReal_pos h hp (hab.trans hbk)).le, ?_⟩
  induction b with
  | zero =>
    have ha0 : a = 0 := by omega
    rw [ha0]
  | succ n ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · exact (ih (by omega) (by omega)).trans
        (mfmcOptSampleReal_strictMono h hp (mem_Icc.mpr ⟨by omega, hbk⟩)).le

/-- **Exact budget attainment**: under `MFMCHierarchyOrdered k w ρ`, the total computational cost
of `mfmcOptSampleReal k p w ρ` equals $p$. -/
theorem mfmcCost_mfmcOptSampleReal_eq {k : ℕ} (p : ℝ) {w ρ : ℕ → ℝ}
    (h : MFMCHierarchyOrdered k w ρ) : mfmcCost k (mfmcOptSampleReal k p w ρ) w = p := by
  have hS : ∑ i ∈ range (k + 1), Real.sqrt (w i * (ρ i ^ 2 - ρ (i + 1) ^ 2)) ≠ 0 :=
    (sum_sqrt_hierarchy_pos h).ne'
  rw [mfmcCost_apply]
  have hterm : ∀ j ∈ range (k + 1), mfmcOptSampleReal k p w ρ j * w j =
      (p / ∑ i ∈ range (k + 1), Real.sqrt (w i * (ρ i ^ 2 - ρ (i + 1) ^ 2))) *
        Real.sqrt (w j * (ρ j ^ 2 - ρ (j + 1) ^ 2)) := by
    intro j hj
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hj)
    have hwj : 0 < w j := h.cost_pos hjk
    have hdj : 0 < ρ j ^ 2 - ρ (j + 1) ^ 2 := h.corr_sq_diff_pos hjk
    rw [mfmcOptSampleReal_apply, mul_assoc]; congr 1
    calc Real.sqrt ((ρ j ^ 2 - ρ (j + 1) ^ 2) / w j) * w j
        = Real.sqrt ((ρ j ^ 2 - ρ (j + 1) ^ 2) / w j) * Real.sqrt (w j ^ 2) := by
          rw [Real.sqrt_sq hwj.le]
      _ = Real.sqrt (w j * (ρ j ^ 2 - ρ (j + 1) ^ 2)) := by
          rw [← Real.sqrt_mul (div_nonneg hdj.le hwj.le)]; congr 1; field_simp [hwj.ne']
  rw [sum_congr rfl hterm, ← mul_sum, div_mul_cancel₀ p hS]

/-- **Exact variance attainment**: under `MFMCHierarchyOrdered k w ρ` and $p > 0$, evaluating
`mfmcVarianceReal` at `mfmcOptSampleReal` yields `mfmcOptimalMSE`. -/
theorem mfmcVarianceReal_mfmcOptSampleReal_eq {k : ℕ} (σ₀ : ℝ) {p : ℝ} {w ρ : ℕ → ℝ}
    (h : MFMCHierarchyOrdered k w ρ) (hp : 0 < p) :
    mfmcVarianceReal k σ₀ ρ (mfmcOptSampleReal k p w ρ) = mfmcOptimalMSE k σ₀ p w ρ := by
  set S := ∑ i ∈ range (k + 1), Real.sqrt (w i * (ρ i ^ 2 - ρ (i + 1) ^ 2))
  have hS_pos : 0 < S := sum_sqrt_hierarchy_pos h
  rw [mfmcVarianceReal_apply, mfmcOptimalMSE_apply]
  have hterm : ∀ j ∈ range (k + 1), (ρ j ^ 2 - ρ (j + 1) ^ 2) / mfmcOptSampleReal k p w ρ j =
      (S / p) * Real.sqrt (w j * (ρ j ^ 2 - ρ (j + 1) ^ 2)) := by
    intro j hj
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hj)
    have hwj : 0 < w j := h.cost_pos hjk
    have hdj : 0 < ρ j ^ 2 - ρ (j + 1) ^ 2 := h.corr_sq_diff_pos hjk
    rw [div_eq_iff (mfmcOptSampleReal_pos h hp hjk).ne', mfmcOptSampleReal_apply]
    have hprod : Real.sqrt (w j * (ρ j ^ 2 - ρ (j + 1) ^ 2)) *
        Real.sqrt ((ρ j ^ 2 - ρ (j + 1) ^ 2) / w j) = ρ j ^ 2 - ρ (j + 1) ^ 2 := by
      rw [← Real.sqrt_mul (mul_nonneg hwj.le hdj.le)]
      have heq : w j * (ρ j ^ 2 - ρ (j + 1) ^ 2) * ((ρ j ^ 2 - ρ (j + 1) ^ 2) / w j) =
          (ρ j ^ 2 - ρ (j + 1) ^ 2) ^ 2 := by field_simp [hwj.ne']
      rw [heq, Real.sqrt_sq hdj.le]
    calc ρ j ^ 2 - ρ (j + 1) ^ 2
        = Real.sqrt (w j * (ρ j ^ 2 - ρ (j + 1) ^ 2)) *
            Real.sqrt ((ρ j ^ 2 - ρ (j + 1) ^ 2) / w j) := hprod.symm
      _ = S / p * Real.sqrt (w j * (ρ j ^ 2 - ρ (j + 1) ^ 2)) *
            (p / S * Real.sqrt ((ρ j ^ 2 - ρ (j + 1) ^ 2) / w j)) := by
          field_simp [hp.ne', hS_pos.ne']
  rw [sum_congr rfl hterm, ← mul_sum]
  change σ₀ ^ 2 * (S / p * S) = σ₀ ^ 2 / p * S ^ 2; ring

/-- **Global Cauchy--Schwarz optimality of `mfmcOptimalMSE` over sample allocations**: for any
positive sample sizes $m_j > 0$ ($0 \le j \le k$) with total cost $\sum_{j=0}^k m_j w_j \le p$
($p > 0$), `mfmcOptimalMSE k σ₀ p w ρ ≤ mfmcVarianceReal k σ₀ ρ m`. -/
theorem mfmcOptimalMSE_le_mfmcVarianceReal {k : ℕ} (σ₀ : ℝ) {p : ℝ} {w ρ m : ℕ → ℝ}
    (hp : 0 < p) (hw : ∀ j ≤ k, 0 ≤ w j) (hρ : ∀ j ≤ k, ρ (j + 1) ^ 2 ≤ ρ j ^ 2)
    (hm : ∀ j ≤ k, 0 < m j) (hcost : mfmcCost k m w ≤ p) :
    mfmcOptimalMSE k σ₀ p w ρ ≤ mfmcVarianceReal k σ₀ ρ m := by
  rw [mfmcOptimalMSE_apply, mfmcVarianceReal_apply]
  have hcs := sum_mul_sq_le_sq_mul_sq (range (k + 1)) (fun j ↦ Real.sqrt (m j * w j))
    (fun j ↦ Real.sqrt ((ρ j ^ 2 - ρ (j + 1) ^ 2) / m j))
  have hlhs : ∑ j ∈ range (k + 1), Real.sqrt (m j * w j) *
      Real.sqrt ((ρ j ^ 2 - ρ (j + 1) ^ 2) / m j) =
      ∑ j ∈ range (k + 1), Real.sqrt (w j * (ρ j ^ 2 - ρ (j + 1) ^ 2)) := by
    refine sum_congr rfl fun j hj ↦ ?_
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hj); have hmj : 0 < m j := hm j hjk
    rw [← Real.sqrt_mul (mul_nonneg hmj.le (hw j hjk))]; congr 1; field_simp [hmj.ne']
  have hrhs1 : ∑ j ∈ range (k + 1), Real.sqrt (m j * w j) ^ 2 = mfmcCost k m w := by
    rw [mfmcCost_apply]; refine sum_congr rfl fun j hj ↦ ?_
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hj)
    exact Real.sq_sqrt (mul_nonneg (hm j hjk).le (hw j hjk))
  have hrhs2 : ∑ j ∈ range (k + 1), Real.sqrt ((ρ j ^ 2 - ρ (j + 1) ^ 2) / m j) ^ 2 =
      ∑ j ∈ range (k + 1), (ρ j ^ 2 - ρ (j + 1) ^ 2) / m j := by
    refine sum_congr rfl fun j hj ↦ ?_
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hj)
    exact Real.sq_sqrt (div_nonneg (sub_nonneg.mpr (hρ j hjk)) (hm j hjk).le)
  rw [hlhs, hrhs1, hrhs2] at hcs
  have hV_nonneg : 0 ≤ ∑ j ∈ range (k + 1), (ρ j ^ 2 - ρ (j + 1) ^ 2) / m j := sum_nonneg fun j hj ↦
    div_nonneg (sub_nonneg.mpr (hρ j (Nat.lt_succ_iff.mp (mem_range.mp hj))))
      (hm j (Nat.lt_succ_iff.mp (mem_range.mp hj))).le
  have hdiv : (∑ j ∈ range (k + 1), Real.sqrt (w j * (ρ j ^ 2 - ρ (j + 1) ^ 2))) ^ 2 / p ≤
      ∑ j ∈ range (k + 1), (ρ j ^ 2 - ρ (j + 1) ^ 2) / m j :=
    (div_le_iff₀ hp).mpr (by linarith [hcs.trans (mul_le_mul_of_nonneg_right hcost hV_nonneg)])
  have hmul := mul_le_mul_of_nonneg_left hdiv (sq_nonneg σ₀)
  linarith [show σ₀ ^ 2 *
      ((∑ j ∈ range (k + 1), Real.sqrt (w j * (ρ j ^ 2 - ρ (j + 1) ^ 2))) ^ 2 / p) =
      (σ₀ ^ 2 / p) * (∑ j ∈ range (k + 1), Real.sqrt (w j * (ρ j ^ 2 - ρ (j + 1) ^ 2))) ^ 2 by
    ring]

/-- **Joint global optimality over sample allocations $m$ and control-variate coefficients
$\alpha$**: for any monotone positive sample allocation $0 < m_0 \le m_1 \le \dots \le m_k$ with
`mfmcCost k m w ≤ p` ($p > 0$) and any coefficients $\alpha : \mathbb{N} \to \mathbb{R}$,
`mfmcOptimalMSE k σ₀ p w ρ ≤ mfmcVarianceFull k σ₀ σ ρ m α`. -/
theorem mfmcOptimalMSE_le_mfmcVarianceFull {k : ℕ} (σ₀ : ℝ) (σ : ℕ → ℝ) {p : ℝ}
    {w ρ m : ℕ → ℝ} (α : ℕ → ℝ)
    (hp : 0 < p) (hρ₀ : |ρ 0| = 1 ∨ σ₀ = 0) (hρk : ρ (k + 1) = 0)
    (hw : ∀ j ≤ k, 0 ≤ w j) (hρ_mono : ∀ j ≤ k, ρ (j + 1) ^ 2 ≤ ρ j ^ 2)
    (hm_pos : ∀ j ≤ k, 0 < m j) (hmono : ∀ j ∈ Icc 1 k, m (j - 1) ≤ m j)
    (hcost : mfmcCost k m w ≤ p) :
    mfmcOptimalMSE k σ₀ p w ρ ≤ mfmcVarianceFull k σ₀ σ ρ m α :=
  (mfmcOptimalMSE_le_mfmcVarianceReal σ₀ hp hw hρ_mono hm_pos hcost).trans
    (mfmcVarianceReal_le_mfmcVarianceFull σ₀ σ α hρ₀ hρk hm_pos hmono)

/-- **End-to-end probability-space MSE optimality bound**: on any probability space $(\Omega, \mu)$
with pairwise-independent identically distributed input draws $\Theta_i$, any integer sample
allocation $1 \le M_0 \le M_1 \le \dots \le M_k$ of total cost $\sum_{j=0}^k M_j w_j \le p$
($p > 0$) and any control-variate weights $\alpha : \mathbb{N} \to \mathbb{R}$ satisfy
`mfmcOptimalMSE k σ₀ p w ρ ≤ meanSquaredError (randomMFMCEstimator k M α f Θ) μ₀ μ`. -/
theorem mfmcOptimalMSE_le_meanSquaredError_randomMFMCEstimator {Ω X : Type*}
    [MeasurableSpace Ω] [MeasurableSpace X] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {k : ℕ} {M : ℕ → ℕ} (α : ℕ → ℝ) {f : ℕ → X → ℝ} {Θ : ℕ → Ω → X}
    {p : ℝ} {w : ℕ → ℝ}
    (hp : 0 < p) (hw : ∀ j ≤ k, 0 ≤ w j)
    (hM0 : 1 ≤ M 0) (hmono : ∀ j ∈ Icc 1 k, M (j - 1) ≤ M j)
    (hcost : mfmcCost k (fun j ↦ (M j : ℝ)) w ≤ p)
    (hf_meas : ∀ j ≤ k, Measurable (f j)) (hf_L2 : ∀ j ≤ k, MemLp (fun ω ↦ f j (Θ 0 ω)) 2 μ)
    (hident : ∀ i < M k, IdentDistrib (Θ i) (Θ 0) μ μ)
    (hindep : ∀ i < M k, ∀ i' < M k, i ≠ i' → IndepFun (Θ i) (Θ i') μ)
    (hρ_mono : ∀ j ≤ k,
      let ρ := paddedCorr k (fun ℓ ↦ pearsonCorr (fun ω ↦ f 0 (Θ 0 ω)) (fun ω ↦ f ℓ (Θ 0 ω)) μ)
      ρ (j + 1) ^ 2 ≤ ρ j ^ 2) :
    let σ₀ := Real.sqrt Var[fun ω ↦ f 0 (Θ 0 ω); μ]
    let ρ := paddedCorr k (fun ℓ ↦ pearsonCorr (fun ω ↦ f 0 (Θ 0 ω)) (fun ω ↦ f ℓ (Θ 0 ω)) μ)
    mfmcOptimalMSE k σ₀ p w ρ ≤
      meanSquaredError (randomMFMCEstimator k M α f Θ) (∫ ω, f 0 (Θ 0 ω) ∂μ) μ := by
  intro σ₀ ρ
  have hM_pos_nat : ∀ j ≤ k, 1 ≤ M j := pos_of_mono_sampleCounts hM0 hmono
  have hM_pos : ∀ j ≤ k, 0 < (M j : ℝ) :=
    fun j hj ↦ Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (hM_pos_nat j hj))
  have hM_mono_real : ∀ j ∈ Icc 1 k, (M (j - 1) : ℝ) ≤ (M j : ℝ) :=
    fun j hj ↦ Nat.cast_le.mpr (hmono j hj)
  let σ : ℕ → ℝ := fun j ↦ Real.sqrt Var[fun ω ↦ f j (Θ 0 ω); μ]
  rw [meanSquaredError_randomMFMCEstimator_eq_of_iid α hM0 hmono hf_meas hf_L2 hident hindep]
  have h_eq : Var[fun ω ↦ f 0 (Θ 0 ω); μ] / (M 0 : ℝ) +
      ∑ j ∈ Icc 1 k, ((M (j - 1) : ℝ)⁻¹ - (M j : ℝ)⁻¹) *
        (α j ^ 2 * Var[fun ω ↦ f j (Θ 0 ω); μ] -
          2 * α j * pearsonCorr (fun ω ↦ f 0 (Θ 0 ω)) (fun ω ↦ f j (Θ 0 ω)) μ *
            Real.sqrt Var[fun ω ↦ f 0 (Θ 0 ω); μ] * Real.sqrt Var[fun ω ↦ f j (Θ 0 ω); μ]) =
      mfmcVarianceFull k σ₀ σ ρ (fun j ↦ (M j : ℝ)) α := by
    rw [mfmcVarianceFull_apply]; congr 1
    · simp only [σ₀, Real.sq_sqrt (variance_nonneg _ μ)]
    · refine sum_congr rfl fun j hj ↦ ?_
      have hρj : ρ j = pearsonCorr (fun ω ↦ f 0 (Θ 0 ω)) (fun ω ↦ f j (Θ 0 ω)) μ :=
        paddedCorr_of_mem_Icc hj _
      simp only [σ, σ₀, Real.sq_sqrt (variance_nonneg _ μ)]; rw [hρj]
  rw [h_eq]
  exact mfmcOptimalMSE_le_mfmcVarianceFull σ₀ σ α hp (Or.inl (by simp [ρ])) (by simp [ρ])
    hw hρ_mono hM_pos hM_mono_real hcost

end OptimalAllocation

/-! ### 4. Context-Aware Multi-Model and Bi-Fidelity MSE and Algebraic Rate Bound -/

section ContextAwareMSE

/-- Context-aware multi-fidelity Monte Carlo (CA-MFMC) MSE functional with $k$ trained low-fidelity
models using $n_1, \dots, n_k$ high-fidelity training evaluations out of total budget $p$. -/
@[nolint defsWithUnderscore] def caMFMCMSE (k : ℕ) (σ₀ p : ℝ) (n : ℕ → ℝ) (w ρ : ℕ → ℝ → ℝ) : ℝ :=
  (σ₀ ^ 2 / (p - ∑ i ∈ Icc 1 k, n i)) *
    (∑ j ∈ range (k + 1),
      Real.sqrt (w j (n j) * (ρ j (n j) ^ 2 - ρ (j + 1) (n (j + 1)) ^ 2))) ^ 2

/-- Definitional expansion of `caMFMCMSE`. -/
lemma caMFMCMSE_def (k : ℕ) (σ₀ p : ℝ) (n : ℕ → ℝ) (w ρ : ℕ → ℝ → ℝ) :
    caMFMCMSE k σ₀ p n w ρ = (σ₀ ^ 2 / (p - ∑ i ∈ Icc 1 k, n i)) *
      (∑ j ∈ range (k + 1),
        Real.sqrt (w j (n j) * (ρ j (n j) ^ 2 - ρ (j + 1) (n (j + 1)) ^ 2))) ^ 2 := by rfl

/-- Simp evaluation rule for `caMFMCMSE`. -/
@[simp, grind =]
lemma caMFMCMSE_apply (k : ℕ) (σ₀ p : ℝ) (n : ℕ → ℝ) (w ρ : ℕ → ℝ → ℝ) :
    caMFMCMSE k σ₀ p n w ρ = (σ₀ ^ 2 / (p - ∑ i ∈ Icc 1 k, n i)) *
      (∑ j ∈ range (k + 1),
        Real.sqrt (w j (n j) * (ρ j (n j) ^ 2 - ρ (j + 1) (n (j + 1)) ^ 2))) ^ 2 := by rfl

/-- Bridge expressing `caMFMCMSE` as `mfmcOptimalMSE` under remaining sampling budget
$p - \sum_{i=1}^k n_i$. -/
theorem caMFMCMSE_eq_mfmcOptimalMSE (k : ℕ) (σ₀ p : ℝ) (n : ℕ → ℝ) (w ρ : ℕ → ℝ → ℝ) :
    caMFMCMSE k σ₀ p n w ρ =
      mfmcOptimalMSE k σ₀ (p - ∑ i ∈ Icc 1 k, n i)
        (fun j ↦ w j (n j)) (fun j ↦ ρ j (n j)) := by rfl

/-- Bi-fidelity context-aware MFMC MSE functional for a single trained low-fidelity model ($k = 1$)
with $n$ training evaluations. -/
@[nolint defsWithUnderscore] def caBiFidelityMSE (σ₀ p n : ℝ) (w₁ ρ₁ : ℝ → ℝ) : ℝ :=
  (σ₀ ^ 2 / (p - n)) * (Real.sqrt (1 - ρ₁ n ^ 2) + Real.sqrt (w₁ n * ρ₁ n ^ 2)) ^ 2

/-- Definitional expansion of `caBiFidelityMSE`. -/
lemma caBiFidelityMSE_def (σ₀ p n : ℝ) (w₁ ρ₁ : ℝ → ℝ) :
    caBiFidelityMSE σ₀ p n w₁ ρ₁ =
      (σ₀ ^ 2 / (p - n)) * (Real.sqrt (1 - ρ₁ n ^ 2) + Real.sqrt (w₁ n * ρ₁ n ^ 2)) ^ 2 := by
  rfl

/-- Simp evaluation rule for `caBiFidelityMSE`. -/
@[simp, grind =]
lemma caBiFidelityMSE_apply (σ₀ p n : ℝ) (w₁ ρ₁ : ℝ → ℝ) :
    caBiFidelityMSE σ₀ p n w₁ ρ₁ =
      (σ₀ ^ 2 / (p - n)) * (Real.sqrt (1 - ρ₁ n ^ 2) + Real.sqrt (w₁ n * ρ₁ n ^ 2)) ^ 2 := by
  rfl

/-- At $k = 1$ with normalized high-fidelity cost $w_0(n_0) = 1$, $|\rho_0(n_0)| = 1$, and
$\rho_2(n_2) = 0$, `caMFMCMSE` coincides with `caBiFidelityMSE`. -/
theorem caMFMCMSE_one_eq_caBiFidelityMSE (σ₀ p : ℝ) (n : ℕ → ℝ) (w ρ : ℕ → ℝ → ℝ)
    (hw₀ : w 0 (n 0) = 1) (hρ₀ : |ρ 0 (n 0)| = 1) (hρ₂ : ρ 2 (n 2) = 0) :
    caMFMCMSE 1 σ₀ p n w ρ = caBiFidelityMSE σ₀ p (n 1) (w 1) (ρ 1) := by
  have hsq : ρ 0 (n 0) ^ 2 = 1 := by
    have h := congrArg (fun x : ℝ ↦ x ^ 2) hρ₀; rwa [sq_abs, one_pow] at h
  rw [caMFMCMSE_apply, caBiFidelityMSE_apply]
  simp [sum_range_succ, hw₀, hsq, hρ₂]

/-- Elementary inequality $(\sqrt{a} + \sqrt{b})^2 \le 2(a + b)$ for $a, b \ge 0$. -/
lemma sq_add_sqrt_le_two_mul_add {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (Real.sqrt a + Real.sqrt b) ^ 2 ≤ 2 * (a + b) := by
  have hdiff : 0 ≤ (Real.sqrt a - Real.sqrt b) ^ 2 := sq_nonneg _
  have hexp1 : (Real.sqrt a + Real.sqrt b) ^ 2 =
      Real.sqrt a ^ 2 + Real.sqrt b ^ 2 + 2 * (Real.sqrt a * Real.sqrt b) := by ring
  have hexp2 : (Real.sqrt a - Real.sqrt b) ^ 2 =
      Real.sqrt a ^ 2 + Real.sqrt b ^ 2 - 2 * (Real.sqrt a * Real.sqrt b) := by ring
  rw [Real.sq_sqrt ha, Real.sq_sqrt hb] at hexp1 hexp2; linarith

/-- Rate-free upper bound on `caBiFidelityMSE`: when $n < p$, $0 \le w_1(n)$, and
$\rho_1(n)^2 \le 1$, $\mathrm{MSE} \le \frac{2 \sigma_0^2}{p - n} (1 - \rho_1(n)^2 + w_1(n))$. -/
theorem caBiFidelityMSE_le_two_mul_one_sub_sq_add_cost (σ₀ : ℝ) {p n : ℝ} {w₁ ρ₁ : ℝ → ℝ}
    (hnp : n < p) (hw₁ : 0 ≤ w₁ n) (hρ₁ : ρ₁ n ^ 2 ≤ 1) :
    caBiFidelityMSE σ₀ p n w₁ ρ₁ ≤ (2 * σ₀ ^ 2 / (p - n)) * (1 - ρ₁ n ^ 2 + w₁ n) := by
  rw [caBiFidelityMSE_apply]
  have h1 := sq_add_sqrt_le_two_mul_add (sub_nonneg.mpr hρ₁) (mul_nonneg hw₁ (sq_nonneg (ρ₁ n)))
  have h2 : w₁ n * ρ₁ n ^ 2 ≤ w₁ n := by simpa using mul_le_mul_of_nonneg_left hρ₁ hw₁
  have h3 : (Real.sqrt (1 - ρ₁ n ^ 2) + Real.sqrt (w₁ n * ρ₁ n ^ 2)) ^ 2 ≤
      2 * (1 - ρ₁ n ^ 2 + w₁ n) := by linarith
  have hmul := mul_le_mul_of_nonneg_left h3 (div_nonneg (sq_nonneg σ₀) (sub_pos.mpr hnp).le)
  linarith [show (σ₀ ^ 2 / (p - n)) * (2 * (1 - ρ₁ n ^ 2 + w₁ n)) =
    (2 * σ₀ ^ 2 / (p - n)) * (1 - ρ₁ n ^ 2 + w₁ n) by ring]

/-- **Context-aware bi-fidelity MSE upper bound under algebraic accuracy and cost rates**: if
$n < p$, $0 \le w_1(n)$, $\rho_1(n)^2 \le 1$, $1 - \rho_1(n)^2 \le c_1 n^{-\alpha}$, and
$w_1(n) \le c_2 n^\beta$, then
$\mathrm{MSE}(\hat{E}^{\mathrm{CA\text{-}MFMC}}_n) \le
\frac{2 \sigma_0^2}{p - n} \left(c_1 n^{-\alpha} + c_2 n^\beta\right)$. -/
theorem caBiFidelityMSE_le_algebraic (σ₀ : ℝ) {p n c₁ α c₂ β : ℝ} {w₁ ρ₁ : ℝ → ℝ}
    (hnp : n < p) (hw₁ : 0 ≤ w₁ n) (hρ₁ : ρ₁ n ^ 2 ≤ 1)
    (hacc : 1 - ρ₁ n ^ 2 ≤ c₁ * n ^ (-α)) (hcost : w₁ n ≤ c₂ * n ^ β) :
    caBiFidelityMSE σ₀ p n w₁ ρ₁ ≤ (2 * σ₀ ^ 2 / (p - n)) * (c₁ * n ^ (-α) + c₂ * n ^ β) := by
  refine (caBiFidelityMSE_le_two_mul_one_sub_sq_add_cost σ₀ hnp hw₁ hρ₁).trans ?_
  exact mul_le_mul_of_nonneg_left (add_le_add hacc hcost)
    (div_nonneg (mul_nonneg zero_le_two (sq_nonneg σ₀)) (sub_pos.mpr hnp).le)

end ContextAwareMSE

/-! ### 5. Non-Vacuous Three-Model ($k = 2$) Probability-Space Hierarchy Witness -/

section Witness

/-- Concrete evaluation-cost hierarchy $(1, 1/36, 1/144)$ for $k = 2$ low-fidelity models. -/
@[nolint defsWithUnderscore]
def witnessWeights : ℕ → ℝ | 0 => 1 | 1 => 1 / 36 | 2 => 1 / 144 | _ => 1 / 200

/-- Concrete correlation hierarchy $(1, 3/5, 9/25, 0, \dots)$ for $k = 2$ low-fidelity models. -/
@[nolint defsWithUnderscore] def witnessCorrs : ℕ → ℝ | 0 => 1 | 1 => 3 / 5 | 2 => 9 / 25 | _ => 0

/-- **Non-vacuity of `MFMCHierarchyOrdered` for $k = 2$**: `(witnessWeights, witnessCorrs)`
satisfies all strict correlation and cost--efficiency inequalities of the 3-model MFMC hierarchy. -/
theorem mfmcHierarchyOrdered_witness : MFMCHierarchyOrdered 2 witnessWeights witnessCorrs := by
  rw [mfmcHierarchyOrdered_def]
  refine ⟨rfl, ?_, by norm_num [witnessCorrs], ?_, ?_, ?_⟩
  · intro j hj; rcases mem_Icc.mp hj with ⟨_, _⟩; interval_cases j <;> norm_num [witnessWeights]
  · intro j hj; rcases mem_Icc.mp hj with ⟨_, _⟩; interval_cases j <;> norm_num [witnessCorrs]
  · intro ℓ hℓ; rcases ℓ with _ | _ | _ | _ <;> first | omega | rfl
  · intro j hj; rcases mem_Icc.mp hj with ⟨_, _⟩
    interval_cases j <;> norm_num [witnessWeights, witnessCorrs]

/-- Three-coordinate Boolean input domain $((B \times B) \times B)$ for the $k = 2$ witness. -/
@[nolint defsWithUnderscore] abbrev WitnessInput : Type := (Bool × Bool) × Bool

/-- Uniform 8-atom product probability measure on `WitnessInput`. -/
@[nolint defsWithUnderscore] def witnessInputMeasure : Measure WitnessInput :=
  (fairBoolMeasure.prod fairBoolMeasure).prod fairBoolMeasure

instance instIsProbabilityMeasureWitnessInputMeasure :
    IsProbabilityMeasure witnessInputMeasure := by dsimp [witnessInputMeasure]; infer_instance

/-- Infinite product sample space $\mathbb{N} \to \mathrm{WitnessInput}$ supporting i.i.d. draws. -/
@[nolint defsWithUnderscore] abbrev WitnessSpace : Type := ℕ → WitnessInput

/-- Infinite product probability measure on `WitnessSpace`. -/
@[nolint defsWithUnderscore] def witnessMeasure : Measure WitnessSpace :=
  Measure.infinitePi (fun _ : ℕ ↦ witnessInputMeasure)

instance instIsProbabilityMeasureWitnessMeasure :
    IsProbabilityMeasure witnessMeasure := by dsimp [witnessMeasure]; infer_instance

/-- Coordinate sample projections $\Theta_i(\omega) = \omega_i$ on `WitnessSpace`. -/
@[nolint defsWithUnderscore] def witnessSample (i : ℕ) (ω : WitnessSpace) : WitnessInput := ω i

/-- Three-level Pythagorean Rademacher model hierarchy $f^{(0)}, f^{(1)}, f^{(2)}$ with exact
standard deviations $(25, 15, 9)$ and Pearson correlations $(1, 3/5, 9/25)$. -/
@[nolint defsWithUnderscore] def witnessModel : ℕ → WitnessInput → ℝ
  | 0 => fun x ↦ 9 * rademacherBool x.1.1 + 12 * rademacherBool x.1.2 + 20 * rademacherBool x.2
  | 1 => fun x ↦ 9 * rademacherBool x.1.1 + 12 * rademacherBool x.1.2
  | _ => fun x ↦ 9 * rademacherBool x.1.1

/-- Optimal integer sample counts $(80, 288, 432)$ attaining `mfmcOptimalMSE` at budget $p = 91$. -/
@[nolint defsWithUnderscore] def witnessSampleCounts : ℕ → ℕ | 0 => 80 | 1 => 288 | _ => 432

private lemma integral_witnessInputMeasure (g : WitnessInput → ℝ) :
    ∫ x, g x ∂witnessInputMeasure =
      (g ((false, false), false) + g ((false, false), true) +
        g ((false, true), false) + g ((false, true), true) +
        g ((true, false), false) + g ((true, false), true) +
        g ((true, true), false) + g ((true, true), true)) / 8 := by
  rw [witnessInputMeasure, MeasureTheory.integral_prod g Integrable.of_finite]
  simp only [integral_fairBoolMeasure]
  rw [MeasureTheory.integral_prod _ Integrable.of_finite]
  simp only [integral_fairBoolMeasure]; ring

private lemma identDistrib_witnessSample (i : ℕ) :
    IdentDistrib (witnessSample i) (id : WitnessInput → WitnessInput)
      witnessMeasure witnessInputMeasure :=
  (measurePreserving_eval_infinitePi
    (fun _ : ℕ ↦ witnessInputMeasure) i).hasLaw.identDistrib .id

/-- Mutual independence of the coordinate projections `witnessSample` under `witnessMeasure`. -/
theorem iIndepFun_witnessSample : iIndepFun witnessSample witnessMeasure := by
  have hm : ∀ i, Measurable (witnessSample i) := fun i ↦ measurable_pi_apply i
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map hm]
  have hid : (fun ω i ↦ witnessSample i ω) = id := rfl
  rw [hid, Measure.map_id, witnessMeasure]; congr 1; funext i
  exact ((measurePreserving_eval_infinitePi (fun _ : ℕ ↦ witnessInputMeasure) i).map_eq).symm

/-- Identical distribution of all input draws `witnessSample i` under `witnessMeasure`. -/
theorem identDistrib_witnessSample_zero (i : ℕ) :
    IdentDistrib (witnessSample i) (witnessSample 0) witnessMeasure witnessMeasure :=
  (identDistrib_witnessSample i).trans (identDistrib_witnessSample 0).symm

private lemma witnessModel_integral_zero (j : ℕ) :
    ∫ ω, witnessModel j (witnessSample 0 ω) ∂witnessMeasure = 0 := by
  have heq : ∫ ω, witnessModel j (witnessSample 0 ω) ∂witnessMeasure =
      ∫ x, witnessModel j x ∂witnessInputMeasure :=
    ((identDistrib_witnessSample 0).comp (Measurable.of_discrete (f := witnessModel j))).integral_eq
  rw [heq, integral_witnessInputMeasure]; rcases j with _ | _ | _ <;> norm_num [witnessModel]

private lemma witnessModel_variance_eq :
    Var[fun ω ↦ witnessModel 0 (witnessSample 0 ω); witnessMeasure] = 625 ∧
    Var[fun ω ↦ witnessModel 1 (witnessSample 0 ω); witnessMeasure] = 225 ∧
    Var[fun ω ↦ witnessModel 2 (witnessSample 0 ω); witnessMeasure] = 81 := by
  have hvar : ∀ j, Var[fun ω ↦ witnessModel j (witnessSample 0 ω); witnessMeasure] =
      ∫ x, (witnessModel j x) ^ 2 ∂witnessInputMeasure := by
    intro j
    have hid := (identDistrib_witnessSample 0).comp (Measurable.of_discrete (f := witnessModel j))
    have hv : Var[fun ω ↦ witnessModel j (witnessSample 0 ω); witnessMeasure] =
        Var[witnessModel j; witnessInputMeasure] := hid.variance_eq
    have hi : ∫ ω, witnessModel j (witnessSample 0 ω) ∂witnessMeasure =
        ∫ x, witnessModel j x ∂witnessInputMeasure := hid.integral_eq
    rw [hv, variance_eq_integral Measurable.of_discrete.aemeasurable, ← hi,
      witnessModel_integral_zero]
    simp
  refine ⟨?_, ?_, ?_⟩ <;> rw [hvar, integral_witnessInputMeasure] <;> norm_num [witnessModel]

private lemma sqrt_witness_consts :
    Real.sqrt 625 = 25 ∧ Real.sqrt 225 = 15 ∧ Real.sqrt 81 = 9 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [show (625 : ℝ) = 25 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  · rw [show (225 : ℝ) = 15 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  · rw [show (81 : ℝ) = 9 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private lemma witnessModel_pearsonCorr_eq :
    ∀ j ≤ 2, pearsonCorr (fun ω ↦ witnessModel 0 (witnessSample 0 ω))
      (fun ω ↦ witnessModel j (witnessSample 0 ω)) witnessMeasure = witnessCorrs j := by
  obtain ⟨hv0, hv1, hv2⟩ := witnessModel_variance_eq
  obtain ⟨hs625, hs225, hs81⟩ := sqrt_witness_consts
  have hL2 : ∀ j, MemLp (fun ω ↦ witnessModel j (witnessSample 0 ω)) 2 witnessMeasure := fun _ ↦
    ((identDistrib_witnessSample 0).comp Measurable.of_discrete).symm.memLp_snd MemLp.of_discrete
  intro j hj; interval_cases j
  · rw [pearsonCorr_self (hL2 0) (by linarith), witnessCorrs]
  · rw [pearsonCorr_def, hv0, hv1, hs625, hs225]
    have hcov : cov[fun ω ↦ witnessModel 0 (witnessSample 0 ω),
        fun ω ↦ witnessModel 1 (witnessSample 0 ω); witnessMeasure] = 225 := by
      rw [covariance_eq_sub (hL2 0) (hL2 1), witnessModel_integral_zero 0,
        witnessModel_integral_zero 1]
      have heq : witnessMeasure[(fun ω ↦ witnessModel 0 (witnessSample 0 ω)) *
          (fun ω ↦ witnessModel 1 (witnessSample 0 ω))] =
          ∫ x, witnessModel 0 x * witnessModel 1 x ∂witnessInputMeasure :=
        ((identDistrib_witnessSample 0).comp
          (Measurable.of_discrete (f := fun x ↦ witnessModel 0 x * witnessModel 1 x))).integral_eq
      rw [heq, integral_witnessInputMeasure]; norm_num [witnessModel]
    rw [hcov]; norm_num [witnessCorrs]
  · rw [pearsonCorr_def, hv0, hv2, hs625, hs81]
    have hcov : cov[fun ω ↦ witnessModel 0 (witnessSample 0 ω),
        fun ω ↦ witnessModel 2 (witnessSample 0 ω); witnessMeasure] = 81 := by
      rw [covariance_eq_sub (hL2 0) (hL2 2), witnessModel_integral_zero 0,
        witnessModel_integral_zero 2]
      have heq : witnessMeasure[(fun ω ↦ witnessModel 0 (witnessSample 0 ω)) *
          (fun ω ↦ witnessModel 2 (witnessSample 0 ω))] =
          ∫ x, witnessModel 0 x * witnessModel 2 x ∂witnessInputMeasure :=
        ((identDistrib_witnessSample 0).comp
          (Measurable.of_discrete (f := fun x ↦ witnessModel 0 x * witnessModel 2 x))).integral_eq
      rw [heq, integral_witnessInputMeasure]; norm_num [witnessModel]
    rw [hcov]; norm_num [witnessCorrs]

/-- **Concrete probability-space $k = 2$ MFMC attainment and variance-reduction theorem**: on the
i.i.d. probability space `(WitnessSpace, witnessMeasure)` at budget $p = 91$, the integer sample
allocation `witnessSampleCounts` $(80, 288, 432)$ has exact cost $91$, exact Pearson correlations
`witnessCorrs`, attains `mfmcOptimalMSE 2 25 91` ($= 91/16$) on
`ProbabilityTheory.meanSquaredError`, and strictly improves upon equal-budget standard Monte Carlo
($625 / 91$). -/
theorem witness_meanSquaredError_eq_mfmcOptimalMSE :
    mfmcCost 2 (fun j ↦ (witnessSampleCounts j : ℝ)) witnessWeights = 91 ∧
    (∀ j ≤ 2, pearsonCorr (fun ω ↦ witnessModel 0 (witnessSample 0 ω))
      (fun ω ↦ witnessModel j (witnessSample 0 ω)) witnessMeasure = witnessCorrs j) ∧
    meanSquaredError (randomMFMCEstimator 2 witnessSampleCounts (fun _ ↦ 1)
        witnessModel witnessSample)
      (∫ ω, witnessModel 0 (witnessSample 0 ω) ∂witnessMeasure) witnessMeasure =
      mfmcOptimalMSE 2 25 91 witnessWeights witnessCorrs ∧
    mfmcOptimalMSE 2 25 91 witnessWeights witnessCorrs < 625 / 91 := by
  obtain ⟨hv0, hv1, hv2⟩ := witnessModel_variance_eq
  obtain ⟨hs625, hs225, hs81⟩ := sqrt_witness_consts
  have hcost : mfmcCost 2 (fun j ↦ (witnessSampleCounts j : ℝ)) witnessWeights = 91 := by
    simp [mfmcCost_apply, sum_range_succ, witnessSampleCounts, witnessWeights]; norm_num
  have hmono : ∀ j ∈ Icc 1 2, witnessSampleCounts (j - 1) ≤ witnessSampleCounts j := by
    intro j hj; rcases mem_Icc.mp hj with ⟨_, _⟩; interval_cases j <;> simp [witnessSampleCounts]
  have hL2 : ∀ j ≤ 2, MemLp (fun ω ↦ witnessModel j (witnessSample 0 ω)) 2 witnessMeasure :=
    fun _ _ ↦ ((identDistrib_witnessSample 0).comp Measurable.of_discrete).symm.memLp_snd
      MemLp.of_discrete
  have hmse := meanSquaredError_randomMFMCEstimator_eq_of_iid (k := 2) (m := witnessSampleCounts)
    (fun _ ↦ 1) (f := witnessModel) (Θ := witnessSample)
    (by simp [witnessSampleCounts]) hmono (fun _ _ ↦ Measurable.of_discrete) hL2
    (fun i _ ↦ identDistrib_witnessSample_zero i)
    (fun _ _ _ _ hne ↦ iIndepFun_witnessSample.indepFun hne)
  have hmse_val : meanSquaredError (randomMFMCEstimator 2 witnessSampleCounts (fun _ ↦ 1)
        witnessModel witnessSample)
      (∫ ω, witnessModel 0 (witnessSample 0 ω) ∂witnessMeasure) witnessMeasure = 91 / 16 := by
    rw [hmse, hv0, show Icc 1 2 = ({1, 2} : Finset ℕ) by decide, sum_pair (by decide),
      witnessModel_pearsonCorr_eq 1 (by omega), witnessModel_pearsonCorr_eq 2 (by omega),
      hv1, hv2, hs625, hs225, hs81]
    norm_num [witnessSampleCounts, witnessCorrs]
  have hopt_val : mfmcOptimalMSE 2 25 91 witnessWeights witnessCorrs = 91 / 16 := by
    rw [mfmcOptimalMSE_apply, sum_range_succ, sum_range_succ, sum_range_one]
    have hsq (a b : ℝ) (hb : 0 ≤ b) (h : a = b ^ 2) : Real.sqrt a = b := by
      rw [h, Real.sqrt_sq hb]
    rw [hsq _ (4 / 5) (by norm_num) (by norm_num [witnessWeights, witnessCorrs]),
      hsq _ (2 / 25) (by norm_num) (by norm_num [witnessWeights, witnessCorrs]),
      hsq _ (3 / 100) (by norm_num) (by norm_num [witnessWeights, witnessCorrs])]
    norm_num
  refine ⟨hcost, witnessModel_pearsonCorr_eq, hmse_val.trans hopt_val.symm, ?_⟩
  rw [hopt_val]; norm_num

end Witness

end Papers.arxiv_2211_10835

end

end
