module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Østergaard, "Stabilizing Error
   Correction Codes for Controlling LTI Systems over Erasure Channels", arXiv:2201.05488 (v1),
   https://arxiv.org/abs/2201.05488. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2201_05488.CausalCodes
public import Papers.arxiv_2201_05488.LTISystem

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Independence.Basic

/-!
# Multiple-Description Stabilizing Codes and Subtractive Dithering (`arXiv:2201.05488v1`)

This module formalizes Section IV-C and Section V of Jan Østergaard, *Stabilizing Error Correction
Codes for Controlling LTI Systems over Erasure Channels* (`arXiv:2201.05488v1`):

1. **Equicorrelated Noise Families and Positive-Definite Covariance**:
   `IsEquicorrelated`, the $k'$-description average variance formula (Equation (23)),
   positive-definiteness of the equicorrelated covariance matrix
   $\Sigma_{ij} = \sigma^2 (\delta_{ij} + (1 - \delta_{ij})\rho)$ for
   $-\frac{1}{k - 1} < \rho < 1$, and an explicit zero-mean jointly Gaussian construction on
   `Measure.pi` (`exists_equicorrelated_gaussian`) establishing joint intended-domain
   non-vacuity.
2. **$(k, k')$ Stabilizing Codes Based on Multiple Descriptions (Lemma 5)**:
   Strict and boundary variance conditions (Equations (22)–(26)) guaranteeing the $(k, k')$
   SNR-stabilizing property (`lemma5_md_stabilizing_code`, `lemma5_md_stabilizing_code_weak`),
   strict enlargement of the admissible noise variance over independent encodings when $\rho < 0$
   (`lemma5_md_enlarges_noise_bound`), and instantiation on the Example 1 unstable plant.
3. **Pradhan–Puri–Ramchandran Sum-Rate Formula (Equation (27))**:
   Per-description rate `mdPerDescRate`, symmetric sum-rate `mdSumRate`, Shannon's $k$-description
   Gaussian rate-distortion bound `shannonJointGaussianRate`, specialization to the Shannon limit
   ($k' = k$), independent encodings ($k' = 1, \rho = 0$), and Ozarow's 1980 two-channel Gaussian
   multiple-description sum-rate ($k = 2, k' = 1$), the general inequality
   `shannonJointGaussianRate ≤ mdSumRate` via weighted AM-GM, and a counterexample to the unscaled
   printed Equation (27) expression.
4. **Subtractively Dithered Scalar Quantization (Equation (28)) and Simulation Study**:
   Uniform scalar quantizer `uniformQuantizer`, subtractively dithered quantizer
   `subDitherQuantize` and quantization error `subDitherError`, Zamir's uniform dither moment
   identities (exact zero mean and variance $\Delta^2 / 12$ independent of the source input $v$),
   and verification of the Section V $(3, 2)$ independent, $(2, 1)$ independent, and $(3, 2)$
   multiple-description ($\rho = -0.41$) simulation code parameters against the Example 1
   stability threshold $3$.

## Main declarations

- `Papers.arxiv_2201_05488.IsEquicorrelated`,
  `Papers.arxiv_2201_05488.isEquicorrelated_iff`,
  `Papers.arxiv_2201_05488.one_add_pred_mul_pos`,
  `Papers.arxiv_2201_05488.variance_avg_equicorrelated`,
  `Papers.arxiv_2201_05488.equicorrelatedMatrix`,
  `Papers.arxiv_2201_05488.equicorrelatedMatrix_posDef`,
  `Papers.arxiv_2201_05488.equicorrelatedGaussianRV`,
  `Papers.arxiv_2201_05488.exists_equicorrelated_gaussian`: equicorrelated noise families,
  average variance, positive-definite covariance matrix, and Gaussian witness.
- `Papers.arxiv_2201_05488.lemma5_md_stabilizing_code`,
  `Papers.arxiv_2201_05488.lemma5_md_stabilizing_code_weak`,
  `Papers.arxiv_2201_05488.lemma5_md_enlarges_noise_bound`: multiple-description $(k, k')$
  stabilizing code variance bounds and noise-tolerance enlargement over independent encodings.
- `Papers.arxiv_2201_05488.mdPerDescRate`, `Papers.arxiv_2201_05488.mdSumRate`,
  `Papers.arxiv_2201_05488.shannonJointGaussianRate`,
  `Papers.arxiv_2201_05488.mdSumRate_eq_shannon_of_eq`,
  `Papers.arxiv_2201_05488.mdSumRate_eq_indep_of_one_zero`,
  `Papers.arxiv_2201_05488.mdSumRate_eq_ozarow_two`,
  `Papers.arxiv_2201_05488.mdSumRate_ge_shannon`,
  `Papers.arxiv_2201_05488.errata_eq28_missing_factor_k`: symmetric $k$-description Gaussian
  sum-rate, classical specializations, Shannon lower bound, and unscaled-formula counterexample.
- `Papers.arxiv_2201_05488.uniformQuantizer`, `Papers.arxiv_2201_05488.subDitherQuantize`,
  `Papers.arxiv_2201_05488.subDitherError`,
  `Papers.arxiv_2201_05488.subDitherError_mean_zero_uniform`,
  `Papers.arxiv_2201_05488.subDitherError_variance_uniform`: subtractively dithered scalar
  quantization, Zamir's uniform dither moments, and Section V simulation code verifications.

## Source correspondence

- Specification file: `stabilizing_codes_cdc_2021.tex`
  (`arXiv:2201.05488v1`)
  - Section IV-C, Lemma 5, Equations (22)–(26) (lines 510–542): `IsEquicorrelated`,
    `one_add_pred_mul_pos`, `variance_avg_equicorrelated`, `equicorrelatedMatrix`,
    `equicorrelatedMatrix_posDef`, `exists_equicorrelated_gaussian`, `lemma5_md_stabilizing_code`,
    `lemma5_md_stabilizing_code_weak`, `lemma5_md_enlarges_noise_bound`.
  - Section IV-C, Equation (27) (lines 545–550): `mdPerDescRate`, `mdSumRate`,
    `shannonJointGaussianRate`, `mdSumRate_eq_shannon_of_eq`, `mdSumRate_eq_indep_of_one_zero`,
    `mdSumRate_eq_ozarow_two`, `mdSumRate_ge_shannon`, `errata_eq28_missing_factor_k`.
  - Section V, Equation (28) and simulation parameters (lines 555–584): `uniformQuantizer`,
    `subDitherQuantize`, `subDitherError`, `subDitherError_mean_zero_uniform`,
    `subDitherError_variance_uniform`, and Section V $(3, 2)$ / $(2, 1)$ SNR and efficiency
    theorems.

## Formalization Notes

- Section IV-C, Equation (27) (`stabilizing_codes_cdc_2021.tex`, lines 546–549): prints the
  Pradhan–Puri–Ramchandran symmetric $k$-description Gaussian per-description rate
  $R = \frac{1}{2k'}\log_2\bigl(\frac{k' + \sigma^2(1 + (k'-1)\rho)}{\sigma^2(1-\rho)}\bigr) +
  \frac{1}{2k}\log_2\bigl(\frac{1-\rho}{1+(k-1)\rho}\bigr)$ as the sum-rate $R_S$ without the
  leading factor of $k$ (and with a stray closing parenthesis `\bigg)\bigg)`). Without the factor
  of $k$, the printed right-hand side falls strictly below Shannon's $k$-description Gaussian
  rate-distortion lower bound $\frac{1}{2}\log_2\bigl(1 + \frac{k}{\sigma^2(1 + (k-1)\rho)}\bigr)$:
  for $k = 2$, $\sigma^2 = 1$, $\rho = 0$, the printed expression evaluates to $1/2$ for $k' = 1$
  and $\frac{1}{4}\log_2 3$ for $k' = 2$, both strictly below $\frac{1}{2}\log_2 3$
  (`errata_eq28_missing_factor_k`). Multiplying by $k$ (`mdSumRate`) restores the true sum-rate
  $R_S = k R$, recovering the Shannon limit at $k' = k$ (`mdSumRate_eq_shannon_of_eq`), the
  independent-encoding sum-rate at $k' = 1, \rho = 0$ (`mdSumRate_eq_indep_of_one_zero`),
  Ozarow's 1980 two-channel sum-rate at $k = 2, k' = 1$ (`mdSumRate_eq_ozarow_two`), and the
  general lower bound `shannonJointGaussianRate k σSq ρ ≤ mdSumRate k k' σSq ρ`
  (`mdSumRate_ge_shannon`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2201_05488

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Matrix

/-! ### Section 1: Equicorrelated Random Variables, Variance, and Gaussian Construction -/

section Equicorrelated

/-- A family of $k$ real-valued random variables $q_0, \dots, q_{k-1}$ is equicorrelated with
common variance $\sigma^2$ and pairwise correlation coefficient $\rho$ if each $q_i \in L^2(\mu)$
has zero mean, variance $\sigma^2$, and pairwise covariance $\mathrm{cov}(q_i, q_j) = \rho \sigma^2$
for all $i \neq j$. -/
def IsEquicorrelated {k : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (q : Fin k → Ω → ℝ) (μ : Measure Ω) (σSq ρ : ℝ) : Prop :=
  (∀ i, MemLp (q i) 2 μ) ∧
    (∀ i, μ[q i] = 0) ∧
    (∀ i, Var[q i; μ] = σSq) ∧
    (∀ i j, i ≠ j → cov[q i, q j; μ] = ρ * σSq)

/-- Unfolding characterization of `IsEquicorrelated`. -/
theorem isEquicorrelated_iff {k : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (q : Fin k → Ω → ℝ) (μ : Measure Ω) (σSq ρ : ℝ) :
    IsEquicorrelated q μ σSq ρ ↔
      (∀ i, MemLp (q i) 2 μ) ∧
        (∀ i, μ[q i] = 0) ∧
        (∀ i, Var[q i; μ] = σSq) ∧
        (∀ i j, i ≠ j → cov[q i, q j; μ] = ρ * σSq) :=
  Iff.rfl

/-- Positivity of $1 + (k' - 1)\rho$ for $1 \le k' \le k$, $k \ge 2$, and
$-\frac{1}{k - 1} < \rho$. -/
theorem one_add_pred_mul_pos {k k' : ℕ} {ρ : ℝ}
    (hk' : 1 ≤ k') (hk'k : k' ≤ k) (hk : 2 ≤ k)
    (hρ : -(1 : ℝ) / ((k : ℝ) - 1) < ρ) :
    0 < 1 + ((k' : ℝ) - 1) * ρ := by
  have hk'_nonneg : (0 : ℝ) ≤ (k' : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (k' : ℝ) := by exact_mod_cast hk'
    linarith
  rcases le_or_gt 0 ρ with hρ_nonneg | hρ_neg
  · have : 0 ≤ ((k' : ℝ) - 1) * ρ := mul_nonneg hk'_nonneg hρ_nonneg
    linarith
  · have hk_sub_pos : (0 : ℝ) < (k : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    have hk'k_real : (k' : ℝ) - 1 ≤ (k : ℝ) - 1 := by
      have : (k' : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk'k
      linarith
    have hmul : ((k : ℝ) - 1) * ρ ≤ ((k' : ℝ) - 1) * ρ :=
      mul_le_mul_of_nonpos_right hk'k_real hρ_neg.le
    have hdiv := (div_lt_iff₀ hk_sub_pos).mp hρ
    linarith

/-- Upper bound $1 + (k' - 1)\rho \le 1$ when $1 \le k'$ and $\rho \le 0$. -/
theorem one_add_pred_mul_le_one {k' : ℕ} {ρ : ℝ} (hk' : 1 ≤ k') (hρ : ρ ≤ 0) :
    1 + ((k' : ℝ) - 1) * ρ ≤ 1 := by
  have hk'_nonneg : (0 : ℝ) ≤ (k' : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (k' : ℝ) := by exact_mod_cast hk'
    linarith
  have : ((k' : ℝ) - 1) * ρ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hk'_nonneg hρ
  linarith

/-- Variance of the arithmetic average of any nonempty subset $\mathcal{I}$ of equicorrelated
random variables: $\mathrm{Var}\bigl(\frac{1}{|\mathcal{I}|}\sum_{i \in \mathcal{I}} q_i\bigr) =
\frac{\sigma^2}{|\mathcal{I}|}(1 + (|\mathcal{I}| - 1)\rho)$. -/
theorem variance_avg_equicorrelated {k : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {q : Fin k → Ω → ℝ} {σSq ρ : ℝ}
    (hq : IsEquicorrelated q μ σSq ρ)
    (I : Finset (Fin k)) (hI : 1 ≤ I.card) :
    Var[fun ω ↦ (∑ i ∈ I, q i ω) / (I.card : ℝ); μ] =
      (σSq / (I.card : ℝ)) * (1 + ((I.card : ℝ) - 1) * ρ) := by
  classical
  have hcard_pos : (0 : ℝ) < (I.card : ℝ) := by
    exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hI
  have hcard_ne : (I.card : ℝ) ≠ 0 := hcard_pos.ne'
  have hfun : (fun ω ↦ (∑ i ∈ I, q i ω) / (I.card : ℝ)) =
      fun ω ↦ (I.card : ℝ)⁻¹ * ∑ i ∈ I, q i ω := by
    ext ω; rw [div_eq_inv_mul]
  rw [hfun, variance_const_mul, variance_fun_sum' (fun i _ ↦ hq.1 i)]
  have hrow : ∀ i ∈ I, ∑ j ∈ I, cov[q i, q j; μ] = σSq * (1 + ((I.card : ℝ) - 1) * ρ) := by
    intro i hi
    rw [← Finset.add_sum_erase I (fun j ↦ cov[q i, q j; μ]) hi,
      covariance_self (hq.1 i).aemeasurable, hq.2.2.1 i]
    have herase : ∑ j ∈ I.erase i, cov[q i, q j; μ] = ∑ _j ∈ I.erase i, (ρ * σSq) :=
      Finset.sum_congr rfl fun j hj ↦ hq.2.2.2 i j (Finset.ne_of_mem_erase hj).symm
    rw [herase, Finset.sum_const, Finset.card_erase_of_mem hi, nsmul_eq_mul,
      Nat.cast_sub hI, Nat.cast_one]
    ring
  rw [Finset.sum_congr rfl hrow, Finset.sum_const, nsmul_eq_mul]
  field_simp [hcard_ne]

/-- Equicorrelated $k \times k$ covariance matrix $\Sigma_{ij} = \sigma^2 (\delta_{ij} +
(1 - \delta_{ij})\rho)$ with diagonal entries $\sigma^2$ and off-diagonal entries
$\rho \sigma^2$. -/
def equicorrelatedMatrix (k : ℕ) (σSq ρ : ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j ↦ if i = j then σSq else ρ * σSq

/-- Unfolding characterization of `equicorrelatedMatrix`. -/
theorem equicorrelatedMatrix_def (k : ℕ) (σSq ρ : ℝ) :
    equicorrelatedMatrix k σSq ρ = Matrix.of fun i j ↦ if i = j then σSq else ρ * σSq :=
  rfl

@[simp]
theorem equicorrelatedMatrix_apply_same (k : ℕ) (σSq ρ : ℝ) (i : Fin k) :
    equicorrelatedMatrix k σSq ρ i i = σSq := by
  simp [equicorrelatedMatrix_def]

@[simp]
theorem equicorrelatedMatrix_apply_of_ne (k : ℕ) (σSq ρ : ℝ) {i j : Fin k} (hij : i ≠ j) :
    equicorrelatedMatrix k σSq ρ i j = ρ * σSq := by
  simp [equicorrelatedMatrix_def, hij]

/-- Symmetry (Hermitian property) of `equicorrelatedMatrix`. -/
theorem equicorrelatedMatrix_isHermitian (k : ℕ) (σSq ρ : ℝ) :
    (equicorrelatedMatrix k σSq ρ).IsHermitian := by
  ext i j
  simp [equicorrelatedMatrix_def, eq_comm]

/-- Quadratic form expansion $x^\top \Sigma x = \sigma^2 \bigl((1 - \rho)\sum_i x_i^2 +
\rho (\sum_i x_i)^2\bigr)$. -/
theorem equicorrelatedMatrix_quadForm (k : ℕ) (σSq ρ : ℝ) (x : Fin k → ℝ) :
    star x ⬝ᵥ (equicorrelatedMatrix k σSq ρ *ᵥ x) =
      σSq * ((1 - ρ) * (∑ i : Fin k, x i ^ 2) + ρ * (∑ i : Fin k, x i) ^ 2) := by
  classical
  conv_lhs =>
    simp only [star_trivial, dotProduct, Matrix.mulVec, equicorrelatedMatrix_def,
      Matrix.of_apply, Finset.mul_sum]
  have hsplit : ∀ i j : Fin k,
      x i * ((if i = j then σSq else ρ * σSq) * x j) =
        (if i = j then σSq * (1 - ρ) * x i ^ 2 else 0) + ρ * σSq * (x i * x j) := by
    intro i j
    by_cases hij : i = j
    · subst hij; simp; ring
    · simp [hij]; ring
  have hsum_split :
      (∑ i : Fin k, ∑ j : Fin k, x i * ((if i = j then σSq else ρ * σSq) * x j)) =
        (∑ i : Fin k, ∑ j : Fin k, if i = j then σSq * (1 - ρ) * x i ^ 2 else 0) +
          (∑ i : Fin k, ∑ j : Fin k, ρ * σSq * (x i * x j)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ hsplit i j
  have hdiag : (∑ i : Fin k, ∑ j : Fin k, if i = j then σSq * (1 - ρ) * x i ^ 2 else 0) =
      σSq * (1 - ρ) * ∑ i : Fin k, x i ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp
  have hoff : (∑ i : Fin k, ∑ j : Fin k, ρ * σSq * (x i * x j)) =
      ρ * σSq * (∑ i : Fin k, x i) ^ 2 := by
    calc
      (∑ i : Fin k, ∑ j : Fin k, ρ * σSq * (x i * x j))
          = ∑ i : Fin k, (ρ * σSq * x i) * (∑ j : Fin k, x j) :=
              Finset.sum_congr rfl fun i _ ↦ by
                rw [Finset.mul_sum]
                exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ = (∑ i : Fin k, ρ * σSq * x i) * (∑ j : Fin k, x j) := (Finset.sum_mul _ _ _).symm
      _ = ρ * σSq * (∑ i : Fin k, x i) ^ 2 := by rw [← Finset.mul_sum, sq]; ring
  rw [hsum_split, hdiag, hoff]
  ring

/-- Centered quadratic form decomposition $x^\top \Sigma x =
\sigma^2 \bigl(\frac{1 + (k - 1)\rho}{k} (\sum_i x_i)^2 +
(1 - \rho) \sum_i (x_i - \bar{x})^2\bigr)$ for $k \ge 1$. -/
theorem equicorrelatedMatrix_quadForm_centered {k : ℕ} (hk : 1 ≤ k) (σSq ρ : ℝ)
    (x : Fin k → ℝ) :
    let m := (∑ i : Fin k, x i) / (k : ℝ)
    star x ⬝ᵥ (equicorrelatedMatrix k σSq ρ *ᵥ x) =
      σSq * (((1 + ((k : ℝ) - 1) * ρ) / (k : ℝ)) * (∑ i : Fin k, x i) ^ 2 +
        (1 - ρ) * ∑ i : Fin k, (x i - m) ^ 2) := by
  intro m
  have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hk).ne'
  rw [equicorrelatedMatrix_quadForm]
  have hcent : ∑ i : Fin k, (x i - m) ^ 2 =
      (∑ i : Fin k, x i ^ 2) - (∑ i : Fin k, x i) ^ 2 / (k : ℝ) := by
    have hterm : ∀ i : Fin k, (x i - m) ^ 2 = x i ^ 2 - 2 * m * x i + m ^ 2 := fun i ↦ by ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    dsimp [m]
    field_simp [hk_ne]
    ring
  rw [hcent]
  field_simp [hk_ne]
  ring

/-- Positive-definiteness of `equicorrelatedMatrix k σSq ρ` under $k \ge 1$, $\sigma^2 > 0$,
$1 + (k - 1)\rho > 0$, and $\rho < 1$. -/
theorem equicorrelatedMatrix_posDef_of_one_add_pos {k : ℕ} (hk : 1 ≤ k) {σSq ρ : ℝ}
    (hσ : 0 < σSq) (hρ_pos : 0 < 1 + ((k : ℝ) - 1) * ρ) (hρ_lt : ρ < 1) :
    (equicorrelatedMatrix k σSq ρ).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (equicorrelatedMatrix_isHermitian k σSq ρ) ?_
  intro x hx
  rw [equicorrelatedMatrix_quadForm_centered hk σSq ρ x]
  refine mul_pos hσ ?_
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hk
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ_lt
  have hcoeff : 0 < (1 + ((k : ℝ) - 1) * ρ) / (k : ℝ) := div_pos hρ_pos hk_pos
  set m := (∑ i : Fin k, x i) / (k : ℝ)
  have hsum_sq_nonneg : 0 ≤ ∑ i : Fin k, (x i - m) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  by_cases hS : ∑ i : Fin k, x i = 0
  · have hm : m = 0 := by simp [m, hS]
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin k, x i₀ ≠ 0 := Function.ne_iff.mp hx
    have hterm_pos : 0 < (x i₀ - m) ^ 2 := by
      rw [hm, sub_zero]; exact sq_pos_of_ne_zero hi₀
    have hsum_pos : 0 < ∑ i : Fin k, (x i - m) ^ 2 :=
      lt_of_lt_of_le hterm_pos
        (Finset.single_le_sum (fun i _ ↦ sq_nonneg (x i - m)) (Finset.mem_univ i₀))
    have hfirst_nonneg : 0 ≤ ((1 + ((k : ℝ) - 1) * ρ) / (k : ℝ)) * (∑ i : Fin k, x i) ^ 2 :=
      mul_nonneg hcoeff.le (sq_nonneg _)
    linarith [mul_pos h1ρ hsum_pos]
  · have hfirst_pos : 0 < ((1 + ((k : ℝ) - 1) * ρ) / (k : ℝ)) * (∑ i : Fin k, x i) ^ 2 :=
      mul_pos hcoeff (sq_pos_of_ne_zero hS)
    have hsecond_nonneg : 0 ≤ (1 - ρ) * ∑ i : Fin k, (x i - m) ^ 2 :=
      mul_nonneg h1ρ.le hsum_sq_nonneg
    linarith

/-- Positive-definiteness of the equicorrelated covariance matrix $\Sigma_{ij} = \sigma^2
(\delta_{ij} + (1 - \delta_{ij})\rho)$ for $k \ge 1$, $\sigma^2 > 0$, and
$-\frac{1}{k - 1} < \rho < 1$. -/
theorem equicorrelatedMatrix_posDef {k : ℕ} (hk : 1 ≤ k) {σSq ρ : ℝ}
    (hσ : 0 < σSq) (hρ_low : -(1 : ℝ) / ((k : ℝ) - 1) < ρ) (hρ_lt : ρ < 1) :
    (equicorrelatedMatrix k σSq ρ).PosDef := by
  have hρ_pos : 0 < 1 + ((k : ℝ) - 1) * ρ := by
    rcases eq_or_lt_of_le hk with rfl | hk2
    · norm_num
    · exact one_add_pred_mul_pos hk le_rfl hk2 hρ_low
  exact equicorrelatedMatrix_posDef_of_one_add_pos hk hσ hρ_pos hρ_lt

/-- Explicit zero-mean jointly Gaussian equicorrelated random variables
$q_i(z) = a z_i + b \bar{z}$ on $\mathbb{R}^k$ with $a = \sqrt{\sigma^2(1 - \rho)}$ and
$a + b = \sqrt{\sigma^2(1 + (k - 1)\rho)}$. -/
noncomputable def equicorrelatedGaussianRV (k : ℕ) (σSq ρ : ℝ) (i : Fin k)
    (z : Fin k → ℝ) : ℝ :=
  let a := Real.sqrt (σSq * (1 - ρ))
  let b := Real.sqrt (σSq * (1 + ((k : ℝ) - 1) * ρ)) - a
  a * z i + b * ((∑ j : Fin k, z j) / (k : ℝ))

/-- Unfolding characterization of `equicorrelatedGaussianRV`. -/
theorem equicorrelatedGaussianRV_def (k : ℕ) (σSq ρ : ℝ) (i : Fin k) (z : Fin k → ℝ) :
    equicorrelatedGaussianRV k σSq ρ i z =
      Real.sqrt (σSq * (1 - ρ)) * z i +
        (Real.sqrt (σSq * (1 + ((k : ℝ) - 1) * ρ)) - Real.sqrt (σSq * (1 - ρ))) *
          ((∑ j : Fin k, z j) / (k : ℝ)) :=
  rfl

private lemma equicorrelatedGaussianRV_eq_sum (k : ℕ) (σSq ρ : ℝ) (i : Fin k)
    (z : Fin k → ℝ) :
    let a := Real.sqrt (σSq * (1 - ρ))
    let b := Real.sqrt (σSq * (1 + ((k : ℝ) - 1) * ρ)) - a
    equicorrelatedGaussianRV k σSq ρ i z =
      ∑ l : Fin k, (if l = i then a + b / (k : ℝ) else b / (k : ℝ)) * z l := by
  classical
  intro a b
  rw [← Finset.add_sum_erase Finset.univ
    (fun l ↦ (if l = i then a + b / (k : ℝ) else b / (k : ℝ)) * z l) (Finset.mem_univ i)]
  simp only [↓reduceIte]
  have herase :
      ∑ l ∈ Finset.univ.erase i,
          (if l = i then a + b / (k : ℝ) else b / (k : ℝ)) * z l =
        ∑ l ∈ Finset.univ.erase i, (b / (k : ℝ)) * z l :=
    Finset.sum_congr rfl fun l hl ↦ by simp [Finset.ne_of_mem_erase hl]
  rw [herase, ← Finset.mul_sum]
  have hsum_z : z i + ∑ l ∈ Finset.univ.erase i, z l = ∑ l : Fin k, z l :=
    Finset.add_sum_erase Finset.univ z (Finset.mem_univ i)
  have herase_eq : ∑ l ∈ Finset.univ.erase i, z l = (∑ l : Fin k, z l) - z i :=
    eq_sub_of_add_eq' hsum_z
  rw [herase_eq, equicorrelatedGaussianRV_def]
  dsimp [a, b]
  ring

private lemma equicorrelatedGaussianRV_coeff_inner_same {k : ℕ} (hk : 2 ≤ k) {σSq ρ : ℝ}
    (hσ : 0 < σSq) (hρ_low : -(1 : ℝ) / ((k : ℝ) - 1) < ρ) (hρ_lt : ρ < 1) (i : Fin k) :
    let a := Real.sqrt (σSq * (1 - ρ))
    let b := Real.sqrt (σSq * (1 + ((k : ℝ) - 1) * ρ)) - a
    ∑ l : Fin k, (if l = i then a + b / (k : ℝ) else b / (k : ℝ)) *
      (if l = i then a + b / (k : ℝ) else b / (k : ℝ)) = σSq := by
  classical
  intro a b
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le (by norm_num) hk
  have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ_lt
  have hρ_pos : 0 < 1 + ((k : ℝ) - 1) * ρ :=
    one_add_pred_mul_pos (by omega) le_rfl hk hρ_low
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
  simp only [↓reduceIte]
  have herase :
      ∑ l ∈ Finset.univ.erase i,
          (if l = i then a + b / (k : ℝ) else b / (k : ℝ)) *
            (if l = i then a + b / (k : ℝ) else b / (k : ℝ)) =
        ∑ _l ∈ Finset.univ.erase i, (b / (k : ℝ)) * (b / (k : ℝ)) :=
    Finset.sum_congr rfl fun l hl ↦ by simp [Finset.ne_of_mem_erase hl]
  rw [herase, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ k),
    Nat.cast_one]
  have ha_sq : a ^ 2 = σSq * (1 - ρ) := Real.sq_sqrt (mul_pos hσ h1ρ).le
  have hab_sq : (a + b) ^ 2 = σSq * (1 + ((k : ℝ) - 1) * ρ) := by
    have hab : a + b = Real.sqrt (σSq * (1 + ((k : ℝ) - 1) * ρ)) := by dsimp [b]; ring
    rw [hab, Real.sq_sqrt (mul_pos hσ hρ_pos).le]
  have halg : (a + b / (k : ℝ)) * (a + b / (k : ℝ)) +
      ((k : ℝ) - 1) * ((b / (k : ℝ)) * (b / (k : ℝ))) =
      (((k : ℝ) - 1) * a ^ 2 + (a + b) ^ 2) / (k : ℝ) := by
    field_simp [hk_ne]; ring
  rw [halg, ha_sq, hab_sq]
  field_simp [hk_ne]
  ring

private lemma equicorrelatedGaussianRV_coeff_inner_ne {k : ℕ} (hk : 2 ≤ k) {σSq ρ : ℝ}
    (hσ : 0 < σSq) (hρ_low : -(1 : ℝ) / ((k : ℝ) - 1) < ρ) (hρ_lt : ρ < 1)
    {i j : Fin k} (hij : i ≠ j) :
    let a := Real.sqrt (σSq * (1 - ρ))
    let b := Real.sqrt (σSq * (1 + ((k : ℝ) - 1) * ρ)) - a
    ∑ l : Fin k, (if l = i then a + b / (k : ℝ) else b / (k : ℝ)) *
      (if l = j then a + b / (k : ℝ) else b / (k : ℝ)) = ρ * σSq := by
  classical
  intro a b
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le (by norm_num) hk
  have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ_lt
  have hρ_pos : 0 < 1 + ((k : ℝ) - 1) * ρ :=
    one_add_pred_mul_pos (by omega) le_rfl hk hρ_low
  have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase (Finset.univ.erase i) _ hj_mem]
  simp only [↓reduceIte, hij, hij.symm]
  have herase :
      ∑ l ∈ (Finset.univ.erase i).erase j,
          (if l = i then a + b / (k : ℝ) else b / (k : ℝ)) *
            (if l = j then a + b / (k : ℝ) else b / (k : ℝ)) =
        ∑ _l ∈ (Finset.univ.erase i).erase j, (b / (k : ℝ)) * (b / (k : ℝ)) := by
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hlj : l ≠ j := Finset.ne_of_mem_erase hl
    have hli : l ≠ i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hl)
    simp [hli, hlj]
  rw [herase, Finset.sum_const, Finset.card_erase_of_mem hj_mem,
    Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.sub_sub, Nat.cast_sub hk, Nat.cast_ofNat]
  have ha_sq : a ^ 2 = σSq * (1 - ρ) := Real.sq_sqrt (mul_pos hσ h1ρ).le
  have hab_sq : (a + b) ^ 2 = σSq * (1 + ((k : ℝ) - 1) * ρ) := by
    have hab : a + b = Real.sqrt (σSq * (1 + ((k : ℝ) - 1) * ρ)) := by dsimp [b]; ring
    rw [hab, Real.sq_sqrt (mul_pos hσ hρ_pos).le]
  have halg : (a + b / (k : ℝ)) * (b / (k : ℝ)) +
      ((b / (k : ℝ)) * (a + b / (k : ℝ)) +
        ((k : ℝ) - 2) * ((b / (k : ℝ)) * (b / (k : ℝ)))) =
      ((a + b) ^ 2 - a ^ 2) / (k : ℝ) := by
    field_simp [hk_ne]; ring
  rw [halg, ha_sq, hab_sq]
  field_simp [hk_ne]
  ring

/-- Joint Gaussianity of `equicorrelatedGaussianRV k σSq ρ` on the product standard Gaussian
probability space $\bigotimes_{i=0}^{k-1} \mathcal{N}(0, 1)$. -/
theorem equicorrelatedGaussianRV_hasGaussianLaw_joint (k : ℕ) (σSq ρ : ℝ) :
    let μ : Measure (Fin k → ℝ) := Measure.pi (fun _ : Fin k ↦ gaussianReal 0 1)
    HasGaussianLaw (fun z : Fin k → ℝ ↦ fun i : Fin k ↦ equicorrelatedGaussianRV k σSq ρ i z)
      μ := by
  intro μ
  let Z : Fin k → (Fin k → ℝ) → ℝ := fun l z ↦ z l
  have hZ_law : ∀ l : Fin k, HasLaw (Z l) (gaussianReal 0 1) μ := fun l ↦
    { aemeasurable := (measurable_pi_apply l).aemeasurable
      map_eq := (measurePreserving_eval (fun _ : Fin k ↦ gaussianReal 0 1) l).map_eq }
  have hZ_gauss : ∀ l : Fin k, HasGaussianLaw (Z l) μ := fun l ↦ (hZ_law l).hasGaussianLaw
  have hZ_indep : iIndepFun Z μ := iIndepFun_pi (fun _ ↦ aemeasurable_id)
  have hZ_joint : HasGaussianLaw (fun z : Fin k → ℝ ↦ z) μ := hZ_indep.hasGaussianLaw hZ_gauss
  let a := Real.sqrt (σSq * (1 - ρ))
  let b := Real.sqrt (σSq * (1 + ((k : ℝ) - 1) * ρ)) - a
  let L : (Fin k → ℝ) →L[ℝ] (Fin k → ℝ) :=
    ContinuousLinearMap.pi fun i ↦
      a • ContinuousLinearMap.proj (R := ℝ) i +
        (b / (k : ℝ)) • ∑ l : Fin k, ContinuousLinearMap.proj (R := ℝ) l
  have hcomp :
      (fun z : Fin k → ℝ ↦ fun i : Fin k ↦ equicorrelatedGaussianRV k σSq ρ i z) =
        L ∘ (fun z : Fin k → ℝ ↦ z) := by
    ext z i
    simp only [Function.comp_apply, L, ContinuousLinearMap.pi_apply,
      add_apply, smul_apply, FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.proj_apply,
      smul_eq_mul, equicorrelatedGaussianRV_def]
    dsimp [a, b]
    ring
  rw [hcomp]
  exact hZ_joint.map L

/-- Existence of zero-mean jointly Gaussian equicorrelated random variables on the product
standard Gaussian probability space $\bigotimes_{i=0}^{k-1} \mathcal{N}(0, 1)$ for every
$k \ge 2$, $\sigma^2 > 0$, and $-\frac{1}{k - 1} < \rho < 1$. -/
theorem exists_equicorrelated_gaussian {k : ℕ} (hk : 2 ≤ k) {σSq ρ : ℝ}
    (hσ : 0 < σSq) (hρ_low : -(1 : ℝ) / ((k : ℝ) - 1) < ρ) (hρ_lt : ρ < 1) :
    let μ : Measure (Fin k → ℝ) := Measure.pi (fun _ : Fin k ↦ gaussianReal 0 1)
    ∃ q : Fin k → (Fin k → ℝ) → ℝ,
      IsEquicorrelated q μ σSq ρ ∧ ∀ i, HasGaussianLaw (q i) μ := by
  intro μ
  refine ⟨equicorrelatedGaussianRV k σSq ρ, ?_, fun i ↦ ?_⟩
  · let Z : Fin k → (Fin k → ℝ) → ℝ := fun l z ↦ z l
    have hZ_law : ∀ l : Fin k, HasLaw (Z l) (gaussianReal 0 1) μ := fun l ↦
      { aemeasurable := (measurable_pi_apply l).aemeasurable
        map_eq := (measurePreserving_eval (fun _ : Fin k ↦ gaussianReal 0 1) l).map_eq }
    have hZ_gauss : ∀ l : Fin k, HasGaussianLaw (Z l) μ := fun l ↦ (hZ_law l).hasGaussianLaw
    have hZ_indep : iIndepFun Z μ := iIndepFun_pi (fun _ ↦ aemeasurable_id)
    have hZ_mean : ∀ l : Fin k, μ[Z l] = 0 := by
      intro l
      have hmap : ∫ x, id x ∂(μ.map (Z l)) = ∫ z, Z l z ∂μ :=
        integral_map (measurable_pi_apply l).aemeasurable aestronglyMeasurable_id
      rw [← hmap, (hZ_law l).map_eq]
      exact integral_id_gaussianReal
    have hZ_cov : ∀ l m : Fin k, cov[Z l, Z m; μ] = if l = m then 1 else 0 := by
      intro l m
      by_cases hlm : l = m
      · subst hlm
        rw [covariance_self (hZ_gauss l).aemeasurable,
          ← variance_id_map (measurable_pi_apply l).aemeasurable,
          (hZ_law l).map_eq, variance_id_gaussianReal]
        simp
      · rw [(hZ_indep.indepFun hlm).covariance_eq_zero (hZ_gauss l).memLp_two
          (hZ_gauss m).memLp_two]
        simp [hlm]
    let a := Real.sqrt (σSq * (1 - ρ))
    let b := Real.sqrt (σSq * (1 + ((k : ℝ) - 1) * ρ)) - a
    let α : Fin k → Fin k → ℝ := fun i l ↦ if l = i then a + b / (k : ℝ) else b / (k : ℝ)
    have hq_eq : ∀ i, equicorrelatedGaussianRV k σSq ρ i = fun z ↦ ∑ l : Fin k, α i l * Z l z :=
      fun i ↦ funext fun z ↦ equicorrelatedGaussianRV_eq_sum k σSq ρ i z
    have hq_gauss : ∀ i, HasGaussianLaw (equicorrelatedGaussianRV k σSq ρ i) μ := fun i ↦
      (equicorrelatedGaussianRV_hasGaussianLaw_joint k σSq ρ).eval i
    have hcov_pair : ∀ i j : Fin k,
        cov[equicorrelatedGaussianRV k σSq ρ i, equicorrelatedGaussianRV k σSq ρ j; μ] =
          ∑ l : Fin k, α i l * α j l := by
      intro i j
      rw [hq_eq i, hq_eq j,
        covariance_fun_sum_fun_sum (fun l ↦ (hZ_gauss l).memLp_two.const_mul (α i l))
          (fun m ↦ (hZ_gauss m).memLp_two.const_mul (α j m))]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      simp_rw [covariance_const_mul_left, covariance_const_mul_right, hZ_cov l]
      simp
    refine ⟨fun i ↦ (hq_gauss i).memLp_two, fun i ↦ ?_, fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · rw [hq_eq i, integral_finsetSum _ fun l _ ↦ (hZ_gauss l).integrable.const_mul (α i l)]
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      rw [integral_const_mul, hZ_mean l, mul_zero]
    · rw [← covariance_self (hq_gauss i).aemeasurable, hcov_pair i i]
      exact equicorrelatedGaussianRV_coeff_inner_same hk hσ hρ_low hρ_lt i
    · rw [hcov_pair i j]
      exact equicorrelatedGaussianRV_coeff_inner_ne hk hσ hρ_low hρ_lt hij
  · exact (equicorrelatedGaussianRV_hasGaussianLaw_joint k σSq ρ).eval i

end Equicorrelated

/-! ### Section 2: $(k, k')$ Stabilizing Code Based on Multiple Descriptions -/

section Lemma5MultipleDescriptions

/-- Multiple-description $(k, k')$ SNR-stabilizing code criterion under equicorrelated coding
noise with common variance $\sigma^2 > 0$ and pairwise correlation
$-\frac{1}{k - 1} < \rho \le 0$. -/
theorem lemma5_md_stabilizing_code {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (sys : LinearGaussianSystem) {k k' : ℕ}
    (hk : 2 ≤ k) (hk' : 1 ≤ k') (hk'k : k' ≤ k)
    {σSq ρ : ℝ} (hσ : 0 < σSq)
    (hρ_low : -(1 : ℝ) / ((k : ℝ) - 1) < ρ) (hρ_nonpos : ρ ≤ 0)
    {q : Fin k → Ω → ℝ} (hq : IsEquicorrelated q μ σSq ρ)
    (hS_pos : 0 < h2NormSq (sensitivity sys.plant sys.controller - 1))
    (hLy_pos :
      0 < h2NormSq (sys.controller.Ly * sys.plant.p21 * sensitivity sys.plant sys.controller))
    (hσ_bound :
      let S := sensitivity sys.plant sys.controller
      σSq < snr sys * (k' : ℝ) * h2NormSq (sys.controller.Ly * sys.plant.p21 * S) /
        (h2NormSq (S - 1) * (snr sys - h2NormSq (S - 1)) * (1 + ((k' : ℝ) - 1) * ρ))) :
    let S := sensitivity sys.plant sys.controller
    IsSnrStabilizingCode k k' (h2NormSq (S - 1))
      (fun I ↦ signalVar sys / Var[fun ω ↦ (∑ i ∈ I, q i ω) / (I.card : ℝ); μ]) := by
  intro S
  refine (isSnrStabilizingCode_iff k k' (h2NormSq (S - 1)) _).mpr ⟨hk', hk'k, fun I hI ↦ ?_⟩
  have hI_one : 1 ≤ I.card := le_trans hk' hI
  have hI_le_k : I.card ≤ k := by simpa using Finset.card_le_univ I
  have hI_pos : (0 : ℝ) < (I.card : ℝ) := by
    exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hI_one
  have hk'_pos : (0 : ℝ) < (k' : ℝ) := by
    exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hk'
  have h1ρ_I : 0 < 1 + ((I.card : ℝ) - 1) * ρ := one_add_pred_mul_pos hI_one hI_le_k hk hρ_low
  have h1ρ_k' : 0 < 1 + ((k' : ℝ) - 1) * ρ := one_add_pred_mul_pos hk' hk'k hk hρ_low
  have hvar_I := variance_avg_equicorrelated hq I hI_one
  have hvar_pos : 0 < Var[fun ω ↦ (∑ i ∈ I, q i ω) / (I.card : ℝ); μ] := by
    rw [hvar_I]; exact mul_pos (div_pos hσ hI_pos) h1ρ_I
  have hcard_le : (k' : ℝ) ≤ (I.card : ℝ) := by exact_mod_cast hI
  have h1ρ_le : 1 + ((I.card : ℝ) - 1) * ρ ≤ 1 + ((k' : ℝ) - 1) * ρ := by
    have : ((I.card : ℝ) - 1) * ρ ≤ ((k' : ℝ) - 1) * ρ :=
      mul_le_mul_of_nonpos_right (by linarith) hρ_nonpos
    linarith
  have hvar_le :
      Var[fun ω ↦ (∑ i ∈ I, q i ω) / (I.card : ℝ); μ] ≤
        (σSq / (k' : ℝ)) * (1 + ((k' : ℝ) - 1) * ρ) := by
    rw [hvar_I]
    exact mul_le_mul (div_le_div_of_nonneg_left hσ.le hk'_pos hcard_le)
      h1ρ_le h1ρ_I.le (div_pos hσ hk'_pos).le
  have hsnr_gt : h2NormSq (S - 1) < snr sys := snr_gt_sensitivity_sub_one_sq sys hLy_pos
  have hsnr_sub_pos : 0 < snr sys - h2NormSq (S - 1) := sub_pos.mpr hsnr_gt
  have hsv := signalVar_eq_of_snr_gt sys hsnr_gt
  have hD_pos :
      0 < h2NormSq (S - 1) * (snr sys - h2NormSq (S - 1)) * (1 + ((k' : ℝ) - 1) * ρ) :=
    mul_pos (mul_pos hS_pos hsnr_sub_pos) h1ρ_k'
  have hσ_mul :
      σSq * (h2NormSq (S - 1) * (snr sys - h2NormSq (S - 1)) * (1 + ((k' : ℝ) - 1) * ρ)) <
        snr sys * (k' : ℝ) * h2NormSq (sys.controller.Ly * sys.plant.p21 * S) :=
    (lt_div_iff₀ hD_pos).mp hσ_bound
  have hprod_lt :
      h2NormSq (S - 1) * Var[fun ω ↦ (∑ i ∈ I, q i ω) / (I.card : ℝ); μ] < signalVar sys := by
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left hvar_le hS_pos.le) ?_
    rw [hsv]
    have hscale : (0 : ℝ) < (k' : ℝ) * (snr sys - h2NormSq (S - 1)) :=
      mul_pos hk'_pos hsnr_sub_pos
    refine lt_of_mul_lt_mul_left ?_ hscale.le
    have hlhs :
        (k' : ℝ) * (snr sys - h2NormSq (S - 1)) *
          (h2NormSq (S - 1) * ((σSq / (k' : ℝ)) * (1 + ((k' : ℝ) - 1) * ρ))) =
        σSq * (h2NormSq (S - 1) * (snr sys - h2NormSq (S - 1)) * (1 + ((k' : ℝ) - 1) * ρ)) := by
      field_simp [hk'_pos.ne']
    have hrhs :
        (k' : ℝ) * (snr sys - h2NormSq (S - 1)) *
          (snr sys * (snr sys - h2NormSq (S - 1))⁻¹ *
            h2NormSq (sys.controller.Ly * sys.plant.p21 * S)) =
        snr sys * (k' : ℝ) * h2NormSq (sys.controller.Ly * sys.plant.p21 * S) := by
      field_simp [hsnr_sub_pos.ne']
    rw [hlhs, hrhs]
    exact hσ_mul
  exact (lt_div_iff₀ hvar_pos).mpr hprod_lt

/-- Boundary weak multiple-description $(k, k')$ stabilizing code criterion when $\sigma^2$
satisfies the non-strict variance upper bound. -/
theorem lemma5_md_stabilizing_code_weak {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (sys : LinearGaussianSystem) {k k' : ℕ}
    (hk : 2 ≤ k) (hk' : 1 ≤ k') (hk'k : k' ≤ k)
    {σSq ρ : ℝ} (hσ : 0 < σSq)
    (hρ_low : -(1 : ℝ) / ((k : ℝ) - 1) < ρ) (hρ_nonpos : ρ ≤ 0)
    {q : Fin k → Ω → ℝ} (hq : IsEquicorrelated q μ σSq ρ)
    (hS_pos : 0 < h2NormSq (sensitivity sys.plant sys.controller - 1))
    (hLy_pos :
      0 < h2NormSq (sys.controller.Ly * sys.plant.p21 * sensitivity sys.plant sys.controller))
    (hσ_bound :
      let S := sensitivity sys.plant sys.controller
      σSq ≤ snr sys * (k' : ℝ) * h2NormSq (sys.controller.Ly * sys.plant.p21 * S) /
        (h2NormSq (S - 1) * (snr sys - h2NormSq (S - 1)) * (1 + ((k' : ℝ) - 1) * ρ))) :
    let S := sensitivity sys.plant sys.controller
    IsSnrStabilizingCodeWeak k k' (h2NormSq (S - 1))
      (fun I ↦ signalVar sys / Var[fun ω ↦ (∑ i ∈ I, q i ω) / (I.card : ℝ); μ]) := by
  intro S
  refine (isSnrStabilizingCodeWeak_iff k k' (h2NormSq (S - 1)) _).mpr ⟨hk', hk'k, fun I hI ↦ ?_⟩
  have hI_one : 1 ≤ I.card := le_trans hk' hI
  have hI_le_k : I.card ≤ k := by simpa using Finset.card_le_univ I
  have hI_pos : (0 : ℝ) < (I.card : ℝ) := by
    exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hI_one
  have hk'_pos : (0 : ℝ) < (k' : ℝ) := by
    exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hk'
  have h1ρ_I : 0 < 1 + ((I.card : ℝ) - 1) * ρ := one_add_pred_mul_pos hI_one hI_le_k hk hρ_low
  have h1ρ_k' : 0 < 1 + ((k' : ℝ) - 1) * ρ := one_add_pred_mul_pos hk' hk'k hk hρ_low
  have hvar_I := variance_avg_equicorrelated hq I hI_one
  have hvar_pos : 0 < Var[fun ω ↦ (∑ i ∈ I, q i ω) / (I.card : ℝ); μ] := by
    rw [hvar_I]; exact mul_pos (div_pos hσ hI_pos) h1ρ_I
  have hcard_le : (k' : ℝ) ≤ (I.card : ℝ) := by exact_mod_cast hI
  have h1ρ_le : 1 + ((I.card : ℝ) - 1) * ρ ≤ 1 + ((k' : ℝ) - 1) * ρ := by
    have : ((I.card : ℝ) - 1) * ρ ≤ ((k' : ℝ) - 1) * ρ :=
      mul_le_mul_of_nonpos_right (by linarith) hρ_nonpos
    linarith
  have hvar_le :
      Var[fun ω ↦ (∑ i ∈ I, q i ω) / (I.card : ℝ); μ] ≤
        (σSq / (k' : ℝ)) * (1 + ((k' : ℝ) - 1) * ρ) := by
    rw [hvar_I]
    exact mul_le_mul (div_le_div_of_nonneg_left hσ.le hk'_pos hcard_le)
      h1ρ_le h1ρ_I.le (div_pos hσ hk'_pos).le
  have hsnr_gt : h2NormSq (S - 1) < snr sys := snr_gt_sensitivity_sub_one_sq sys hLy_pos
  have hsnr_sub_pos : 0 < snr sys - h2NormSq (S - 1) := sub_pos.mpr hsnr_gt
  have hsv := signalVar_eq_of_snr_gt sys hsnr_gt
  have hD_pos :
      0 < h2NormSq (S - 1) * (snr sys - h2NormSq (S - 1)) * (1 + ((k' : ℝ) - 1) * ρ) :=
    mul_pos (mul_pos hS_pos hsnr_sub_pos) h1ρ_k'
  have hσ_mul :
      σSq * (h2NormSq (S - 1) * (snr sys - h2NormSq (S - 1)) * (1 + ((k' : ℝ) - 1) * ρ)) ≤
        snr sys * (k' : ℝ) * h2NormSq (sys.controller.Ly * sys.plant.p21 * S) :=
    (le_div_iff₀ hD_pos).mp hσ_bound
  have hprod_le :
      h2NormSq (S - 1) * Var[fun ω ↦ (∑ i ∈ I, q i ω) / (I.card : ℝ); μ] ≤ signalVar sys := by
    refine le_trans (mul_le_mul_of_nonneg_left hvar_le hS_pos.le) ?_
    rw [hsv]
    have hscale : (0 : ℝ) < (k' : ℝ) * (snr sys - h2NormSq (S - 1)) :=
      mul_pos hk'_pos hsnr_sub_pos
    refine le_of_mul_le_mul_left ?_ hscale
    have hlhs :
        (k' : ℝ) * (snr sys - h2NormSq (S - 1)) *
          (h2NormSq (S - 1) * ((σSq / (k' : ℝ)) * (1 + ((k' : ℝ) - 1) * ρ))) =
        σSq * (h2NormSq (S - 1) * (snr sys - h2NormSq (S - 1)) * (1 + ((k' : ℝ) - 1) * ρ)) := by
      field_simp [hk'_pos.ne']
    have hrhs :
        (k' : ℝ) * (snr sys - h2NormSq (S - 1)) *
          (snr sys * (snr sys - h2NormSq (S - 1))⁻¹ *
            h2NormSq (sys.controller.Ly * sys.plant.p21 * S)) =
        snr sys * (k' : ℝ) * h2NormSq (sys.controller.Ly * sys.plant.p21 * S) := by
      field_simp [hsnr_sub_pos.ne']
    rw [hlhs, hrhs]
    exact hσ_mul
  exact (le_div_iff₀ hvar_pos).mpr hprod_le

/-- For $2 \le k' \le k$ and $-\frac{1}{k - 1} < \rho < 0$, negative correlation strictly
enlarges the maximum admissible single-description noise variance relative to independent
encodings ($\rho = 0$). -/
theorem lemma5_md_enlarges_noise_bound (sys : LinearGaussianSystem)
    {k k' : ℕ} (hk' : 2 ≤ k') (hk'k : k' ≤ k)
    {ρ : ℝ} (hρ_low : -(1 : ℝ) / ((k : ℝ) - 1) < ρ) (hρ_neg : ρ < 0)
    (hS_pos : 0 < h2NormSq (sensitivity sys.plant sys.controller - 1))
    (hLy_pos :
      0 < h2NormSq (sys.controller.Ly * sys.plant.p21 * sensitivity sys.plant sys.controller)) :
    let S := sensitivity sys.plant sys.controller
    snr sys * (k' : ℝ) * h2NormSq (sys.controller.Ly * sys.plant.p21 * S) /
        (h2NormSq (S - 1) * (snr sys - h2NormSq (S - 1))) <
      snr sys * (k' : ℝ) * h2NormSq (sys.controller.Ly * sys.plant.p21 * S) /
        (h2NormSq (S - 1) * (snr sys - h2NormSq (S - 1)) * (1 + ((k' : ℝ) - 1) * ρ)) := by
  intro S
  have hk_two : 2 ≤ k := le_trans hk' hk'k
  have hk'_one : 1 ≤ k' := by omega
  have hk'_pos : (0 : ℝ) < (k' : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le (by norm_num) hk'
  have hk'_sub_pos : (0 : ℝ) < (k' : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (k' : ℝ) := by exact_mod_cast hk'
    linarith
  have hsnr_gt : h2NormSq (S - 1) < snr sys := snr_gt_sensitivity_sub_one_sq sys hLy_pos
  have hsnr_pos : 0 < snr sys := lt_trans hS_pos hsnr_gt
  have hsnr_sub_pos : 0 < snr sys - h2NormSq (S - 1) := sub_pos.mpr hsnr_gt
  have hnum_pos :
      0 < snr sys * (k' : ℝ) * h2NormSq (sys.controller.Ly * sys.plant.p21 * S) :=
    mul_pos (mul_pos hsnr_pos hk'_pos) hLy_pos
  have hD₀_pos : 0 < h2NormSq (S - 1) * (snr sys - h2NormSq (S - 1)) :=
    mul_pos hS_pos hsnr_sub_pos
  have h1ρ_pos : 0 < 1 + ((k' : ℝ) - 1) * ρ := one_add_pred_mul_pos hk'_one hk'k hk_two hρ_low
  have h1ρ_lt_one : 1 + ((k' : ℝ) - 1) * ρ < 1 := by
    have : ((k' : ℝ) - 1) * ρ < 0 := mul_neg_of_pos_of_neg hk'_sub_pos hρ_neg
    linarith
  have hD_lt :
      h2NormSq (S - 1) * (snr sys - h2NormSq (S - 1)) * (1 + ((k' : ℝ) - 1) * ρ) <
        h2NormSq (S - 1) * (snr sys - h2NormSq (S - 1)) := by
    simpa only [mul_one] using mul_lt_mul_of_pos_left h1ρ_lt_one hD₀_pos
  exact div_lt_div_of_pos_left hnum_pos (mul_pos hD₀_pos h1ρ_pos) hD_lt

/-- Joint intended-domain non-vacuity witness: on `example1LinearGaussianSystem`, for any
$2 \le k' \le k$ and $-\frac{1}{k - 1} < \rho < 1$ with $\rho \le 0$, there exists an explicit
product-Gaussian probability space and jointly Gaussian equicorrelated noise family forming a
$(k, k')$ SNR-stabilizing code. -/
theorem example1_lemma5_md_stabilizing_code_witness {k k' : ℕ} (hk : 2 ≤ k) (hk' : 1 ≤ k')
    (hk'k : k' ≤ k) {ρ : ℝ} (hρ_low : -(1 : ℝ) / ((k : ℝ) - 1) < ρ)
    (hρ_nonpos : ρ ≤ 0) :
    let S := sensitivity example1LinearGaussianSystem.plant example1LinearGaussianSystem.controller
    let μ : Measure (Fin k → ℝ) := Measure.pi (fun _ : Fin k ↦ gaussianReal 0 1)
    ∃ (σSq : ℝ) (q : Fin k → (Fin k → ℝ) → ℝ),
      0 < σSq ∧
        IsEquicorrelated q μ σSq ρ ∧
        (∀ i, HasGaussianLaw (q i) μ) ∧
        IsSnrStabilizingCode k k' (h2NormSq (S - 1))
          (fun I ↦ signalVar example1LinearGaussianSystem /
            Var[fun ω ↦ (∑ i ∈ I, q i ω) / (I.card : ℝ); μ]) := by
  intro S μ
  have hS_stable : IsDiscreteStable S := example1_isInternallyStable.2.1
  have hS_sub_stable : IsDiscreteStable (S - 1) :=
    isDiscreteStable_sub hS_stable isDiscreteStable_one
  have hS_sub_ne : S - 1 ≠ 0 := by
    intro h0
    have hS1 : S = 1 := sub_eq_zero.mp h0
    have hinv := congrArg Inv.inv hS1
    change (sensitivity example1Plant example1Controller)⁻¹ = 1⁻¹ at hinv
    have hLw : example1Controller.Lw = 0 := rfl
    rw [sensitivity_def, hLw, zero_mul, sub_zero, inv_inv, inv_one] at hinv
    have hzero : example1Plant.p22 * example1Controller.F * example1Controller.Ly = 0 := by
      linear_combination -hinv
    have hF : example1Controller.F = 1 := rfl
    rw [hF, mul_one] at hzero
    rcases mul_eq_zero.mp hzero with hp22 | hLy
    · have hp22_val :
          example1Plant.p22 =
            RatFunc.C 0.165 / ((RatFunc.X - 2) * (RatFunc.X - RatFunc.C 0.5789)) := rfl
      have hp_eq :
          example1Plant.p22 =
            algebraMap (Polynomial ℝ) (RatFunc ℝ) (Polynomial.C 0.165) /
              algebraMap (Polynomial ℝ) (RatFunc ℝ)
                ((Polynomial.X - Polynomial.C 2) * (Polynomial.X - Polynomial.C 0.5789)) := by
        rw [hp22_val]
        simp only [map_mul, map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C, map_ofNat]
      rw [hp_eq, div_eq_zero_iff] at hp22
      rcases hp22 with hnum | hden
      · have hev := congrArg (Polynomial.eval 0)
          (RatFunc.algebraMap_injective ℝ (hnum.trans (map_zero _).symm))
        simp at hev
        norm_num at hev
      · have hev := congrArg (Polynomial.eval 0)
          (RatFunc.algebraMap_injective ℝ (hden.trans (map_zero _).symm))
        simp at hev
        norm_num at hev
    · have hLy_val :
          example1Controller.Ly =
            (RatFunc.C ((2 * 0.5789 - (2 + 0.5789) ^ 2) / 0.165) * RatFunc.X +
              RatFunc.C ((2 * 0.5789 * (2 + 0.5789)) / 0.165)) /
              (RatFunc.X + RatFunc.C (2 + 0.5789)) := rfl
      have hLy_eq :
          example1Controller.Ly =
            algebraMap (Polynomial ℝ) (RatFunc ℝ)
                (Polynomial.C ((2 * 0.5789 - (2 + 0.5789) ^ 2) / 0.165) * Polynomial.X +
                  Polynomial.C ((2 * 0.5789 * (2 + 0.5789)) / 0.165)) /
              algebraMap (Polynomial ℝ) (RatFunc ℝ)
                (Polynomial.X + Polynomial.C (2 + 0.5789)) := by
        rw [hLy_val]
        simp only [map_add, map_mul, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
      rw [hLy_eq, div_eq_zero_iff] at hLy
      rcases hLy with hnum | hden
      · have hev := congrArg (Polynomial.eval 0)
          (RatFunc.algebraMap_injective ℝ (hnum.trans (map_zero _).symm))
        simp at hev
        norm_num at hev
      · have hev := congrArg (Polynomial.eval 0)
          (RatFunc.algebraMap_injective ℝ (hden.trans (map_zero _).symm))
        simp at hev
        norm_num at hev
  have hS_pos : 0 < h2NormSq (S - 1) := h2NormSq_pos_of_ne_zero hS_sub_stable hS_sub_ne
  have hLy_pos :
      0 < h2NormSq (example1LinearGaussianSystem.controller.Ly *
        example1LinearGaussianSystem.plant.p21 * S) :=
    example1_transferWFromD_h2NormSq_pos
  have hk'_pos : (0 : ℝ) < (k' : ℝ) := by
    exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hk'
  have h1ρ_k' : 0 < 1 + ((k' : ℝ) - 1) * ρ := one_add_pred_mul_pos hk' hk'k hk hρ_low
  have hsnr_gt : h2NormSq (S - 1) < snr example1LinearGaussianSystem :=
    snr_gt_sensitivity_sub_one_sq example1LinearGaussianSystem hLy_pos
  have hsnr_pos : 0 < snr example1LinearGaussianSystem := lt_trans hS_pos hsnr_gt
  have hsnr_sub_pos : 0 < snr example1LinearGaussianSystem - h2NormSq (S - 1) :=
    sub_pos.mpr hsnr_gt
  let σMax :=
    snr example1LinearGaussianSystem * (k' : ℝ) *
      h2NormSq (example1LinearGaussianSystem.controller.Ly *
        example1LinearGaussianSystem.plant.p21 * S) /
      (h2NormSq (S - 1) * (snr example1LinearGaussianSystem - h2NormSq (S - 1)) *
        (1 + ((k' : ℝ) - 1) * ρ))
  have hσMax_pos : 0 < σMax :=
    div_pos (mul_pos (mul_pos hsnr_pos hk'_pos) hLy_pos)
      (mul_pos (mul_pos hS_pos hsnr_sub_pos) h1ρ_k')
  let σSq := σMax / 2
  have hσ_pos : 0 < σSq := half_pos hσMax_pos
  have hρ_lt : ρ < 1 := lt_of_le_of_lt hρ_nonpos zero_lt_one
  obtain ⟨q, hq_eq, hq_gauss⟩ := exists_equicorrelated_gaussian hk hσ_pos hρ_low hρ_lt
  refine ⟨σSq, q, hσ_pos, hq_eq, hq_gauss,
    lemma5_md_stabilizing_code example1LinearGaussianSystem hk hk' hk'k hσ_pos hρ_low hρ_nonpos
      hq_eq hS_pos hLy_pos (half_lt_self hσMax_pos)⟩

end Lemma5MultipleDescriptions

/-! ### Section 3: Pradhan–Puri–Ramchandran Sum-Rate Formula and Specializations -/

section SumRateFormula

/-- Per-description coding rate $R = R_S / k$ of a symmetric $(k, k')$ Gaussian multiple-description
code with noise variance $\sigma^2$ and correlation coefficient $\rho$. -/
noncomputable def mdPerDescRate (k k' : ℕ) (σSq ρ : ℝ) : ℝ :=
  (1 / (2 * (k' : ℝ))) *
      Real.logb 2 (((k' : ℝ) + σSq * (1 + ((k' : ℝ) - 1) * ρ)) / (σSq * (1 - ρ))) +
    (1 / (2 * (k : ℝ))) * Real.logb 2 ((1 - ρ) / (1 + ((k : ℝ) - 1) * ρ))

/-- Unfolding characterization of `mdPerDescRate`. -/
theorem mdPerDescRate_def (k k' : ℕ) (σSq ρ : ℝ) :
    mdPerDescRate k k' σSq ρ =
      (1 / (2 * (k' : ℝ))) *
          Real.logb 2 (((k' : ℝ) + σSq * (1 + ((k' : ℝ) - 1) * ρ)) / (σSq * (1 - ρ))) +
        (1 / (2 * (k : ℝ))) * Real.logb 2 ((1 - ρ) / (1 + ((k : ℝ) - 1) * ρ)) :=
  rfl

/-- Symmetric $k$-description Gaussian multiple-description sum-rate $R_S = k R$. -/
noncomputable def mdSumRate (k k' : ℕ) (σSq ρ : ℝ) : ℝ :=
  (k : ℝ) * mdPerDescRate k k' σSq ρ

/-- Unfolding characterization of `mdSumRate`. -/
theorem mdSumRate_def (k k' : ℕ) (σSq ρ : ℝ) :
    mdSumRate k k' σSq ρ = (k : ℝ) * mdPerDescRate k k' σSq ρ :=
  rfl

/-- Shannon's $k$-description Gaussian rate-distortion lower bound
$\frac{1}{2}\log_2\bigl(1 + \frac{k}{\sigma^2(1 + (k - 1)\rho)}\bigr)$. -/
noncomputable def shannonJointGaussianRate (k : ℕ) (σSq ρ : ℝ) : ℝ :=
  (1 / 2 : ℝ) *
    Real.logb 2 (((k : ℝ) + σSq * (1 + ((k : ℝ) - 1) * ρ)) /
      (σSq * (1 + ((k : ℝ) - 1) * ρ)))

/-- Unfolding characterization of `shannonJointGaussianRate`. -/
theorem shannonJointGaussianRate_def (k : ℕ) (σSq ρ : ℝ) :
    shannonJointGaussianRate k σSq ρ =
      (1 / 2 : ℝ) *
        Real.logb 2 (((k : ℝ) + σSq * (1 + ((k : ℝ) - 1) * ρ)) /
          (σSq * (1 + ((k : ℝ) - 1) * ρ))) :=
  rfl

/-- When $k' = k \ge 2$, the symmetric multiple-description sum-rate coincides with Shannon's
joint $k$-description Gaussian rate-distortion bound. -/
theorem mdSumRate_eq_shannon_of_eq {k : ℕ} (hk : 2 ≤ k) {σSq ρ : ℝ}
    (hσ : 0 < σSq) (hρ_low : -(1 : ℝ) / ((k : ℝ) - 1) < ρ) (hρ_nonpos : ρ ≤ 0) :
    mdSumRate k k σSq ρ = shannonJointGaussianRate k σSq ρ := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le (by norm_num) hk
  have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
  have h1ρ_sub : 0 < 1 - ρ := by linarith
  have h1ρ_k : 0 < 1 + ((k : ℝ) - 1) * ρ := one_add_pred_mul_pos (by omega) le_rfl hk hρ_low
  have hX_pos : 0 < ((k : ℝ) + σSq * (1 + ((k : ℝ) - 1) * ρ)) / (σSq * (1 - ρ)) :=
    div_pos (by positivity) (mul_pos hσ h1ρ_sub)
  have hY_pos : 0 < (1 - ρ) / (1 + ((k : ℝ) - 1) * ρ) := div_pos h1ρ_sub h1ρ_k
  rw [mdSumRate_def, mdPerDescRate_def, shannonJointGaussianRate_def]
  have hlin :
      (k : ℝ) *
          ((1 / (2 * (k : ℝ))) *
              Real.logb 2 (((k : ℝ) + σSq * (1 + ((k : ℝ) - 1) * ρ)) / (σSq * (1 - ρ))) +
            (1 / (2 * (k : ℝ))) * Real.logb 2 ((1 - ρ) / (1 + ((k : ℝ) - 1) * ρ))) =
        (1 / 2 : ℝ) *
          (Real.logb 2 (((k : ℝ) + σSq * (1 + ((k : ℝ) - 1) * ρ)) / (σSq * (1 - ρ))) +
            Real.logb 2 ((1 - ρ) / (1 + ((k : ℝ) - 1) * ρ))) := by
    field_simp [hk_ne]
  rw [hlin, ← Real.logb_mul hX_pos.ne' hY_pos.ne']
  congr 2
  field_simp [hσ.ne', h1ρ_sub.ne', h1ρ_k.ne']

/-- When $k' = 1$ and $\rho = 0$, the symmetric multiple-description sum-rate reduces to the
independent-encoding sum-rate $\frac{k}{2}\log_2(1 + 1/\sigma^2)$. -/
theorem mdSumRate_eq_indep_of_one_zero {k : ℕ} (hk : 1 ≤ k) {σSq : ℝ} (hσ : 0 < σSq) :
    mdSumRate k 1 σSq 0 = ((k : ℝ) / 2) * Real.logb 2 (1 + 1 / σSq) := by
  have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hk).ne'
  rw [mdSumRate_def, mdPerDescRate_def]
  simp only [Nat.cast_one, sub_self, add_zero, mul_one, sub_zero, div_one, Real.logb_one, mul_zero]
  have harg : (1 + σSq) / σSq = 1 + 1 / σSq := by field_simp [hσ.ne']; ring
  rw [harg]
  ring

/-- For $k = 2$ and $k' = 1$, the symmetric multiple-description sum-rate reduces to Ozarow's
1980 two-channel Gaussian multiple-description sum-rate
$\frac{1}{2}\log_2\bigl(\frac{(1 + \sigma^2)^2}{\sigma^4 (1 - \rho^2)}\bigr)$. -/
theorem mdSumRate_eq_ozarow_two {σSq ρ : ℝ}
    (hσ : 0 < σSq) (hρ_low : -1 < ρ) (hρ_nonpos : ρ ≤ 0) :
    mdSumRate 2 1 σSq ρ =
      (1 / 2 : ℝ) * Real.logb 2 ((1 + σSq) ^ 2 / (σSq ^ 2 * (1 - ρ ^ 2))) := by
  have h1ρ_sub : 0 < 1 - ρ := by linarith
  have h1ρ_add : 0 < 1 + ρ := by linarith
  have hU_pos : 0 < (1 + σSq) / (σSq * (1 - ρ)) :=
    div_pos (by linarith) (mul_pos hσ h1ρ_sub)
  have hV_pos : 0 < (1 - ρ) / (1 + ρ) := div_pos h1ρ_sub h1ρ_add
  rw [mdSumRate_def, mdPerDescRate_def]
  norm_num only [Nat.cast_ofNat, sub_self, zero_mul, add_zero, mul_one, one_mul]
  have hlin :
      (2 : ℝ) *
          ((1 / 2 : ℝ) * Real.logb 2 ((1 + σSq) / (σSq * (1 - ρ))) +
            (1 / 4 : ℝ) * Real.logb 2 ((1 - ρ) / (1 + ρ))) =
        (1 / 2 : ℝ) *
          (2 * Real.logb 2 ((1 + σSq) / (σSq * (1 - ρ))) +
            Real.logb 2 ((1 - ρ) / (1 + ρ))) := by
    ring
  rw [hlin]
  have hpow :
      (2 : ℝ) * Real.logb 2 ((1 + σSq) / (σSq * (1 - ρ))) =
        Real.logb 2 (((1 + σSq) / (σSq * (1 - ρ))) ^ 2) := by
    rw [Real.logb_pow]; norm_num
  rw [hpow, ← Real.logb_mul (pow_pos hU_pos 2).ne' hV_pos.ne']
  congr 2
  have hdiff_sq : 1 - ρ ^ 2 ≠ 0 := by nlinarith
  field_simp [hσ.ne', h1ρ_sub.ne', h1ρ_add.ne', hdiff_sq]
  ring

/-- For all $2 \le k$, $1 \le k' \le k$, $\sigma^2 > 0$, and $-\frac{1}{k - 1} < \rho \le 0$,
the symmetric multiple-description sum-rate is at least Shannon's $k$-description Gaussian
rate-distortion lower bound. -/
theorem mdSumRate_ge_shannon {k k' : ℕ} (hk : 2 ≤ k) (hk' : 1 ≤ k') (hk'k : k' ≤ k)
    {σSq ρ : ℝ} (hσ : 0 < σSq) (hρ_low : -(1 : ℝ) / ((k : ℝ) - 1) < ρ) (hρ_nonpos : ρ ≤ 0) :
    shannonJointGaussianRate k σSq ρ ≤ mdSumRate k k' σSq ρ := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le (by norm_num) hk
  have hk'_pos : (0 : ℝ) < (k' : ℝ) := by
    exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hk'
  have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
  have hk'_ne : (k' : ℝ) ≠ 0 := hk'_pos.ne'
  have h1ρ_sub : 0 < 1 - ρ := by linarith
  have h1ρ_k : 0 < 1 + ((k : ℝ) - 1) * ρ := one_add_pred_mul_pos (by omega) le_rfl hk hρ_low
  have h1ρ_k' : 0 < 1 + ((k' : ℝ) - 1) * ρ := one_add_pred_mul_pos hk' hk'k hk hρ_low
  let A := ((k' : ℝ) + σSq * (1 + ((k' : ℝ) - 1) * ρ)) / (σSq * (1 - ρ))
  let B := (1 - ρ) / (1 + ((k : ℝ) - 1) * ρ)
  let D := ((k : ℝ) + σSq * (1 + ((k : ℝ) - 1) * ρ)) / (σSq * (1 - ρ))
  have hA_pos : 0 < A := div_pos (by positivity) (mul_pos hσ h1ρ_sub)
  have hB_pos : 0 < B := div_pos h1ρ_sub h1ρ_k
  have hD_pos : 0 < D := div_pos (by positivity) (mul_pos hσ h1ρ_sub)
  let w₁ : ℝ := (k' : ℝ) / (k : ℝ)
  let w₂ : ℝ := 1 - w₁
  have hw₁ : 0 ≤ w₁ := div_nonneg hk'_pos.le hk_pos.le
  have hw₂ : 0 ≤ w₂ := sub_nonneg.mpr ((div_le_one hk_pos).mpr (by exact_mod_cast hk'k))
  have hw_sum : w₁ + w₂ = 1 := by ring
  have hamgm := Real.geom_mean_le_arith_mean2_weighted hw₁ hw₂ hD_pos.le zero_le_one hw_sum
  rw [Real.one_rpow, mul_one, mul_one] at hamgm
  have hcomb_eq : w₁ * D + w₂ = A := by
    dsimp [w₁, w₂, D, A]
    field_simp [hk_ne, hσ.ne', h1ρ_sub.ne']
    ring
  rw [hcomb_eq] at hamgm
  have hlog_le : Real.logb 2 (D ^ w₁) ≤ Real.logb 2 A :=
    Real.logb_le_logb_of_le one_lt_two (Real.rpow_pos_of_pos hD_pos w₁) hamgm
  rw [Real.logb_rpow_eq_mul_logb_of_pos hD_pos] at hlog_le
  have hscale_pos : 0 < (k : ℝ) / (2 * (k' : ℝ)) := div_pos hk_pos (by positivity)
  have hscaled := mul_le_mul_of_nonneg_left hlog_le hscale_pos.le
  have hcoeff : ((k : ℝ) / (2 * (k' : ℝ))) * w₁ = 1 / 2 := by
    dsimp [w₁]; field_simp [hk_ne, hk'_ne]
  rw [← mul_assoc, hcoeff] at hscaled
  rw [shannonJointGaussianRate_def, mdSumRate_def, mdPerDescRate_def]
  have hC_eq :
      ((k : ℝ) + σSq * (1 + ((k : ℝ) - 1) * ρ)) / (σSq * (1 + ((k : ℝ) - 1) * ρ)) = D * B := by
    dsimp [D, B]; field_simp [hσ.ne', h1ρ_sub.ne', h1ρ_k.ne']
  rw [hC_eq, Real.logb_mul hD_pos.ne' hB_pos.ne']
  have hsum_eq :
      (k : ℝ) * ((1 / (2 * (k' : ℝ))) * Real.logb 2 A + (1 / (2 * (k : ℝ))) * Real.logb 2 B) =
        ((k : ℝ) / (2 * (k' : ℝ))) * Real.logb 2 A + (1 / 2 : ℝ) * Real.logb 2 B := by
    field_simp [hk_ne, hk'_ne]
  rw [hsum_eq]
  change (1 / 2 : ℝ) * (Real.logb 2 D + Real.logb 2 B) ≤ _
  linarith

/-- Closed-form evaluation of `mdPerDescRate` at $(k, k', \sigma^2, \rho) = (2, 1, 1, 0)$. -/
theorem mdPerDescRate_two_one_one_zero : mdPerDescRate 2 1 1 0 = 1 / 2 := by
  rw [mdPerDescRate_def]
  norm_num

/-- Closed-form evaluation of `mdPerDescRate` at $(k, k', \sigma^2, \rho) = (2, 2, 1, 0)$. -/
theorem mdPerDescRate_two_two_one_zero :
    mdPerDescRate 2 2 1 0 = (1 / 4 : ℝ) * Real.logb 2 3 := by
  rw [mdPerDescRate_def]
  norm_num

/-- Closed-form evaluation of `shannonJointGaussianRate` at $(k, \sigma^2, \rho) = (2, 1, 0)$. -/
theorem shannonJointGaussianRate_two_one_zero :
    shannonJointGaussianRate 2 1 0 = (1 / 2 : ℝ) * Real.logb 2 3 := by
  rw [shannonJointGaussianRate_def]
  norm_num

/-- Counterexample demonstrating that the unscaled per-description rate expression
(`mdPerDescRate`) omits the leading factor of $k$ and falls strictly below Shannon's $k$-description
Gaussian rate-distortion lower bound at $(k, \sigma^2, \rho) = (2, 1, 0)$ for both $k' = 1$
($\frac{1}{2} < \frac{1}{2}\log_2 3$) and $k' = 2$
($\frac{1}{4}\log_2 3 < \frac{1}{2}\log_2 3$). -/
theorem errata_eq28_missing_factor_k :
    mdPerDescRate 2 1 1 0 < shannonJointGaussianRate 2 1 0 ∧
      mdPerDescRate 2 2 1 0 < shannonJointGaussianRate 2 1 0 := by
  rw [mdPerDescRate_two_one_one_zero, mdPerDescRate_two_two_one_zero,
    shannonJointGaussianRate_two_one_zero]
  have hlog3_gt_one : 1 < Real.logb 2 3 := by
    rw [← Real.logb_self_eq_one one_lt_two]
    exact Real.logb_lt_logb one_lt_two zero_lt_two (by norm_num)
  have hlog3_pos : 0 < Real.logb 2 3 := zero_lt_one.trans hlog3_gt_one
  exact ⟨by linarith, by linarith⟩

end SumRateFormula

/-! ### Section 4: Subtractively Dithered Scalar Quantization and Simulation Study -/

section SubtractiveDithering

/-- Uniform scalar mid-tread quantizer $\mathcal{Q}_\Delta(x) = \Delta \lfloor x / \Delta +
1 / 2 \rfloor$ with step size $\Delta$. -/
noncomputable def uniformQuantizer (Δ x : ℝ) : ℝ :=
  Δ * (⌊x / Δ + 1 / 2⌋ : ℝ)

/-- Unfolding characterization of `uniformQuantizer`. -/
theorem uniformQuantizer_def (Δ x : ℝ) :
    uniformQuantizer Δ x = Δ * (⌊x / Δ + 1 / 2⌋ : ℝ) :=
  rfl

/-- Subtractively dithered scalar quantizer $w = \mathcal{Q}_\Delta(v + \xi) - \xi$
with step size $\Delta$, source input $v$, and dither $\xi$. -/
noncomputable def subDitherQuantize (Δ v ξ : ℝ) : ℝ :=
  uniformQuantizer Δ (v + ξ) - ξ

/-- Unfolding characterization of `subDitherQuantize`. -/
theorem subDitherQuantize_def (Δ v ξ : ℝ) :
    subDitherQuantize Δ v ξ = uniformQuantizer Δ (v + ξ) - ξ :=
  rfl

/-- Reconstruction error $e = (\mathcal{Q}_\Delta(v + \xi) - \xi) - v$ of the subtractively
dithered scalar quantizer. -/
noncomputable def subDitherError (Δ v ξ : ℝ) : ℝ :=
  subDitherQuantize Δ v ξ - v

/-- Unfolding characterization of `subDitherError`. -/
theorem subDitherError_def (Δ v ξ : ℝ) :
    subDitherError Δ v ξ = subDitherQuantize Δ v ξ - v :=
  rfl

/-- Equivalent form $e(\Delta, v, \xi) = \mathcal{Q}_\Delta(v + \xi) - (v + \xi)$. -/
theorem subDitherError_eq (Δ v ξ : ℝ) :
    subDitherError Δ v ξ = uniformQuantizer Δ (v + ξ) - (v + ξ) := by
  rw [subDitherError_def, subDitherQuantize_def]
  ring

private def quantizerResidual (Δ x : ℝ) : ℝ :=
  uniformQuantizer Δ x - x

private lemma subDitherError_eq_quantizerResidual (Δ v ξ : ℝ) :
    subDitherError Δ v ξ = quantizerResidual Δ (v + ξ) :=
  subDitherError_eq Δ v ξ

private lemma quantizerResidual_periodic {Δ : ℝ} (hΔ : 0 < Δ) :
    Function.Periodic (quantizerResidual Δ) Δ := by
  intro x
  dsimp [quantizerResidual]
  rw [uniformQuantizer_def, uniformQuantizer_def]
  have hdiv : (x + Δ) / Δ + 1 / 2 = (x / Δ + 1 / 2) + 1 := by
    field_simp [hΔ.ne']; ring
  rw [hdiv, Int.floor_add_one, Int.cast_add, Int.cast_one]
  ring

private lemma quantizerResidual_sq_periodic {Δ : ℝ} (hΔ : 0 < Δ) :
    Function.Periodic (fun x ↦ quantizerResidual Δ x ^ 2) Δ := by
  intro x
  dsimp only
  rw [quantizerResidual_periodic hΔ x]

private lemma quantizerResidual_eqOn_Ioo {Δ : ℝ} (hΔ : 0 < Δ) :
    (Set.Ioo (-Δ / 2) (Δ / 2)).EqOn (quantizerResidual Δ) (fun x ↦ -x) := by
  intro x hx
  rcases hx with ⟨hx_lo, hx_hi⟩
  have h1 : 0 < x / Δ + 1 / 2 := by
    have : -1 / 2 < x / Δ := by
      rw [lt_div_iff₀ hΔ]; linarith
    linarith
  have h2 : x / Δ + 1 / 2 < 1 := by
    have : x / Δ < 1 / 2 := by
      rw [div_lt_iff₀ hΔ]; linarith
    linarith
  have hfl : ⌊x / Δ + 1 / 2⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨h1.le, h2⟩
  dsimp [quantizerResidual]
  rw [uniformQuantizer_def, hfl]
  simp

/-- Periodicity of `subDitherError` in the source value $v$ with period $\Delta > 0$. -/
theorem subDitherError_periodic_source {Δ : ℝ} (hΔ : 0 < Δ) (v ξ : ℝ) :
    subDitherError Δ (v + Δ) ξ = subDitherError Δ v ξ := by
  rw [subDitherError_eq_quantizerResidual, subDitherError_eq_quantizerResidual,
    show v + Δ + ξ = (v + ξ) + Δ by ring, quantizerResidual_periodic hΔ]

/-- Uniform bound $|e(\Delta, v, \xi)| \le \Delta / 2$ for all $\Delta > 0$ and
$v, \xi \in \mathbb{R}$. -/
theorem abs_subDitherError_le {Δ : ℝ} (hΔ : 0 < Δ) (v ξ : ℝ) :
    |subDitherError Δ v ξ| ≤ Δ / 2 := by
  rw [subDitherError_eq, uniformQuantizer_def]
  set u := (v + ξ) / Δ
  have hvξ : v + ξ = Δ * u := by dsimp [u]; field_simp [hΔ.ne']
  have hfl_le : (⌊u + 1 / 2⌋ : ℝ) ≤ u + 1 / 2 := Int.floor_le (u + 1 / 2)
  have hlt_fl : u + 1 / 2 - 1 < (⌊u + 1 / 2⌋ : ℝ) := Int.sub_one_lt_floor (u + 1 / 2)
  have hdiff_lo : -(1 / 2) ≤ (⌊u + 1 / 2⌋ : ℝ) - u := by linarith
  have hdiff_hi : (⌊u + 1 / 2⌋ : ℝ) - u ≤ 1 / 2 := by linarith
  have hmul_lo : Δ * (-(1 / 2)) ≤ Δ * ((⌊u + 1 / 2⌋ : ℝ) - u) :=
    mul_le_mul_of_nonneg_left hdiff_lo hΔ.le
  have hmul_hi : Δ * ((⌊u + 1 / 2⌋ : ℝ) - u) ≤ Δ * (1 / 2) :=
    mul_le_mul_of_nonneg_left hdiff_hi hΔ.le
  rw [hvξ, ← mul_sub]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Measurability of the subtractively dithered quantization error in the dither variable $\xi$. -/
theorem measurable_subDitherError (Δ v : ℝ) :
    Measurable (fun ξ ↦ subDitherError Δ v ξ) := by
  have heq :
      (fun ξ ↦ subDitherError Δ v ξ) =
        fun ξ ↦ Δ * (⌊(v + ξ) / Δ + 1 / 2⌋ : ℝ) - (v + ξ) := by
    ext ξ; rw [subDitherError_eq, uniformQuantizer_def]
  rw [heq]
  have harg : Measurable (fun ξ : ℝ ↦ (v + ξ) / Δ + 1 / 2) :=
    ((measurable_const.add measurable_id).div_const Δ).add_const (1 / 2)
  have hfl : Measurable (fun ξ : ℝ ↦ (⌊(v + ξ) / Δ + 1 / 2⌋ : ℝ)) :=
    measurable_from_top.comp ((Int.measurable_floor (R := ℝ)).comp harg)
  exact (measurable_const.mul hfl).sub (measurable_const.add measurable_id)

private lemma uniformIoc_volume_ne_zero {Δ : ℝ} (hΔ : 0 < Δ) :
    volume (Set.Ioc (-Δ / 2) (Δ / 2)) ≠ 0 := by
  rw [Real.volume_Ioc]
  have hlen : 0 < Δ / 2 - -Δ / 2 := by linarith
  exact (ENNReal.ofReal_pos.mpr hlen).ne'

private lemma uniformIoc_volume_ne_top (Δ : ℝ) :
    volume (Set.Ioc (-Δ / 2) (Δ / 2)) ≠ ∞ := by
  rw [Real.volume_Ioc]
  exact ENNReal.ofReal_ne_top

/-- For $\Delta > 0$, conditioning Lebesgue measure on $(-\Delta / 2, \Delta / 2]$ yields a
probability measure. -/
theorem cond_uniformIoc_isProbabilityMeasure {Δ : ℝ} (hΔ : 0 < Δ) :
    IsProbabilityMeasure (ProbabilityTheory.cond volume (Set.Ioc (-Δ / 2) (Δ / 2))) :=
  cond_isProbabilityMeasure_of_finite (uniformIoc_volume_ne_zero hΔ) (uniformIoc_volume_ne_top Δ)

private lemma integral_cond_uniformIoc {Δ : ℝ} (hΔ : 0 < Δ) (g : ℝ → ℝ) :
    ∫ ξ, g ξ ∂(ProbabilityTheory.cond volume (Set.Ioc (-Δ / 2) (Δ / 2))) =
      Δ⁻¹ * ∫ ξ in (-Δ / 2)..(Δ / 2), g ξ := by
  rw [ProbabilityTheory.cond, integral_smul_measure, Real.volume_Ioc]
  have hlen : Δ / 2 - -Δ / 2 = Δ := by ring
  rw [hlen, ENNReal.toReal_inv, ENNReal.toReal_ofReal hΔ.le, smul_eq_mul,
    intervalIntegral.integral_of_le (by linarith)]

/-- Zamir's subtractive dithering first-moment identity: for any step size $\Delta > 0$ and any
source value $v \in \mathbb{R}$, when the dither $\xi$ is uniformly distributed on
$(-\Delta / 2, \Delta / 2]$, the quantization error $e = \mathcal{Q}_\Delta(v + \xi) - \xi - v$
has exact expectation $0$ independent of $v$. -/
theorem subDitherError_mean_zero_uniform {Δ : ℝ} (hΔ : 0 < Δ) (v : ℝ) :
    (ProbabilityTheory.cond volume (Set.Ioc (-Δ / 2) (Δ / 2)))[fun ξ ↦ subDitherError Δ v ξ] =
      0 := by
  rw [integral_cond_uniformIoc hΔ]
  have hshift :
      ∫ ξ in (-Δ / 2)..(Δ / 2), subDitherError Δ v ξ =
        ∫ x in (v + -Δ / 2)..(v + Δ / 2), quantizerResidual Δ x := by
    simp_rw [subDitherError_eq_quantizerResidual]
    exact intervalIntegral.integral_comp_add_left (quantizerResidual Δ) v
  have hper :
      ∫ x in (v + -Δ / 2)..(v + Δ / 2), quantizerResidual Δ x =
        ∫ x in (-Δ / 2)..(Δ / 2), quantizerResidual Δ x := by
    have h1 : v + -Δ / 2 = v - Δ / 2 := by ring
    have h2 : v + Δ / 2 = (v - Δ / 2) + Δ := by ring
    have h3 : Δ / 2 = (-Δ / 2) + Δ := by ring
    rw [h1, h2]
    conv_rhs => rw [h3]
    exact (quantizerResidual_periodic hΔ).intervalIntegral_add_eq (v - Δ / 2) (-Δ / 2)
  have hcongr :
      ∫ x in (-Δ / 2)..(Δ / 2), quantizerResidual Δ x =
        ∫ x in (-Δ / 2)..(Δ / 2), (-x) :=
    intervalIntegral.integral_congr_Ioo_of_le (by linarith) (quantizerResidual_eqOn_Ioo hΔ)
  have hint_neg : ∫ x in (-Δ / 2)..(Δ / 2), (-x) = 0 := by
    rw [intervalIntegral.integral_neg, integral_id]
    ring
  rw [hshift, hper, hcongr, hint_neg, mul_zero]

/-- Zamir's subtractive dithering second-moment identity: for any step size $\Delta > 0$ and any
source value $v \in \mathbb{R}$, when the dither $\xi$ is uniformly distributed on
$(-\Delta / 2, \Delta / 2]$, the quantization error $e = \mathcal{Q}_\Delta(v + \xi) - \xi - v$
has exact variance $\Delta^2 / 12$ independent of $v$. -/
theorem subDitherError_variance_uniform {Δ : ℝ} (hΔ : 0 < Δ) (v : ℝ) :
    Var[fun ξ ↦ subDitherError Δ v ξ;
      ProbabilityTheory.cond volume (Set.Ioc (-Δ / 2) (Δ / 2))] = Δ ^ 2 / 12 := by
  rw [variance_of_integral_eq_zero (measurable_subDitherError Δ v).aemeasurable
    (subDitherError_mean_zero_uniform hΔ v), integral_cond_uniformIoc hΔ]
  have hshift :
      ∫ ξ in (-Δ / 2)..(Δ / 2), subDitherError Δ v ξ ^ 2 =
        ∫ x in (v + -Δ / 2)..(v + Δ / 2), quantizerResidual Δ x ^ 2 := by
    simp_rw [subDitherError_eq_quantizerResidual]
    exact intervalIntegral.integral_comp_add_left (fun x ↦ quantizerResidual Δ x ^ 2) v
  have hper :
      ∫ x in (v + -Δ / 2)..(v + Δ / 2), quantizerResidual Δ x ^ 2 =
        ∫ x in (-Δ / 2)..(Δ / 2), quantizerResidual Δ x ^ 2 := by
    have h1 : v + -Δ / 2 = v - Δ / 2 := by ring
    have h2 : v + Δ / 2 = (v - Δ / 2) + Δ := by ring
    have h3 : Δ / 2 = (-Δ / 2) + Δ := by ring
    rw [h1, h2]
    conv_rhs => rw [h3]
    exact (quantizerResidual_sq_periodic hΔ).intervalIntegral_add_eq (v - Δ / 2) (-Δ / 2)
  have hcongr :
      ∫ x in (-Δ / 2)..(Δ / 2), quantizerResidual Δ x ^ 2 =
        ∫ x in (-Δ / 2)..(Δ / 2), x ^ 2 := by
    refine intervalIntegral.integral_congr_Ioo_of_le (by linarith) fun x hx ↦ ?_
    rw [quantizerResidual_eqOn_Ioo hΔ hx, neg_sq]
  have hint_sq : ∫ x in (-Δ / 2)..(Δ / 2), x ^ 2 = Δ ^ 3 / 12 := by
    rw [integral_pow]
    ring
  rw [hshift, hper, hcongr, hint_sq]
  field_simp [hΔ.ne']

/-! ### Section 5: Simulation Study Code Verifications -/

/-- Three-channel independent-encoding simulation SNR profile ($1.76$, $3.57$, $5.29$ for
$1, 2, 3$ received descriptions). -/
def sim32IndepSnr (I : Finset (Fin 3)) : ℝ :=
  if I.card = 1 then 1.76 else if I.card = 2 then 3.57 else if I.card = 3 then 5.29 else 0

/-- The three-channel independent-encoding simulation SNR profile satisfies the $(3, 2)$
SNR-stabilizing condition against the stability threshold $3$. -/
theorem sim32Indep_isSnrStabilizingCode :
    IsSnrStabilizingCode 3 2 3 sim32IndepSnr := by
  refine (isSnrStabilizingCode_iff 3 2 3 sim32IndepSnr).mpr ⟨by norm_num, by norm_num, ?_⟩
  intro I hI
  have hle : I.card ≤ 3 := by simpa using Finset.card_le_univ I
  dsimp [sim32IndepSnr]
  interval_cases I.card <;> norm_num

/-- A single description of the three-channel independent-encoding simulation SNR profile yields
$\mathrm{SNR} = 1.76 \le 3$, so it is not $(3, 1)$ SNR-stabilizing. -/
theorem not_sim32Indep_isSnrStabilizingCode_one :
    ¬ IsSnrStabilizingCode 3 1 3 sim32IndepSnr := by
  intro h
  have hlt := h.lt_snrOf (I := {0}) (by simp)
  simp [sim32IndepSnr] at hlt
  linarith

private lemma lt_codeEfficiency_three_of_pow_lt {s₁ s₃ : ℝ} {p q : ℕ}
    (hs₁ : 0 < s₁) (hq : 0 < q) (hpow : (1 + s₁) ^ p < (1 + s₃) ^ q) :
    (p : ℝ) / (3 * (q : ℝ)) < codeEfficiency 3 s₁ s₃ := by
  rw [codeEfficiency_def, Real.logb, Real.logb]
  have hlog2_ne : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have hquot :
      (Real.log (1 + s₃) / Real.log 2) / ((3 : ℕ) * (Real.log (1 + s₁) / Real.log 2)) =
        Real.log (1 + s₃) / (3 * Real.log (1 + s₁)) := by
    push_cast; field_simp [hlog2_ne]
  rw [hquot]
  have hlog_pos : 0 < Real.log (1 + s₁) := Real.log_pos (by linarith)
  have h3log_pos : 0 < 3 * Real.log (1 + s₁) := by positivity
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hlog_pow : Real.log ((1 + s₁) ^ p) < Real.log ((1 + s₃) ^ q) :=
    Real.log_lt_log (by positivity) hpow
  rw [Real.log_pow, Real.log_pow] at hlog_pow
  rw [div_lt_div_iff₀ (by positivity) h3log_pos]
  linarith

private lemma codeEfficiency_three_lt_of_pow_lt {s₁ s₃ : ℝ} {p q : ℕ}
    (hs₁ : 0 < s₁) (hs₃ : 0 < s₃) (hq : 0 < q) (hpow : (1 + s₃) ^ q < (1 + s₁) ^ p) :
    codeEfficiency 3 s₁ s₃ < (p : ℝ) / (3 * (q : ℝ)) := by
  rw [codeEfficiency_def, Real.logb, Real.logb]
  have hlog2_ne : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have hquot :
      (Real.log (1 + s₃) / Real.log 2) / ((3 : ℕ) * (Real.log (1 + s₁) / Real.log 2)) =
        Real.log (1 + s₃) / (3 * Real.log (1 + s₁)) := by
    push_cast; field_simp [hlog2_ne]
  rw [hquot]
  have hlog_pos : 0 < Real.log (1 + s₁) := Real.log_pos (by linarith)
  have h3log_pos : 0 < 3 * Real.log (1 + s₁) := by positivity
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hlog_pow : Real.log ((1 + s₃) ^ q) < Real.log ((1 + s₁) ^ p) :=
    Real.log_lt_log (by positivity) hpow
  rw [Real.log_pow, Real.log_pow] at hlog_pow
  rw [div_lt_div_iff₀ h3log_pos (by positivity)]
  linarith

/-- Theoretical code efficiency $\eta = \frac{\log_2(1 + 5.29)}{3\log_2(1 + 1.76)}$ of the
three-channel independent-encoding simulation code lies strictly in $(0.59, 0.61)$. -/
theorem sim32Indep_codeEfficiency_bounds :
    0.59 < codeEfficiency 3 1.76 5.29 ∧ codeEfficiency 3 1.76 5.29 < 0.61 := by
  have hlo := lt_codeEfficiency_three_of_pow_lt (s₁ := 1.76) (s₃ := 5.29) (p := 9) (q := 5)
    (by norm_num) (by norm_num) (by norm_num)
  have hhi := codeEfficiency_three_lt_of_pow_lt (s₁ := 1.76) (s₃ := 5.29) (p := 20) (q := 11)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at hlo hhi
  exact ⟨by linarith, by linarith⟩

/-- Two-channel independent-encoding simulation SNR profile ($3.45$, $6.91$ for $1, 2$
received descriptions). -/
def sim21IndepSnr (I : Finset (Fin 2)) : ℝ :=
  if I.card = 1 then 3.45 else if I.card = 2 then 6.91 else 0

/-- The two-channel independent-encoding simulation SNR profile satisfies the $(2, 1)$
SNR-stabilizing condition against the stability threshold $3$. -/
theorem sim21Indep_isSnrStabilizingCode :
    IsSnrStabilizingCode 2 1 3 sim21IndepSnr := by
  refine (isSnrStabilizingCode_iff 2 1 3 sim21IndepSnr).mpr ⟨by norm_num, by norm_num, ?_⟩
  intro I hI
  have hle : I.card ≤ 2 := by simpa using Finset.card_le_univ I
  dsimp [sim21IndepSnr]
  interval_cases I.card <;> norm_num

/-- Three-channel multiple-description simulation SNR profile ($1.68$, $5.6$, $12.0$ for
$1, 2, 3$ received descriptions, with pairwise correlation $\rho = -0.41$). -/
def sim32MdSnr (I : Finset (Fin 3)) : ℝ :=
  if I.card = 1 then 1.68 else if I.card = 2 then 5.6 else if I.card = 3 then 12.0 else 0

/-- The three-channel multiple-description correlation coefficient $\rho = -0.41$ lies in
the valid equicorrelated range $(-1 / (3 - 1), 0]$. -/
theorem sim32Md_rho_mem_range :
    -(1 : ℝ) / ((3 : ℕ) - 1) < (-0.41 : ℝ) ∧ (-0.41 : ℝ) ≤ 0 := by
  norm_num

/-- The three-channel multiple-description simulation SNR profile satisfies the $(3, 2)$
SNR-stabilizing condition against the stability threshold $3$. -/
theorem sim32Md_isSnrStabilizingCode :
    IsSnrStabilizingCode 3 2 3 sim32MdSnr := by
  refine (isSnrStabilizingCode_iff 3 2 3 sim32MdSnr).mpr ⟨by norm_num, by norm_num, ?_⟩
  intro I hI
  have hle : I.card ≤ 3 := by simpa using Finset.card_le_univ I
  dsimp [sim32MdSnr]
  interval_cases I.card <;> norm_num

/-- A single description of the three-channel multiple-description simulation SNR profile yields
$\mathrm{SNR} = 1.68 \le 3$, so it is not $(3, 1)$ SNR-stabilizing. -/
theorem not_sim32Md_isSnrStabilizingCode_one :
    ¬ IsSnrStabilizingCode 3 1 3 sim32MdSnr := by
  intro h
  have hlt := h.lt_snrOf (I := {0}) (by simp)
  simp [sim32MdSnr] at hlt
  linarith

/-- Theoretical code efficiency $\eta = \frac{\log_2(1 + 12.0)}{3\log_2(1 + 1.68)}$ of the
three-channel multiple-description simulation code exceeds $0.8$, strictly improving upon
the three-channel independent-encoding simulation code efficiency ($< 0.61$). -/
theorem sim32Md_codeEfficiency_gt :
    0.8 < codeEfficiency 3 1.68 12.0 ∧
      codeEfficiency 3 1.76 5.29 < codeEfficiency 3 1.68 12.0 := by
  have hlo := lt_codeEfficiency_three_of_pow_lt (s₁ := 1.68) (s₃ := 12.0) (p := 12) (q := 5)
    (by norm_num) (by norm_num) (by norm_num)
  norm_num at hlo
  exact ⟨by linarith, lt_trans sim32Indep_codeEfficiency_bounds.2 (by linarith)⟩

end SubtractiveDithering

end Papers.arxiv_2201_05488
