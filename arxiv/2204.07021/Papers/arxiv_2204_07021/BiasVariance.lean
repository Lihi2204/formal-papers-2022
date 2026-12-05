module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Bo Luan, Yoonkyung Lee, Yunzhang Zhu, "On Measuring Model Complexity in Heteroscedastic Linear
Regression", arXiv:2204.07021 (v1), https://arxiv.org/abs/2204.07021. Original paper copyright
(c) 2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2204_07021.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Bias–Variance Decompositions, Optimism, and Representations of Predictive Degrees of Freedom

Formalizes the probabilistic derivations of Sections 2–3 and Appendices A.1–A.2 of Luan, Lee, and
Zhu (`arXiv:2204.07021v1`):
- Weighted and unweighted in-sample expected optimism
  $\mathrm{wOptF}_X = \frac{2}{n} \sum_{i=1}^n w_i \mathrm{Cov}(y_i, \hat{\mu}_i \mid X)$
  (Equations (2.1), (3.1)), covariance formula for linear procedures
  $\mathrm{Cov}(y_i, (H y)_i \mid X) = h_{ii} \sigma_\varepsilon^2 \tau_i$, and unbiasedness of
  $\widehat{\mathrm{wErrF}}$.
- Weighted and unweighted bias–variance decompositions for $\mathrm{wErrR}_X$ and $\mathrm{wErrT}_X$
  (Equations (2.3), (2.4), (3.3), (3.4) and Appendix A.1).
- Decomposition of the out-of-sample expected optimism $\mathrm{wOptR}_X$ into excess irreducible
  error, excess bias $\Delta B_X$, and excess variance involving $\mathrm{df}_{\mathrm{R}}$
  (Equations (2.5), (3.5), (4.6)).
- Proposition 3.1 (`\label{prop: dfR_cov_representation}`): both the covariance penalty
  representation (i) and the generalized degrees of freedom (GDF) representation (ii) of
  $\mathrm{df}_{\mathrm{R}} - \mathrm{df}_{\mathrm{F}}$, together with an explicit counterexample
  showing that the compiled source's part (ii) omits the factor $1/n$ in front of the training-set
  sum, and the sharp repaired identity carrying $1/n$.

## Main declarations

- `Papers.«arxiv-2204.07021».wOptF_eq_two_div_card_sum_cov`,
  `Papers.«arxiv-2204.07021».cov_linear_entry`,
  `Papers.«arxiv-2204.07021».dfFCov_linear_eq_dfFLinear`,
  `Papers.«arxiv-2204.07021».expectation_wErrFHat_eq_wErrF`: in-sample optimism,
  linear covariance identity, equivalence of `dfFCov` and `dfFLinear`, and unbiasedness of
  `wErrFHat`.
- `Papers.«arxiv-2204.07021».wErrT_expectation_bias_variance`,
  `Papers.«arxiv-2204.07021».wErrR_expectation_bias_variance`,
  `Papers.«arxiv-2204.07021».wOptR_decomposition`: Appendix A.1 bias–variance
  decompositions (Equations (3.3)–(3.5)) and homoscedastic specializations (Equations (2.3)–(2.5)).
- `Papers.«arxiv-2204.07021».dfR_sub_dfF_cov_representation`,
  `Papers.«arxiv-2204.07021».dfR_sub_dfF_gdf_representation`: Proposition 3.1
  parts (i) and (repaired) (ii).
- `Papers.«arxiv-2204.07021».prop_dfR_gdf_missing_factor_counterexample`:
  concrete non-degenerate counterexample witnessing the missing $1/n$ factor in compiled
  Proposition 3.1(ii).

## Source correspondence

From `predictive_df_wls_arxiv.tex` (`arXiv:2204.07021v1`):
- Equation `\label{eq: OptF_unweighted}` and Section 3.1 (`\label{eq: dfF_weighted}`):
  `wOptF_eq_two_div_card_sum_cov`, `cov_linear_entry`, `dfFCov_linear_eq_dfFLinear`,
  `expectation_wErrFHat_eq_wErrF`.
- Equations `\label{eq: bias_var_ErrR_weighted}`, `\label{eq: bias_var_ErrT_weighted}`,
  `\label{eq: OptR_weighted_decomposition}`, and Appendix A.1 (`\label{pf: bias_var_Err_weighted}`):
  `wErrR_expectation_bias_variance`, `wErrT_expectation_bias_variance`, `wOptR_decomposition`.
- Equations `\label{eq: bias_var_ErrR_unweighted}`, `\label{eq: bias_var_ErrT_unweighted}`,
  `\label{eq: OptR_unweighted_decomposition}`:
  `errR_unweighted_bias_variance`, `errT_unweighted_bias_variance`, `optR_unweighted_decomposition`.
- Proposition 3.1 (`\label{prop: dfR_cov_representation}`):
  `dfR_sub_dfF_cov_representation`, `dfR_sub_dfF_gdf_representation`,
  `prop_dfR_gdf_missing_factor_counterexample` (see `README.md#formalization-notes` for the
  $1/n$ normalization factor in Proposition 3.1(ii)).
-/

@[expose] public section

open scoped Matrix
open MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2204_07021

/-! ### Uncorrelated Heteroscedastic Errors: Covariance and Quadratic-Form Expectations -/

section LinearErrorExpectations

variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]

section DiagonalQuadraticForms

variable [DecidableEq ι]

/-- Second-moment expansion for a linear combination of zero-mean uncorrelated heteroscedastic
errors: if $\mathbb{E}[\varepsilon_i] = 0$, $\mathbb{E}[\varepsilon_i^2] = \sigma_\varepsilon^2
\tau_i$, and $\mathbb{E}[\varepsilon_i \varepsilon_j] = 0$ for $i \neq j$, then for any
deterministic vector $a \in \mathbb{R}^\iota$,
$\mathbb{E}[(a^{\mathsf{T}} \varepsilon)^2] = \sigma_\varepsilon^2 \|a\|_T^2$. -/
theorem integral_sq_dotProduct_error {P : Measure Ω} {ε : ι → Ω → ℝ} {σSq : ℝ} {τ : ι → ℝ}
    (hL2 : ∀ i, MemLp (ε i) 2 P)
    (hvar : ∀ i, ∫ ω, (ε i ω) ^ 2 ∂P = σSq * τ i)
    (huncorr : ∀ i j, i ≠ j → ∫ ω, ε i ω * ε j ω ∂P = 0)
    (a : ι → ℝ) :
    ∫ ω, (∑ i : ι, a i * ε i ω) ^ 2 ∂P = σSq * weightedNormSq (Matrix.diagonal τ) a := by
  have hexpand : ∀ ω, (∑ i : ι, a i * ε i ω) ^ 2 =
      ∑ i : ι, ∑ j : ι, (a i * a j) * (ε i ω * ε j ω) := fun ω ↦ by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  simp_rw [hexpand]
  have hint_ij : ∀ i j : ι, Integrable (fun ω ↦ (a i * a j) * (ε i ω * ε j ω)) P := fun i j ↦
    ((hL2 i).integrable_mul (hL2 j)).const_mul (a i * a j)
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint_ij i j]
  have hinner : ∀ i : ι,
      ∫ ω, (∑ j : ι, (a i * a j) * (ε i ω * ε j ω)) ∂P = σSq * (τ i * a i ^ 2) := fun i ↦ by
    rw [integral_finsetSum _ fun j _ ↦ hint_ij i j]
    have hdiag : ∀ j : ι,
        ∫ ω, (a i * a j) * (ε i ω * ε j ω) ∂P =
          if j = i then σSq * (τ i * a i ^ 2) else 0 := fun j ↦ by
      rw [integral_const_mul]
      by_cases hji : j = i
      · subst hji
        simp only [↓reduceIte]
        have hsq : (fun ω ↦ ε j ω * ε j ω) = (fun ω ↦ (ε j ω) ^ 2) := funext fun ω ↦ (sq _).symm
        rw [hsq, hvar j]
        ring
      · simp only [hji, ↓reduceIte]
        rw [huncorr i j (Ne.symm hji), mul_zero]
    simp_rw [hdiag]
    simp
  simp_rw [hinner, ← Finset.mul_sum, weightedNormSq_diagonal]

/-- Expected quadratic form $\mathbb{E}[\varepsilon^{\mathsf{T}} M \varepsilon] =
\sigma_\varepsilon^2 \mathrm{tr}(M T)$ for zero-mean uncorrelated heteroscedastic errors. -/
theorem integral_weightedNormSq_error {P : Measure Ω} {ε : ι → Ω → ℝ} {σSq : ℝ} {τ : ι → ℝ}
    (hL2 : ∀ i, MemLp (ε i) 2 P)
    (hvar : ∀ i, ∫ ω, (ε i ω) ^ 2 ∂P = σSq * τ i)
    (huncorr : ∀ i j, i ≠ j → ∫ ω, ε i ω * ε j ω ∂P = 0)
    (M : Matrix ι ι ℝ) :
    ∫ ω, weightedNormSq M (fun i ↦ ε i ω) ∂P = σSq * (M * Matrix.diagonal τ).trace := by
  have hexpand : ∀ ω, weightedNormSq M (fun i ↦ ε i ω) =
      ∑ i : ι, ∑ j : ι, M i j * (ε i ω * ε j ω) := fun ω ↦ by
    simp only [weightedNormSq_def, dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  simp_rw [hexpand]
  have hint_ij : ∀ i j : ι, Integrable (fun ω ↦ M i j * (ε i ω * ε j ω)) P := fun i j ↦
    ((hL2 i).integrable_mul (hL2 j)).const_mul (M i j)
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint_ij i j]
  have hinner : ∀ i : ι,
      ∫ ω, (∑ j : ι, M i j * (ε i ω * ε j ω)) ∂P = σSq * (M i i * τ i) := fun i ↦ by
    rw [integral_finsetSum _ fun j _ ↦ hint_ij i j]
    have hdiag : ∀ j : ι,
        ∫ ω, M i j * (ε i ω * ε j ω) ∂P = if j = i then σSq * (M i i * τ i) else 0 := fun j ↦ by
      rw [integral_const_mul]
      by_cases hji : j = i
      · subst hji
        simp only [↓reduceIte]
        have hsq : (fun ω ↦ ε j ω * ε j ω) = (fun ω ↦ (ε j ω) ^ 2) := funext fun ω ↦ (sq _).symm
        rw [hsq, hvar j]
        ring
      · simp only [hji, ↓reduceIte]
        rw [huncorr i j (Ne.symm hji), mul_zero]
    simp_rw [hdiag]
    simp
  simp_rw [hinner, ← Finset.mul_sum, Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal]

end DiagonalQuadraticForms

/-- Covariance between $y_i = \mu_i + \varepsilon_i$ and a linear prediction
$\hat{\mu} = c^{\mathsf{T}} y$ is $\mathrm{Cov}(y_i, c^{\mathsf{T}} y) = c_i \sigma_\varepsilon^2
\tau_i$ under zero-mean uncorrelated errors with $\mathrm{Var}(\varepsilon_i) = \sigma_\varepsilon^2
\tau_i$. -/
theorem cov_linear_combination {P : Measure Ω} [IsProbabilityMeasure P]
    {ε : ι → Ω → ℝ} {σSq : ℝ} {τ μ : ι → ℝ}
    (hL2 : ∀ i, MemLp (ε i) 2 P)
    (hmean : ∀ i, ∫ ω, ε i ω ∂P = 0)
    (hvar : ∀ i, ∫ ω, (ε i ω) ^ 2 ∂P = σSq * τ i)
    (huncorr : ∀ i j, i ≠ j → ∫ ω, ε i ω * ε j ω ∂P = 0)
    (c : ι → ℝ) (i : ι) :
    cov[fun ω ↦ μ i + ε i ω, fun ω ↦ ∑ k : ι, c k * (μ k + ε k ω); P] = c i * σSq * τ i := by
  classical
  have hint_ε : ∀ k, Integrable (ε k) P := fun k ↦ (hL2 k).integrable one_le_two
  have hsum_eq : (fun ω ↦ ∑ k : ι, c k * (μ k + ε k ω)) =
      (fun ω ↦ (∑ k : ι, c k * μ k) + ∑ k : ι, c k * ε k ω) := by
    ext ω
    simp only [mul_add, Finset.sum_add_distrib]
  rw [hsum_eq]
  have hint_lin : Integrable (fun ω ↦ ∑ k : ι, c k * ε k ω) P :=
    integrable_finsetSum _ fun k _ ↦ (hint_ε k).const_mul (c k)
  rw [covariance_const_add_left (hint_ε i), covariance_const_add_right hint_lin]
  have hL2_lin : MemLp (fun ω ↦ ∑ k : ι, c k * ε k ω) 2 P :=
    memLp_finsetSum _ fun k _ ↦ (hL2 k).const_mul (c k)
  rw [covariance_eq_sub (hL2 i) hL2_lin]
  have hmean_lin : ∫ ω, (∑ k : ι, c k * ε k ω) ∂P = 0 := by
    rw [integral_finsetSum _ fun k _ ↦ (hint_ε k).const_mul (c k)]
    simp_rw [integral_const_mul, hmean, mul_zero, Finset.sum_const_zero]
  rw [hmean i, hmean_lin, mul_zero, sub_zero]
  have hprod : (fun ω ↦ ε i ω * ∑ k : ι, c k * ε k ω) =
      (fun ω ↦ ∑ k : ι, c k * (ε i ω * ε k ω)) := by
    ext ω
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  change ∫ ω, ε i ω * (∑ k : ι, c k * ε k ω) ∂P = c i * σSq * τ i
  rw [hprod, integral_finsetSum (f := fun k ω ↦ c k * (ε i ω * ε k ω)) _
    fun k _ ↦ ((hL2 i).integrable_mul (hL2 k)).const_mul (c k)]
  have hterm : ∀ k : ι, ∫ ω, c k * (ε i ω * ε k ω) ∂P =
      if k = i then c i * σSq * τ i else 0 := fun k ↦ by
    rw [integral_const_mul]
    by_cases hki : k = i
    · subst hki
      simp only [↓reduceIte]
      have hsq : (fun ω ↦ ε k ω * ε k ω) = (fun ω ↦ (ε k ω) ^ 2) := funext fun ω ↦ (sq _).symm
      rw [hsq, hvar k]
      ring
    · simp only [hki, ↓reduceIte]
      rw [huncorr i k (Ne.symm hki), mul_zero]
  simp_rw [hterm]
  simp

/-- Covariance between $y_i$ and the $j$-th linear fitted value $\hat{\mu}_j = (H y)_j$ is
$h_{ji} \sigma_\varepsilon^2 \tau_i$. -/
theorem cov_linear_entry {P : Measure Ω} [IsProbabilityMeasure P]
    {ε : ι → Ω → ℝ} {σSq : ℝ} {τ μ : ι → ℝ}
    (hL2 : ∀ i, MemLp (ε i) 2 P)
    (hmean : ∀ i, ∫ ω, ε i ω ∂P = 0)
    (hvar : ∀ i, ∫ ω, (ε i ω) ^ 2 ∂P = σSq * τ i)
    (huncorr : ∀ i j, i ≠ j → ∫ ω, ε i ω * ε j ω ∂P = 0)
    (H : Matrix ι ι ℝ) (i j : ι) :
    cov[fun ω ↦ μ i + ε i ω, fun ω ↦ (H *ᵥ (fun k ↦ μ k + ε k ω)) j; P] =
      H j i * σSq * τ i := by
  simpa [Matrix.mulVec, dotProduct] using
    cov_linear_combination hL2 hmean hvar huncorr (fun k ↦ H j k) i

section LinearDFAndVariance

variable [DecidableEq ι]

/-- Equivalence of the covariance definition `dfFCov` (Equation (3.1)) and the trace formula
`dfFLinear` (Equation (3.2)) for any linear procedure $\hat{\mu} = H y$. -/
theorem dfFCov_linear_eq_dfFLinear {P : Measure Ω} [IsProbabilityMeasure P]
    {ε : ι → Ω → ℝ} {σSq : ℝ} (hσ : σSq ≠ 0) {τ μ w : ι → ℝ}
    (hL2 : ∀ i, MemLp (ε i) 2 P)
    (hmean : ∀ i, ∫ ω, ε i ω ∂P = 0)
    (hvar : ∀ i, ∫ ω, (ε i ω) ^ 2 ∂P = σSq * τ i)
    (huncorr : ∀ i j, i ≠ j → ∫ ω, ε i ω * ε j ω ∂P = 0)
    (H : Matrix ι ι ℝ) :
    dfFCov P σSq w (fun i ω ↦ μ i + ε i ω) (fun i ω ↦ (H *ᵥ (fun k ↦ μ k + ε k ω)) i) =
      dfFLinear H τ w := by
  rw [dfFCov_def, dfFLinear_eq_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [cov_linear_entry hL2 hmean hvar huncorr H i i]
  field_simp [hσ]

/-- Variance of a linear prediction $\hat{\mu} = c^{\mathsf{T}} y$ is
$\sigma_\varepsilon^2 \|c\|_T^2$. -/
theorem variance_linear_combination {P : Measure Ω} [IsProbabilityMeasure P]
    {ε : ι → Ω → ℝ} {σSq : ℝ} {τ μ : ι → ℝ}
    (hL2 : ∀ i, MemLp (ε i) 2 P)
    (hmean : ∀ i, ∫ ω, ε i ω ∂P = 0)
    (hvar : ∀ i, ∫ ω, (ε i ω) ^ 2 ∂P = σSq * τ i)
    (huncorr : ∀ i j, i ≠ j → ∫ ω, ε i ω * ε j ω ∂P = 0)
    (c : ι → ℝ) :
    Var[fun ω ↦ ∑ k : ι, c k * (μ k + ε k ω); P] =
      σSq * weightedNormSq (Matrix.diagonal τ) c := by
  have hint_ε : ∀ k, Integrable (ε k) P := fun k ↦ (hL2 k).integrable one_le_two
  have hL2_lin : MemLp (fun ω ↦ ∑ k : ι, c k * ε k ω) 2 P :=
    memLp_finsetSum _ fun k _ ↦ (hL2 k).const_mul (c k)
  have hsum_eq : (fun ω ↦ ∑ k : ι, c k * (μ k + ε k ω)) =
      (fun ω ↦ (∑ k : ι, c k * μ k) + ∑ k : ι, c k * ε k ω) := by
    ext ω
    simp only [mul_add, Finset.sum_add_distrib]
  rw [hsum_eq, variance_const_add hL2_lin.aestronglyMeasurable,
    variance_eq_integral hL2_lin.aemeasurable]
  have hmean_lin : ∫ ω, (∑ k : ι, c k * ε k ω) ∂P = 0 := by
    rw [integral_finsetSum _ fun k _ ↦ (hint_ε k).const_mul (c k)]
    simp_rw [integral_const_mul, hmean, mul_zero, Finset.sum_const_zero]
  simp only [hmean_lin, sub_zero]
  exact integral_sq_dotProduct_error hL2 hvar huncorr c

end LinearDFAndVariance

end LinearErrorExpectations

/-! ### In-Sample Expected Optimism and Unbiasedness of `wErrFHat` -/

section InSampleOptimism

variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]

/-- **Weighted in-sample expected optimism** (Equations (2.1) and Section 3.1):
for independent response vector $\tilde{y}$ with the same marginal mean and variance as $y$
($\mathbb{E}[\tilde{y}_i] = \mathbb{E}[y_i]$ and $\mathbb{E}[\tilde{y}_i^2] = \mathbb{E}[y_i^2]$),
the expected difference between weighted in-sample prediction error $\mathrm{wErrF}$ and weighted
training error $\mathrm{wErrT}$ equals
$\frac{2}{n} \sum_{i=1}^n w_i \mathrm{Cov}(y_i, \hat{\mu}_i)$. -/
theorem wOptF_eq_two_div_card_sum_cov {P : Measure Ω} [IsProbabilityMeasure P]
    {w : ι → ℝ} {y μHat : ι → Ω → ℝ}
    (hy : ∀ i, MemLp (y i) 2 P)
    (hμ : ∀ i, MemLp (μHat i) 2 P)
    {yTilde : Ω → ι → ℝ}
    (hyTilde_L2 : ∀ i, MemLp (fun ω ↦ yTilde ω i) 2 P)
    (hyTilde_mean : ∀ i, ∫ ω, yTilde ω i ∂P = ∫ ω, y i ω ∂P)
    (hyTilde_sq : ∀ i, ∫ ω, (yTilde ω i) ^ 2 ∂P = ∫ ω, (y i ω) ^ 2 ∂P) :
    (∫ ω, wErrF P w yTilde (fun i ↦ μHat i ω) ∂P) -
      (∫ ω, wErrT w (fun i ↦ y i ω) (fun i ↦ μHat i ω) ∂P) =
        wOptF P w y μHat := by
  have hint_μ : ∀ i, Integrable (μHat i) P := fun i ↦ (hμ i).integrable one_le_two
  have hint_yT : ∀ i, Integrable (fun ω ↦ yTilde ω i) P :=
    fun i ↦ (hyTilde_L2 i).integrable one_le_two
  have hint_yTsq : ∀ i, Integrable (fun ω ↦ (yTilde ω i) ^ 2) P :=
    fun i ↦ (hyTilde_L2 i).integrable_sq
  have hint_ysq : ∀ i, Integrable (fun ω ↦ (y i ω) ^ 2) P := fun i ↦ (hy i).integrable_sq
  have hint_μsq : ∀ i, Integrable (fun ω ↦ (μHat i ω) ^ 2) P := fun i ↦ (hμ i).integrable_sq
  have hint_yμ : ∀ i, Integrable (fun ω ↦ y i ω * μHat i ω) P :=
    fun i ↦ (hy i).integrable_mul (hμ i)
  have hwErrF_expand : ∀ ω, wErrF P w yTilde (fun i ↦ μHat i ω) =
      (∑ i : ι, w i * ((∫ ω', (y i ω') ^ 2 ∂P) -
        2 * (∫ ω', y i ω' ∂P) * μHat i ω + (μHat i ω) ^ 2)) / (Fintype.card ι : ℝ) := by
    intro ω
    rw [wErrF_def]
    congr 1
    have hexp : ∀ ω', ∑ i : ι, w i * (yTilde ω' i - μHat i ω) ^ 2 =
        ∑ i : ι, (w i * (yTilde ω' i) ^ 2 - 2 * w i * μHat i ω * yTilde ω' i +
          w i * (μHat i ω) ^ 2) := fun ω' ↦
      Finset.sum_congr rfl fun i _ ↦ by ring
    simp_rw [hexp]
    rw [integral_finsetSum _ fun i _ ↦
      (((hint_yTsq i).const_mul (w i)).sub' ((hint_yT i).const_mul (2 * w i * μHat i ω))).fun_add
        (integrable_const _)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_add (((hint_yTsq i).const_mul _).sub' ((hint_yT i).const_mul _))
        (integrable_const _),
      integral_sub ((hint_yTsq i).const_mul _) ((hint_yT i).const_mul _),
      integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul,
      hyTilde_sq i, hyTilde_mean i]
    ring
  simp_rw [hwErrF_expand, wErrT_def, integral_div]
  have hint_Fterm : ∀ i : ι, Integrable (fun ω ↦ w i * ((∫ ω', (y i ω') ^ 2 ∂P) -
      2 * (∫ ω', y i ω' ∂P) * μHat i ω + (μHat i ω) ^ 2)) P := fun i ↦
    (((integrable_const _).sub' ((hint_μ i).const_mul _)).fun_add (hint_μsq i)).const_mul (w i)
  have hint_Tterm : ∀ i : ι, Integrable (fun ω ↦ w i * (y i ω - μHat i ω) ^ 2) P := fun i ↦ by
    have heq : (fun ω ↦ w i * (y i ω - μHat i ω) ^ 2) =
        (fun ω ↦ w i * (y i ω) ^ 2 - 2 * w i * (y i ω * μHat i ω) + w i * (μHat i ω) ^ 2) :=
      funext fun ω ↦ by ring
    rw [heq]
    exact (((hint_ysq i).const_mul _).sub' ((hint_yμ i).const_mul _)).fun_add
      ((hint_μsq i).const_mul _)
  rw [integral_finsetSum _ fun i _ ↦ hint_Fterm i,
    integral_finsetSum _ fun i _ ↦ hint_Tterm i, ← sub_div, ← Finset.sum_sub_distrib, wOptF_def]
  have hterm : ∀ i : ι,
      (∫ ω, w i * ((∫ ω', (y i ω') ^ 2 ∂P) - 2 * (∫ ω', y i ω' ∂P) * μHat i ω + (μHat i ω) ^ 2)
          ∂P) -
        (∫ ω, w i * (y i ω - μHat i ω) ^ 2 ∂P) =
      2 * (w i * cov[y i, μHat i; P]) := fun i ↦ by
    rw [integral_const_mul, integral_add ((integrable_const _).sub' ((hint_μ i).const_mul _))
      (hint_μsq i), integral_sub (integrable_const _) ((hint_μ i).const_mul _),
      integral_const, probReal_univ, one_smul, integral_const_mul]
    have hT : ∫ ω, w i * (y i ω - μHat i ω) ^ 2 ∂P =
        w i * ((∫ ω, (y i ω) ^ 2 ∂P) - 2 * (∫ ω, y i ω * μHat i ω ∂P) +
          ∫ ω, (μHat i ω) ^ 2 ∂P) := by
      have heq : (fun ω ↦ w i * (y i ω - μHat i ω) ^ 2) =
          (fun ω ↦ w i * ((y i ω) ^ 2 - 2 * (y i ω * μHat i ω) + (μHat i ω) ^ 2)) :=
        funext fun ω ↦ by ring
      rw [heq, integral_const_mul, integral_add ((hint_ysq i).sub' ((hint_yμ i).const_mul 2))
        (hint_μsq i), integral_sub (hint_ysq i) ((hint_yμ i).const_mul 2), integral_const_mul]
    rw [hT, covariance_eq_sub (hy i) (hμ i)]
    change w i * ((∫ ω, (y i ω) ^ 2 ∂P) - 2 * (∫ ω, y i ω ∂P) * (∫ ω, μHat i ω ∂P) +
        ∫ ω, (μHat i ω) ^ 2 ∂P) -
      w i * ((∫ ω, (y i ω) ^ 2 ∂P) - 2 * (∫ ω, y i ω * μHat i ω ∂P) +
        ∫ ω, (μHat i ω) ^ 2 ∂P) =
      2 * (w i * ((∫ ω, y i ω * μHat i ω ∂P) - (∫ ω, y i ω ∂P) * (∫ ω, μHat i ω ∂P)))
    ring
  simp_rw [hterm, ← Finset.mul_sum]
  ring

/-- **Unbiasedness of `wErrFHat`** (Section 3.1):
$\mathbb{E}[\widehat{\mathrm{wErrF}}] = \mathrm{wErrF}_X$. -/
theorem expectation_wErrFHat_eq_wErrF [Nonempty ι] {P : Measure Ω} [IsProbabilityMeasure P]
    {σSq : ℝ} (hσ : σSq ≠ 0) {w : ι → ℝ} (hw : meanVal w ≠ 0)
    {y μHat : ι → Ω → ℝ}
    (hy : ∀ i, MemLp (y i) 2 P)
    (hμ : ∀ i, MemLp (μHat i) 2 P)
    {yTilde : Ω → ι → ℝ}
    (hyTilde_L2 : ∀ i, MemLp (fun ω ↦ yTilde ω i) 2 P)
    (hyTilde_mean : ∀ i, ∫ ω, yTilde ω i ∂P = ∫ ω, y i ω ∂P)
    (hyTilde_sq : ∀ i, ∫ ω, (yTilde ω i) ^ 2 ∂P = ∫ ω, (y i ω) ^ 2 ∂P) :
    ∫ ω, wErrFHat σSq (dfFCov P σSq w y μHat) w (fun i ↦ y i ω) (fun i ↦ μHat i ω) ∂P =
      ∫ ω, wErrF P w yTilde (fun i ↦ μHat i ω) ∂P := by
  have hint_T : Integrable (fun ω ↦ wErrT w (fun i ↦ y i ω) (fun i ↦ μHat i ω)) P := by
    simp_rw [wErrT_def]
    refine (integrable_finsetSum _ fun i _ ↦ ?_).div_const _
    have heq : (fun ω ↦ w i * (y i ω - μHat i ω) ^ 2) =
        (fun ω ↦ w i * (y i ω) ^ 2 - 2 * w i * (y i ω * μHat i ω) + w i * (μHat i ω) ^ 2) :=
      funext fun ω ↦ by ring
    rw [heq]
    exact ((((hy i).integrable_sq).const_mul _).sub'
      (((hy i).integrable_mul (hμ i)).const_mul _)).fun_add (((hμ i).integrable_sq).const_mul _)
  simp_rw [wErrFHat_def]
  rw [integral_add hint_T (integrable_const _), integral_const, probReal_univ, one_smul,
    ← wOptF_eq_dfFCov hσ hw y μHat,
    ← wOptF_eq_two_div_card_sum_cov hy hμ hyTilde_L2 hyTilde_mean hyTilde_sq]
  ring

end InSampleOptimism

/-! ### Bias–Variance Decompositions for Weighted Training and Out-of-Sample Errors
(Appendix A.1) -/

section BiasVariance

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]

/-- **Weighted training error bias–variance decomposition**
(Equation (3.4) / `\label{eq: bias_var_ErrT_weighted}`, Appendix A.1):
for a linear procedure $\hat{\mu} = H y$ with $y = \mu + \varepsilon$,
$\mathbb{E}[\mathrm{wErrT}_{X, y}] = \frac{1}{n} \sigma_\varepsilon^2 \sum_{i=1}^n w_i \tau_i +
\frac{1}{n} \|\mu - H \mu\|_W^2 + \frac{1}{n} \sigma_\varepsilon^2
\mathrm{tr}(H^{\mathsf{T}} W H T - 2 H T W)$. -/
theorem wErrT_expectation_bias_variance {P : Measure Ω} [IsProbabilityMeasure P]
    {ε : ι → Ω → ℝ} {σSq : ℝ} {τ μ w : ι → ℝ}
    (hL2 : ∀ i, MemLp (ε i) 2 P)
    (hmean : ∀ i, ∫ ω, ε i ω ∂P = 0)
    (hvar : ∀ i, ∫ ω, (ε i ω) ^ 2 ∂P = σSq * τ i)
    (huncorr : ∀ i j, i ≠ j → ∫ ω, ε i ω * ε j ω ∂P = 0)
    (H : Matrix ι ι ℝ) :
    ∫ ω, wErrT w (fun i ↦ μ i + ε i ω) (H *ᵥ (fun i ↦ μ i + ε i ω)) ∂P =
      (σSq * ∑ i : ι, w i * τ i) / (Fintype.card ι : ℝ) +
        weightedNormSq (Matrix.diagonal w) (μ - H *ᵥ μ) / (Fintype.card ι : ℝ) +
        (σSq * (Hᵀ * Matrix.diagonal w * H * Matrix.diagonal τ -
          2 • (H * Matrix.diagonal τ * Matrix.diagonal w)).trace) / (Fintype.card ι : ℝ) := by
  let W : Matrix ι ι ℝ := Matrix.diagonal w
  let T : Matrix ι ι ℝ := Matrix.diagonal τ
  let IsubH : Matrix ι ι ℝ := 1 - H
  let rμ : ι → ℝ := μ - H *ᵥ μ
  have hint_ε : ∀ i, Integrable (ε i) P := fun i ↦ (hL2 i).integrable one_le_two
  have hresid : ∀ ω, (fun i ↦ μ i + ε i ω) - H *ᵥ (fun i ↦ μ i + ε i ω) =
      rμ + IsubH *ᵥ (fun i ↦ ε i ω) := fun ω ↦ by
    change (μ + fun i ↦ ε i ω) - H *ᵥ (μ + fun i ↦ ε i ω) =
      (μ - H *ᵥ μ) + (1 - H) *ᵥ (fun i ↦ ε i ω)
    rw [Matrix.mulVec_add, Matrix.sub_mulVec, Matrix.one_mulVec]
    abel
  have hexpand : ∀ ω, weightedNormSq W ((fun i ↦ μ i + ε i ω) - H *ᵥ (fun i ↦ μ i + ε i ω)) =
      weightedNormSq W rμ + 2 * weightedInner W rμ (IsubH *ᵥ (fun i ↦ ε i ω)) +
        weightedNormSq (IsubHᵀ * W * IsubH) (fun i ↦ ε i ω) := fun ω ↦ by
    rw [hresid ω]
    have hWsym : W.IsSymm := Matrix.isSymm_diagonal w
    rw [weightedNormSq_def, Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add,
      ← weightedNormSq_def, ← weightedNormSq_def, ← weightedInner_def, ← weightedInner_def,
      weightedInner_comm_of_isSymm hWsym (IsubH *ᵥ (fun i ↦ ε i ω)) rμ]
    have hquad : weightedNormSq W (IsubH *ᵥ (fun i ↦ ε i ω)) =
        weightedNormSq (IsubHᵀ * W * IsubH) (fun i ↦ ε i ω) := by
      rw [weightedNormSq_def, weightedNormSq_def, dotProduct_comm, Matrix.dotProduct_mulVec,
        ← Matrix.mulVec_transpose, dotProduct_comm, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    rw [hquad]
    ring
  have hlin : ∀ ω, weightedInner W rμ (IsubH *ᵥ (fun i ↦ ε i ω)) =
      ∑ j : ι, ((IsubHᵀ * W) *ᵥ rμ) j * ε j ω := fun ω ↦ by
    rw [weightedInner_def, Matrix.dotProduct_mulVec, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, ← Matrix.mulVec_transpose, (Matrix.isSymm_diagonal w).eq,
      Matrix.mulVec_mulVec]
    rfl
  have hcross_int : ∫ ω, weightedInner W rμ (IsubH *ᵥ (fun i ↦ ε i ω)) ∂P = 0 := by
    simp_rw [hlin]
    rw [integral_finsetSum _ fun j _ ↦ (hint_ε j).const_mul _]
    simp_rw [integral_const_mul, hmean, mul_zero, Finset.sum_const_zero]
  have hint_inner : Integrable (fun ω ↦ weightedInner W rμ (IsubH *ᵥ (fun i ↦ ε i ω))) P := by
    simp_rw [hlin]
    exact integrable_finsetSum _ fun j _ ↦ (hint_ε j).const_mul _
  have hint_cross : Integrable (fun ω ↦ 2 * weightedInner W rμ (IsubH *ᵥ (fun i ↦ ε i ω))) P :=
    hint_inner.const_mul 2
  have hint_quad : Integrable (fun ω ↦ weightedNormSq (IsubHᵀ * W * IsubH) (fun i ↦ ε i ω)) P := by
    have hq : (fun ω ↦ weightedNormSq (IsubHᵀ * W * IsubH) (fun i ↦ ε i ω)) =
        (fun ω ↦ ∑ i : ι, ∑ j : ι, (IsubHᵀ * W * IsubH) i j * (ε i ω * ε j ω)) := by
      ext ω
      simp only [weightedNormSq_def, dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hq]
    exact integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
      ((hL2 i).integrable_mul (hL2 j)).const_mul _
  simp_rw [wErrT_eq_weightedNormSq, integral_div]
  change (∫ ω, weightedNormSq W ((fun i ↦ μ i + ε i ω) - H *ᵥ (fun i ↦ μ i + ε i ω)) ∂P) /
      (Fintype.card ι : ℝ) = _
  simp_rw [hexpand]
  rw [integral_add ((integrable_const _).fun_add hint_cross) hint_quad,
    integral_add (integrable_const _) hint_cross,
    integral_const, probReal_univ, one_smul, integral_const_mul, hcross_int, mul_zero, add_zero,
    integral_weightedNormSq_error hL2 hvar huncorr (IsubHᵀ * W * IsubH)]
  have htrace_expand : (IsubHᵀ * W * IsubH * T).trace =
      (∑ i : ι, w i * τ i) + (Hᵀ * W * H * T - 2 • (H * T * W)).trace := by
    have hmat : IsubHᵀ * W * IsubH * T =
        W * T + Hᵀ * W * H * T - Hᵀ * W * T - W * H * T := by
      simp only [IsubH, Matrix.transpose_sub, Matrix.transpose_one, Matrix.sub_mul, Matrix.mul_sub,
        Matrix.one_mul, Matrix.mul_one]
      abel
    rw [hmat, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_sub,
      Matrix.trace_smul, nsmul_eq_mul]
    have hWT : (W * T).trace = ∑ i : ι, w i * τ i := by
      simp [W, T, Matrix.trace, Matrix.diagonal_mul_diagonal]
    have hHTW1 : (Hᵀ * W * T).trace = (H * T * W).trace := by
      rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_transpose, (Matrix.isSymm_diagonal τ).eq, (Matrix.isSymm_diagonal w).eq,
        Matrix.mul_assoc, Matrix.trace_mul_comm T (W * H)]
      rw [Matrix.mul_assoc, Matrix.trace_mul_comm W (H * T), ← Matrix.mul_assoc]
    have hHTW2 : (W * H * T).trace = (H * T * W).trace := by
      rw [Matrix.mul_assoc, Matrix.trace_mul_comm W (H * T)]
    rw [hWT, hHTW1, hHTW2]
    ring
  rw [htrace_expand]
  ring

/-- **Weighted out-of-sample error bias–variance decomposition
(inner expectation at fixed $x_\ast$)** (Appendix A.1): for a fixed test covariate $x_\ast$
with weight $w_\ast$, mean $\mu_\ast$, hat vector $h_\ast$, and test error $\varepsilon_\ast$
(mean $0$, variance $\sigma_\varepsilon^2 \tau_\ast$, uncorrelated with $\varepsilon_i$),
$\mathbb{E}[w_\ast (y_\ast - h_\ast^{\mathsf{T}} y)^2 \mid x_\ast, X] =
\sigma_\varepsilon^2 w_\ast \tau_\ast + w_\ast (\mu_\ast - h_\ast^{\mathsf{T}} \mu)^2 +
\sigma_\varepsilon^2 w_\ast \|h_\ast\|_T^2$. -/
theorem wErrR_inner_bias_variance {P : Measure Ω} [IsProbabilityMeasure P]
    {ε : ι → Ω → ℝ} {εStar : Ω → ℝ} {σSq wStar τStar μStar : ℝ} {τ μ hStar : ι → ℝ}
    (hL2 : ∀ i, MemLp (ε i) 2 P)
    (hL2Star : MemLp εStar 2 P)
    (hmean : ∀ i, ∫ ω, ε i ω ∂P = 0)
    (hmeanStar : ∫ ω, εStar ω ∂P = 0)
    (hvar : ∀ i, ∫ ω, (ε i ω) ^ 2 ∂P = σSq * τ i)
    (hvarStar : ∫ ω, (εStar ω) ^ 2 ∂P = σSq * τStar)
    (huncorr : ∀ i j, i ≠ j → ∫ ω, ε i ω * ε j ω ∂P = 0)
    (hindepStar : ∀ i, ∫ ω, εStar ω * ε i ω ∂P = 0) :
    ∫ ω, wStar * ((μStar + εStar ω) - hStar ⬝ᵥ (fun i ↦ μ i + ε i ω)) ^ 2 ∂P =
      σSq * (wStar * τStar) + wStar * (μStar - hStar ⬝ᵥ μ) ^ 2 +
        σSq * (wStar * weightedNormSq (Matrix.diagonal τ) hStar) := by
  let b : ℝ := μStar - hStar ⬝ᵥ μ
  let L : Ω → ℝ := fun ω ↦ ∑ i : ι, hStar i * ε i ω
  have hint_ε : ∀ i, Integrable (ε i) P := fun i ↦ (hL2 i).integrable one_le_two
  have hint_εStar : Integrable εStar P := hL2Star.integrable one_le_two
  have hL2_L : MemLp L 2 P := memLp_finsetSum _ fun i _ ↦ (hL2 i).const_mul (hStar i)
  have hint_L : Integrable L P := hL2_L.integrable one_le_two
  have hmean_L : ∫ ω, L ω ∂P = 0 := by
    rw [integral_finsetSum _ fun i _ ↦ (hint_ε i).const_mul _]
    simp_rw [integral_const_mul, hmean, mul_zero, Finset.sum_const_zero]
  have hcross_starL : ∫ ω, εStar ω * L ω ∂P = 0 := by
    have heq : (fun ω ↦ εStar ω * L ω) = (fun ω ↦ ∑ i : ι, hStar i * (εStar ω * ε i ω)) := by
      ext ω
      simp only [L, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [heq, integral_finsetSum (f := fun i ω ↦ hStar i * (εStar ω * ε i ω)) _
      fun i _ ↦ (hL2Star.integrable_mul (hL2 i)).const_mul _]
    simp_rw [integral_const_mul, hindepStar, mul_zero, Finset.sum_const_zero]
  have hdecomp : ∀ ω, ((μStar + εStar ω) - hStar ⬝ᵥ (fun i ↦ μ i + ε i ω)) ^ 2 =
      (εStar ω) ^ 2 + b ^ 2 + (L ω) ^ 2 + 2 * b * εStar ω - 2 * b * L ω -
        2 * (εStar ω * L ω) := fun ω ↦ by
    have hdot : hStar ⬝ᵥ (fun i ↦ μ i + ε i ω) = hStar ⬝ᵥ μ + L ω := by
      simp only [dotProduct, L, mul_add, Finset.sum_add_distrib]
    rw [hdot]
    simp only [b]
    ring
  simp_rw [integral_const_mul, hdecomp]
  have h1 : Integrable (fun ω ↦ (εStar ω) ^ 2) P := hL2Star.integrable_sq
  have h2 : Integrable (fun _ : Ω ↦ b ^ 2) P := integrable_const _
  have h3 : Integrable (fun ω ↦ (L ω) ^ 2) P := hL2_L.integrable_sq
  have h4 : Integrable (fun ω ↦ 2 * b * εStar ω) P := hint_εStar.const_mul _
  have h5 : Integrable (fun ω ↦ 2 * b * L ω) P := hint_L.const_mul _
  have h6 : Integrable (fun ω ↦ 2 * (εStar ω * L ω)) P := (hL2Star.integrable_mul hL2_L).const_mul _
  rw [integral_sub (((((h1.fun_add h2).fun_add h3).fun_add h4).sub' h5)) h6,
    integral_sub (((h1.fun_add h2).fun_add h3).fun_add h4) h5,
    integral_add ((h1.fun_add h2).fun_add h3) h4,
    integral_add (h1.fun_add h2) h3,
    integral_add h1 h2,
    hvarStar, integral_const, probReal_univ, one_smul,
    integral_sq_dotProduct_error hL2 hvar huncorr hStar,
    integral_const_mul, hmeanStar, mul_zero,
    integral_const_mul, hmean_L, mul_zero,
    integral_const_mul, hcross_starL, mul_zero]
  ring

section OutOfSampleWeighted

variable {Ω' : Type*} [MeasurableSpace Ω']

/-- **Weighted out-of-sample error bias–variance decomposition**
(Equation (3.3) / `\label{eq: bias_var_ErrR_weighted}`, Appendix A.1):
averaging the inner decomposition over the test covariate distribution `Q` yields
$\mathrm{wErrR}_X = \sigma_\varepsilon^2 \mathbb{E}[w_\ast \tau_\ast] +
\mathbb{E}[w_\ast (\mu_\ast - h_\ast^{\mathsf{T}} \mu)^2 \mid X] +
\sigma_\varepsilon^2 \mathbb{E}[w_\ast \|h_\ast\|_T^2 \mid X]$. -/
theorem wErrR_expectation_bias_variance {P : Measure Ω} [IsProbabilityMeasure P]
    {Q : Measure Ω'}
    {ε : ι → Ω → ℝ} {εStar : Ω' → Ω → ℝ} {σSq : ℝ} {τ μ : ι → ℝ}
    {wStar τStar μStar : Ω' → ℝ} {hStar : Ω' → ι → ℝ}
    (hL2 : ∀ i, MemLp (ε i) 2 P)
    (hL2Star : ∀ x, MemLp (εStar x) 2 P)
    (hmean : ∀ i, ∫ ω, ε i ω ∂P = 0)
    (hmeanStar : ∀ x, ∫ ω, εStar x ω ∂P = 0)
    (hvar : ∀ i, ∫ ω, (ε i ω) ^ 2 ∂P = σSq * τ i)
    (hvarStar : ∀ x, ∫ ω, (εStar x ω) ^ 2 ∂P = σSq * τStar x)
    (huncorr : ∀ i j, i ≠ j → ∫ ω, ε i ω * ε j ω ∂P = 0)
    (hindepStar : ∀ x i, ∫ ω, εStar x ω * ε i ω ∂P = 0)
    (hint_irred : Integrable (fun x ↦ wStar x * τStar x) Q)
    (hint_bias : Integrable (fun x ↦ wStar x * (μStar x - hStar x ⬝ᵥ μ) ^ 2) Q)
    (hint_var : Integrable (fun x ↦ wStar x * weightedNormSq (Matrix.diagonal τ) (hStar x)) Q) :
    ∫ x, (∫ ω, wStar x * ((μStar x + εStar x ω) - hStar x ⬝ᵥ (fun i ↦ μ i + ε i ω)) ^ 2 ∂P) ∂Q =
      σSq * (∫ x, wStar x * τStar x ∂Q) +
        (∫ x, wStar x * (μStar x - hStar x ⬝ᵥ μ) ^ 2 ∂Q) +
        σSq * (∫ x, wStar x * weightedNormSq (Matrix.diagonal τ) (hStar x) ∂Q) := by
  have hinner : ∀ x,
      ∫ ω, wStar x * ((μStar x + εStar x ω) - hStar x ⬝ᵥ (fun i ↦ μ i + ε i ω)) ^ 2 ∂P =
        σSq * (wStar x * τStar x) + wStar x * (μStar x - hStar x ⬝ᵥ μ) ^ 2 +
          σSq * (wStar x * weightedNormSq (Matrix.diagonal τ) (hStar x)) := fun x ↦
    wErrR_inner_bias_variance hL2 (hL2Star x) hmean (hmeanStar x) hvar (hvarStar x)
      huncorr (hindepStar x)
  simp_rw [hinner]
  rw [integral_add ((hint_irred.const_mul σSq).fun_add hint_bias) (hint_var.const_mul σSq),
    integral_add (hint_irred.const_mul σSq) hint_bias,
    integral_const_mul, integral_const_mul]

/-- **Weighted expected out-of-sample optimism decomposition**
(Equation (3.5) / `\label{eq: OptR_weighted_decomposition}` and Equation (4.6) /
`\label{eq: ErrR_decomposition}`):
$\mathrm{wOptR}_X = \mathrm{wErrR}_X - \mathrm{wErrT}_X =
\sigma_\varepsilon^2 (\mathbb{E}[w_\ast \tau_\ast] - \frac{1}{n}\sum_{i=1}^n w_i \tau_i) +
\Delta B_X + \frac{2}{n} \bar{w} \sigma_\varepsilon^2 \mathrm{df}_{\mathrm{R}}$. -/
theorem wOptR_decomposition [Nonempty ι] {P : Measure Ω} [IsProbabilityMeasure P]
    {Q : Measure Ω'}
    {ε : ι → Ω → ℝ} {εStar : Ω' → Ω → ℝ} {σSq : ℝ} {τ μ w : ι → ℝ}
    (hw : meanVal w ≠ 0)
    {wStar τStar μStar : Ω' → ℝ} {hStar : Ω' → ι → ℝ}
    (H : Matrix ι ι ℝ)
    (hL2 : ∀ i, MemLp (ε i) 2 P)
    (hL2Star : ∀ x, MemLp (εStar x) 2 P)
    (hmean : ∀ i, ∫ ω, ε i ω ∂P = 0)
    (hmeanStar : ∀ x, ∫ ω, εStar x ω ∂P = 0)
    (hvar : ∀ i, ∫ ω, (ε i ω) ^ 2 ∂P = σSq * τ i)
    (hvarStar : ∀ x, ∫ ω, (εStar x ω) ^ 2 ∂P = σSq * τStar x)
    (huncorr : ∀ i j, i ≠ j → ∫ ω, ε i ω * ε j ω ∂P = 0)
    (hindepStar : ∀ x i, ∫ ω, εStar x ω * ε i ω ∂P = 0)
    (hint_irred : Integrable (fun x ↦ wStar x * τStar x) Q)
    (hint_bias : Integrable (fun x ↦ wStar x * (μStar x - hStar x ⬝ᵥ μ) ^ 2) Q)
    (hint_var : Integrable (fun x ↦ wStar x * weightedNormSq (Matrix.diagonal τ) (hStar x)) Q) :
    (∫ x, (∫ ω, wStar x * ((μStar x + εStar x ω) - hStar x ⬝ᵥ (fun i ↦ μ i + ε i ω)) ^ 2 ∂P) ∂Q) -
      (∫ ω, wErrT w (fun i ↦ μ i + ε i ω) (H *ᵥ (fun i ↦ μ i + ε i ω)) ∂P) =
      σSq * ((∫ x, wStar x * τStar x ∂Q) - (∑ i : ι, w i * τ i) / (Fintype.card ι : ℝ)) +
        ((∫ x, wStar x * (μStar x - hStar x ⬝ᵥ μ) ^ 2 ∂Q) -
          weightedNormSq (Matrix.diagonal w) (μ - H *ᵥ μ) / (Fintype.card ι : ℝ)) +
        (2 / (Fintype.card ι : ℝ)) * meanVal w * σSq *
          dfRLinear H τ w
            (∫ x, wStar x * weightedNormSq (Matrix.diagonal τ) (hStar x) ∂Q) := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [wErrR_expectation_bias_variance hL2 hL2Star hmean hmeanStar hvar hvarStar huncorr hindepStar
    hint_irred hint_bias hint_var,
    wErrT_expectation_bias_variance hL2 hmean hvar huncorr H]
  rw [dfRLinear_def, dfFLinear_def, Matrix.trace_sub, Matrix.trace_smul, nsmul_eq_mul]
  have htr_comm : (Hᵀ * Matrix.diagonal w * H * Matrix.diagonal τ).trace =
      (Matrix.diagonal w * H * Matrix.diagonal τ * Hᵀ).trace := by
    rw [Matrix.mul_assoc Hᵀ, Matrix.mul_assoc Hᵀ, Matrix.trace_mul_comm Hᵀ]
  rw [htr_comm]
  field_simp [hcard, hw]
  ring

end OutOfSampleWeighted

/-- **Unweighted homoscedastic specialization of `wErrT_expectation_bias_variance`**
(Equation (2.4) / `\label{eq: bias_var_ErrT_unweighted}`). -/
theorem errT_unweighted_bias_variance [Nonempty ι] {P : Measure Ω} [IsProbabilityMeasure P]
    {ε : ι → Ω → ℝ} {σSq : ℝ} {μ : ι → ℝ}
    (hL2 : ∀ i, MemLp (ε i) 2 P)
    (hmean : ∀ i, ∫ ω, ε i ω ∂P = 0)
    (hvar : ∀ i, ∫ ω, (ε i ω) ^ 2 ∂P = σSq)
    (huncorr : ∀ i j, i ≠ j → ∫ ω, ε i ω * ε j ω ∂P = 0)
    (H : Matrix ι ι ℝ) :
    ∫ ω, wErrT (fun _ ↦ 1) (fun i ↦ μ i + ε i ω) (H *ᵥ (fun i ↦ μ i + ε i ω)) ∂P =
      σSq + weightedNormSq (1 : Matrix ι ι ℝ) (μ - H *ᵥ μ) / (Fintype.card ι : ℝ) +
        (σSq * (Hᵀ * H - 2 • H).trace) / (Fintype.card ι : ℝ) := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have h := wErrT_expectation_bias_variance (τ := fun _ ↦ 1) (μ := μ) (w := fun _ ↦ 1)
    hL2 hmean (fun i ↦ by simpa using hvar i) huncorr H
  simpa [Matrix.diagonal_one, hcard] using h

section OutOfSampleUnweighted

variable {Ω' : Type*} [MeasurableSpace Ω']

/-- **Unweighted homoscedastic specialization of `wErrR_expectation_bias_variance`**
(Equation (2.3) / `\label{eq: bias_var_ErrR_unweighted}`). -/
theorem errR_unweighted_bias_variance {P : Measure Ω} [IsProbabilityMeasure P]
    {Q : Measure Ω'} [IsProbabilityMeasure Q]
    {ε : ι → Ω → ℝ} {εStar : Ω' → Ω → ℝ} {σSq : ℝ} {μ : ι → ℝ}
    {μStar : Ω' → ℝ} {hStar : Ω' → ι → ℝ}
    (hL2 : ∀ i, MemLp (ε i) 2 P)
    (hL2Star : ∀ x, MemLp (εStar x) 2 P)
    (hmean : ∀ i, ∫ ω, ε i ω ∂P = 0)
    (hmeanStar : ∀ x, ∫ ω, εStar x ω ∂P = 0)
    (hvar : ∀ i, ∫ ω, (ε i ω) ^ 2 ∂P = σSq)
    (hvarStar : ∀ x, ∫ ω, (εStar x ω) ^ 2 ∂P = σSq)
    (huncorr : ∀ i j, i ≠ j → ∫ ω, ε i ω * ε j ω ∂P = 0)
    (hindepStar : ∀ x i, ∫ ω, εStar x ω * ε i ω ∂P = 0)
    (hint_bias : Integrable (fun x ↦ (μStar x - hStar x ⬝ᵥ μ) ^ 2) Q)
    (hint_var : Integrable (fun x ↦ weightedNormSq (1 : Matrix ι ι ℝ) (hStar x)) Q) :
    ∫ x, (∫ ω, ((μStar x + εStar x ω) - hStar x ⬝ᵥ (fun i ↦ μ i + ε i ω)) ^ 2 ∂P) ∂Q =
      σSq + (∫ x, (μStar x - hStar x ⬝ᵥ μ) ^ 2 ∂Q) +
        σSq * (∫ x, weightedNormSq (1 : Matrix ι ι ℝ) (hStar x) ∂Q) := by
  have h := wErrR_expectation_bias_variance (τ := fun _ ↦ 1) (wStar := fun _ ↦ 1)
    (τStar := fun _ ↦ 1) hL2 hL2Star hmean hmeanStar
    (fun i ↦ by simpa using hvar i) (fun x ↦ by simpa using hvarStar x)
    huncorr hindepStar (integrable_const _)
    (by simpa using hint_bias) (by simpa [Matrix.diagonal_one] using hint_var)
  simpa [Matrix.diagonal_one, probReal_univ] using h

/-- **Unweighted homoscedastic expected out-of-sample optimism decomposition**
(Equation `\label{eq: OptR_unweighted_decomposition}`):
$\mathrm{OptR}_X = \mathrm{ErrR}_X - \mathrm{ErrT}_X =
\Delta B_X + \frac{2}{n} \sigma_\varepsilon^2 \mathrm{df}_{\mathrm{R}}$. -/
theorem optR_unweighted_decomposition [Nonempty ι] {P : Measure Ω} [IsProbabilityMeasure P]
    {Q : Measure Ω'} [IsProbabilityMeasure Q]
    {ε : ι → Ω → ℝ} {εStar : Ω' → Ω → ℝ} {σSq : ℝ} {μ : ι → ℝ}
    {μStar : Ω' → ℝ} {hStar : Ω' → ι → ℝ}
    (H : Matrix ι ι ℝ)
    (hL2 : ∀ i, MemLp (ε i) 2 P)
    (hL2Star : ∀ x, MemLp (εStar x) 2 P)
    (hmean : ∀ i, ∫ ω, ε i ω ∂P = 0)
    (hmeanStar : ∀ x, ∫ ω, εStar x ω ∂P = 0)
    (hvar : ∀ i, ∫ ω, (ε i ω) ^ 2 ∂P = σSq)
    (hvarStar : ∀ x, ∫ ω, (εStar x ω) ^ 2 ∂P = σSq)
    (huncorr : ∀ i j, i ≠ j → ∫ ω, ε i ω * ε j ω ∂P = 0)
    (hindepStar : ∀ x i, ∫ ω, εStar x ω * ε i ω ∂P = 0)
    (hint_bias : Integrable (fun x ↦ (μStar x - hStar x ⬝ᵥ μ) ^ 2) Q)
    (hint_var : Integrable (fun x ↦ weightedNormSq (1 : Matrix ι ι ℝ) (hStar x)) Q) :
    (∫ x, (∫ ω, ((μStar x + εStar x ω) - hStar x ⬝ᵥ (fun i ↦ μ i + ε i ω)) ^ 2 ∂P) ∂Q) -
      (∫ ω, wErrT (fun _ ↦ 1) (fun i ↦ μ i + ε i ω) (H *ᵥ (fun i ↦ μ i + ε i ω)) ∂P) =
      ((∫ x, (μStar x - hStar x ⬝ᵥ μ) ^ 2 ∂Q) -
        weightedNormSq (1 : Matrix ι ι ℝ) (μ - H *ᵥ μ) / (Fintype.card ι : ℝ)) +
        (2 / (Fintype.card ι : ℝ)) * σSq *
          dfRLinear H (fun _ ↦ 1) (fun _ ↦ 1)
            (∫ x, weightedNormSq (1 : Matrix ι ι ℝ) (hStar x) ∂Q) := by
  have hw : meanVal (fun _ : ι ↦ (1 : ℝ)) ≠ 0 := by
    rw [meanVal_const]
    exact one_ne_zero
  have h := wOptR_decomposition (τ := fun _ ↦ 1) (w := fun _ ↦ 1) hw (wStar := fun _ ↦ 1)
    (τStar := fun _ ↦ 1) H hL2 hL2Star hmean hmeanStar
    (fun i ↦ by simpa using hvar i) (fun x ↦ by simpa using hvarStar x)
    huncorr hindepStar (integrable_const _)
    (by simpa using hint_bias) (by simpa [Matrix.diagonal_one] using hint_var)
  simpa [Matrix.diagonal_one, meanVal_const, probReal_univ] using h

end OutOfSampleUnweighted

end BiasVariance

/-! ### Proposition 3.1: Covariance Penalty and GDF Representations of
$\mathrm{df}_{\mathrm{R}} - \mathrm{df}_{\mathrm{F}}$ -/

private lemma dfRLinear_sub_dfFLinear_eq_sum {ι Ω' : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Ω'] {Q : Measure Ω'} {τ w : ι → ℝ} {wStar : Ω' → ℝ} {hStar : Ω' → ι → ℝ}
    (H : Matrix ι ι ℝ) (hint : ∀ i, Integrable (fun x ↦ wStar x * (hStar x i) ^ 2) Q) :
    dfRLinear H τ w (∫ x, wStar x * weightedNormSq (Matrix.diagonal τ) (hStar x) ∂Q) -
      dfFLinear H τ w =
      ((Fintype.card ι : ℝ) / (2 * meanVal w)) *
        ∑ i : ι, τ i *
          ((∫ x, wStar x * (hStar x i) ^ 2 ∂Q) -
            (∑ j : ι, w j * (H j i) ^ 2) / (Fintype.card ι : ℝ)) := by
  rw [dfRLinear_def, add_sub_cancel_left]
  congr 1
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  congr 1
  · have hsum_int : ∀ x, wStar x * weightedNormSq (Matrix.diagonal τ) (hStar x) =
        ∑ i : ι, τ i * (wStar x * (hStar x i) ^ 2) := fun x ↦ by
      rw [weightedNormSq_diagonal, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    simp_rw [hsum_int]
    rw [integral_finsetSum _ fun i _ ↦ (hint i).const_mul (τ i)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_const_mul]
  · simp_rw [← mul_div_assoc, ← Finset.sum_div]
    congr 1
    rw [Matrix.trace]
    simp_rw [Matrix.diag_apply, Matrix.mul_apply (N := Hᵀ), Matrix.mul_diagonal,
      Matrix.diagonal_mul, Matrix.transpose_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring

section Proposition31Cov

variable {ι Ω Ω' : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω] [MeasurableSpace Ω']

/-- **Proposition 3.1(i): Covariance penalty representation**
(`\label{prop: dfR_cov_representation}`):
for any linear procedure with hat matrix $H$ and hat vector $h_\ast(x_\ast)$,
$$\mathrm{df}_{\mathrm{R}} - \mathrm{df}_{\mathrm{F}} = \frac{n}{2\bar{w}} \sum_{i=1}^n \tau_i
\left[\mathbb{E}\!\left(w_\ast \frac{\mathrm{Cov}(y_i, \hat{\mu}_\ast \mid x_\ast, X)^2}
{(\sigma_\varepsilon^2 \tau_i)^2} \;\middle|\; X\right) - \frac{1}{n} \sum_{j=1}^n w_j
\frac{\mathrm{Cov}(y_i, \hat{\mu}_j \mid X)^2}{(\sigma_\varepsilon^2 \tau_i)^2}\right].$$ -/
theorem dfR_sub_dfF_cov_representation {P : Measure Ω} [IsProbabilityMeasure P]
    {Q : Measure Ω'}
    {ε : ι → Ω → ℝ} {σSq : ℝ} (hσ : σSq ≠ 0)
    {τ μ w : ι → ℝ} (hτ : ∀ i, τ i ≠ 0)
    {wStar : Ω' → ℝ} {hStar : Ω' → ι → ℝ}
    (H : Matrix ι ι ℝ)
    (hL2 : ∀ i, MemLp (ε i) 2 P)
    (hmean : ∀ i, ∫ ω, ε i ω ∂P = 0)
    (hvar : ∀ i, ∫ ω, (ε i ω) ^ 2 ∂P = σSq * τ i)
    (huncorr : ∀ i j, i ≠ j → ∫ ω, ε i ω * ε j ω ∂P = 0)
    (hint : ∀ i, Integrable (fun x ↦ wStar x * (hStar x i) ^ 2) Q) :
    dfRLinear H τ w (∫ x, wStar x * weightedNormSq (Matrix.diagonal τ) (hStar x) ∂Q) -
      dfFLinear H τ w =
      ((Fintype.card ι : ℝ) / (2 * meanVal w)) *
        ∑ i : ι, τ i *
          ((∫ x, wStar x *
              (cov[fun ω ↦ μ i + ε i ω,
                fun ω ↦ ∑ k : ι, hStar x k * (μ k + ε k ω); P] / (σSq * τ i)) ^ 2 ∂Q) -
            (∑ j : ι, w j *
              (cov[fun ω ↦ μ i + ε i ω,
                fun ω ↦ (H *ᵥ (fun k ↦ μ k + ε k ω)) j; P] / (σSq * τ i)) ^ 2) /
              (Fintype.card ι : ℝ)) := by
  have hcov_star : ∀ (x : Ω') (i : ι),
      cov[fun ω ↦ μ i + ε i ω, fun ω ↦ ∑ k : ι, hStar x k * (μ k + ε k ω); P] / (σSq * τ i) =
        hStar x i := fun x i ↦ by
    rw [cov_linear_combination hL2 hmean hvar huncorr (hStar x) i, mul_assoc,
      mul_div_cancel_right₀ _ (mul_ne_zero hσ (hτ i))]
  have hcov_in : ∀ (i j : ι),
      cov[fun ω ↦ μ i + ε i ω, fun ω ↦ (H *ᵥ (fun k ↦ μ k + ε k ω)) j; P] / (σSq * τ i) =
        H j i := fun i j ↦ by
    rw [cov_linear_entry hL2 hmean hvar huncorr H i j, mul_assoc,
      mul_div_cancel_right₀ _ (mul_ne_zero hσ (hτ i))]
  simp_rw [hcov_star, hcov_in]
  exact dfRLinear_sub_dfFLinear_eq_sum H hint

end Proposition31Cov

section Proposition31Deriv

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Partial derivative with respect to $\mu_i$ of the expected linear prediction
$\mathbb{E}[\hat{\mu} \mid X] = \sum_k c_k \mu_k$ equals $c_i$. -/
lemma deriv_expected_linear_pred {c μ : ι → ℝ} (i : ι) :
    deriv (fun t : ℝ ↦ ∑ k : ι, c k * Function.update μ i t k) (μ i) = c i := by
  have hhas : HasDerivAt (fun t : ℝ ↦ ∑ k : ι, c k * Function.update μ i t k) (c i) (μ i) := by
    have hfun : (fun t : ℝ ↦ ∑ k : ι, c k * Function.update μ i t k) =
        fun t : ℝ ↦ c i * t + ∑ k ∈ Finset.univ.erase i, c k * μ k := by
      ext t
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self]
      congr 1
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
    rw [hfun]
    simpa using ((hasDerivAt_id (μ i)).const_mul (c i)).add_const
      (∑ k ∈ Finset.univ.erase i, c k * μ k)
  exact hhas.deriv

end Proposition31Deriv

section Proposition31GDF

variable {ι Ω' : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω']

/-- **Proposition 3.1(ii): Generalized degrees of freedom (GDF) representation (repaired)**
(`\label{prop: dfR_cov_representation}`):
for a linear procedure $\hat{\mu} = H y$ with $\mathbb{E}[\hat{\mu}_\ast \mid x_\ast, X] =
h_\ast^{\mathsf{T}} \mu$ and $\mathbb{E}[\hat{\mu}_j \mid X] = (H \mu)_j$,
$$\mathrm{df}_{\mathrm{R}} - \mathrm{df}_{\mathrm{F}} = \frac{n}{2\bar{w}} \sum_{i=1}^n \tau_i
\left[\mathbb{E}\!\left(w_\ast \left(\frac{\partial \mathbb{E}[\hat{\mu}_\ast \mid x_\ast, X]}
{\partial \mu_i}\right)^2 \;\middle|\; X\right) - \frac{1}{n} \sum_{j=1}^n w_j
\left(\frac{\partial \mathbb{E}[\hat{\mu}_j \mid X]}{\partial \mu_i}\right)^2\right].$$
The factor $1/n$ in front of the second sum repairs its omission in the displayed equation of
compiled Proposition 3.1(ii). -/
theorem dfR_sub_dfF_gdf_representation {Q : Measure Ω'}
    {τ μ w : ι → ℝ} {wStar : Ω' → ℝ} {hStar : Ω' → ι → ℝ}
    (H : Matrix ι ι ℝ)
    (hint : ∀ i, Integrable (fun x ↦ wStar x * (hStar x i) ^ 2) Q) :
    dfRLinear H τ w (∫ x, wStar x * weightedNormSq (Matrix.diagonal τ) (hStar x) ∂Q) -
      dfFLinear H τ w =
      ((Fintype.card ι : ℝ) / (2 * meanVal w)) *
        ∑ i : ι, τ i *
          ((∫ x, wStar x *
              (deriv (fun t : ℝ ↦ ∑ k : ι, hStar x k * Function.update μ i t k) (μ i)) ^ 2 ∂Q) -
            (∑ j : ι, w j *
              (deriv (fun t : ℝ ↦ (H *ᵥ Function.update μ i t) j) (μ i)) ^ 2) /
              (Fintype.card ι : ℝ)) := by
  have hd_star : ∀ (x : Ω') (i : ι),
      deriv (fun t : ℝ ↦ ∑ k : ι, hStar x k * Function.update μ i t k) (μ i) = hStar x i :=
    fun x i ↦ deriv_expected_linear_pred (c := hStar x) (μ := μ) i
  have hd_in : ∀ (i j : ι),
      deriv (fun t : ℝ ↦ (H *ᵥ Function.update μ i t) j) (μ i) = H j i := fun i j ↦ by
    simpa [Matrix.mulVec, dotProduct] using
      deriv_expected_linear_pred (c := fun k ↦ H j k) (μ := μ) i
  simp_rw [hd_star, hd_in]
  exact dfRLinear_sub_dfFLinear_eq_sum H hint

end Proposition31GDF

/-- **Counterexample to compiled Proposition 3.1(ii) without the $1/n$ factor**:
Take $n = 2$, homoscedastic constant weights $w_1 = w_2 = 1$, $\tau_1 = \tau_2 = 1$, OLS sample
mean hat matrix $H = \frac{1}{2}\mathbf{1}\mathbf{1}^{\mathsf{T}}$ (for intercept-only regression
with $X = (1, 1)^{\mathsf{T}}$), and test point $x_\ast = 1$ (Dirac measure at $1$) with
$h_\ast = (1/2, 1/2)^{\mathsf{T}}$ and $w_\ast = 1$. Then all standing assumptions hold:
$\mathrm{df}_{\mathrm{R}} - \mathrm{df}_{\mathrm{F}} = 0$, whereas the displayed formula in
Proposition 3.1(ii) without $1/n$ evaluates to $-1/2 \neq 0$. -/
theorem prop_dfR_gdf_missing_factor_counterexample :
    let X : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (1 : ℝ)
    let H : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ (1 / 2 : ℝ)
    let τ : Fin 2 → ℝ := fun _ ↦ 1
    let w : Fin 2 → ℝ := fun _ ↦ 1
    let μ : Fin 2 → ℝ := fun _ ↦ 0
    let hStar : Unit → Fin 2 → ℝ := fun _ _ ↦ (1 / 2 : ℝ)
    let wStar : Unit → ℝ := fun _ ↦ 1
    let Q : Measure Unit := Measure.dirac ()
    H = X * (Xᵀ * Matrix.diagonal w * X)⁻¹ * Xᵀ * Matrix.diagonal w ∧
      hStar () = Matrix.diagonal w *ᵥ (X *ᵥ ((Xᵀ * Matrix.diagonal w * X)⁻¹ *ᵥ fun _ ↦ 1)) ∧
      dfRLinear H τ w (∫ x, wStar x * weightedNormSq (Matrix.diagonal τ) (hStar x) ∂Q) -
        dfFLinear H τ w = 0 ∧
      ((Fintype.card (Fin 2) : ℝ) / (2 * meanVal w)) *
        ∑ i : Fin 2, τ i *
          ((∫ x, wStar x *
              (deriv (fun t : ℝ ↦ ∑ k : Fin 2, hStar x k * Function.update μ i t k) (μ i)) ^ 2 ∂Q) -
            (∑ j : Fin 2, w j *
              (deriv (fun t : ℝ ↦ (H *ᵥ Function.update μ i t) j) (μ i)) ^ 2)) = -1 / 2 := by
  intro X H τ w μ hStar wStar Q
  have hGval : Xᵀ * Matrix.diagonal w * X = Matrix.of fun _ _ ↦ (2 : ℝ) := by
    ext i j
    fin_cases i; fin_cases j
    simp [X, w, Matrix.mul_apply]
  have hGinv : (Xᵀ * Matrix.diagonal w * X)⁻¹ = Matrix.of fun _ _ ↦ (1 / 2 : ℝ) := by
    apply Matrix.inv_eq_right_inv
    rw [hGval]
    ext i j
    fin_cases i; fin_cases j
    simp [Matrix.mul_apply]
  have hH_eq : H = X * (Xᵀ * Matrix.diagonal w * X)⁻¹ * Xᵀ * Matrix.diagonal w := by
    rw [hGinv]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [H, X, w, Matrix.mul_apply]
  have hhStar_eq :
      hStar () = Matrix.diagonal w *ᵥ (X *ᵥ ((Xᵀ * Matrix.diagonal w * X)⁻¹ *ᵥ fun _ ↦ 1)) := by
    rw [hGinv]
    ext i
    fin_cases i <;> simp [hStar, X, w, Matrix.mulVec, dotProduct]
  have hd_star : ∀ i : Fin 2,
      deriv (fun t : ℝ ↦ ∑ k : Fin 2, hStar () k * Function.update μ i t k) (μ i) = 1 / 2 :=
    fun i ↦ deriv_expected_linear_pred (c := hStar ()) (μ := μ) i
  have hd_in : ∀ i j : Fin 2,
      deriv (fun t : ℝ ↦ (H *ᵥ Function.update μ i t) j) (μ i) = 1 / 2 := fun i j ↦ by
    simpa [Matrix.mulVec, dotProduct, H] using
      deriv_expected_linear_pred (c := fun k ↦ H j k) (μ := μ) i
  have hwbar : meanVal w = 1 := meanVal_const 1
  have hQ1 : ∫ x, wStar x * weightedNormSq (Matrix.diagonal τ) (hStar x) ∂Q = 1 / 2 := by
    simp only [Q, integral_dirac, wStar, weightedNormSq_diagonal, τ, hStar, Fin.sum_univ_two]
    norm_num
  have htr : (Matrix.diagonal w * H * Matrix.diagonal τ * Hᵀ).trace = 1 := by
    simp only [w, τ, Matrix.diagonal_one, Matrix.one_mul, Matrix.mul_one, Matrix.trace,
      Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, H, Matrix.of_apply,
      Fin.sum_univ_two]
    norm_num
  refine ⟨hH_eq, hhStar_eq, ?_, ?_⟩
  · rw [dfRLinear_def, add_sub_cancel_left, hQ1, htr, hwbar, Fintype.card_fin]
    norm_num
  · simp_rw [Q, integral_dirac, hd_star, hd_in]
    simp only [hwbar, Fintype.card_fin, τ, w, wStar, Fin.sum_univ_two]
    norm_num

end Papers.arxiv_2204_07021
