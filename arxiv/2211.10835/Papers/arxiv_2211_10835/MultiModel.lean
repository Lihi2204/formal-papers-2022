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

public import Mathlib.GroupTheory.Perm.Basic
public import Papers.arxiv_2211_10835.RateFunctions
public import Papers.arxiv_2211_10835.StaticMFMC

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Multi-Model Context-Aware Multi-Fidelity Monte Carlo Estimation and Scenarios

This module formalizes the sequential multi-model context-aware multi-fidelity Monte Carlo
(CA-MFMC) optimization theory, model-reordering invariance, empirical replicate MSE, and concrete
numerical experiment parameter verifications from Farcas et al. (`arXiv:2211.10835v1`) in Lean with
standard Lean axioms:

1. **Remaining Budget and Accumulated Residual**:
   Sequential remaining budget $p_{m} = p - \sum_{j=1}^{m} n_j$ (`caMFMCRemainingBudget`) and
   accumulated correlation residual
   $\kappa_{m} = \sum_{j=0}^{m-1} w_j(n_j)(1 - \rho_{j+1}^2(n_{j+1}))$ (`caMFMCAccumResidual`),
   with base-case and recurrence lemmas.
2. **Multi-Model CA-MFMC MSE Upper Bound (Lemma 1)**:
   The Cauchy--Schwarz sum-of-squares inequality `sq_sum_range_le_mul_sum_sq`, the multi-model
   rate upper bound `lm_BoundMSEMulti`, and a concrete $k = 2$ counterexample
   (`counterexample_lemma1_pk_index_typo`) documenting the index typo in the source definition of
   $p_{k-1}$.
3. **Sequential Multi-Model Objective and Existence/Uniqueness/Boundedness (Propositions 3--4)**:
   Stage-$j$ objective `caMFMCObjSeq`, recursively coupled sequential minimizers
   `caMFMCSeqMinimizer`, single-stage and coupled multi-stage unique global minimizer theorems
   (`prop_MultiCAMFMC_step`, `prop_MultiCAMFMC`), and budget-independent upper bounds
   (`prop_BoundMulti_step`, `prop_BoundMulti`, proving uniform $p$-independence across varying
   budgets $p$).
4. **Hierarchy Ordering and Model Swapping (Remark 2)**:
   Identification of `caMFMCMSE` with `mfmcOptimalMSE` and optimal MFMC sample variance under
   `MFMCHierarchyOrdered` (`caMFMCMSE_eq_mfmcOptimalMSE_of_ordered`), together with permutation
   invariance of remaining budget and evaluation cost (`caMFMCRemainingBudget_perm_eq`,
   `mfmcCost_perm_eq`, `remark2_reordered_caMFMCMSE_eq_mfmcOptimalMSE`).
5. **Empirical Replicate MSE and Numerical Scenario Verifications**:
   Replicate MSE `empiricalReplicateMSE` and verified rate-function, concavity, and
   second-derivative strict-positivity properties for the 2-model Thermal Block
   (RB + $\varepsilon$-SVR) and 3-model ASDEX Upgrade (coarse-grid + sparse grid + deep neural
   network) experiments, covering both the Section 4.2.6 swapped/printed formulations and the
   canonical Eq. (3.13) formulation.

## Main declarations

* `Papers.arxiv_2211_10835.caMFMCRemainingBudget`,
  `Papers.arxiv_2211_10835.caMFMCAccumResidual`.
* `Papers.arxiv_2211_10835.sq_sum_range_le_mul_sum_sq`,
  `Papers.arxiv_2211_10835.lm_BoundMSEMulti`,
  `Papers.arxiv_2211_10835.counterexample_lemma1_pk_index_typo`.
* `Papers.arxiv_2211_10835.caMFMCObjSeq`, `Papers.arxiv_2211_10835.caMFMCSeqMinimizer`,
  `Papers.arxiv_2211_10835.prop_MultiCAMFMC_step`, `Papers.arxiv_2211_10835.prop_MultiCAMFMC`,
  `Papers.arxiv_2211_10835.prop_BoundMulti_step`, `Papers.arxiv_2211_10835.prop_BoundMulti`.
* `Papers.arxiv_2211_10835.caMFMCMSE_eq_mfmcOptimalMSE_of_ordered`,
  `Papers.arxiv_2211_10835.remark2_reordered_caMFMCMSE_eq_mfmcOptimalMSE`.
* `Papers.arxiv_2211_10835.empiricalReplicateMSE`,
  `Papers.arxiv_2211_10835.tb_svr_extraStrictConvex_on_Icc`,
  `Papers.arxiv_2211_10835.aug_sg_strictConvex_on_Ioi`,
  `Papers.arxiv_2211_10835.aug_dnn_extraStrictConvex_on_Icc`,
  `Papers.arxiv_2211_10835.aug_dnn_printed_extraStrictConvex_on_Icc`,
  `Papers.arxiv_2211_10835.aug_dnn_canonical_extraStrictConvex_on_Icc`.

## Source correspondence

* Eq. (3.12): `caMFMCRemainingBudget`, `caMFMCAccumResidual`.
* Lemma 1, Eq. (3.11): `sq_sum_range_le_mul_sum_sq`, `lm_BoundMSEMulti`.
* Eq. (3.13): `caMFMCObjSeq`.
* Proposition 3, Eq. (3.14): `caMFMCSeqMinimizer`, `prop_MultiCAMFMC_step`, `prop_MultiCAMFMC`.
* Proposition 4: `prop_BoundMulti_step`, `prop_BoundMulti`.
* Remark 2: `caMFMCMSE_eq_mfmcOptimalMSE_of_ordered`,
  `caMFMCRemainingBudget_perm_eq`, `mfmcCost_perm_eq`,
  `remark2_reordered_caMFMCMSE_eq_mfmcOptimalMSE`.
* Eq. (4.3), Section 4.1.5: `empiricalReplicateMSE`, `tb_svr_extraStrictConvex_on_Icc`.
* Table 5, Section 4.2, Section 4.2.6: `aug_sg_strictConvex_on_Ioi`,
  `aug_dnn_extraStrictConvex_on_Icc`, `aug_dnn_printed_extraStrictConvex_on_Icc`,
  `aug_dnn_canonical_extraStrictConvex_on_Icc`.

## Formalization Notes

* In Section 3, the remaining budget $p_{k-1}$ is printed with summand
  $n_k$ instead of $n_j$ ($p_{k-1} = p - \sum_{j=1}^{k-1} n_k$). When $n_1 \ne n_2$ (e.g.,
  $k = 2$, $n_1 = 1$, $n_2 = 10$, $p = 15$), the literal formula yields $(p - n_2) - n_2 = -5 < 0$
  and a strictly negative upper bound violating Lemma 1 (`counterexample_lemma1_pk_index_typo`),
  whereas the intended definition $p_{k-1} = p - \sum_{j=1}^{k-1} n_j$ gives $p_1 - n_2 = 4 > 0$
  and validates `lm_BoundMSEMulti`.
* In Section 4.1.5, the text swaps
  the symbols $\kappa_1$ and $\kappa_2$ relative to Eq. (3.12) (writing
  $\kappa_1 = c_{c,1} r_{c,1}(n_1^*)$ and $\kappa_2 = c_{a,1} r_{a,1}(n_1^*)$ while assigning the
  numerical values $2.0061 \times 10^{-5}$ to $\kappa_1$ and $2.1227 \times 10^{-4}$ to
  $\kappa_2$, and printing $\hat{c}_{a,3} = \kappa_2 c_{a,3}$ instead of $\hat{c}_{a,2}$); we use
  the numerical values $\kappa_1 = 2.0061 \times 10^{-5}$ and $\hat{c}_{a,2} = \kappa_2 c_{a,2}$
  with $\kappa_2 = 2.1227 \times 10^{-4}$ as in Figure 5.
* In Section 4.2.6, the text similarly swaps $\kappa_1$ and $\kappa_2$ relative to Eq. (3.12) and
  Eq. (3.13), writing $h_3(n_3) = \kappa_2 + \hat{c}_{a,3} r_{a,3}(n_3) + c_{c,3} r_{c,3}(n_3)$
  with $\kappa_2 = w_1 = 0.0849$ and $\hat{c}_{a,3} = \kappa_1 c_{a,3}$ where
  $\kappa_1 = 1 - \rho_1^2 = 0.0018$ (note also that $\rho_1 = 0.9990$ gives
  $1 - \rho_1^2 = 0.001999$ vs. printed $0.0018$). Since $0.0018 < 0.001999 < 0.0849$, strict
  positivity of $h_3''$ on $[1, 24330]$ holds under all three formulations
  (`aug_dnn_printed_extraStrictConvex_on_Icc`, `aug_dnn_extraStrictConvex_on_Icc`, and the
  Eq. (3.13)-canonical `aug_dnn_canonical_extraStrictConvex_on_Icc`).
-/

public section

namespace Papers.arxiv_2211_10835

open Finset

/-! ### 1. Remaining Budget $p_{k-1}$ and Accumulated Residual $\kappa_{k-1}$ -/

/-- Remaining sampling budget $p_m = p - \sum_{j=1}^m n_j$ after training the first $m$
low-fidelity models. -/
@[nolint defsWithUnderscore] def caMFMCRemainingBudget (p : ℝ) (n : ℕ → ℝ) (m : ℕ) : ℝ :=
  p - ∑ j ∈ Icc 1 m, n j

theorem caMFMCRemainingBudget_def (p : ℝ) (n : ℕ → ℝ) (m : ℕ) :
    caMFMCRemainingBudget p n m = p - ∑ j ∈ Icc 1 m, n j := by rfl

@[simp, grind =]
theorem caMFMCRemainingBudget_apply (p : ℝ) (n : ℕ → ℝ) (m : ℕ) :
    caMFMCRemainingBudget p n m = p - ∑ j ∈ Icc 1 m, n j := by rfl

/-- Base case $p_0 = p$ for `caMFMCRemainingBudget`. -/
theorem caMFMCRemainingBudget_zero (p : ℝ) (n : ℕ → ℝ) :
    caMFMCRemainingBudget p n 0 = p := by
  simp

/-- Recurrence $p_{m+1} = p_m - n_{m+1}$ for `caMFMCRemainingBudget`. -/
theorem caMFMCRemainingBudget_succ (p : ℝ) (n : ℕ → ℝ) (m : ℕ) :
    caMFMCRemainingBudget p n (m + 1) = caMFMCRemainingBudget p n m - n (m + 1) := by
  rw [caMFMCRemainingBudget_apply, caMFMCRemainingBudget_apply,
    sum_Icc_succ_top (Nat.succ_pos m)]
  ring

/-- For $k \ge 1$, $p_{k-1} - n_k = p - \sum_{i=1}^k n_i$. -/
theorem caMFMCRemainingBudget_pred_sub {k : ℕ} (hk : 1 ≤ k) (p : ℝ) (n : ℕ → ℝ) :
    caMFMCRemainingBudget p n (k - 1) - n k = p - ∑ i ∈ Icc 1 k, n i := by
  have hsucc := caMFMCRemainingBudget_succ p n (k - 1)
  have hk1 : k - 1 + 1 = k := Nat.sub_add_cancel hk
  rw [hk1] at hsucc
  rw [← hsucc, caMFMCRemainingBudget_apply]

/-- Accumulated weighted correlation residual
$\kappa_m = \sum_{j=0}^{m-1} w_j(n_j)(1 - \rho_{j+1}^2(n_{j+1}))$ prior to stage $m + 1$. -/
@[nolint defsWithUnderscore] def caMFMCAccumResidual (n : ℕ → ℝ) (w ρ : ℕ → ℝ → ℝ) (m : ℕ) : ℝ :=
  ∑ j ∈ range m, w j (n j) * (1 - ρ (j + 1) (n (j + 1)) ^ 2)

theorem caMFMCAccumResidual_def (n : ℕ → ℝ) (w ρ : ℕ → ℝ → ℝ) (m : ℕ) :
    caMFMCAccumResidual n w ρ m =
      ∑ j ∈ range m, w j (n j) * (1 - ρ (j + 1) (n (j + 1)) ^ 2) := by rfl

@[simp, grind =]
theorem caMFMCAccumResidual_apply (n : ℕ → ℝ) (w ρ : ℕ → ℝ → ℝ) (m : ℕ) :
    caMFMCAccumResidual n w ρ m =
      ∑ j ∈ range m, w j (n j) * (1 - ρ (j + 1) (n (j + 1)) ^ 2) := by rfl

/-- Base case $\kappa_0 = 0$ for `caMFMCAccumResidual`. -/
theorem caMFMCAccumResidual_zero (n : ℕ → ℝ) (w ρ : ℕ → ℝ → ℝ) :
    caMFMCAccumResidual n w ρ 0 = 0 := by
  simp

/-- Recurrence $\kappa_{m+1} = \kappa_m + w_m(n_m)(1 - \rho_{m+1}^2(n_{m+1}))$. -/
theorem caMFMCAccumResidual_succ (n : ℕ → ℝ) (w ρ : ℕ → ℝ → ℝ) (m : ℕ) :
    caMFMCAccumResidual n w ρ (m + 1) =
      caMFMCAccumResidual n w ρ m + w m (n m) * (1 - ρ (m + 1) (n (m + 1)) ^ 2) := by
  simp [sum_range_succ]

/-- Nonnegativity of `caMFMCAccumResidual` when $w_j(n_j) \ge 0$ and $\rho_{j+1}(n_{j+1})^2 \le 1$
for all $j < m$. -/
theorem caMFMCAccumResidual_nonneg {n : ℕ → ℝ} {w ρ : ℕ → ℝ → ℝ} {m : ℕ}
    (hw : ∀ j < m, 0 ≤ w j (n j)) (hρ : ∀ j < m, ρ (j + 1) (n (j + 1)) ^ 2 ≤ 1) :
    0 ≤ caMFMCAccumResidual n w ρ m := by
  rw [caMFMCAccumResidual_apply]
  refine sum_nonneg fun j hj ↦ ?_
  have hjm : j < m := mem_range.mp hj
  exact mul_nonneg (hw j hjm) (sub_nonneg.mpr (hρ j hjm))

/-! ### 2. Multi-Model CA-MFMC MSE Upper Bound (Lemma 1) and Index-Typo Counterexample -/

/-- Sum-of-squares Cauchy--Schwarz inequality
$(\sum_{i=0}^k a_i)^2 \le (k + 1) \sum_{i=0}^k a_i^2$. -/
theorem sq_sum_range_le_mul_sum_sq (k : ℕ) (a : ℕ → ℝ) :
    (∑ i ∈ range (k + 1), a i) ^ 2 ≤ ((k : ℝ) + 1) * ∑ i ∈ range (k + 1), a i ^ 2 := by
  have hcs := sum_mul_sq_le_sq_mul_sq (range (k + 1)) (fun _ ↦ (1 : ℝ)) a
  have hones : ∑ _ ∈ range (k + 1), (1 : ℝ) ^ 2 = (k : ℝ) + 1 := by
    simp [Nat.cast_add]
  simpa [hones] using hcs

/-- **Lemma 1**: for $k \ge 1$ low-fidelity models with positive
remaining budget $p_{k-1} - n_k > 0$, $n_k > 0$, nonnegative costs $w_j(n_j) \ge 0$, monotone
squared correlations
$1 \ge \rho_0(n_0)^2 \ge \dots \ge \rho_k(n_k)^2 \ge \rho_{k+1}(n_{k+1})^2 = 0$,
and accuracy and cost rate bounds at stage $k$,
$$\mathrm{MSE}[\hat{E}^{\mathrm{CA\text{-}MFMC}}_{n_1, \dots, n_k}] \le
\frac{(k + 1) \sigma_0^2}{p_{k-1} - n_k}
\left(\kappa_{k-1} + w_{k-1}(n_{k-1}) c_{a,k} r_{a,k}(n_k) + c_{c,k} r_{c,k}(n_k)\right).$$ -/
theorem lm_BoundMSEMulti {k : ℕ} (hk : 1 ≤ k) (σ₀ p : ℝ) {n : ℕ → ℝ} {w ρ : ℕ → ℝ → ℝ}
    {c_a c_c : ℕ → ℝ} {r_a r_c : ℕ → ℝ → ℝ}
    (hbudget : 0 < p - ∑ i ∈ Icc 1 k, n i) (hnk : 0 < n k)
    (hw : ∀ j ≤ k, 0 ≤ w j (n j)) (hρ_le_one : ∀ j ≤ k, ρ j (n j) ^ 2 ≤ 1)
    (hρ_anti : ∀ j ≤ k, ρ (j + 1) (n (j + 1)) ^ 2 ≤ ρ j (n j) ^ 2)
    (hρ_end : ρ (k + 1) (n (k + 1)) = 0)
    (hacc : SatisfiesAccuracyRateBound (ρ k) (c_a k) (r_a k))
    (hcost : SatisfiesCostRateBound (w k) (c_c k) (r_c k)) :
    caMFMCMSE k σ₀ p n w ρ ≤
      (((k : ℝ) + 1) * σ₀ ^ 2 / (caMFMCRemainingBudget p n (k - 1) - n k)) *
        (caMFMCAccumResidual n w ρ (k - 1) +
          w (k - 1) (n (k - 1)) * c_a k * r_a k (n k) + c_c k * r_c k (n k)) := by
  rw [caMFMCMSE_apply, caMFMCRemainingBudget_pred_sub hk]
  have hsq_sum := sq_sum_range_le_mul_sum_sq k
    (fun j ↦ Real.sqrt (w j (n j) * (ρ j (n j) ^ 2 - ρ (j + 1) (n (j + 1)) ^ 2)))
  have hsq_elim : ∑ j ∈ range (k + 1),
      Real.sqrt (w j (n j) * (ρ j (n j) ^ 2 - ρ (j + 1) (n (j + 1)) ^ 2)) ^ 2 =
      ∑ j ∈ range (k + 1), w j (n j) * (ρ j (n j) ^ 2 - ρ (j + 1) (n (j + 1)) ^ 2) := by
    refine sum_congr rfl fun j hj ↦ ?_
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hj)
    exact Real.sq_sqrt (mul_nonneg (hw j hjk) (sub_nonneg.mpr (hρ_anti j hjk)))
  rw [hsq_elim] at hsq_sum
  have hk1 : k - 1 + 1 = k := Nat.sub_add_cancel hk
  have hsplit : ∑ j ∈ range (k + 1), w j (n j) * (ρ j (n j) ^ 2 - ρ (j + 1) (n (j + 1)) ^ 2) =
      (∑ j ∈ range (k - 1), w j (n j) * (ρ j (n j) ^ 2 - ρ (j + 1) (n (j + 1)) ^ 2)) +
        w (k - 1) (n (k - 1)) * (ρ (k - 1) (n (k - 1)) ^ 2 - ρ k (n k) ^ 2) +
        w k (n k) * (ρ k (n k) ^ 2 - ρ (k + 1) (n (k + 1)) ^ 2) := by
    rw [sum_range_succ]
    conv_lhs => lhs; rw [← hk1, sum_range_succ, hk1]
  have hhead : ∑ j ∈ range (k - 1), w j (n j) * (ρ j (n j) ^ 2 - ρ (j + 1) (n (j + 1)) ^ 2) ≤
      caMFMCAccumResidual n w ρ (k - 1) := by
    rw [caMFMCAccumResidual_apply]
    refine sum_le_sum fun j hj ↦ ?_
    have hjk : j ≤ k := by have := mem_range.mp hj; omega
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right (hρ_le_one j hjk) _) (hw j hjk)
  have hmid : w (k - 1) (n (k - 1)) * (ρ (k - 1) (n (k - 1)) ^ 2 - ρ k (n k) ^ 2) ≤
      w (k - 1) (n (k - 1)) * c_a k * r_a k (n k) := by
    have h1 : ρ (k - 1) (n (k - 1)) ^ 2 - ρ k (n k) ^ 2 ≤ 1 - ρ k (n k) ^ 2 :=
      sub_le_sub_right (hρ_le_one (k - 1) (by omega)) _
    have h2 : 1 - ρ k (n k) ^ 2 ≤ c_a k * r_a k (n k) := hacc.bound hnk
    have h3 := mul_le_mul_of_nonneg_left (h1.trans h2) (hw (k - 1) (by omega))
    linarith [show w (k - 1) (n (k - 1)) * (c_a k * r_a k (n k)) =
      w (k - 1) (n (k - 1)) * c_a k * r_a k (n k) by ring]
  have htail : w k (n k) * (ρ k (n k) ^ 2 - ρ (k + 1) (n (k + 1)) ^ 2) ≤ c_c k * r_c k (n k) := by
    rw [hρ_end, zero_pow two_ne_zero, sub_zero]
    have h1 : w k (n k) * ρ k (n k) ^ 2 ≤ w k (n k) := by
      simpa using mul_le_mul_of_nonneg_left (hρ_le_one k le_rfl) (hw k le_rfl)
    exact h1.trans (hcost.bound hnk)
  have hinner : ∑ j ∈ range (k + 1), w j (n j) * (ρ j (n j) ^ 2 - ρ (j + 1) (n (j + 1)) ^ 2) ≤
      caMFMCAccumResidual n w ρ (k - 1) +
        w (k - 1) (n (k - 1)) * c_a k * r_a k (n k) + c_c k * r_c k (n k) := by
    linarith
  have htotal_sq :
      (∑ j ∈ range (k + 1),
        Real.sqrt (w j (n j) * (ρ j (n j) ^ 2 - ρ (j + 1) (n (j + 1)) ^ 2))) ^ 2 ≤
      ((k : ℝ) + 1) * (caMFMCAccumResidual n w ρ (k - 1) +
        w (k - 1) (n (k - 1)) * c_a k * r_a k (n k) + c_c k * r_c k (n k)) :=
    hsq_sum.trans (mul_le_mul_of_nonneg_left hinner (by positivity))
  have hmul := mul_le_mul_of_nonneg_left htotal_sq
    (div_nonneg (sq_nonneg σ₀) hbudget.le)
  linarith [show (σ₀ ^ 2 / (p - ∑ i ∈ Icc 1 k, n i)) * (((k : ℝ) + 1) *
      (caMFMCAccumResidual n w ρ (k - 1) +
        w (k - 1) (n (k - 1)) * c_a k * r_a k (n k) + c_c k * r_c k (n k))) =
    (((k : ℝ) + 1) * σ₀ ^ 2 / (p - ∑ i ∈ Icc 1 k, n i)) *
      (caMFMCAccumResidual n w ρ (k - 1) +
        w (k - 1) (n (k - 1)) * c_a k * r_a k (n k) + c_c k * r_c k (n k)) by ring]

/-- **Counterexample to the literal index typo in Eq. (3.12)**: for $k = 2$,
$p = 15$, $n_1 = 1$, and $n_2 = 10$, all hypotheses of Lemma 1 (`lm_BoundMSEMulti`) hold with
positive true remaining budget $p - (n_1 + n_2) = 4 > 0$ and strictly positive `caMFMCMSE`, yet
replacing $p_{k-1} = p - \sum_{j=1}^{k-1} n_j$ by the printed formula
$p_{k-1}^{\mathrm{typo}} = p - \sum_{j=1}^{k-1} n_k$ yields $(p - n_2) - n_2 = -5 < 0$ and a
strictly negative right-hand side, violating the MSE upper bound. -/
theorem counterexample_lemma1_pk_index_typo :
    let k : ℕ := 2
    let p : ℝ := 15
    let σ₀ : ℝ := 1
    let n : ℕ → ℝ := fun j ↦ if j = 0 then 0 else if j = 1 then 1 else 10
    let w : ℕ → ℝ → ℝ := fun j x ↦ if j = 0 then 1 else if j = 1 then 1 / 2 else x / 40
    let ρ : ℕ → ℝ → ℝ := fun j x ↦ if j ≤ 1 then 1 else if j = 2 then 1 - Real.exp (-x) else 0
    let c_a : ℕ → ℝ := fun _ ↦ 2
    let c_c : ℕ → ℝ := fun _ ↦ 1
    let r_a : ℕ → ℝ → ℝ := fun _ ↦ expDecayRate 1
    let r_c : ℕ → ℝ → ℝ := fun _ ↦ algebraicGrowthRate 1
    let p_pred_typo : ℝ := p - ∑ _ ∈ Icc 1 (k - 1), n k
    0 < p - ∑ i ∈ Icc 1 k, n i ∧
    0 < n k ∧
    (∀ j ≤ k, 0 ≤ w j (n j)) ∧
    (∀ j ≤ k, ρ j (n j) ^ 2 ≤ 1) ∧
    (∀ j ≤ k, ρ (j + 1) (n (j + 1)) ^ 2 ≤ ρ j (n j) ^ 2) ∧
    ρ (k + 1) (n (k + 1)) = 0 ∧
    SatisfiesAccuracyRateBound (ρ k) (c_a k) (r_a k) ∧
    SatisfiesCostRateBound (w k) (c_c k) (r_c k) ∧
    0 < caMFMCMSE k σ₀ p n w ρ ∧
    (((k : ℝ) + 1) * σ₀ ^ 2 / (p_pred_typo - n k)) *
      (caMFMCAccumResidual n w ρ (k - 1) +
        w (k - 1) (n (k - 1)) * c_a k * r_a k (n k) + c_c k * r_c k (n k)) <
      caMFMCMSE k σ₀ p n w ρ := by
  intro k p σ₀ n w ρ c_a c_c r_a r_c p_pred_typo
  have hexp10_pos : 0 < Real.exp (-10 : ℝ) := Real.exp_pos _
  have hexp10_lt_one : Real.exp (-10 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hrho2_pos : 0 < 1 - Real.exp (-10 : ℝ) := sub_pos.mpr hexp10_lt_one
  have hrho2_lt_one : 1 - Real.exp (-10 : ℝ) < 1 := by linarith
  have hrho2_sq_lt_one : (1 - Real.exp (-10 : ℝ)) ^ 2 < 1 := by nlinarith
  have hrho2_sq_pos : 0 < (1 - Real.exp (-10 : ℝ)) ^ 2 := sq_pos_of_pos hrho2_pos
  have hbudget : 0 < p - ∑ i ∈ Icc 1 k, n i := by
    have hsum : ∑ i ∈ Icc 1 2, n i = 11 := by
      rw [sum_Icc_succ_top (by decide : 1 ≤ 2), Icc_self, sum_singleton]
      simp [n]; norm_num
    dsimp [p, k]; rw [hsum]; norm_num
  have hnk : 0 < n k := by dsimp [n, k]; norm_num
  have hw : ∀ j ≤ k, 0 ≤ w j (n j) := by
    intro j hj
    interval_cases j <;> simp [w, n]; norm_num
  have hρ_le_one : ∀ j ≤ k, ρ j (n j) ^ 2 ≤ 1 := by
    intro j hj
    interval_cases j <;> dsimp [ρ, n] <;> norm_num
    rw [abs_of_pos hrho2_pos]; linarith
  have hρ_anti : ∀ j ≤ k, ρ (j + 1) (n (j + 1)) ^ 2 ≤ ρ j (n j) ^ 2 := by
    intro j hj
    interval_cases j <;> dsimp [ρ, n] <;> norm_num
    rw [abs_of_pos hrho2_pos]; linarith
  have hρ_end : ρ (k + 1) (n (k + 1)) = 0 := by simp [ρ, k]
  have hacc : SatisfiesAccuracyRateBound (ρ k) (c_a k) (r_a k) := by
    rw [satisfiesAccuracyRateBound_iff]
    refine ⟨by dsimp [c_a]; norm_num, isAccuracyRateFunction_expDecayRate zero_lt_one,
      fun x hx ↦ ?_⟩
    have hexp_pos : 0 < Real.exp (-x) := Real.exp_pos _
    dsimp [ρ, k, c_a, r_a]
    rw [expDecayRate_apply, neg_one_mul]
    nlinarith [sq_nonneg (Real.exp (-x))]
  have hcost : SatisfiesCostRateBound (w k) (c_c k) (r_c k) := by
    rw [satisfiesCostRateBound_iff]
    refine ⟨by dsimp [c_c]; norm_num, isCostRateFunction_algebraicGrowthRate zero_lt_one,
      fun x hx ↦ ?_⟩
    dsimp [w, k, c_c, r_c]
    rw [algebraicGrowthRate_apply, Real.rpow_one]
    linarith [Set.mem_Ioi.mp hx]
  have hmse_pos : 0 < caMFMCMSE k σ₀ p n w ρ := by
    rw [caMFMCMSE_apply]
    refine mul_pos (div_pos (by dsimp [σ₀]; norm_num) hbudget) (sq_pos_of_pos ?_)
    have hsum_pos : 0 < ∑ j ∈ range (k + 1),
        Real.sqrt (w j (n j) * (ρ j (n j) ^ 2 - ρ (j + 1) (n (j + 1)) ^ 2)) := by
      refine sum_pos' (fun j hj ↦ Real.sqrt_nonneg _) ⟨2, mem_range.mpr (by omega), ?_⟩
      refine Real.sqrt_pos.mpr ?_
      simp only [w, n, ρ]
      norm_num
    exact hsum_pos
  have hrhs_neg :
      (((k : ℝ) + 1) * σ₀ ^ 2 / (p_pred_typo - n k)) *
        (caMFMCAccumResidual n w ρ (k - 1) +
          w (k - 1) (n (k - 1)) * c_a k * r_a k (n k) + c_c k * r_c k (n k)) < 0 := by
    have hden_neg : p_pred_typo - n k < 0 := by
      dsimp [p_pred_typo, p, k, n]
      rw [Icc_self, sum_singleton]
      norm_num
    have hnum_pos : 0 < ((k : ℝ) + 1) * σ₀ ^ 2 := by dsimp [k, σ₀]; norm_num
    have hfac_pos : 0 < caMFMCAccumResidual n w ρ (k - 1) +
        w (k - 1) (n (k - 1)) * c_a k * r_a k (n k) + c_c k * r_c k (n k) := by
      have hκ : caMFMCAccumResidual n w ρ (k - 1) = 0 := by
        simp [caMFMCAccumResidual_apply, k, ρ]
      rw [hκ]
      have hw1 : w (k - 1) (n (k - 1)) = 1 / 2 := by simp [w, k]
      have hca2 : c_a k = 2 := rfl
      have hcc2 : c_c k = 1 := rfl
      have hra2 : 0 < r_a k (n k) := by
        dsimp [r_a]; rw [expDecayRate_apply]; exact Real.exp_pos _
      have hrc2 : r_c k (n k) = 10 := by
        dsimp [r_c, k, n]; rw [algebraicGrowthRate_apply, Real.rpow_one]
      rw [hw1, hca2, hcc2, hrc2]
      linarith
    exact mul_neg_of_neg_of_pos (div_neg_of_pos_of_neg hnum_pos hden_neg) hfac_pos
  exact ⟨hbudget, hnk, hw, hρ_le_one, hρ_anti, hρ_end, hacc, hcost, hmse_pos,
    hrhs_neg.trans hmse_pos⟩

/-! ### 3. Sequential Multi-Model Objective and Existence/Uniqueness/Boundedness -/

/-- Sequential stage-$j$ CA-MFMC training-sample objective
$$u_j(n_j; n_1, \dots, n_{j-1}) = \frac{1}{p_{j-1} - n_j}
\left(\kappa_{j-1} + w_{j-1}(n_{j-1}) c_{a,j} r_{a,j}(n_j) + c_{c,j} r_{c,j}(n_j)\right)$$
defined via `ratioObjective`. -/
@[nolint defsWithUnderscore]
noncomputable def caMFMCObjSeq (j : ℕ) (p : ℝ) (nVal : ℕ → ℝ) (w ρ : ℕ → ℝ → ℝ)
    (c_a c_c : ℕ → ℝ) (r_a r_c : ℕ → ℝ → ℝ) (nj : ℝ) : ℝ :=
  ratioObjective (caMFMCRemainingBudget p nVal (j - 1))
    (fun x ↦ caMFMCAccumResidual nVal w ρ (j - 1) +
      (w (j - 1) (nVal (j - 1)) * c_a j) * r_a j x + c_c j * r_c j x) nj

theorem caMFMCObjSeq_def (j : ℕ) (p : ℝ) (nVal : ℕ → ℝ) (w ρ : ℕ → ℝ → ℝ)
    (c_a c_c : ℕ → ℝ) (r_a r_c : ℕ → ℝ → ℝ) :
    caMFMCObjSeq j p nVal w ρ c_a c_c r_a r_c =
      ratioObjective (caMFMCRemainingBudget p nVal (j - 1))
        (fun x ↦ caMFMCAccumResidual nVal w ρ (j - 1) +
          (w (j - 1) (nVal (j - 1)) * c_a j) * r_a j x + c_c j * r_c j x) := by rfl

@[simp, grind =]
theorem caMFMCObjSeq_apply (j : ℕ) (p : ℝ) (nVal : ℕ → ℝ) (w ρ : ℕ → ℝ → ℝ)
    (c_a c_c : ℕ → ℝ) (r_a r_c : ℕ → ℝ → ℝ) (nj : ℝ) :
    caMFMCObjSeq j p nVal w ρ c_a c_c r_a r_c nj =
      ratioObjective (caMFMCRemainingBudget p nVal (j - 1))
        (fun x ↦ caMFMCAccumResidual nVal w ρ (j - 1) +
          (w (j - 1) (nVal (j - 1)) * c_a j) * r_a j x + c_c j * r_c j x) nj := by rfl

/-- At stage $j = 1$ with normalized high-fidelity cost $w_0(n_0) = 1$, `caMFMCObjSeq` reduces
to the single-model objective `ratioObjective p (fun x ↦ c_a 1 * r_a 1 x + c_c 1 * r_c 1 x)`. -/
theorem caMFMCObjSeq_one_eq_ratioObjective (p : ℝ) (nVal : ℕ → ℝ) (w ρ : ℕ → ℝ → ℝ)
    (c_a c_c : ℕ → ℝ) (r_a r_c : ℕ → ℝ → ℝ) (hw₀ : w 0 (nVal 0) = 1) (nj : ℝ) :
    caMFMCObjSeq 1 p nVal w ρ c_a c_c r_a r_c nj =
      ratioObjective p (fun x ↦ c_a 1 * r_a 1 x + c_c 1 * r_c 1 x) nj := by
  simp [caMFMCObjSeq_apply, hw₀]

/-- Strict positivity of `caMFMCObjSeq` on $(0, p_{j-1})$ under nonnegativity of $\kappa_{j-1}$
and $w_{j-1}(n_{j-1})$. -/
theorem caMFMCObjSeq_pos {j : ℕ} {p : ℝ} {nVal : ℕ → ℝ} {w ρ : ℕ → ℝ → ℝ}
    {c_a c_c : ℕ → ℝ} {r_a r_c : ℕ → ℝ → ℝ} {nj : ℝ}
    (hnj_pos : 0 < nj) (hnj_lt : nj < caMFMCRemainingBudget p nVal (j - 1))
    (hκ : 0 ≤ caMFMCAccumResidual nVal w ρ (j - 1))
    (hw_prev : 0 ≤ w (j - 1) (nVal (j - 1))) (hca : 0 < c_a j) (hcc : 0 < c_c j)
    (hra : IsAccuracyRateFunction (r_a j)) (hrc : IsCostRateFunction (r_c j)) :
    0 < caMFMCObjSeq j p nVal w ρ c_a c_c r_a r_c nj := by
  rw [caMFMCObjSeq_apply, ratioObjective_apply]
  have hden : 0 < caMFMCRemainingBudget p nVal (j - 1) - nj := sub_pos.mpr hnj_lt
  have ha : 0 ≤ (w (j - 1) (nVal (j - 1)) * c_a j) * r_a j nj :=
    mul_nonneg (mul_nonneg hw_prev hca.le) (hra.nonneg hnj_pos)
  have hc : 0 < c_c j * r_c j nj := mul_pos hcc (hrc.pos hnj_pos)
  exact mul_pos (one_div_pos.mpr hden) (by linarith)

/-- **Single-stage Proposition 3**: at any stage $j$ with remaining
budget $p_{j-1} \ge 2$, if
$\hat{c}_{a,j} r_{a,j}''(n_j) + c_{c,j} r_{c,j}''(n_j) > 0$ on $[1, p_{j-1} - 1]$, then
`caMFMCObjSeq j` has a unique global minimizer
$n_j^* \in [1, p_{j-1} - 1]$. -/
theorem prop_MultiCAMFMC_step {j : ℕ} {p : ℝ} {nStar : ℕ → ℝ} {w ρ : ℕ → ℝ → ℝ}
    {c_a c_c : ℕ → ℝ} {r_a r_c : ℕ → ℝ → ℝ}
    (hbudget : 2 ≤ caMFMCRemainingBudget p nStar (j - 1))
    (hra : IsAccuracyRateFunction (r_a j)) (hrc : IsCostRateFunction (r_c j))
    (hconv2 : ∀ nj ∈ Set.Icc 1 (caMFMCRemainingBudget p nStar (j - 1) - 1),
      0 < (w (j - 1) (nStar (j - 1)) * c_a j) * iteratedDeriv 2 (r_a j) nj +
        c_c j * iteratedDeriv 2 (r_c j) nj) :
    ∃! njStar, njStar ∈ Set.Icc 1 (caMFMCRemainingBudget p nStar (j - 1) - 1) ∧
      IsMinOn (caMFMCObjSeq j p nStar w ρ c_a c_c r_a r_c)
        (Set.Icc 1 (caMFMCRemainingBudget p nStar (j - 1) - 1)) njStar := by
  rw [caMFMCObjSeq_def]
  refine existsUnique_isMinOn_ratioObjective_of_iteratedDeriv_two_pos hbudget
    (contDiffOn_two_comb _ _ _ hra.contDiffOn hrc.contDiffOn) fun nj hnj ↦ ?_
  rw [iteratedDeriv_two_comb _ _ _ hra.contDiffOn hrc.contDiffOn
    (lt_of_lt_of_le zero_lt_one hnj.1)]
  exact hconv2 nj hnj

/-- Sequential stage step selecting a global minimizer on $[1, p_{j-1} - 1]$ given the prefix
of earlier training counts. -/
private noncomputable def seqMinStep (p : ℝ) (w ρ : ℕ → ℝ → ℝ)
    (c_a c_c : ℕ → ℝ) (r_a r_c : ℕ → ℝ → ℝ) (j : ℕ) (prev : ℕ → ℝ) : ℝ :=
  Classical.epsilon fun njStar ↦
    njStar ∈ Set.Icc 1 (caMFMCRemainingBudget p prev j - 1) ∧
    IsMinOn (caMFMCObjSeq (j + 1) p prev w ρ c_a c_c r_a r_c)
      (Set.Icc 1 (caMFMCRemainingBudget p prev j - 1)) njStar

private noncomputable def caMFMCSeqMinimizerPrefix (p : ℝ) (w ρ : ℕ → ℝ → ℝ)
    (c_a c_c : ℕ → ℝ) (r_a r_c : ℕ → ℝ → ℝ) : ℕ → ℕ → ℝ
  | 0 => fun _ ↦ 0
  | j + 1 =>
    let prev := caMFMCSeqMinimizerPrefix p w ρ c_a c_c r_a r_c j
    Function.update prev (j + 1) (seqMinStep p w ρ c_a c_c r_a r_c j prev)

/-- Recursively coupled sequential minimizer sequence $n^*$ defined by $n_0^* = 0$ and setting
each $n_{j+1}^*$ to the global minimizer of `caMFMCObjSeq (j + 1)` on $[1, p_j - 1]$ given
$n_0^*, \dots, n_j^*$. -/
@[nolint defsWithUnderscore] noncomputable def caMFMCSeqMinimizer (p : ℝ) (w ρ : ℕ → ℝ → ℝ)
    (c_a c_c : ℕ → ℝ) (r_a r_c : ℕ → ℝ → ℝ) (j : ℕ) : ℝ :=
  caMFMCSeqMinimizerPrefix p w ρ c_a c_c r_a r_c j j

/-- Base case $n_0^* = 0$ of `caMFMCSeqMinimizer`. -/
@[simp]
theorem caMFMCSeqMinimizer_zero (p : ℝ) (w ρ : ℕ → ℝ → ℝ)
    (c_a c_c : ℕ → ℝ) (r_a r_c : ℕ → ℝ → ℝ) :
    caMFMCSeqMinimizer p w ρ c_a c_c r_a r_c 0 = 0 := by rfl

private lemma caMFMCSeqMinimizerPrefix_eq_of_le (p : ℝ) (w ρ : ℕ → ℝ → ℝ)
    (c_a c_c : ℕ → ℝ) (r_a r_c : ℕ → ℝ → ℝ) {i m : ℕ} (hi : i ≤ m) :
    caMFMCSeqMinimizerPrefix p w ρ c_a c_c r_a r_c m i =
      caMFMCSeqMinimizer p w ρ c_a c_c r_a r_c i := by
  induction m with
  | zero =>
    have hi0 : i = 0 := Nat.eq_zero_of_le_zero hi
    subst hi0; rfl
  | succ m ih =>
    rcases eq_or_lt_of_le hi with rfl | hlt
    · rfl
    · have him : i ≤ m := Nat.lt_succ_iff.mp hlt
      simp only [caMFMCSeqMinimizerPrefix, Function.update_of_ne (by omega : i ≠ m + 1)]
      exact ih him

private lemma caMFMCObjSeq_prefix_eq (p : ℝ) (w ρ : ℕ → ℝ → ℝ)
    (c_a c_c : ℕ → ℝ) (r_a r_c : ℕ → ℝ → ℝ) (j : ℕ) :
    caMFMCRemainingBudget p (caMFMCSeqMinimizerPrefix p w ρ c_a c_c r_a r_c j) j =
      caMFMCRemainingBudget p (caMFMCSeqMinimizer p w ρ c_a c_c r_a r_c) j ∧
    caMFMCObjSeq (j + 1) p (caMFMCSeqMinimizerPrefix p w ρ c_a c_c r_a r_c j) w ρ c_a c_c r_a r_c =
      caMFMCObjSeq (j + 1) p (caMFMCSeqMinimizer p w ρ c_a c_c r_a r_c) w ρ c_a c_c r_a r_c := by
  have heq : ∀ i ≤ j,
      caMFMCSeqMinimizerPrefix p w ρ c_a c_c r_a r_c j i =
        caMFMCSeqMinimizer p w ρ c_a c_c r_a r_c i :=
    fun i hi ↦ caMFMCSeqMinimizerPrefix_eq_of_le p w ρ c_a c_c r_a r_c hi
  have hbud : caMFMCRemainingBudget p (caMFMCSeqMinimizerPrefix p w ρ c_a c_c r_a r_c j) j =
      caMFMCRemainingBudget p (caMFMCSeqMinimizer p w ρ c_a c_c r_a r_c) j := by
    simp only [caMFMCRemainingBudget_apply]
    congr 1
    refine sum_congr rfl fun i hi ↦ heq i (mem_Icc.mp hi).2
  have hres : caMFMCAccumResidual (caMFMCSeqMinimizerPrefix p w ρ c_a c_c r_a r_c j) w ρ j =
      caMFMCAccumResidual (caMFMCSeqMinimizer p w ρ c_a c_c r_a r_c) w ρ j := by
    simp only [caMFMCAccumResidual_apply]
    refine sum_congr rfl fun i hi ↦ ?_
    have hij : i < j := mem_range.mp hi
    rw [heq i hij.le, heq (i + 1) hij]
  refine ⟨hbud, ?_⟩
  funext nj
  simp only [caMFMCObjSeq_apply, Nat.add_sub_cancel]
  rw [hbud, hres, heq j le_rfl]

private lemma caMFMCSeqMinimizer_succ_eq_epsilon (p : ℝ) (w ρ : ℕ → ℝ → ℝ)
    (c_a c_c : ℕ → ℝ) (r_a r_c : ℕ → ℝ → ℝ) (j : ℕ) :
    let nStar := caMFMCSeqMinimizer p w ρ c_a c_c r_a r_c
    nStar (j + 1) = Classical.epsilon fun njStar ↦
      njStar ∈ Set.Icc 1 (caMFMCRemainingBudget p nStar j - 1) ∧
      IsMinOn (caMFMCObjSeq (j + 1) p nStar w ρ c_a c_c r_a r_c)
        (Set.Icc 1 (caMFMCRemainingBudget p nStar j - 1)) njStar := by
  intro nStar
  obtain ⟨hbud, hobj⟩ := caMFMCObjSeq_prefix_eq p w ρ c_a c_c r_a r_c j
  change caMFMCSeqMinimizerPrefix p w ρ c_a c_c r_a r_c (j + 1) (j + 1) = _
  simp only [caMFMCSeqMinimizerPrefix, Function.update_self, seqMinStep]
  rw [hbud, hobj]

/-- **Proposition 3**: across all sequential stages $j \in \{1, \dots, k\}$ with the recursively
coupled minimizer sequence $n^* = \mathrm{caMFMCSeqMinimizer}$ ($n_0^* = 0$), if
$p_{j-1} \ge 2$ and Eq. (3.14) holds on $[1, p_{j-1} - 1]$ at each stage, then every $n_j^*$
belongs to $[1, p_{j-1} - 1]$ and is the unique global minimizer of
$u_j(\cdot; n_1^*, \dots, n_{j-1}^*)$ on $[1, p_{j-1} - 1]$. -/
theorem prop_MultiCAMFMC {k : ℕ} {p : ℝ} {w ρ : ℕ → ℝ → ℝ}
    {c_a c_c : ℕ → ℝ} {r_a r_c : ℕ → ℝ → ℝ}
    (hbudget : ∀ j ∈ Icc 1 k,
      2 ≤ caMFMCRemainingBudget p (caMFMCSeqMinimizer p w ρ c_a c_c r_a r_c) (j - 1))
    (hra : ∀ j ∈ Icc 1 k, IsAccuracyRateFunction (r_a j))
    (hrc : ∀ j ∈ Icc 1 k, IsCostRateFunction (r_c j))
    (hconv2 : ∀ j ∈ Icc 1 k,
      ∀ nj ∈ Set.Icc 1
        (caMFMCRemainingBudget p (caMFMCSeqMinimizer p w ρ c_a c_c r_a r_c) (j - 1) - 1),
        0 < (w (j - 1) (caMFMCSeqMinimizer p w ρ c_a c_c r_a r_c (j - 1)) * c_a j) *
            iteratedDeriv 2 (r_a j) nj +
          c_c j * iteratedDeriv 2 (r_c j) nj) :
    let nStar := caMFMCSeqMinimizer p w ρ c_a c_c r_a r_c
    nStar 0 = 0 ∧
    ∀ j ∈ Icc 1 k,
      nStar j ∈ Set.Icc 1 (caMFMCRemainingBudget p nStar (j - 1) - 1) ∧
      IsMinOn (caMFMCObjSeq j p nStar w ρ c_a c_c r_a r_c)
        (Set.Icc 1 (caMFMCRemainingBudget p nStar (j - 1) - 1)) (nStar j) ∧
      ∀ y ∈ Set.Icc 1 (caMFMCRemainingBudget p nStar (j - 1) - 1),
        IsMinOn (caMFMCObjSeq j p nStar w ρ c_a c_c r_a r_c)
          (Set.Icc 1 (caMFMCRemainingBudget p nStar (j - 1) - 1)) y → y = nStar j := by
  intro nStar
  refine ⟨caMFMCSeqMinimizer_zero p w ρ c_a c_c r_a r_c, fun j hj ↦ ?_⟩
  have hj1 : 1 ≤ j := (mem_Icc.mp hj).1
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  obtain ⟨nj₀, hnj₀, huniq⟩ := prop_MultiCAMFMC_step (w := w) (ρ := ρ)
    (hbudget (m + 1) hj) (hra (m + 1) hj) (hrc (m + 1) hj) (hconv2 (m + 1) hj)
  simp only [Nat.add_sub_cancel] at hnj₀ huniq ⊢
  have hspec := Classical.epsilon_spec (p := fun njStar ↦
    njStar ∈ Set.Icc 1 (caMFMCRemainingBudget p nStar m - 1) ∧
    IsMinOn (caMFMCObjSeq (m + 1) p nStar w ρ c_a c_c r_a r_c)
      (Set.Icc 1 (caMFMCRemainingBudget p nStar m - 1)) njStar) ⟨nj₀, hnj₀⟩
  have hspec' : nStar (m + 1) ∈ Set.Icc 1 (caMFMCRemainingBudget p nStar m - 1) ∧
      IsMinOn (caMFMCObjSeq (m + 1) p nStar w ρ c_a c_c r_a r_c)
        (Set.Icc 1 (caMFMCRemainingBudget p nStar m - 1)) (nStar (m + 1)) := by
    dsimp [nStar]
    rw [caMFMCSeqMinimizer_succ_eq_epsilon p w ρ c_a c_c r_a r_c m]; exact hspec
  refine ⟨hspec'.1, hspec'.2, fun y hy_mem hy_min ↦ ?_⟩
  exact (huniq y ⟨hy_mem, hy_min⟩).trans (huniq (nStar (m + 1)) hspec').symm

/-- **Single-stage Proposition 4**: when Eq. (3.14)
holds on $(0, \infty)$ at stage $j$ and $\bar{n}_j \in (0, \infty)$ satisfies
$\hat{c}_{a,j} r_{a,j}'(\bar{n}_j) + c_{c,j} r_{c,j}'(\bar{n}_j) = 0$, the stationary point
$\bar{n}_j$ is unique in $(0, \infty)$ and the unique global minimizer $n_j^* \in [1, p_{j-1} - 1]$
of $u_j$ satisfies the budget-independent bound $n_j^* \le \max(1, \bar{n}_j)$. -/
theorem prop_BoundMulti_step {j : ℕ} {p : ℝ} {nStar : ℕ → ℝ} {w ρ : ℕ → ℝ → ℝ}
    {c_a c_c : ℕ → ℝ} {r_a r_c : ℕ → ℝ → ℝ}
    (hbudget : 2 ≤ caMFMCRemainingBudget p nStar (j - 1))
    (hκ : 0 ≤ caMFMCAccumResidual nStar w ρ (j - 1))
    (hw_prev : 0 < w (j - 1) (nStar (j - 1))) (hca : 0 < c_a j) (hcc : 0 < c_c j)
    (hra : IsAccuracyRateFunction (r_a j)) (hrc : IsCostRateFunction (r_c j))
    (hconv2 : ∀ nj ∈ Set.Ioi (0 : ℝ),
      0 < (w (j - 1) (nStar (j - 1)) * c_a j) * iteratedDeriv 2 (r_a j) nj +
        c_c j * iteratedDeriv 2 (r_c j) nj)
    {nBar_j : ℝ} (hnBar : nBar_j ∈ Set.Ioi (0 : ℝ))
    (hstat : (w (j - 1) (nStar (j - 1)) * c_a j) * deriv (r_a j) nBar_j +
      c_c j * deriv (r_c j) nBar_j = 0) :
    (∃! x, x ∈ Set.Ioi (0 : ℝ) ∧
        (w (j - 1) (nStar (j - 1)) * c_a j) * deriv (r_a j) x +
          c_c j * deriv (r_c j) x = 0) ∧
      ∃! njStar, njStar ∈ Set.Icc 1 (caMFMCRemainingBudget p nStar (j - 1) - 1) ∧
        IsMinOn (caMFMCObjSeq j p nStar w ρ c_a c_c r_a r_c)
          (Set.Icc 1 (caMFMCRemainingBudget p nStar (j - 1) - 1)) njStar ∧
        njStar ≤ max 1 nBar_j := by
  let h : ℝ → ℝ := fun x ↦ caMFMCAccumResidual nStar w ρ (j - 1) +
    (w (j - 1) (nStar (j - 1)) * c_a j) * r_a j x + c_c j * r_c j x
  have hh_diff : ContDiffOn ℝ 2 h (Set.Ioi 0) :=
    contDiffOn_two_comb _ _ _ hra.contDiffOn hrc.contDiffOn
  have hh_pos : ∀ x ∈ Set.Ioi (0 : ℝ), 0 < h x := fun x hx ↦ by
    have ha : 0 < (w (j - 1) (nStar (j - 1)) * c_a j) * r_a j x :=
      mul_pos (mul_pos hw_prev hca) (hra.pos hx)
    have hc : 0 < c_c j * r_c j x := mul_pos hcc (hrc.pos hx)
    dsimp [h]; linarith
  have hh2 : ∀ x ∈ Set.Ioi (0 : ℝ), 0 < iteratedDeriv 2 h x := fun x hx ↦ by
    dsimp [h]
    rw [iteratedDeriv_two_comb _ _ _ hra.contDiffOn hrc.contDiffOn hx]
    exact hconv2 x hx
  have hstat_h : deriv h nBar_j = 0 := by
    dsimp [h]
    rw [deriv_comb _ _ _ hra.contDiffOn hrc.contDiffOn hnBar]
    exact hstat
  obtain ⟨⟨x₀, ⟨hx₀_pos, hx₀_stat⟩, hx₀_uniq⟩, hmin⟩ :=
    existsUnique_isMinOn_ratioObjective_and_le_max_one hbudget hh_diff hh_pos hh2 hnBar hstat_h
  refine ⟨⟨x₀, ⟨hx₀_pos, ?_⟩, fun y ⟨hy_pos, hy_stat⟩ ↦ hx₀_uniq y ⟨hy_pos, ?_⟩⟩, hmin⟩
  · have hEq := deriv_comb (caMFMCAccumResidual nStar w ρ (j - 1))
      (w (j - 1) (nStar (j - 1)) * c_a j) (c_c j) hra.contDiffOn hrc.contDiffOn hx₀_pos
    dsimp [h] at hx₀_stat; linarith
  · dsimp [h]
    rw [deriv_comb _ _ _ hra.contDiffOn hrc.contDiffOn hy_pos]
    exact hy_stat

private lemma exists_pos_comb_deriv_pos_of_lower_bound {r_a r_c : ℝ → ℝ}
    (hra : IsAccuracyRateFunction r_a) {A c_c x₀ δ : ℝ}
    (hA : 0 < A) (hx₀ : 0 < x₀) (hδ : 0 < δ)
    (hc_deriv : ∀ x, x₀ ≤ x → δ ≤ c_c * deriv r_c x) :
    ∃ M, x₀ ≤ M ∧ 0 < A * deriv r_a M + c_c * deriv r_c M := by
  obtain ⟨N, hN⟩ := exists_nat_gt (A * r_a x₀ / δ)
  have htel : ∀ M : ℕ, ∑ i ∈ range M,
      (r_a (x₀ + (i : ℝ)) - r_a (x₀ + ((i + 1 : ℕ) : ℝ))) = r_a x₀ - r_a (x₀ + (M : ℝ)) := by
    intro M; induction M with
    | zero => simp
    | succ m ih => rw [sum_range_succ, ih]; push_cast; ring
  have hsum_lt : ∑ i ∈ range N, (r_a (x₀ + (i : ℝ)) - r_a (x₀ + ((i + 1 : ℕ) : ℝ))) <
      r_a x₀ := by
    rw [htel N]
    linarith [hra.pos (by positivity : 0 < x₀ + (N : ℝ))]
  have hnot_all : ¬ ∀ i ∈ range N,
      δ / A ≤ r_a (x₀ + (i : ℝ)) - r_a (x₀ + ((i + 1 : ℕ) : ℝ)) := by
    intro hall
    have hsum_ge : (N : ℝ) * (δ / A) ≤
        ∑ i ∈ range N, (r_a (x₀ + (i : ℝ)) - r_a (x₀ + ((i + 1 : ℕ) : ℝ))) := by
      calc (N : ℝ) * (δ / A) = ∑ _i ∈ range N, (δ / A) := by
            rw [sum_const, card_range, nsmul_eq_mul]
        _ ≤ _ := sum_le_sum hall
    have hmul := (div_lt_iff₀ hδ).mp hN
    have hge_ra : r_a x₀ < (N : ℝ) * (δ / A) := by
      calc r_a x₀ = (A * r_a x₀) / A := by field_simp [hA.ne']
        _ < ((N : ℝ) * δ) / A := div_lt_div_of_pos_right hmul hA
        _ = (N : ℝ) * (δ / A) := by ring
    linarith
  push Not at hnot_all
  obtain ⟨i, _, hi_lt⟩ := hnot_all
  set a : ℝ := x₀ + (i : ℝ)
  set b : ℝ := x₀ + ((i + 1 : ℕ) : ℝ)
  have hab : a < b := by dsimp [a, b]; push_cast; linarith
  have ha_pos : 0 < a := by dsimp [a]; positivity
  have hsub_Icc : Set.Icc a b ⊆ Set.Ioi 0 := fun x hx ↦ lt_of_lt_of_le ha_pos hx.1
  obtain ⟨M, hM_mem, hM_eq⟩ := exists_deriv_eq_slope r_a hab (hra.continuousOn.mono hsub_Icc)
    (hra.differentiableOn.mono fun x hx ↦ ha_pos.trans hx.1)
  have hba : b - a = 1 := by dsimp [a, b]; push_cast; ring
  have hM_ge : x₀ ≤ M := (by dsimp [a]; linarith [Nat.cast_nonneg (α := ℝ) i] : x₀ ≤ a).trans
    hM_mem.1.le
  have hderiv_gt : -(δ / A) < deriv r_a M := by rw [hM_eq, hba, div_one]; linarith
  have hA_mul : -δ < A * deriv r_a M := by
    have hmul := mul_lt_mul_of_pos_left hderiv_gt hA
    rwa [mul_neg, mul_div_cancel₀ _ hA.ne'] at hmul
  exact ⟨M, hM_ge, by linarith [hc_deriv M hM_ge]⟩

private lemma comb_deriv_strictMonoOn {A c : ℝ} {r_a r_c : ℝ → ℝ}
    (hra : IsAccuracyRateFunction r_a) (hrc : IsCostRateFunction r_c)
    (h2 : ∀ x ∈ Set.Ioi (0 : ℝ), 0 < A * iteratedDeriv 2 r_a x + c * iteratedDeriv 2 r_c x) :
    StrictMonoOn (fun x ↦ A * deriv r_a x + c * deriv r_c x) (Set.Ioi 0) := by
  have hmono := strictMonoOn_deriv_of_iteratedDeriv_two_pos
    (contDiffOn_two_comb 0 A c hra.contDiffOn hrc.contDiffOn) fun x hx ↦ by
    rw [iteratedDeriv_two_comb 0 A c hra.contDiffOn hrc.contDiffOn hx]; exact h2 x hx
  intro x hx y hy hxy
  have hx' := deriv_comb 0 A c hra.contDiffOn hrc.contDiffOn hx
  have hy' := deriv_comb 0 A c hra.contDiffOn hrc.contDiffOn hy
  linarith [hmono hx hy hxy]

/-- **Proposition 4**: under Assumptions 1--2, across all feasible budgets $p$ at which
Eq. (3.14) holds on $(0, \infty)$ and each sequential stage admits a stationary point
$\bar{n}_j(p) \in (0, \infty)$, there exist budget-independent upper bounds
$\bar{n}_1^*, \dots, \bar{n}_k^*$ such that the coupled sequential minimizers
$n^*(p) = \mathrm{caMFMCSeqMinimizer}\,p$ satisfy $n_j^*(p) \le \bar{n}_j^*$ uniformly for all
such budgets $p$ and all stages $j \in \{1, \dots, k\}$. -/
theorem prop_BoundMulti {k : ℕ} {w ρ : ℕ → ℝ → ℝ}
    {c_a c_c : ℕ → ℝ} {r_a r_c : ℕ → ℝ → ℝ}
    (hw₀ : w 0 0 = 1)
    (hw_pos : ∀ j ∈ Icc 1 (k - 1), ∀ x ∈ Set.Ici (1 : ℝ), 0 < w j x)
    (hρ_le_one : ∀ j ∈ Icc 1 (k - 1), ∀ x ∈ Set.Ici (1 : ℝ), ρ j x ^ 2 ≤ 1)
    (hca : ∀ j ∈ Icc 1 k, 0 < c_a j)
    (hra : ∀ j ∈ Icc 1 k, IsAccuracyRateFunction (r_a j))
    (hcost : ∀ j ∈ Icc 1 k, SatisfiesCostRateBound (w j) (c_c j) (r_c j)) :
    let nStar := fun p ↦ caMFMCSeqMinimizer p w ρ c_a c_c r_a r_c
    ∃ nBarStar : ℕ → ℝ,
      ∀ p : ℝ,
        (∀ j ∈ Icc 1 k, 2 ≤ caMFMCRemainingBudget p (nStar p) (j - 1)) →
        (∀ j ∈ Icc 1 k, ∀ nj ∈ Set.Ioi (0 : ℝ),
          0 < (w (j - 1) (nStar p (j - 1)) * c_a j) * iteratedDeriv 2 (r_a j) nj +
            c_c j * iteratedDeriv 2 (r_c j) nj) →
        (∀ j ∈ Icc 1 k, ∃ nBar_j ∈ Set.Ioi (0 : ℝ),
          (w (j - 1) (nStar p (j - 1)) * c_a j) * deriv (r_a j) nBar_j +
            c_c j * deriv (r_c j) nBar_j = 0) →
        ∀ j ∈ Icc 1 k,
          (∃! x, x ∈ Set.Ioi (0 : ℝ) ∧
            (w (j - 1) (nStar p (j - 1)) * c_a j) * deriv (r_a j) x +
              c_c j * deriv (r_c j) x = 0) ∧
          nStar p j ∈ Set.Icc 1 (caMFMCRemainingBudget p (nStar p) (j - 1) - 1) ∧
          IsMinOn (caMFMCObjSeq j p (nStar p) w ρ c_a c_c r_a r_c)
            (Set.Icc 1 (caMFMCRemainingBudget p (nStar p) (j - 1) - 1)) (nStar p j) ∧
          (∀ y ∈ Set.Icc 1 (caMFMCRemainingBudget p (nStar p) (j - 1) - 1),
            IsMinOn (caMFMCObjSeq j p (nStar p) w ρ c_a c_c r_a r_c)
              (Set.Icc 1 (caMFMCRemainingBudget p (nStar p) (j - 1) - 1)) y → y = nStar p j) ∧
          nStar p j ≤ nBarStar j := by
  intro nStar
  let Admissible : ℝ → Prop := fun p ↦
    (∀ j ∈ Icc 1 k, 2 ≤ caMFMCRemainingBudget p (nStar p) (j - 1)) ∧
    (∀ j ∈ Icc 1 k, ∀ nj ∈ Set.Ioi (0 : ℝ),
      0 < (w (j - 1) (nStar p (j - 1)) * c_a j) * iteratedDeriv 2 (r_a j) nj +
        c_c j * iteratedDeriv 2 (r_c j) nj) ∧
    (∀ j ∈ Icc 1 k, ∃ nBar_j ∈ Set.Ioi (0 : ℝ),
      (w (j - 1) (nStar p (j - 1)) * c_a j) * deriv (r_a j) nBar_j +
        c_c j * deriv (r_c j) nBar_j = 0)
  have hmin_props : ∀ p, Admissible p → ∀ j ∈ Icc 1 k,
      nStar p j ∈ Set.Icc 1 (caMFMCRemainingBudget p (nStar p) (j - 1) - 1) ∧
      IsMinOn (caMFMCObjSeq j p (nStar p) w ρ c_a c_c r_a r_c)
        (Set.Icc 1 (caMFMCRemainingBudget p (nStar p) (j - 1) - 1)) (nStar p j) ∧
      (∀ y ∈ Set.Icc 1 (caMFMCRemainingBudget p (nStar p) (j - 1) - 1),
        IsMinOn (caMFMCObjSeq j p (nStar p) w ρ c_a c_c r_a r_c)
          (Set.Icc 1 (caMFMCRemainingBudget p (nStar p) (j - 1) - 1)) y → y = nStar p j) :=
    fun p ⟨hp_bud, hp_conv, _⟩ j hj ↦ (prop_MultiCAMFMC hp_bud hra
      (fun i hi ↦ (hcost i hi).isCostRateFunction)
      (fun i hi nj hnj ↦ hp_conv i hi nj (lt_of_lt_of_le zero_lt_one hnj.1))).2 j hj
  have hw_prev_pos : ∀ p, Admissible p → ∀ j ∈ Icc 1 k, 0 < w (j - 1) (nStar p (j - 1)) := by
    intro p hp j hj; have hjb := mem_Icc.mp hj
    rcases eq_or_lt_of_le hjb.1 with h1 | hgt
    · rw [← h1, Nat.sub_self]; dsimp [nStar]; rw [caMFMCSeqMinimizer_zero, hw₀]; exact zero_lt_one
    · exact hw_pos (j - 1) (mem_Icc.mpr ⟨by omega, by omega⟩) (nStar p (j - 1))
        (hmin_props p hp (j - 1) (mem_Icc.mpr ⟨by omega, by omega⟩)).1.1
  have hκ_nonneg : ∀ p, Admissible p → ∀ j ∈ Icc 1 k,
      0 ≤ caMFMCAccumResidual (nStar p) w ρ (j - 1) := by
    intro p hp j hj; have hjb := mem_Icc.mp hj
    refine caMFMCAccumResidual_nonneg (fun i hi ↦ ?_) (fun i hi ↦ ?_)
    · rcases eq_or_ne i 0 with rfl | hi0
      · dsimp [nStar]; rw [caMFMCSeqMinimizer_zero, hw₀]; exact zero_le_one
      · exact (hw_pos i (mem_Icc.mpr ⟨by omega, by omega⟩) (nStar p i)
          (hmin_props p hp i (mem_Icc.mpr ⟨by omega, by omega⟩)).1.1).le
    · exact hρ_le_one (i + 1) (mem_Icc.mpr ⟨by omega, by omega⟩) (nStar p (i + 1))
        (hmin_props p hp (i + 1) (mem_Icc.mpr ⟨by omega, by omega⟩)).1.1
  by_cases hexP : ∃ p₀, Admissible p₀
  · obtain ⟨p₀, hp₀⟩ := hexP
    have hbounds_up_to : ∀ m : ℕ, m ≤ k →
        ∃ B : ℕ → ℝ, (∀ j ∈ Icc 1 m, 1 ≤ B j) ∧
          ∀ p, Admissible p → ∀ j ∈ Icc 1 m, nStar p j ≤ B j := by
      intro m; induction m with
      | zero =>
        intro _; refine ⟨fun _ ↦ 1, fun j hj ↦ ?_, fun _ _ j hj ↦ ?_⟩
        · have := mem_Icc.mp hj; omega
        · have := mem_Icc.mp hj; omega
      | succ m ih =>
        intro hm; obtain ⟨B, hB_ge, hB_le⟩ := ih (by omega)
        have hm1_mem : m + 1 ∈ Icc 1 k := mem_Icc.mpr ⟨by omega, hm⟩
        let W : ℝ := if m = 0 then 1 else c_c m * r_c m (B m)
        have hW_pos : 0 < W := by
          rcases eq_or_ne m 0 with rfl | hm0
          · simp [W]
          · have hm_mem : m ∈ Icc 1 k := mem_Icc.mpr ⟨by omega, by omega⟩
            have hBm_pos : 0 < B m :=
              lt_of_lt_of_le zero_lt_one (hB_ge m (mem_Icc.mpr ⟨by omega, le_rfl⟩))
            dsimp [W]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm0]
            exact mul_pos (hcost m hm_mem).c_pos ((hcost m hm_mem).isCostRateFunction.pos hBm_pos)
        have hw_le_W : ∀ p, Admissible p → w m (nStar p m) ≤ W := by
          intro p hp; rcases eq_or_ne m 0 with rfl | hm0
          · dsimp [W, nStar]; rw [caMFMCSeqMinimizer_zero, hw₀]
          · have hm_mem : m ∈ Icc 1 k := mem_Icc.mpr ⟨by omega, by omega⟩
            have hpos_n : 0 < nStar p m := lt_of_lt_of_le zero_lt_one (hmin_props p hp m hm_mem).1.1
            have hle_B : nStar p m ≤ B m := hB_le p hp m (mem_Icc.mpr ⟨by omega, le_rfl⟩)
            have hcost_m := hcost m hm_mem
            dsimp [W]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm0]
            exact (hcost_m.bound hpos_n).trans (mul_le_mul_of_nonneg_left
              (hcost_m.isCostRateFunction.monotoneOn hpos_n (lt_of_lt_of_le hpos_n hle_B) hle_B)
              hcost_m.c_pos.le)
        obtain ⟨nBar₀, hnBar₀_pos, hstat₀⟩ := hp₀.2.2 (m + 1) hm1_mem
        have hw₀_pos : 0 < w m (nStar p₀ m) := by
          simpa [Nat.add_sub_cancel] using hw_prev_pos p₀ hp₀ (m + 1) hm1_mem
        have hmono₀ := comb_deriv_strictMonoOn (hra (m + 1) hm1_mem)
          (hcost (m + 1) hm1_mem).isCostRateFunction
          (fun x hx ↦ by simpa [Nat.add_sub_cancel] using hp₀.2.1 (m + 1) hm1_mem x hx)
        set x₀ : ℝ := nBar₀ + 1
        have hx₀_pos : 0 < x₀ := by dsimp [x₀]; linarith [Set.mem_Ioi.mp hnBar₀_pos]
        set δ : ℝ := (w m (nStar p₀ m) * c_a (m + 1)) * deriv (r_a (m + 1)) x₀ +
          c_c (m + 1) * deriv (r_c (m + 1)) x₀
        have hδ_pos : 0 < δ := by
          have hz : (w m (nStar p₀ m) * c_a (m + 1)) * deriv (r_a (m + 1)) nBar₀ +
              c_c (m + 1) * deriv (r_c (m + 1)) nBar₀ = 0 := by
            simpa [Nat.add_sub_cancel] using hstat₀
          dsimp [δ]; rw [← hz]; exact hmono₀ hnBar₀_pos hx₀_pos (by dsimp [x₀]; linarith)
        have hc_deriv_ge : ∀ x, x₀ ≤ x → δ ≤ c_c (m + 1) * deriv (r_c (m + 1)) x := by
          intro x hx; have hx_pos : 0 < x := lt_of_lt_of_le hx₀_pos hx
          have hle_df₀ : δ ≤ (w m (nStar p₀ m) * c_a (m + 1)) * deriv (r_a (m + 1)) x +
              c_c (m + 1) * deriv (r_c (m + 1)) x := by
            rcases eq_or_lt_of_le hx with rfl | hlt
            · exact le_rfl
            · exact (hmono₀ hx₀_pos hx_pos hlt).le
          have hnonpos_a : (w m (nStar p₀ m) * c_a (m + 1)) * deriv (r_a (m + 1)) x ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (mul_pos hw₀_pos (hca (m + 1) hm1_mem)).le
              ((hra (m + 1) hm1_mem).deriv_nonpos hx_pos)
          linarith
        obtain ⟨M, hM_ge, hM_pos⟩ := exists_pos_comb_deriv_pos_of_lower_bound (hra (m + 1) hm1_mem)
          (mul_pos hW_pos (hca (m + 1) hm1_mem)) hx₀_pos hδ_pos hc_deriv_ge
        have hM_pos_pt : 0 < M := lt_of_lt_of_le hx₀_pos hM_ge
        refine ⟨Function.update B (m + 1) (max 1 M), fun j hj ↦ ?_, fun p hp j hj ↦ ?_⟩
        · have hjb := mem_Icc.mp hj; rcases eq_or_lt_of_le hjb.2 with rfl | hlt
          · simp [Function.update_self]
          · rw [Function.update_of_ne (by omega)]; exact hB_ge j (mem_Icc.mpr ⟨hjb.1, by omega⟩)
        · have hjb := mem_Icc.mp hj; rcases eq_or_lt_of_le hjb.2 with rfl | hlt
          · simp only [Function.update_self]
            obtain ⟨nBar_p, hnBar_p_pos, hstat_p⟩ := hp.2.2 (m + 1) hm1_mem
            have hmono_p := comb_deriv_strictMonoOn (hra (m + 1) hm1_mem)
              (hcost (m + 1) hm1_mem).isCostRateFunction
              (fun x hx ↦ by simpa [Nat.add_sub_cancel] using hp.2.1 (m + 1) hm1_mem x hx)
            have hdf_p_zero : (w m (nStar p m) * c_a (m + 1)) * deriv (r_a (m + 1)) nBar_p +
                c_c (m + 1) * deriv (r_c (m + 1)) nBar_p = 0 := by
              simpa [Nat.add_sub_cancel] using hstat_p
            have hdf_p_M : 0 < (w m (nStar p m) * c_a (m + 1)) * deriv (r_a (m + 1)) M +
                c_c (m + 1) * deriv (r_c (m + 1)) M := by
              have hderiv_nonpos := (hra (m + 1) hm1_mem).deriv_nonpos hM_pos_pt
              have hw_ca_le : w m (nStar p m) * c_a (m + 1) ≤ W * c_a (m + 1) :=
                mul_le_mul_of_nonneg_right (hw_le_W p hp) (hca (m + 1) hm1_mem).le
              have hmul_ge : (W * c_a (m + 1)) * deriv (r_a (m + 1)) M ≤
                  (w m (nStar p m) * c_a (m + 1)) * deriv (r_a (m + 1)) M := by nlinarith
              linarith
            have hnBar_lt_M : nBar_p < M := by
              by_contra hge
              rcases eq_or_lt_of_le (le_of_not_gt hge) with rfl | hlt_M
              · linarith
              · have := hmono_p hM_pos_pt hnBar_p_pos hlt_M; linarith
            have hstep := prop_BoundMulti_step (hp.1 (m + 1) hm1_mem)
              (hκ_nonneg p hp (m + 1) hm1_mem) (hw_prev_pos p hp (m + 1) hm1_mem)
              (hca (m + 1) hm1_mem) (hcost (m + 1) hm1_mem).c_pos (hra (m + 1) hm1_mem)
              (hcost (m + 1) hm1_mem).isCostRateFunction (hp.2.1 (m + 1) hm1_mem)
              hnBar_p_pos hstat_p
            obtain ⟨njStar, ⟨hnj_mem, hnj_min, hnj_le⟩, _⟩ := hstep.2
            have hown := hmin_props p hp (m + 1) hm1_mem
            rw [(hown.2.2 njStar hnj_mem hnj_min).symm]
            exact hnj_le.trans (max_le_max_left 1 hnBar_lt_M.le)
          · rw [Function.update_of_ne (by omega)]
            exact hB_le p hp j (mem_Icc.mpr ⟨hjb.1, by omega⟩)
    obtain ⟨nBarStar, _, hnBarStar⟩ := hbounds_up_to k le_rfl
    refine ⟨nBarStar, fun p hp_bud hp_conv hp_stat j hj ↦ ?_⟩
    have hp : Admissible p := ⟨hp_bud, hp_conv, hp_stat⟩
    obtain ⟨nBar_j, hnBar_j_pos, hstat_j⟩ := hp_stat j hj
    have hstep := prop_BoundMulti_step (hp_bud j hj) (hκ_nonneg p hp j hj)
      (hw_prev_pos p hp j hj) (hca j hj) (hcost j hj).c_pos (hra j hj)
      (hcost j hj).isCostRateFunction (hp_conv j hj) hnBar_j_pos hstat_j
    have hown := hmin_props p hp j hj
    exact ⟨hstep.1, hown.1, hown.2.1, hown.2.2, hnBarStar p hp j hj⟩
  · exact ⟨fun _ ↦ 1, fun p hp_bud hp_conv hp_stat ↦
      False.elim (hexP ⟨p, hp_bud, hp_conv, hp_stat⟩)⟩

/-! ### 4. Hierarchy Ordering and Model Swapping (Remark 2) -/

/-- When the $j$ trained low-fidelity models satisfy `MFMCHierarchyOrdered` at $n^*$ and the
remaining budget $p_j = p - \sum_{i=1}^j n_i^*$ is strictly positive, `caMFMCMSE` equals
`mfmcOptimalMSE` and matches the continuous MFMC variance at the optimal sample allocation
`mfmcOptSampleReal`. -/
theorem caMFMCMSE_eq_mfmcOptimalMSE_of_ordered {j : ℕ} (σ₀ p : ℝ) (nStar : ℕ → ℝ)
    (w ρ : ℕ → ℝ → ℝ)
    (hord : MFMCHierarchyOrdered j (fun i ↦ w i (nStar i)) (fun i ↦ ρ i (nStar i)))
    (hp : 0 < caMFMCRemainingBudget p nStar j) :
    caMFMCMSE j σ₀ p nStar w ρ =
      mfmcOptimalMSE j σ₀ (caMFMCRemainingBudget p nStar j)
        (fun i ↦ w i (nStar i)) (fun i ↦ ρ i (nStar i)) ∧
    caMFMCMSE j σ₀ p nStar w ρ =
      mfmcVarianceReal j σ₀ (fun i ↦ ρ i (nStar i))
        (mfmcOptSampleReal j (caMFMCRemainingBudget p nStar j)
          (fun i ↦ w i (nStar i)) (fun i ↦ ρ i (nStar i))) := by
  have heq : caMFMCMSE j σ₀ p nStar w ρ =
      mfmcOptimalMSE j σ₀ (caMFMCRemainingBudget p nStar j)
        (fun i ↦ w i (nStar i)) (fun i ↦ ρ i (nStar i)) :=
    caMFMCMSE_eq_mfmcOptimalMSE j σ₀ p nStar w ρ
  exact ⟨heq, heq.trans (mfmcVarianceReal_mfmcOptSampleReal_eq σ₀ hord hp).symm⟩

/-- Extension of a permutation `σ : Equiv.Perm (Fin (j + 1))` to `ℕ` fixing indices `> j`. -/
@[nolint defsWithUnderscore] def extendFinPerm (j : ℕ) (σ : Equiv.Perm (Fin (j + 1))) (i : ℕ) : ℕ :=
  if h : i < j + 1 then (σ ⟨i, h⟩).val else i

theorem extendFinPerm_def (j : ℕ) (σ : Equiv.Perm (Fin (j + 1))) (i : ℕ) :
    extendFinPerm j σ i = if h : i < j + 1 then (σ ⟨i, h⟩).val else i := by rfl

@[simp, grind =]
theorem extendFinPerm_apply (j : ℕ) (σ : Equiv.Perm (Fin (j + 1))) (i : ℕ) :
    extendFinPerm j σ i = if h : i < j + 1 then (σ ⟨i, h⟩).val else i := by rfl

private lemma extendFinPerm_zero {j : ℕ} {σ : Equiv.Perm (Fin (j + 1))} (hσ0 : σ 0 = 0) :
    extendFinPerm j σ 0 = 0 := by
  simp [extendFinPerm_apply, hσ0]

private lemma extendFinPerm_bijOn_range (j : ℕ) (σ : Equiv.Perm (Fin (j + 1))) :
    Set.BijOn (extendFinPerm j σ) (range (j + 1) : Set ℕ) (range (j + 1) : Set ℕ) := by
  refine ⟨fun i hi ↦ ?_, fun a ha b hb hab ↦ ?_, fun y hy ↦ ?_⟩
  · have hi' : i < j + 1 := mem_range.mp (Finset.mem_coe.mp hi)
    simp only [extendFinPerm_apply, hi', ↓reduceDIte, Finset.mem_coe, mem_range]
    exact (σ ⟨i, hi'⟩).isLt
  · have ha' : a < j + 1 := mem_range.mp (Finset.mem_coe.mp ha)
    have hb' : b < j + 1 := mem_range.mp (Finset.mem_coe.mp hb)
    simp only [extendFinPerm_apply, ha', hb', ↓reduceDIte] at hab
    have hfin : (⟨a, ha'⟩ : Fin (j + 1)) = ⟨b, hb'⟩ := σ.injective (Fin.ext hab)
    exact congrArg Fin.val hfin
  · have hy' : y < j + 1 := mem_range.mp (Finset.mem_coe.mp hy)
    refine ⟨(σ.symm ⟨y, hy'⟩).val, Finset.mem_coe.mpr (mem_range.mpr (σ.symm ⟨y, hy'⟩).isLt), ?_⟩
    simp only [extendFinPerm_apply, (σ.symm ⟨y, hy'⟩).isLt, ↓reduceDIte, Fin.eta,
      Equiv.apply_symm_apply]

private lemma extendFinPerm_bijOn_Icc {j : ℕ} {σ : Equiv.Perm (Fin (j + 1))} (hσ0 : σ 0 = 0) :
    Set.BijOn (extendFinPerm j σ) (Icc 1 j : Set ℕ) (Icc 1 j : Set ℕ) := by
  have h0 : extendFinPerm j σ 0 = 0 := extendFinPerm_zero hσ0
  have hrange := extendFinPerm_bijOn_range j σ
  refine ⟨fun i hi ↦ ?_, fun a ha b hb hab ↦ ?_, fun y hy ↦ ?_⟩
  · have hi_b := mem_Icc.mp (Finset.mem_coe.mp hi)
    have hi_r : i ∈ (range (j + 1) : Set ℕ) := Finset.mem_coe.mpr (mem_range.mpr (by omega))
    have hval := mem_range.mp (Finset.mem_coe.mp (hrange.mapsTo hi_r))
    have hne0 : extendFinPerm j σ i ≠ 0 := by
      intro heq
      have hinj := hrange.injOn hi_r
        (Finset.mem_coe.mpr (mem_range.mpr (Nat.zero_lt_succ j))) (heq.trans h0.symm)
      omega
    exact Finset.mem_coe.mpr (mem_Icc.mpr ⟨by omega, by omega⟩)
  · have ha_b := mem_Icc.mp (Finset.mem_coe.mp ha)
    have hb_b := mem_Icc.mp (Finset.mem_coe.mp hb)
    exact hrange.injOn (Finset.mem_coe.mpr (mem_range.mpr (by omega)))
      (Finset.mem_coe.mpr (mem_range.mpr (by omega))) hab
  · have hy_b := mem_Icc.mp (Finset.mem_coe.mp hy)
    obtain ⟨x, hx_r, hx_eq⟩ :=
      hrange.surjOn (Finset.mem_coe.mpr (mem_range.mpr (Nat.lt_succ_of_le hy_b.2)))
    have hx_lt : x < j + 1 := mem_range.mp (Finset.mem_coe.mp hx_r)
    have hx_ne0 : x ≠ 0 := by
      rintro rfl; rw [h0] at hx_eq; omega
    exact ⟨x, Finset.mem_coe.mpr (mem_Icc.mpr ⟨by omega, by omega⟩), hx_eq⟩

/-- **Remaining budget invariance under low-fidelity model reordering**:
permuting the $j$ low-fidelity models by $\sigma \in \mathrm{Perm}(\mathrm{Fin}(j + 1))$ with
$\sigma(0) = 0$ preserves `caMFMCRemainingBudget`. -/
theorem caMFMCRemainingBudget_perm_eq (j : ℕ) (p : ℝ) (n : ℕ → ℝ)
    (σ : Equiv.Perm (Fin (j + 1))) (hσ0 : σ 0 = 0) :
    caMFMCRemainingBudget p (fun i ↦ n (extendFinPerm j σ i)) j =
      caMFMCRemainingBudget p n j := by
  have hbij := extendFinPerm_bijOn_Icc hσ0
  rw [caMFMCRemainingBudget_apply, caMFMCRemainingBudget_apply]
  congr 1
  exact Finset.sum_bij (fun i _ ↦ extendFinPerm j σ i)
    (fun i hi ↦ Finset.mem_coe.mp (hbij.mapsTo (Finset.mem_coe.mpr hi)))
    (fun a ha b hb hab ↦ hbij.injOn (Finset.mem_coe.mpr ha) (Finset.mem_coe.mpr hb) hab)
    (fun y hy ↦ by
      obtain ⟨x, hx, hxy⟩ := hbij.surjOn (Finset.mem_coe.mpr hy)
      exact ⟨x, Finset.mem_coe.mp hx, hxy⟩)
    (fun _ _ ↦ rfl)

/-- **Evaluation cost invariance under low-fidelity model reordering**:
permuting models and sample sizes by $\sigma \in \mathrm{Perm}(\mathrm{Fin}(j + 1))$ preserves
`mfmcCost`. -/
theorem mfmcCost_perm_eq (j : ℕ) (m w : ℕ → ℝ) (σ : Equiv.Perm (Fin (j + 1))) :
    mfmcCost j (fun i ↦ m (extendFinPerm j σ i)) (fun i ↦ w (extendFinPerm j σ i)) =
      mfmcCost j m w := by
  have hbij := extendFinPerm_bijOn_range j σ
  rw [mfmcCost_apply, mfmcCost_apply]
  exact Finset.sum_bij (fun i _ ↦ extendFinPerm j σ i)
    (fun i hi ↦ Finset.mem_coe.mp (hbij.mapsTo (Finset.mem_coe.mpr hi)))
    (fun a ha b hb hab ↦ hbij.injOn (Finset.mem_coe.mpr ha) (Finset.mem_coe.mpr hb) hab)
    (fun y hy ↦ by
      obtain ⟨x, hx, hxy⟩ := hbij.surjOn (Finset.mem_coe.mpr hy)
      exact ⟨x, Finset.mem_coe.mp hx, hxy⟩)
    (fun _ _ ↦ rfl)

/-- **Remark 2**: if permuting the $j$ low-fidelity models by
$\sigma \in \mathrm{Perm}(\mathrm{Fin}(j + 1))$ fixing the high-fidelity model ($\sigma(0) = 0$)
restores `MFMCHierarchyOrdered` at the trained sample sizes $n^*$, then the reordered `caMFMCMSE`
retains the exact same remaining budget $p_j = p - \sum_{i=1}^j n_i^*$ and equals
`mfmcOptimalMSE` of the reordered hierarchy (bounding all feasible allocations on the original
models). -/
theorem remark2_reordered_caMFMCMSE_eq_mfmcOptimalMSE {j : ℕ} (σ₀ p : ℝ) (nStar : ℕ → ℝ)
    (w ρ : ℕ → ℝ → ℝ) (σ : Equiv.Perm (Fin (j + 1))) (hσ0 : σ 0 = 0)
    (hord : MFMCHierarchyOrdered j
      (fun i ↦ w (extendFinPerm j σ i) (nStar (extendFinPerm j σ i)))
      (fun i ↦ ρ (extendFinPerm j σ i) (nStar (extendFinPerm j σ i))))
    (hp : 0 < caMFMCRemainingBudget p nStar j) :
    let π := extendFinPerm j σ
    caMFMCMSE j σ₀ p (fun i ↦ nStar (π i)) (fun i ↦ w (π i)) (fun i ↦ ρ (π i)) =
      mfmcOptimalMSE j σ₀ (caMFMCRemainingBudget p nStar j)
        (fun i ↦ w (π i) (nStar (π i))) (fun i ↦ ρ (π i) (nStar (π i))) ∧
    ∀ m : ℕ → ℝ, (∀ i ≤ j, 0 < m (π i)) →
      mfmcCost j m (fun i ↦ w i (nStar i)) ≤ caMFMCRemainingBudget p nStar j →
      caMFMCMSE j σ₀ p (fun i ↦ nStar (π i)) (fun i ↦ w (π i)) (fun i ↦ ρ (π i)) ≤
        mfmcVarianceReal j σ₀ (fun i ↦ ρ (π i) (nStar (π i))) (fun i ↦ m (π i)) := by
  intro π
  have hp' : 0 < caMFMCRemainingBudget p (fun i ↦ nStar (π i)) j := by
    rwa [caMFMCRemainingBudget_perm_eq j p nStar σ hσ0]
  have heq := (caMFMCMSE_eq_mfmcOptimalMSE_of_ordered σ₀ p (fun i ↦ nStar (π i))
    (fun i ↦ w (π i)) (fun i ↦ ρ (π i)) hord hp').1
  rw [caMFMCRemainingBudget_perm_eq j p nStar σ hσ0] at heq
  refine ⟨heq, fun m hm_pos hcost ↦ ?_⟩
  rw [heq]
  have hw_nonneg : ∀ i ≤ j, 0 ≤ w (π i) (nStar (π i)) := fun i hi ↦ (hord.cost_pos hi).le
  have hρ_anti : ∀ i ≤ j,
      ρ (π (i + 1)) (nStar (π (i + 1))) ^ 2 ≤ ρ (π i) (nStar (π i)) ^ 2 :=
    fun i hi ↦ sub_nonneg.mp (hord.corr_sq_diff_pos hi).le
  have hcost' : mfmcCost j (fun i ↦ m (π i)) (fun i ↦ w (π i) (nStar (π i))) ≤
      caMFMCRemainingBudget p nStar j := by
    rwa [mfmcCost_perm_eq j m (fun i ↦ w i (nStar i)) σ]
  exact mfmcOptimalMSE_le_mfmcVarianceReal σ₀ hp hw_nonneg hρ_anti hm_pos hcost'

/-! ### 5. Empirical Replicate MSE and Numerical Scenario Verifications -/

/-- Empirical MSE over $N$ independent replicates:
$e_{\mathrm{MSE}}(\hat{E}) = \frac{1}{N} \sum_{i=0}^{N-1} (\hat{\mu}_{\mathrm{ref}} - \hat{E}_i)^2$.
-/
@[nolint defsWithUnderscore]
noncomputable def empiricalReplicateMSE (N : ℕ) (μRef : ℝ) (est : ℕ → ℝ) : ℝ :=
  (1 / (N : ℝ)) * ∑ i ∈ range N, (μRef - est i) ^ 2

theorem empiricalReplicateMSE_def (N : ℕ) (μRef : ℝ) (est : ℕ → ℝ) :
    empiricalReplicateMSE N μRef est = (1 / (N : ℝ)) * ∑ i ∈ range N, (μRef - est i) ^ 2 := by rfl

@[simp, grind =]
theorem empiricalReplicateMSE_apply (N : ℕ) (μRef : ℝ) (est : ℕ → ℝ) :
    empiricalReplicateMSE N μRef est = (1 / (N : ℝ)) * ∑ i ∈ range N, (μRef - est i) ^ 2 := by rfl

/-- Nonnegativity of `empiricalReplicateMSE`. -/
theorem empiricalReplicateMSE_nonneg (N : ℕ) (μRef : ℝ) (est : ℕ → ℝ) :
    0 ≤ empiricalReplicateMSE N μRef est :=
  mul_nonneg (by positivity) (sum_nonneg fun _ _ ↦ sq_nonneg _)

/-! #### Thermal Block 2-model (RB + $\varepsilon$-SVR) scenario -/

/-- Accuracy rate constant $c_{a,2} = 0.7309$ for the Thermal Block $\varepsilon$-SVR model. -/
@[nolint defsWithUnderscore] noncomputable def tbSVRCa2 : ℝ := 7309 / 10000

/-- Accuracy rate exponent $\alpha_2 = 0.4053$ for the Thermal Block $\varepsilon$-SVR model. -/
@[nolint defsWithUnderscore] noncomputable def tbSVRAlpha2 : ℝ := 4053 / 10000

/-- Cost rate constant $c_{c,2} = 9.3245 \times 10^{-7}$ for the Thermal Block $\varepsilon$-SVR
model. -/
@[nolint defsWithUnderscore] noncomputable def tbSVRCc2 : ℝ := 93245 / 100000000000

/-- Cost rate exponent $\beta_2 = 0.5696$ for the Thermal Block $\varepsilon$-SVR model. -/
@[nolint defsWithUnderscore] noncomputable def tbSVRBeta2 : ℝ := 5696 / 10000

/-- Stage-1 accumulated residual $\kappa_1 = 2.0061 \times 10^{-5}$ at $n_1^* = 18$ in the Thermal
Block experiment. -/
@[nolint defsWithUnderscore] noncomputable def tbKappa1 : ℝ := 20061 / 1000000000

/-- Stage-1 cost factor $\kappa_2 = 2.1227 \times 10^{-4}$ at $n_1^* = 18$ in the Thermal Block
experiment. -/
@[nolint defsWithUnderscore] noncomputable def tbKappa2 : ℝ := 21227 / 100000000

/-- Effective accuracy rate constant $\hat{c}_{a,2} = \kappa_2 c_{a,2}$ for the Thermal Block
$\varepsilon$-SVR stage-2 objective. -/
@[nolint defsWithUnderscore] noncomputable def tbSVRCa2Hat : ℝ := tbKappa2 * tbSVRCa2

/-- Stage-2 numerator function
$h_2(n_2) = \kappa_1 + \hat{c}_{a,2} n_2^{-\alpha_2} + c_{c,2} n_2^{\beta_2}$ for the Thermal Block
$\varepsilon$-SVR model. -/
@[nolint defsWithUnderscore] noncomputable def tbSVRH2 (n₂ : ℝ) : ℝ :=
  tbKappa1 + tbSVRCa2Hat * algebraicDecayRate tbSVRAlpha2 n₂ +
    tbSVRCc2 * algebraicGrowthRate tbSVRBeta2 n₂

theorem tbSVRH2_def :
    tbSVRH2 = fun n₂ ↦ tbKappa1 + tbSVRCa2Hat * algebraicDecayRate tbSVRAlpha2 n₂ +
      tbSVRCc2 * algebraicGrowthRate tbSVRBeta2 n₂ := by rfl

@[simp, grind =]
theorem tbSVRH2_apply (n₂ : ℝ) :
    tbSVRH2 n₂ = tbKappa1 + tbSVRCa2Hat * algebraicDecayRate tbSVRAlpha2 n₂ +
      tbSVRCc2 * algebraicGrowthRate tbSVRBeta2 n₂ := by rfl

/-- The Thermal Block $\varepsilon$-SVR accuracy rate $n_2^{-\alpha_2}$ satisfies
`IsAccuracyRateFunction`, its cost rate $n_2^{\beta_2}$ satisfies `IsCostRateFunction`, and its
cost rate is strictly concave on $(0, \infty)$ because $0 < \beta_2 < 1$. -/
theorem tb_svr_rate_properties :
    IsAccuracyRateFunction (algebraicDecayRate tbSVRAlpha2) ∧
      IsCostRateFunction (algebraicGrowthRate tbSVRBeta2) ∧
      StrictConcaveOn ℝ (Set.Ioi 0) (algebraicGrowthRate tbSVRBeta2) :=
  ⟨isAccuracyRateFunction_algebraicDecayRate (by dsimp [tbSVRAlpha2]; norm_num),
    isCostRateFunction_algebraicGrowthRate (by dsimp [tbSVRBeta2]; norm_num),
    strictConcaveOn_algebraicGrowthRate
      (by dsimp [tbSVRBeta2]; norm_num) (by dsimp [tbSVRBeta2]; norm_num)⟩

private lemma rpow_415_bound : (415 : ℝ) ^ (tbSVRAlpha2 + tbSVRBeta2) < 386 := by
  have h1 : (415 : ℝ) ^ (tbSVRAlpha2 + tbSVRBeta2) ≤ (415 : ℝ) ^ ((39 : ℝ) / 40) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by dsimp [tbSVRAlpha2, tbSVRBeta2]; norm_num)
  have hpow : ((415 : ℝ) ^ ((39 : ℝ) / 40)) ^ (40 : ℕ) < (386 : ℝ) ^ (40 : ℕ) := by
    rw [← Real.rpow_natCast ((415 : ℝ) ^ ((39 : ℝ) / 40)) 40,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 415)]
    norm_num
  exact h1.trans_lt (lt_of_pow_lt_pow_left₀ 40 (by norm_num) hpow)

/-- **Thermal Block $\varepsilon$-SVR convexity verification**:
despite the concave cost rate $n_2^{0.5696}$, $h_2''(n_2) > 0$ holds for all $n_2 \in [1, 415]$
(corresponding to budgets $p \le 50$ seconds), so Proposition 3 (`prop_MultiCAMFMC_step`) applies
and guarantees a unique global minimizer $n_2^* \in [1, p_1 - 1]$. -/
theorem tb_svr_extraStrictConvex_on_Icc :
    ∀ n₂ ∈ Set.Icc (1 : ℝ) 415, 0 < iteratedDeriv 2 tbSVRH2 n₂ := by
  intro n₂ hn₂
  have hn₂_pos : 0 < n₂ := lt_of_lt_of_le zero_lt_one hn₂.1
  rw [tbSVRH2_def, iteratedDeriv_two_comb _ _ _
    (contDiffOn_algebraicDecayRate tbSVRAlpha2)
    (contDiffOn_algebraicGrowthRate tbSVRBeta2) hn₂_pos,
    iteratedDeriv_two_algebraicDecayRate tbSVRAlpha2 hn₂_pos,
    iteratedDeriv_two_algebraicGrowthRate tbSVRBeta2 hn₂_pos]
  have hsplit : n₂ ^ (tbSVRBeta2 - 2) =
      n₂ ^ (-tbSVRAlpha2 - 2) * n₂ ^ (tbSVRAlpha2 + tbSVRBeta2) := by
    rw [← Real.rpow_add hn₂_pos]; congr 1; ring
  rw [hsplit]
  have hrpow_le : n₂ ^ (tbSVRAlpha2 + tbSVRBeta2) ≤ 386 :=
    (Real.rpow_le_rpow hn₂_pos.le hn₂.2
      (by dsimp [tbSVRAlpha2, tbSVRBeta2]; norm_num)).trans rpow_415_bound.le
  have hneg_coeff : tbSVRCc2 * (tbSVRBeta2 * (tbSVRBeta2 - 1)) < 0 := by
    dsimp [tbSVRCc2, tbSVRBeta2]; norm_num
  have hcoeff_bound :
      0 < tbSVRCa2Hat * (tbSVRAlpha2 * (tbSVRAlpha2 + 1)) +
        tbSVRCc2 * (tbSVRBeta2 * (tbSVRBeta2 - 1)) * 386 := by
    dsimp [tbSVRCa2Hat, tbKappa2, tbSVRCa2, tbSVRAlpha2, tbSVRCc2, tbSVRBeta2]
    norm_num
  have hbracket :
      0 < tbSVRCa2Hat * (tbSVRAlpha2 * (tbSVRAlpha2 + 1)) +
        tbSVRCc2 * (tbSVRBeta2 * (tbSVRBeta2 - 1)) * n₂ ^ (tbSVRAlpha2 + tbSVRBeta2) := by
    nlinarith
  have hfactor :
      tbSVRCa2Hat * (tbSVRAlpha2 * (tbSVRAlpha2 + 1) * n₂ ^ (-tbSVRAlpha2 - 2)) +
        tbSVRCc2 * (tbSVRBeta2 * (tbSVRBeta2 - 1) *
          (n₂ ^ (-tbSVRAlpha2 - 2) * n₂ ^ (tbSVRAlpha2 + tbSVRBeta2))) =
      n₂ ^ (-tbSVRAlpha2 - 2) *
        (tbSVRCa2Hat * (tbSVRAlpha2 * (tbSVRAlpha2 + 1)) +
          tbSVRCc2 * (tbSVRBeta2 * (tbSVRBeta2 - 1)) * n₂ ^ (tbSVRAlpha2 + tbSVRBeta2)) := by
    ring
  rw [hfactor]
  exact mul_pos (Real.rpow_pos_of_pos hn₂_pos _) hbracket

/-! #### ASDEX Upgrade 3-model (coarse-grid + SG + DNN) scenario -/

/-- Relative evaluation cost $w_1 = 0.0849$ of the ASDEX Upgrade coarse-grid model $f^{(1)}$. -/
@[nolint defsWithUnderscore] noncomputable def augCoarseW1 : ℝ := 849 / 10000

/-- Correlation $\rho_1 = 0.9990$ of the ASDEX Upgrade coarse-grid model $f^{(1)}$. -/
@[nolint defsWithUnderscore] noncomputable def augCoarseRho1 : ℝ := 999 / 1000

/-- Accuracy rate constant $c_{a,2} = 0.3361$ for the ASDEX Upgrade sparse grid (SG) model. -/
@[nolint defsWithUnderscore] noncomputable def augSGCa2 : ℝ := 3361 / 10000

/-- Accuracy rate exponent $\alpha_2 = 0.8617$ for the ASDEX Upgrade SG model. -/
@[nolint defsWithUnderscore] noncomputable def augSGAlpha2 : ℝ := 8617 / 10000

/-- Cost rate constant $c_{c,2} = 2.9060 \times 10^{-7}$ for the ASDEX Upgrade SG model. -/
@[nolint defsWithUnderscore] noncomputable def augSGCc2 : ℝ := 2906 / 10000000000

/-- Cost rate exponent $\beta_2 = 1.1480 > 1$ for the ASDEX Upgrade SG model. -/
@[nolint defsWithUnderscore] noncomputable def augSGBeta2 : ℝ := 1148 / 1000

/-- **ASDEX Upgrade SG convexity verification**:
because $\alpha_2 = 0.8617 > 0$ and $\beta_2 = 1.1480 > 1$, both rate functions are strictly
convex on $(0, \infty)$, so $\hat{c}_{a,2} r_{a,2}''(n_2) + c_{c,2} r_{c,2}''(n_2) > 0$ holds
for all $n_2 \in (0, \infty)$ and Propositions 3 and 4 apply for every budget $p$. -/
theorem aug_sg_strictConvex_on_Ioi {c_a2Hat : ℝ} (hca : 0 < c_a2Hat) :
    IsAccuracyRateFunction (algebraicDecayRate augSGAlpha2) ∧
      IsCostRateFunction (algebraicGrowthRate augSGBeta2) ∧
      StrictConvexOn ℝ (Set.Ioi 0) (algebraicGrowthRate augSGBeta2) ∧
      (∀ n₂ ∈ Set.Ioi (0 : ℝ),
        0 < c_a2Hat * iteratedDeriv 2 (algebraicDecayRate augSGAlpha2) n₂ +
          augSGCc2 * iteratedDeriv 2 (algebraicGrowthRate augSGBeta2) n₂) ∧
      ∃ nBar ∈ Set.Ioi (0 : ℝ),
        c_a2Hat * deriv (algebraicDecayRate augSGAlpha2) nBar +
          augSGCc2 * deriv (algebraicGrowthRate augSGBeta2) nBar = 0 := by
  have hα : 0 < augSGAlpha2 := by dsimp [augSGAlpha2]; norm_num
  have hβ1 : 1 < augSGBeta2 := by dsimp [augSGBeta2]; norm_num
  have hβ0 : 0 < augSGBeta2 := zero_lt_one.trans hβ1
  have hcc : 0 < augSGCc2 := by dsimp [augSGCc2]; norm_num
  refine ⟨isAccuracyRateFunction_algebraicDecayRate hα,
    isCostRateFunction_algebraicGrowthRate hβ0,
    strictConvexOn_algebraicGrowthRate hβ1,
    fun n₂ hn₂ ↦ add_pos
      (mul_pos hca (iteratedDeriv_two_algebraicDecayRate_pos hα hn₂))
      (mul_pos hcc (iteratedDeriv_two_algebraicGrowthRate_pos hβ1 hn₂)),
    exists_stationary_algebraicDecay_algebraicGrowth hca hα hcc hβ0⟩

/-- Accuracy rate constant $c_{a,3} = 0.1399$ for the ASDEX Upgrade DNN model. -/
@[nolint defsWithUnderscore] noncomputable def augDNNCa3 : ℝ := 1399 / 10000

/-- Accuracy rate exponent $\alpha_3 = 0.2180$ for the ASDEX Upgrade DNN model. -/
@[nolint defsWithUnderscore] noncomputable def augDNNAlpha3 : ℝ := 218 / 1000

/-- Cost rate constant $c_{c,3} = 3.6664 \times 10^{-7}$ for the ASDEX Upgrade DNN model. -/
@[nolint defsWithUnderscore] noncomputable def augDNNCc3 : ℝ := 36664 / 100000000000

/-- Cost rate exponent $\beta_3 = 0.0501$ for the ASDEX Upgrade DNN model. -/
@[nolint defsWithUnderscore] noncomputable def augDNNBeta3 : ℝ := 501 / 10000

/-- Correlation residual $\kappa_1 = 1 - \rho_1^2 = 1 - 0.999^2 = 0.001999$ from the ASDEX Upgrade
coarse-grid model. -/
@[nolint defsWithUnderscore] noncomputable def augDNNKappa1 : ℝ := 1 - augCoarseRho1 ^ 2

/-- Printed correlation residual $\kappa_1^{\mathrm{print}} = 0.0018$ reported in Section 4.2.6
for the ASDEX Upgrade coarse-grid model (vs. exact $1 - 0.999^2 = 0.001999$). -/
@[nolint defsWithUnderscore] noncomputable def augDNNKappa1Printed : ℝ := 18 / 10000

/-- Accumulated cost $\kappa_2 = w_1$ from the ASDEX Upgrade coarse-grid model (swapped into the
constant term in Section 4.2.6). -/
@[nolint defsWithUnderscore] noncomputable def augDNNKappa2 : ℝ := augCoarseW1

/-- Effective accuracy rate constant $\hat{c}_{a,3} = \kappa_1 c_{a,3}$ using the swapped
Section 4.2.6 formula with exact $\kappa_1 = 1 - \rho_1^2 = 0.001999$. -/
@[nolint defsWithUnderscore] noncomputable def augDNNCa3Hat : ℝ := augDNNKappa1 * augDNNCa3

/-- Effective accuracy rate constant $\hat{c}_{a,3}^{\mathrm{print}} = 0.0018 \, c_{a,3}$ from
the literal printed Section 4.2.6 text. -/
@[nolint defsWithUnderscore]
noncomputable def augDNNCa3HatPrinted : ℝ := augDNNKappa1Printed * augDNNCa3

/-- Canonical Eq. (3.13) effective accuracy rate constant $\hat{c}_{a,3}^{\mathrm{canon}} = w_1
c_{a,3}$ for adding the DNN model after the coarse-grid model. -/
@[nolint defsWithUnderscore] noncomputable def augDNNCa3HatCanonical : ℝ := augCoarseW1 * augDNNCa3

/-- Stage-3 numerator function
$h_3(n_3) = \kappa_2 + \hat{c}_{a,3} n_3^{-\alpha_3} + c_{c,3} n_3^{\beta_3}$ for the ASDEX
Upgrade DNN model under the Section 4.2.6 swapped labels with $\kappa_1 = 1 - 0.999^2$. -/
@[nolint defsWithUnderscore] noncomputable def augDNNH3 (n₃ : ℝ) : ℝ :=
  augDNNKappa2 + augDNNCa3Hat * algebraicDecayRate augDNNAlpha3 n₃ +
    augDNNCc3 * algebraicGrowthRate augDNNBeta3 n₃

theorem augDNNH3_def :
    augDNNH3 = fun n₃ ↦ augDNNKappa2 + augDNNCa3Hat * algebraicDecayRate augDNNAlpha3 n₃ +
      augDNNCc3 * algebraicGrowthRate augDNNBeta3 n₃ := by rfl

@[simp, grind =]
theorem augDNNH3_apply (n₃ : ℝ) :
    augDNNH3 n₃ = augDNNKappa2 + augDNNCa3Hat * algebraicDecayRate augDNNAlpha3 n₃ +
      augDNNCc3 * algebraicGrowthRate augDNNBeta3 n₃ := by rfl

/-- Literal printed Section 4.2.6 numerator function
$h_3^{\mathrm{print}}(n_3) = 0.0849 + (0.0018 \, c_{a,3}) n_3^{-\alpha_3} +
c_{c,3} n_3^{\beta_3}$. -/
@[nolint defsWithUnderscore] noncomputable def augDNNH3Printed (n₃ : ℝ) : ℝ :=
  augDNNKappa2 + augDNNCa3HatPrinted * algebraicDecayRate augDNNAlpha3 n₃ +
    augDNNCc3 * algebraicGrowthRate augDNNBeta3 n₃

theorem augDNNH3Printed_def :
    augDNNH3Printed = fun n₃ ↦
      augDNNKappa2 + augDNNCa3HatPrinted * algebraicDecayRate augDNNAlpha3 n₃ +
        augDNNCc3 * algebraicGrowthRate augDNNBeta3 n₃ := by rfl

@[simp, grind =]
theorem augDNNH3Printed_apply (n₃ : ℝ) :
    augDNNH3Printed n₃ =
      augDNNKappa2 + augDNNCa3HatPrinted * algebraicDecayRate augDNNAlpha3 n₃ +
        augDNNCc3 * algebraicGrowthRate augDNNBeta3 n₃ := by rfl

/-- Canonical Eq. (3.13) stage-3 numerator function
$h_3^{\mathrm{canon}}(n_3) = (1 - \rho_1^2) + (w_1 c_{a,3}) n_3^{-\alpha_3} +
c_{c,3} n_3^{\beta_3}$ without the Section 4.2.6 $\kappa_1/\kappa_2$ swap. -/
@[nolint defsWithUnderscore] noncomputable def augDNNH3Canonical (n₃ : ℝ) : ℝ :=
  augDNNKappa1 + augDNNCa3HatCanonical * algebraicDecayRate augDNNAlpha3 n₃ +
    augDNNCc3 * algebraicGrowthRate augDNNBeta3 n₃

theorem augDNNH3Canonical_def :
    augDNNH3Canonical = fun n₃ ↦
      augDNNKappa1 + augDNNCa3HatCanonical * algebraicDecayRate augDNNAlpha3 n₃ +
        augDNNCc3 * algebraicGrowthRate augDNNBeta3 n₃ := by rfl

@[simp, grind =]
theorem augDNNH3Canonical_apply (n₃ : ℝ) :
    augDNNH3Canonical n₃ =
      augDNNKappa1 + augDNNCa3HatCanonical * algebraicDecayRate augDNNAlpha3 n₃ +
        augDNNCc3 * algebraicGrowthRate augDNNBeta3 n₃ := by rfl

/-- The ASDEX Upgrade DNN accuracy rate $n_3^{-\alpha_3}$ satisfies `IsAccuracyRateFunction`,
its cost rate $n_3^{\beta_3}$ satisfies `IsCostRateFunction`, and its cost rate is strictly
concave on $(0, \infty)$ because $0 < \beta_3 < 1$. -/
theorem aug_dnn_rate_properties :
    IsAccuracyRateFunction (algebraicDecayRate augDNNAlpha3) ∧
      IsCostRateFunction (algebraicGrowthRate augDNNBeta3) ∧
      StrictConcaveOn ℝ (Set.Ioi 0) (algebraicGrowthRate augDNNBeta3) :=
  ⟨isAccuracyRateFunction_algebraicDecayRate (by dsimp [augDNNAlpha3]; norm_num),
    isCostRateFunction_algebraicGrowthRate (by dsimp [augDNNBeta3]; norm_num),
    strictConcaveOn_algebraicGrowthRate
      (by dsimp [augDNNBeta3]; norm_num) (by dsimp [augDNNBeta3]; norm_num)⟩

private lemma rpow_24330_bound : (24330 : ℝ) ^ (augDNNAlpha3 + augDNNBeta3) < 30 := by
  have h1 : (24330 : ℝ) ^ (augDNNAlpha3 + augDNNBeta3) ≤ (24330 : ℝ) ^ ((1 : ℝ) / 3) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (by dsimp [augDNNAlpha3, augDNNBeta3]; norm_num)
  have hpow : ((24330 : ℝ) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) < (30 : ℝ) ^ (3 : ℕ) := by
    rw [← Real.rpow_natCast ((24330 : ℝ) ^ ((1 : ℝ) / 3)) 3,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 24330)]
    norm_num
  exact h1.trans_lt (lt_of_pow_lt_pow_left₀ 3 (by norm_num) hpow)

private lemma aug_dnn_extraStrictConvex_on_Icc_of_le (κ c_a3Hat : ℝ)
    (hca : augDNNCa3HatPrinted ≤ c_a3Hat) :
    ∀ n₃ ∈ Set.Icc (1 : ℝ) 24330,
      0 < iteratedDeriv 2 (fun x ↦ κ + c_a3Hat * algebraicDecayRate augDNNAlpha3 x +
        augDNNCc3 * algebraicGrowthRate augDNNBeta3 x) n₃ := by
  intro n₃ hn₃
  have hn₃_pos : 0 < n₃ := lt_of_lt_of_le zero_lt_one hn₃.1
  rw [iteratedDeriv_two_comb _ _ _
    (contDiffOn_algebraicDecayRate augDNNAlpha3)
    (contDiffOn_algebraicGrowthRate augDNNBeta3) hn₃_pos,
    iteratedDeriv_two_algebraicDecayRate augDNNAlpha3 hn₃_pos,
    iteratedDeriv_two_algebraicGrowthRate augDNNBeta3 hn₃_pos]
  have hsplit : n₃ ^ (augDNNBeta3 - 2) =
      n₃ ^ (-augDNNAlpha3 - 2) * n₃ ^ (augDNNAlpha3 + augDNNBeta3) := by
    rw [← Real.rpow_add hn₃_pos]; congr 1; ring
  rw [hsplit]
  have hrpow_le : n₃ ^ (augDNNAlpha3 + augDNNBeta3) ≤ 30 :=
    (Real.rpow_le_rpow hn₃_pos.le hn₃.2
      (by dsimp [augDNNAlpha3, augDNNBeta3]; norm_num)).trans rpow_24330_bound.le
  have hneg_coeff : augDNNCc3 * (augDNNBeta3 * (augDNNBeta3 - 1)) < 0 := by
    dsimp [augDNNCc3, augDNNBeta3]; norm_num
  have hcoeff_printed :
      0 < augDNNCa3HatPrinted * (augDNNAlpha3 * (augDNNAlpha3 + 1)) +
        augDNNCc3 * (augDNNBeta3 * (augDNNBeta3 - 1)) * 30 := by
    dsimp [augDNNCa3HatPrinted, augDNNKappa1Printed, augDNNCa3, augDNNAlpha3,
      augDNNCc3, augDNNBeta3]
    norm_num
  have hα_pos : 0 < augDNNAlpha3 * (augDNNAlpha3 + 1) := by dsimp [augDNNAlpha3]; norm_num
  have hcoeff_bound :
      0 < c_a3Hat * (augDNNAlpha3 * (augDNNAlpha3 + 1)) +
        augDNNCc3 * (augDNNBeta3 * (augDNNBeta3 - 1)) * 30 := by
    nlinarith
  have hbracket :
      0 < c_a3Hat * (augDNNAlpha3 * (augDNNAlpha3 + 1)) +
        augDNNCc3 * (augDNNBeta3 * (augDNNBeta3 - 1)) * n₃ ^ (augDNNAlpha3 + augDNNBeta3) := by
    nlinarith
  have hfactor :
      c_a3Hat * (augDNNAlpha3 * (augDNNAlpha3 + 1) * n₃ ^ (-augDNNAlpha3 - 2)) +
        augDNNCc3 * (augDNNBeta3 * (augDNNBeta3 - 1) *
          (n₃ ^ (-augDNNAlpha3 - 2) * n₃ ^ (augDNNAlpha3 + augDNNBeta3))) =
      n₃ ^ (-augDNNAlpha3 - 2) *
        (c_a3Hat * (augDNNAlpha3 * (augDNNAlpha3 + 1)) +
          augDNNCc3 * (augDNNBeta3 * (augDNNBeta3 - 1)) * n₃ ^ (augDNNAlpha3 + augDNNBeta3)) := by
    ring
  rw [hfactor]
  exact mul_pos (Real.rpow_pos_of_pos hn₃_pos _) hbracket

/-- **ASDEX Upgrade DNN convexity verification (literal printed Section 4.2.6 formula)**:
$h_3^{\mathrm{print}\,\prime\prime}(n_3) > 0$ holds for all $n_3 \in [1, 24330]$. -/
theorem aug_dnn_printed_extraStrictConvex_on_Icc :
    ∀ n₃ ∈ Set.Icc (1 : ℝ) 24330, 0 < iteratedDeriv 2 augDNNH3Printed n₃ := by
  rw [augDNNH3Printed_def]
  exact aug_dnn_extraStrictConvex_on_Icc_of_le augDNNKappa2 augDNNCa3HatPrinted le_rfl

/-- **ASDEX Upgrade DNN convexity verification**:
despite the concave cost rate $n_3^{0.0501}$, $h_3''(n_3) > 0$ holds for all
$n_3 \in [1, 24330]$ (corresponding to budgets $p \le 10^7$ seconds, including $p = 5 \times 10^5$
seconds), so Proposition 3 (`prop_MultiCAMFMC_step`) applies and guarantees a unique global
minimizer $n_3^* \in [1, p_2 - 1]$. -/
theorem aug_dnn_extraStrictConvex_on_Icc :
    ∀ n₃ ∈ Set.Icc (1 : ℝ) 24330, 0 < iteratedDeriv 2 augDNNH3 n₃ := by
  rw [augDNNH3_def]
  refine aug_dnn_extraStrictConvex_on_Icc_of_le augDNNKappa2 augDNNCa3Hat ?_
  dsimp [augDNNCa3HatPrinted, augDNNKappa1Printed, augDNNCa3Hat, augDNNKappa1, augCoarseRho1,
    augDNNCa3]
  norm_num

/-- **ASDEX Upgrade DNN convexity verification (canonical Eq. (3.13) formula)**:
without the Section 4.2.6 $\kappa_1/\kappa_2$ label swap (using $\hat{c}_{a,3} = w_1 c_{a,3}$
with $w_1 = 0.0849$), $h_3^{\mathrm{canon}\,\prime\prime}(n_3) > 0$ likewise holds for all
$n_3 \in [1, 24330]$. -/
theorem aug_dnn_canonical_extraStrictConvex_on_Icc :
    ∀ n₃ ∈ Set.Icc (1 : ℝ) 24330, 0 < iteratedDeriv 2 augDNNH3Canonical n₃ := by
  rw [augDNNH3Canonical_def]
  refine aug_dnn_extraStrictConvex_on_Icc_of_le augDNNKappa1 augDNNCa3HatCanonical ?_
  dsimp [augDNNCa3HatPrinted, augDNNKappa1Printed, augDNNCa3HatCanonical, augCoarseW1, augDNNCa3]
  norm_num

/-- **Non-vacuity of `prop_BoundMulti`**: for a $k = 2$ hierarchy with algebraic accuracy decay
$n^{-1}$, linear cost $w_j(n) = n$ ($c_{c,j} = 1, \beta_j = 1$), and $c_{a,j} = 1$, every budget
$p \ge 4$ satisfies all admissibility hypotheses of `prop_BoundMulti` and yields uniform
budget-independent bounds on the coupled sequential minimizers `caMFMCSeqMinimizer p`. -/
theorem prop_BoundMulti_algebraic_nonempty :
    let w : ℕ → ℝ → ℝ := fun j x ↦ if j = 0 then 1 else x
    let ρ : ℕ → ℝ → ℝ := fun j x ↦ if j = 0 then 1 else Real.sqrt (1 - min 1 (x⁻¹))
    let c_a : ℕ → ℝ := fun _ ↦ 1
    let c_c : ℕ → ℝ := fun _ ↦ 1
    let r_a : ℕ → ℝ → ℝ := fun _ ↦ algebraicDecayRate 1
    let r_c : ℕ → ℝ → ℝ := fun _ ↦ algebraicGrowthRate 1
    ∃ nBarStar : ℕ → ℝ, ∀ p : ℝ, 4 ≤ p →
      let nStar := caMFMCSeqMinimizer p w ρ c_a c_c r_a r_c
      (∀ j ∈ Icc 1 2,
        nStar j ∈ Set.Icc 1 (caMFMCRemainingBudget p nStar (j - 1) - 1) ∧
        IsMinOn (caMFMCObjSeq j p nStar w ρ c_a c_c r_a r_c)
          (Set.Icc 1 (caMFMCRemainingBudget p nStar (j - 1) - 1)) (nStar j) ∧
        nStar j ≤ nBarStar j) := by
  intro w ρ c_a c_c r_a r_c
  have hw₀ : w 0 0 = 1 := rfl
  have hw_pos : ∀ j ∈ Icc 1 (2 - 1), ∀ x ∈ Set.Ici (1 : ℝ), 0 < w j x := by
    intro j hj x hx
    have hj1 : j = 1 := by have := mem_Icc.mp hj; omega
    subst hj1; simpa [w] using lt_of_lt_of_le zero_lt_one (Set.mem_Ici.mp hx)
  have hρ_le_one : ∀ j ∈ Icc 1 (2 - 1), ∀ x ∈ Set.Ici (1 : ℝ), ρ j x ^ 2 ≤ 1 := by
    intro j hj x hx
    have hj1 : j = 1 := by have := mem_Icc.mp hj; omega
    subst hj1; simp only [ρ, one_ne_zero, ↓reduceIte]
    rw [Real.sq_sqrt (sub_nonneg.mpr (min_le_left _ _))]
    have : 0 ≤ min 1 x⁻¹ := le_min zero_le_one (inv_nonneg.mpr (by linarith [Set.mem_Ici.mp hx]))
    linarith
  have hca : ∀ j ∈ Icc 1 2, 0 < c_a j := fun _ _ ↦ zero_lt_one
  have hra : ∀ j ∈ Icc 1 2, IsAccuracyRateFunction (r_a j) :=
    fun _ _ ↦ isAccuracyRateFunction_algebraicDecayRate zero_lt_one
  have hcost : ∀ j ∈ Icc 1 2, SatisfiesCostRateBound (w j) (c_c j) (r_c j) := by
    intro j hj
    have hj1 : j ≠ 0 := by have := (mem_Icc.mp hj).1; omega
    rw [satisfiesCostRateBound_iff]
    refine ⟨zero_lt_one, isCostRateFunction_algebraicGrowthRate zero_lt_one, fun x hx ↦ ?_⟩
    simp only [w, c_c, r_c, hj1, ↓reduceIte, algebraicGrowthRate_apply, Real.rpow_one, one_mul,
      le_refl]
  obtain ⟨nBarStar, hnBarStar⟩ := prop_BoundMulti hw₀ hw_pos hρ_le_one hca hra hcost
  refine ⟨nBarStar, fun p hp ↦ ?_⟩
  let nStar := caMFMCSeqMinimizer p w ρ c_a c_c r_a r_c
  have hn1_multi := prop_MultiCAMFMC (k := 1) (p := p) (w := w) (ρ := ρ)
    (c_a := c_a) (c_c := c_c) (r_a := r_a) (r_c := r_c)
    (fun j hj ↦ by
      have : j = 1 := by have := mem_Icc.mp hj; omega
      subst this; rw [Nat.sub_self, caMFMCRemainingBudget_zero]; linarith)
    (fun j hj ↦ hra j (mem_Icc.mpr ⟨(mem_Icc.mp hj).1, (mem_Icc.mp hj).2.trans (by omega)⟩))
    (fun j hj ↦ (hcost j (mem_Icc.mpr ⟨(mem_Icc.mp hj).1,
      (mem_Icc.mp hj).2.trans (by omega)⟩)).isCostRateFunction)
    (fun j hj nj hnj ↦ by
      have : j = 1 := by have := mem_Icc.mp hj; omega
      subst this; have hnj0 : 0 < nj := lt_of_lt_of_le zero_lt_one hnj.1
      rw [Nat.sub_self, caMFMCSeqMinimizer_zero, hw₀, one_mul, show c_a 1 = 1 from rfl,
        show c_c 1 = 1 from rfl, one_mul, one_mul,
        iteratedDeriv_two_algebraicDecayRate 1 hnj0, iteratedDeriv_two_algebraicGrowthRate 1 hnj0]
      positivity)
  have hn1_mem := (hn1_multi.2 1 (by simp)).1
  have hn1_uniq := (hn1_multi.2 1 (by simp)).2.2
  have hstat1 : (w 0 (nStar 0) * c_a 1) * deriv (r_a 1) 1 + c_c 1 * deriv (r_c 1) 1 = 0 := by
    have hval1 : algebraicPairStationaryPoint 1 1 1 1 = 1 := by
      rw [algebraicPairStationaryPoint_def]; norm_num
    have hst := stationary_eq_zero_algebraicPairStationaryPoint zero_lt_one zero_lt_one
      zero_lt_one zero_lt_one
    rw [hval1] at hst; simpa [nStar, caMFMCSeqMinimizer_zero, hw₀, c_a, c_c, r_a, r_c] using hst
  have hstep1 := prop_BoundMulti_step (j := 1) (p := p) (nStar := nStar) (w := w) (ρ := ρ)
    (c_a := c_a) (c_c := c_c) (r_a := r_a) (r_c := r_c)
    (by rw [Nat.sub_self, caMFMCRemainingBudget_zero]; linarith)
    (by rw [Nat.sub_self, caMFMCAccumResidual_zero])
    (by simp [nStar, caMFMCSeqMinimizer_zero, hw₀]) zero_lt_one zero_lt_one
    (hra 1 (by simp)) (hcost 1 (by simp)).isCostRateFunction
    (fun nj hnj ↦ by
      have hnj0 : 0 < nj := hnj
      dsimp [nStar]; rw [caMFMCSeqMinimizer_zero, hw₀, one_mul, show c_a 1 = 1 from rfl,
        show c_c 1 = 1 from rfl, one_mul, one_mul,
        iteratedDeriv_two_algebraicDecayRate 1 hnj0, iteratedDeriv_two_algebraicGrowthRate 1 hnj0]
      positivity)
    (Set.mem_Ioi.mpr zero_lt_one) hstat1
  obtain ⟨nj₁, ⟨hnj₁_mem, hnj₁_min, hnj₁_le⟩, _⟩ := hstep1.2
  have h1_bound : nStar 1 ≤ 1 := by
    dsimp [nStar]; rw [← hn1_uniq nj₁ hnj₁_mem hnj₁_min]; simpa using hnj₁_le
  have hp_bud : ∀ j ∈ Icc 1 2, 2 ≤ caMFMCRemainingBudget p nStar (j - 1) := by
    intro j hj; rcases mem_Icc.mp hj with ⟨hj1, hj2⟩; interval_cases j
    · rw [Nat.sub_self, caMFMCRemainingBudget_zero]; linarith
    · rw [show (2 - 1 : ℕ) = 1 from rfl, caMFMCRemainingBudget_apply, Icc_self, sum_singleton]
      linarith
  have hwj_pos : ∀ j ∈ Icc 1 2, 0 < w (j - 1) (nStar (j - 1)) := by
    intro j hj; rcases mem_Icc.mp hj with ⟨hj1, hj2⟩; interval_cases j
    · simp [nStar, caMFMCSeqMinimizer_zero, hw₀]
    · exact hw_pos 1 (by simp) _ hn1_mem.1
  have hp_conv : ∀ j ∈ Icc 1 2, ∀ nj ∈ Set.Ioi (0 : ℝ),
      0 < (w (j - 1) (nStar (j - 1)) * c_a j) * iteratedDeriv 2 (r_a j) nj +
        c_c j * iteratedDeriv 2 (r_c j) nj := by
    intro j hj nj hnj; have hwj := hwj_pos j hj; have hnj0 : 0 < nj := hnj
    rw [iteratedDeriv_two_algebraicDecayRate 1 hnj0, iteratedDeriv_two_algebraicGrowthRate 1 hnj0]
    have hcaj : 0 < c_a j := hca j hj; have hccj : 0 < c_c j := (hcost j hj).c_pos; positivity
  have hp_stat : ∀ j ∈ Icc 1 2, ∃ nBar_j ∈ Set.Ioi (0 : ℝ),
      (w (j - 1) (nStar (j - 1)) * c_a j) * deriv (r_a j) nBar_j +
        c_c j * deriv (r_c j) nBar_j = 0 := fun j hj ↦
    exists_stationary_algebraicDecay_algebraicGrowth (mul_pos (hwj_pos j hj) (hca j hj))
      zero_lt_one (hcost j hj).c_pos zero_lt_one
  dsimp only; intro j hj; have hres := hnBarStar p hp_bud hp_conv hp_stat j hj
  exact ⟨hres.2.1, hres.2.2.1, hres.2.2.2.2⟩

end Papers.arxiv_2211_10835
