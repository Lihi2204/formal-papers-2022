module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zijian Zhang, Linglong Dai,
   "Pattern-Division Multiplexing for Continuous-Aperture MIMO", arXiv:2203.14264 (v1),
   https://arxiv.org/abs/2203.14264, DOI: https://doi.org/10.1109/ICC45855.2022.9839220. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Papers.arxiv_2203_14264.SystemModel

/-!
# Section III-B: WMMSE Reformulation and Subproblem $\mathcal{P}_3$

This module formalizes the weighted minimum mean-square error (WMMSE) reformulation of the
continuous-aperture MIMO (CAP-MIMO) sum-rate maximization problem, the closed-form alternating
updates for the auxiliary weights $\bm{\rho}$ and receiver combiners $\bm{\psi}$, the exact
equivalence between the original sum-rate problem $\mathcal{P}_o$ and the WMMSE problem
$\mathcal{P}_1$, and the continuous pattern optimization subproblem $\mathcal{P}_3$ from Section
III-B of Zijian Zhang and Linglong Dai, "Pattern-Division Multiplexing for Continuous-Aperture
MIMO" (`arXiv:2203.14264v1`), under standard Lean axioms.

## Main declarations

- `userMSE`, `wmmseObjective`: Mean-square error $E_k$ of the decoded symbol
  $\hat{x}_k = \bm{\psi}_k^{\mathrm{H}}\mathbf{y}_k$ and the WMMSE objective $R_{\mathrm{sum}}'$,
  together with integral-inner-product commutativity (`inner_channelGainVec_eq_setIntegral`),
  nonnegativity (`userMSE_nonneg`), and strict positivity for $\sigma \neq 0$ (`userMSE_pos`).
- `optWeight`, `hasDerivAt_wmmseTerm`, `hasDerivAt_wmmseTerm_eq_zero`,
  `wmmseObjective_optWeight_eq`, `wmmseObjective_le_optWeight`,
  `wmmseObjective_eq_optWeight_iff`: Step 1 closed-form weight update
  $\rho_k^{\mathrm{opt}} = E_k^{-1}$, first-order stationarity, and global optimality with strict
  uniqueness over $\bm{\rho} \in \mathbb{R}_{+}^K$.
- `totalCovMatrix`, `combinerMatrix`, `weightedAlphaVec`, `optCombiner`, `mmseCombiner`: Total
  received covariance matrix, weighted covariance matrix $\mathbf{A}_k$, weighted desired channel
  vector, optimal combiner $\bm{\psi}_k^{\mathrm{opt}} = \mathbf{A}_k^{-1}\bm{\alpha}_k$, and
  $\rho$-invariance (`optCombiner_eq_mmseCombiner`).
- `userMSE_eq_quadratic`, `userMSE_eq_mmse_add_quad`, `userMSE_mmseCombiner_eq`,
  `userMSE_mmseCombiner_le`, `userMSE_eq_mmseCombiner_iff`, `wmmseObjective_le_optCombiner`,
  `wmmseObjective_eq_optCombiner_iff`: Step 2 quadratic completion of the square for $E_k$ and
  global optimality and uniqueness of $\bm{\psi}_k^{\mathrm{opt}}$.
- `matVecMul_totalCovMatrix_inv_interferenceNoiseCov`,
  `mmseCombiner_eq_inv_interferenceNoiseCov`, `userMSE_mmseCombiner_eq_inv_one_add_userSINR`,
  `optWeight_mmseCombiner_eq_one_add_userSINR`: Rank-one Sherman–Morrison–Woodbury identity
  relating the MMSE combiner and minimum MSE to the interference-plus-noise covariance
  $\mathbf{J}_k$ and user SINR ($E_k^{\mathrm{min}} = (1 + \mathrm{SINR}_k)^{-1}$).
- `wmmseObjective_mmse_eq_sumRate`, `wmmseObjective_le_sumRate`, `wmmseObjective_eq_sumRate_iff`,
  `IsWmmseOptimal`, `isOriginalSumRateOptimal_iff_isWmmseOptimal`,
  `isWmmseOptimal_imp_isOriginalSumRateOptimal_and_eq`: Exact equivalence between problem
  $\mathcal{P}_o$ and problem $\mathcal{P}_1$.
- `patternSubObjG`, `userMSE_eq_one_add_noise_add_patternSubObjG`,
  `wmmseObjective_eq_const_sub_sum_patternSubObjG`,
  `wmmseObjective_le_wmmseObjective_iff_sum_patternSubObjG_le`,
  `IsPatternSubproblemOptimal`, `IsPatternSubproblemLiteralMax`,
  `errata_p3_max_vs_min_counterexample`: Continuous pattern subproblem $\mathcal{P}_3$,
  equivalence between maximizing $R_{\mathrm{sum}}'$ and minimizing
  $\sum_{k=1}^K \rho_k g_k(\bm{\theta})$, and counterexample to literal maximization in
  Eq. (21a).

## Source correspondence

- Section III-B, Lemma 2, Eqs. (17a)–(17b) and Eq. (18): `userMSE`,
  `wmmseObjective`, `IsWmmseOptimal`, `wmmseObjective_mmse_eq_sumRate`, `wmmseObjective_le_sumRate`,
  `isOriginalSumRateOptimal_iff_isWmmseOptimal`.
- Section III-B.1, Eq. (19): `optWeight`, `hasDerivAt_wmmseTerm`,
  `hasDerivAt_wmmseTerm_eq_zero`, `wmmseObjective_optWeight_eq`, `wmmseObjective_le_optWeight`,
  `wmmseObjective_eq_optWeight_iff`.
- Section III-B.2, unnumbered displays (lines 344–345) and Eq. (20):
  `totalCovMatrix`, `combinerMatrix`, `weightedAlphaVec`, `optCombiner`, `mmseCombiner`,
  `optCombiner_eq_mmseCombiner`, `userMSE_eq_mmse_add_quad`, `wmmseObjective_le_optCombiner`,
  `wmmseObjective_eq_optCombiner_iff`.
- Section III-B.3, Eqs. (21a)–(21b) and Eq. (22): `patternSubObjG`,
  `userMSE_eq_one_add_noise_add_patternSubObjG`,
  `wmmseObjective_eq_const_sub_sum_patternSubObjG`,
  `wmmseObjective_le_wmmseObjective_iff_sum_patternSubObjG_le`.

## Formalization Notes

- Section III-B.3, Eq. (21a): From Eq. (18) and Eq. (22),
  $E_k = 1 + \sigma^2\|\bm{\psi}_k\|^2 + g_k(\bm{\theta})$, and substituting this into Eq. (17a)
  gives $R_{\mathrm{sum}}' = C(\bm{\rho}, \bm{\psi}) -
  \frac{1}{\ln 2}\sum_{k=1}^K \rho_k g_k(\bm{\theta})$
  with $\frac{1}{\ln 2} > 0$. Because the sum of $\rho_k E_k$ carries a minus sign in Eq. (17a),
  maximizing $R_{\mathrm{sum}}'$ with fixed $\bm{\rho} \in \mathbb{R}_{+}^K$ and $\bm{\psi}$ is
  equivalent to **minimizing** $\sum_{k=1}^K \rho_k g_k(\bm{\theta})$ (or maximizing
  $-\sum_{k=1}^K \rho_k g_k(\bm{\theta})$), whereas Eq. (21a) writes $\max_{\bm{\theta}}
  \sum_{k=1}^K \rho_k g_k(\bm{\theta})$ (note that the subsequent stationary point in Eq. (26) is
  derived for the correct minimization problem). This sign relationship and a concrete $K = 1$
  counterexample on any unit-measure aperture $\mathcal{S}_{\mathrm{T}}$ are formalized in
  `wmmseObjective_le_wmmseObjective_iff_sum_patternSubObjG_le` and
  `errata_p3_max_vs_min_counterexample`.
-/

public section

namespace Papers.arxiv_2203_14264

open MeasureTheory Complex Matrix
open scoped ComplexOrder InnerProductSpace

/-! ### Section III-B, Lemma 2: Mean-Square Error $E_k$ and WMMSE Objective $R_{\mathrm{sum}}'$ -/

/-- Mean-square error
$E_k = \left|1 - \langle \bm{\psi}_k, \mathbf{g}_{k,k} \rangle_{\mathbb{C}}\right|^2 +
\sum_{j \neq k} \left|\langle \bm{\psi}_k, \mathbf{g}_{k,j} \rangle_{\mathbb{C}}\right|^2 +
\sigma^2 \|\bm{\psi}_k\|^2$ of the decoded symbol
$\hat{x}_k = \bm{\psi}_k^{\mathrm{H}}\mathbf{y}_k$ at receiver $k$. -/
@[nolint defsWithUnderscore]
noncomputable def userMSE {K : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin 3)))
    (S_T : Set (EuclideanSpace ℝ (Fin 3)))
    (G : Fin K → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℂ)
    (θ : Fin K → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3))
    (σ : ℝ) (ψ : Fin K → EuclideanSpace ℂ (Fin 3)) (k : Fin K) : ℝ :=
  ‖(1 : ℂ) - ⟪ψ k, channelGainVec μ S_T (G k) (θ k)⟫_ℂ‖ ^ 2 +
    (∑ j ∈ Finset.univ.erase k, ‖⟪ψ k, channelGainVec μ S_T (G k) (θ j)⟫_ℂ‖ ^ 2) +
    σ ^ 2 * ‖ψ k‖ ^ 2

theorem userMSE_def {K : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin 3)))
    (S_T : Set (EuclideanSpace ℝ (Fin 3)))
    (G : Fin K → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℂ)
    (θ : Fin K → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3))
    (σ : ℝ) (ψ : Fin K → EuclideanSpace ℂ (Fin 3)) (k : Fin K) :
    userMSE μ S_T G θ σ ψ k =
      ‖(1 : ℂ) - ⟪ψ k, channelGainVec μ S_T (G k) (θ k)⟫_ℂ‖ ^ 2 +
        (∑ j ∈ Finset.univ.erase k, ‖⟪ψ k, channelGainVec μ S_T (G k) (θ j)⟫_ℂ‖ ^ 2) +
        σ ^ 2 * ‖ψ k‖ ^ 2 := by
  rfl

/-- Commutativity of the combiner inner product with the aperture integral:
$\bm{\psi}_k^{\mathrm{H}} \int_{\mathcal{S}_{\mathrm{T}}} \mathbf{G}_k(\mathbf{s})
\bm{\theta}_j(\mathbf{s})\,\mathrm{d}\mathbf{s} =
\int_{\mathcal{S}_{\mathrm{T}}} \bm{\psi}_k^{\mathrm{H}}\mathbf{G}_k(\mathbf{s})
\bm{\theta}_j(\mathbf{s})\,\mathrm{d}\mathbf{s}$. -/
theorem inner_channelGainVec_eq_setIntegral (μ : Measure (EuclideanSpace ℝ (Fin 3)))
    (S_T : Set (EuclideanSpace ℝ (Fin 3)))
    (G_k : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℂ)
    (θ_j : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3))
    (ψ_k : EuclideanSpace ℂ (Fin 3))
    (hf : IntegrableOn (fun s ↦ matVecMul (G_k s) (θ_j s)) S_T μ) :
    ⟪ψ_k, channelGainVec μ S_T G_k θ_j⟫_ℂ =
      ∫ s in S_T, ⟪ψ_k, matVecMul (G_k s) (θ_j s)⟫_ℂ ∂μ := by
  rw [channelGainVec_def]
  exact ((innerSL ℂ ψ_k).integral_comp_comm hf).symm

/-- The mean-square error $E_k$ is always nonnegative. -/
theorem userMSE_nonneg {K : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin 3)))
    (S_T : Set (EuclideanSpace ℝ (Fin 3)))
    (G : Fin K → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℂ)
    (θ : Fin K → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3))
    (σ : ℝ) (ψ : Fin K → EuclideanSpace ℂ (Fin 3)) (k : Fin K) :
    0 ≤ userMSE μ S_T G θ σ ψ k := by
  unfold userMSE
  have h1 : 0 ≤ ‖(1 : ℂ) - ⟪ψ k, channelGainVec μ S_T (G k) (θ k)⟫_ℂ‖ ^ 2 := sq_nonneg _
  have h2 : 0 ≤ ∑ j ∈ Finset.univ.erase k, ‖⟪ψ k, channelGainVec μ S_T (G k) (θ j)⟫_ℂ‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h3 : 0 ≤ σ ^ 2 * ‖ψ k‖ ^ 2 := mul_nonneg (sq_nonneg σ) (sq_nonneg _)
  linarith

/-- For nonzero noise standard deviation $\sigma \neq 0$, the mean-square error $E_k$ is strictly
positive for every combiner $\bm{\psi}_k \in \mathbb{C}^3$. -/
theorem userMSE_pos {K : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin 3)))
    (S_T : Set (EuclideanSpace ℝ (Fin 3)))
    (G : Fin K → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℂ)
    (θ : Fin K → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3))
    {σ : ℝ} (hσ : σ ≠ 0) (ψ : Fin K → EuclideanSpace ℂ (Fin 3)) (k : Fin K) :
    0 < userMSE μ S_T G θ σ ψ k := by
  unfold userMSE
  have h2 : 0 ≤ ∑ j ∈ Finset.univ.erase k, ‖⟪ψ k, channelGainVec μ S_T (G k) (θ j)⟫_ℂ‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  by_cases hψ : ψ k = 0
  · have h1 : ‖(1 : ℂ) - ⟪ψ k, channelGainVec μ S_T (G k) (θ k)⟫_ℂ‖ ^ 2 = 1 := by
      simp [hψ]
    have h3 : 0 ≤ σ ^ 2 * ‖ψ k‖ ^ 2 := mul_nonneg (sq_nonneg σ) (sq_nonneg _)
    linarith
  · have h1 : 0 ≤ ‖(1 : ℂ) - ⟪ψ k, channelGainVec μ S_T (G k) (θ k)⟫_ℂ‖ ^ 2 := sq_nonneg _
    have h3 : 0 < σ ^ 2 * ‖ψ k‖ ^ 2 :=
      mul_pos (sq_pos_of_ne_zero hσ) (sq_pos_of_pos (norm_pos_iff.mpr hψ))
    linarith

/-- WMMSE reformulated objective function
$R_{\mathrm{sum}}' = \sum_{k=1}^K \log_2 \rho_k - \frac{1}{\ln 2}\sum_{k=1}^K \rho_k E_k +
\frac{K}{\ln 2}$ for problem $\mathcal{P}_1$. -/
@[nolint defsWithUnderscore]
noncomputable def wmmseObjective {K : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin 3)))
    (S_T : Set (EuclideanSpace ℝ (Fin 3)))
    (G : Fin K → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℂ)
    (θ : Fin K → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3))
    (σ : ℝ) (ρ : Fin K → ℝ) (ψ : Fin K → EuclideanSpace ℂ (Fin 3)) : ℝ :=
  (∑ k : Fin K, Real.logb 2 (ρ k)) -
    (1 / Real.log 2) * (∑ k : Fin K, ρ k * userMSE μ S_T G θ σ ψ k) +
    (K : ℝ) / Real.log 2

theorem wmmseObjective_def {K : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin 3)))
    (S_T : Set (EuclideanSpace ℝ (Fin 3)))
    (G : Fin K → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℂ)
    (θ : Fin K → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3))
    (σ : ℝ) (ρ : Fin K → ℝ) (ψ : Fin K → EuclideanSpace ℂ (Fin 3)) :
    wmmseObjective μ S_T G θ σ ρ ψ =
      (∑ k : Fin K, Real.logb 2 (ρ k)) -
        (1 / Real.log 2) * (∑ k : Fin K, ρ k * userMSE μ S_T G θ σ ψ k) +
        (K : ℝ) / Real.log 2 := by
  rfl

/-- Per-user additive decomposition of `wmmseObjective`. -/
theorem wmmseObjective_eq_sum {K : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin 3)))
    (S_T : Set (EuclideanSpace ℝ (Fin 3)))
    (G : Fin K → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℂ)
    (θ : Fin K → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3))
    (σ : ℝ) (ρ : Fin K → ℝ) (ψ : Fin K → EuclideanSpace ℂ (Fin 3)) :
    wmmseObjective μ S_T G θ σ ρ ψ =
      ∑ k : Fin K,
        (Real.logb 2 (ρ k) - (ρ k * userMSE μ S_T G θ σ ψ k - 1) / Real.log 2) := by
  unfold wmmseObjective
  have hK : (K : ℝ) = ∑ _k : Fin K, (1 : ℝ) := by
    simp
  rw [hK, Finset.mul_sum, Finset.sum_div]
  simp only [sub_div, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-! ### Section III-B.1: Step 1 — Optimizing $\bm{\rho}$ with Fixed $\bm{\psi}$ and $\bm{\theta}$ -/

/-- Optimal WMMSE weight $\rho_k^{\mathrm{opt}} = E_k^{-1}$ for receiver $k$ with fixed combiners
$\bm{\psi}$ and patterns $\bm{\theta}$. -/
@[nolint defsWithUnderscore]
noncomputable def optWeight {K : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin 3)))
    (S_T : Set (EuclideanSpace ℝ (Fin 3)))
    (G : Fin K → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℂ)
    (θ : Fin K → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3))
    (σ : ℝ) (ψ : Fin K → EuclideanSpace ℂ (Fin 3)) (k : Fin K) : ℝ :=
  (userMSE μ S_T G θ σ ψ k)⁻¹

theorem optWeight_def {K : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin 3)))
    (S_T : Set (EuclideanSpace ℝ (Fin 3)))
    (G : Fin K → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℂ)
    (θ : Fin K → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3))
    (σ : ℝ) (ψ : Fin K → EuclideanSpace ℂ (Fin 3)) (k : Fin K) :
    optWeight μ S_T G θ σ ψ k = (userMSE μ S_T G θ σ ψ k)⁻¹ := by
  rfl

/-- For $\sigma \neq 0$, the optimal weight $\rho_k^{\mathrm{opt}} = E_k^{-1}$ is strictly
positive. -/
theorem optWeight_pos {K : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin 3)))
    (S_T : Set (EuclideanSpace ℝ (Fin 3)))
    (G : Fin K → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℂ)
    (θ : Fin K → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3))
    {σ : ℝ} (hσ : σ ≠ 0) (ψ : Fin K → EuclideanSpace ℂ (Fin 3)) (k : Fin K) :
    0 < optWeight μ S_T G θ σ ψ k :=
  inv_pos.mpr (userMSE_pos μ S_T G θ hσ ψ k)

/-- For $\sigma \neq 0$, $\rho_k^{\mathrm{opt}} E_k = 1$. -/
theorem optWeight_mul_userMSE {K : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin 3)))
    (S_T : Set (EuclideanSpace ℝ (Fin 3)))
    (G : Fin K → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℂ)
    (θ : Fin K → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3))
    {σ : ℝ} (hσ : σ ≠ 0) (ψ : Fin K → EuclideanSpace ℂ (Fin 3)) (k : Fin K) :
    optWeight μ S_T G θ σ ψ k * userMSE μ S_T G θ σ ψ k = 1 :=
  inv_mul_cancel₀ (ne_of_gt (userMSE_pos μ S_T G θ hσ ψ k))

/-- Derivative of the single-user WMMSE weight objective
$\rho \mapsto \log_2 \rho - (\rho E - 1) / \ln 2$ at $\rho > 0$. -/
theorem hasDerivAt_wmmseTerm (E : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun x : ℝ ↦ Real.logb 2 x - (x * E - 1) / Real.log 2)
      ((r⁻¹ - E) / Real.log 2) r := by
  have h1 : HasDerivAt (fun x : ℝ ↦ Real.logb 2 x) (r⁻¹ / Real.log 2) r := by
    unfold Real.logb
    exact (Real.hasDerivAt_log hr.ne').div_const (Real.log 2)
  have h2 : HasDerivAt (fun x : ℝ ↦ (x * E - 1) / Real.log 2) (E / Real.log 2) r := by
    have hlin : HasDerivAt (fun x : ℝ ↦ x * E - 1) E r := by
      simpa using ((hasDerivAt_id r).mul_const E).sub_const 1
    exact hlin.div_const (Real.log 2)
  rw [sub_div]
  exact h1.sub h2

/-- First-order stationarity characterization for the single-user WMMSE weight update: for
$E > 0$ and $\rho > 0$, the derivative $(\rho^{-1} - E) / \ln 2$ vanishes if and only if
$\rho = E^{-1}$. -/
theorem hasDerivAt_wmmseTerm_eq_zero (E r : ℝ) (_hE : 0 < E) (_hr : 0 < r) :
    (r⁻¹ - E) / Real.log 2 = 0 ↔ r = E⁻¹ := by
  have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  rw [div_eq_zero_iff, or_iff_left hlog2, sub_eq_zero, inv_eq_iff_eq_inv]

private theorem wmmseTerm_le_neg_logb {E r : ℝ} (hE : 0 < E) (hr : 0 < r) :
    Real.logb 2 r - (r * E - 1) / Real.log 2 ≤ -Real.logb 2 E := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hrE : 0 < r * E := mul_pos hr hE
  have hexp : Real.log (r * E) + 1 ≤ r * E := by
    have h := Real.add_one_le_exp (Real.log (r * E))
    rwa [Real.exp_log hrE] at h
  have hlog_mul : Real.log (r * E) = Real.log r + Real.log E :=
    Real.log_mul (ne_of_gt hr) (ne_of_gt hE)
  have hnum : Real.log r - (r * E - 1) ≤ -Real.log E := by
    linarith
  unfold Real.logb
  rw [← sub_div, ← neg_div]
  exact div_le_div_of_nonneg_right hnum (le_of_lt hlog2)

private theorem wmmseTerm_eq_neg_logb_iff {E r : ℝ} (hE : 0 < E) (hr : 0 < r) :
    Real.logb 2 r - (r * E - 1) / Real.log 2 = -Real.logb 2 E ↔ r = E⁻¹ := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_ne : Real.log 2 ≠ 0 := ne_of_gt hlog2
  have hrE : 0 < r * E := mul_pos hr hE
  have hlog_mul : Real.log (r * E) = Real.log r + Real.log E :=
    Real.log_mul (ne_of_gt hr) (ne_of_gt hE)
  constructor
  · intro heq
    unfold Real.logb at heq
    rw [← sub_div, ← neg_div, div_left_inj₀ hlog2_ne] at heq
    have hlog_eq : Real.log (r * E) + 1 = r * E := by linarith
    have hlog_zero : Real.log (r * E) = 0 := by
      by_contra hne
      have hlt := Real.add_one_lt_exp hne
      rw [Real.exp_log hrE] at hlt
      linarith
    have hrE_one : r * E = 1 := by
      have h := congrArg Real.exp hlog_zero
      rwa [Real.exp_log hrE, Real.exp_zero] at h
    exact eq_inv_of_mul_eq_one_left hrE_one
  · rintro rfl
    unfold Real.logb
    rw [Real.log_inv, inv_mul_cancel₀ (ne_of_gt hE), sub_self, zero_div, sub_zero, neg_div]

/-- Substituting the optimal weights $\rho_k^{\mathrm{opt}} = E_k^{-1}$ into $R_{\mathrm{sum}}'$
yields $-\sum_{k=1}^K \log_2 E_k$. -/
theorem wmmseObjective_optWeight_eq {K : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin 3)))
    (S_T : Set (EuclideanSpace ℝ (Fin 3)))
    (G : Fin K → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℂ)
    (θ : Fin K → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3))
    {σ : ℝ} (hσ : σ ≠ 0) (ψ : Fin K → EuclideanSpace ℂ (Fin 3)) :
    wmmseObjective μ S_T G θ σ (optWeight μ S_T G θ σ ψ) ψ =
      -∑ k : Fin K, Real.logb 2 (userMSE μ S_T G θ σ ψ k) := by
  rw [wmmseObjective_eq_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [optWeight_mul_userMSE μ S_T G θ hσ ψ k, sub_self, zero_div, sub_zero, optWeight,
    Real.logb_inv]

/-- Global optimality of $\rho_k^{\mathrm{opt}} = E_k^{-1}$: for any positive weight vector
$\bm{\rho} \in \mathbb{R}_{+}^K$,
$R_{\mathrm{sum}}'(\bm{\rho}, \bm{\psi}, \bm{\theta}) \le
R_{\mathrm{sum}}'(\bm{\rho}^{\mathrm{opt}}, \bm{\psi}, \bm{\theta})$. -/
theorem wmmseObjective_le_optWeight {K : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin 3)))
    (S_T : Set (EuclideanSpace ℝ (Fin 3)))
    (G : Fin K → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℂ)
    (θ : Fin K → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3))
    {σ : ℝ} (hσ : σ ≠ 0) (ρ : Fin K → ℝ) (hρ : ∀ k, 0 < ρ k)
    (ψ : Fin K → EuclideanSpace ℂ (Fin 3)) :
    wmmseObjective μ S_T G θ σ ρ ψ ≤
      wmmseObjective μ S_T G θ σ (optWeight μ S_T G θ σ ψ) ψ := by
  rw [wmmseObjective_eq_sum, wmmseObjective_optWeight_eq μ S_T G θ hσ ψ,
    ← Finset.sum_neg_distrib]
  exact Finset.sum_le_sum fun k _ ↦
    wmmseTerm_le_neg_logb (userMSE_pos μ S_T G θ hσ ψ k) (hρ k)

/-- Strict uniqueness of the optimal weight vector $\bm{\rho}^{\mathrm{opt}}$: for
$\bm{\rho} \in \mathbb{R}_{+}^K$, equality holds in `wmmseObjective_le_optWeight` if and only if
$\bm{\rho} = \bm{\rho}^{\mathrm{opt}}$. -/
theorem wmmseObjective_eq_optWeight_iff {K : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin 3)))
    (S_T : Set (EuclideanSpace ℝ (Fin 3)))
    (G : Fin K → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℂ)
    (θ : Fin K → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3))
    {σ : ℝ} (hσ : σ ≠ 0) (ρ : Fin K → ℝ) (hρ : ∀ k, 0 < ρ k)
    (ψ : Fin K → EuclideanSpace ℂ (Fin 3)) :
    wmmseObjective μ S_T G θ σ ρ ψ =
      wmmseObjective μ S_T G θ σ (optWeight μ S_T G θ σ ψ) ψ ↔
      ρ = optWeight μ S_T G θ σ ψ := by
  constructor
  · intro heq
    rw [wmmseObjective_eq_sum, wmmseObjective_optWeight_eq μ S_T G θ hσ ψ,
      ← Finset.sum_neg_distrib] at heq
    have hterm := (Finset.sum_eq_sum_iff_of_le fun k _ ↦
      wmmseTerm_le_neg_logb (userMSE_pos μ S_T G θ hσ ψ k) (hρ k)).mp heq
    funext k
    exact (wmmseTerm_eq_neg_logb_iff (userMSE_pos μ S_T G θ hσ ψ k) (hρ k)).mp
      (hterm k (Finset.mem_univ k))
  · rintro rfl
    rfl

/-! ### Section III-B.2: Step 2 — Optimizing $\bm{\psi}$ with Fixed $\bm{\rho}$ and $\bm{\theta}$ -/

/-- Total received signal-plus-interference-plus-noise covariance matrix
$\sum_{j=1}^K \mathbf{g}_{k,j}\mathbf{g}_{k,j}^{\mathrm{H}} + \sigma^2 \mathbf{I}_3 \in
\mathbb{C}^{3 \times 3}$ at receiver $k$. -/
@[nolint defsWithUnderscore]
noncomputable def totalCovMatrix {K : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin 3)))
    (S_T : Set (EuclideanSpace ℝ (Fin 3)))
    (G : Fin K → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℂ)
    (θ : Fin K → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3))
    (σ : ℝ) (k : Fin K) : Matrix (Fin 3) (Fin 3) ℂ :=
  (∑ j : Fin K,
    outerProd (channelGainVec μ S_T (G k) (θ j)) (channelGainVec μ S_T (G k) (θ j))) +
    ((σ : ℂ) ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℂ)

theorem totalCovMatrix_def {K : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin 3)))
    (S_T : Set (EuclideanSpace ℝ (Fin 3)))
    (G : Fin K → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℂ)
    (θ : Fin K → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3))
    (σ : ℝ) (k : Fin K) :
    totalCovMatrix μ S_T G θ σ k =
      (∑ j : Fin K,
        outerProd (channelGainVec μ S_T (G k) (θ j)) (channelGainVec μ S_T (G k) (θ j))) +
        ((σ : ℂ) ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
  rfl

/-- Decomposition of the total received covariance matrix into the interference-plus-noise
covariance matrix $\mathbf{J}_k$ and the desired signal outer product
$\bm{\alpha}_k\bm{\alpha}_k^{\mathrm{H}}$. -/
theorem totalCovMatrix_eq_interferenceNoiseCov_add {K : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin 3))) (S_T : Set (EuclideanSpace ℝ (Fin 3)))
    (G : Fin K → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℂ)
    (θ : Fin K → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3))
    (σ : ℝ) (k : Fin K) :
    totalCovMatrix μ S_T G θ σ k =
      interferenceNoiseCov μ S_T G θ σ k +
        outerProd (alphaVec μ S_T G θ k) (alphaVec μ S_T G θ k) := by
  rw [totalCovMatrix_def, interferenceNoiseCov_def, alphaVec_def,
    ← Finset.add_sum_erase Finset.univ
      (fun j ↦ outerProd (channelGainVec μ S_T (G k) (θ j)) (channelGainVec μ S_T (G k) (θ j)))
      (Finset.mem_univ k)]
  abel

/-- The total received covariance matrix is positive semidefinite for all
$\sigma \in \mathbb{R}$. -/
theorem posSemidef_totalCovMatrix {K : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin 3)))
    (S_T : Set (EuclideanSpace ℝ (Fin 3)))
    (G : Fin K → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℂ)
    (θ : Fin K → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3))
    (σ : ℝ) (k : Fin K) :
    (totalCovMatrix μ S_T G θ σ k).PosSemidef := by
  rw [totalCovMatrix_eq_interferenceNoiseCov_add]
  exact (posSemidef_interferenceNoiseCov μ S_T G θ σ k).add
    (posSemidef_outerProd_self (alphaVec μ S_T G θ k))

/-- The total received covariance matrix is Hermitian for all $\sigma \in \mathbb{R}$. -/
theorem isHermitian_totalCovMatrix {K : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin 3)))
    (S_T : Set (EuclideanSpace ℝ (Fin 3)))
    (G : Fin K → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℂ)
    (θ : Fin K → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3))
    (σ : ℝ) (k : Fin K) :
    (totalCovMatrix μ S_T G θ σ k).IsHermitian :=
  (posSemidef_totalCovMatrix μ S_T G θ σ k).isHermitian

/-- For nonzero noise standard deviation $\sigma \neq 0$, the total received covariance matrix is
strictly positive definite. -/
theorem posDef_totalCovMatrix {K : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin 3)))
    (S_T : Set (EuclideanSpace ℝ (Fin 3)))
    (G : Fin K → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℂ)
    (θ : Fin K → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3))
    {σ : ℝ} (hσ : σ ≠ 0) (k : Fin K) :
    (totalCovMatrix μ S_T G θ σ k).PosDef := by
  rw [totalCovMatrix_eq_interferenceNoiseCov_add]
  exact (posDef_interferenceNoiseCov μ S_T G θ hσ k).add_posSemidef
    (posSemidef_outerProd_self (alphaVec μ S_T G θ k))

/-- For $\sigma \neq 0$, the total received covariance matrix is invertible (`IsUnit`). -/
theorem isUnit_totalCovMatrix {K : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin 3)))
    (S_T : Set (EuclideanSpace ℝ (Fin 3)))
    (G : Fin K → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℂ)
    (θ : Fin K → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3))
    {σ : ℝ} (hσ : σ ≠ 0) (k : Fin K) :
    IsUnit (totalCovMatrix μ S_T G θ σ k) :=
  (posDef_totalCovMatrix μ S_T G θ hσ k).isUnit

/-- For $\sigma \neq 0$, the determinant of the total received covariance matrix is a unit. -/
theorem isUnit_det_totalCovMatrix {K : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin 3)))
    (S_T : Set (EuclideanSpace ℝ (Fin 3)))
    (G : Fin K → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℂ)
    (θ : Fin K → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3))
    {σ : ℝ} (hσ : σ ≠ 0) (k : Fin K) :
    IsUnit (totalCovMatrix μ S_T G θ σ k).det :=
  (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_totalCovMatrix μ S_T G θ hσ k)

/-- For $\sigma \neq 0$, the inverse total received covariance matrix is strictly positive
definite. -/
theorem posDef_inv_totalCovMatrix {K : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin 3)))
    (S_T : Set (EuclideanSpace ℝ (Fin 3)))
    (G : Fin K → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℂ)
    (θ : Fin K → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3))
    {σ : ℝ} (hσ : σ ≠ 0) (k : Fin K) :
    (totalCovMatrix μ S_T G θ σ k)⁻¹.PosDef :=
  (posDef_totalCovMatrix μ S_T G θ hσ k).inv

/-- The inverse total received covariance matrix is Hermitian for all $\sigma \in \mathbb{R}$. -/
theorem isHermitian_inv_totalCovMatrix {K : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin 3)))
    (S_T : Set (EuclideanSpace ℝ (Fin 3)))
    (G : Fin K → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℂ)
    (θ : Fin K → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3))
    (σ : ℝ) (k : Fin K) :
    (totalCovMatrix μ S_T G θ σ k)⁻¹.IsHermitian :=
  (isHermitian_totalCovMatrix μ S_T G θ σ k).inv

/-- Weighted total covariance matrix
$\mathbf{A}_k = \rho_k \sum_{j=1}^K \mathbf{g}_{k,j}\mathbf{g}_{k,j}^{\mathrm{H}} +
\rho_k \sigma^2 \mathbf{I}_3$ at receiver $k$. -/
@[nolint defsWithUnderscore]
noncomputable def combinerMatrix {K : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin 3)))
    (S_T : Set (EuclideanSpace ℝ (Fin 3)))
    (G : Fin K → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℂ)
    (θ : Fin K → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3))
    (σ : ℝ) (ρ : Fin K → ℝ) (k : Fin K) : Matrix (Fin 3) (Fin 3) ℂ :=
  (ρ k : ℂ) • totalCovMatrix μ S_T G θ σ k

theorem combinerMatrix_def {K : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin 3)))
    (S_T : Set (EuclideanSpace ℝ (Fin 3)))
    (G : Fin K → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℂ)
    (θ : Fin K → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3))
    (σ : ℝ) (ρ : Fin K → ℝ) (k : Fin K) :
    combinerMatrix μ S_T G θ σ ρ k = (ρ k : ℂ) • totalCovMatrix μ S_T G θ σ k := by
  rfl

/-- Weighted desired effective channel vector
$\rho_k \int_{\mathcal{S}_{\mathrm{T}}} \mathbf{G}_k(\mathbf{s})\bm{\theta}_k(\mathbf{s})
\,\mathrm{d}\mathbf{s}$ at receiver $k$. -/
@[nolint defsWithUnderscore]
noncomputable def weightedAlphaVec {K : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin 3)))
    (S_T : Set (EuclideanSpace ℝ (Fin 3)))
    (G : Fin K → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℂ)
    (θ : Fin K → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3))
    (ρ : Fin K → ℝ) (k : Fin K) : EuclideanSpace ℂ (Fin 3) :=
  (ρ k : ℂ) • alphaVec μ S_T G θ k

theorem weightedAlphaVec_def {K : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin 3)))
    (S_T : Set (EuclideanSpace ℝ (Fin 3)))
    (G : Fin K → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℂ)
    (θ : Fin K → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3))
    (ρ : Fin K → ℝ) (k : Fin K) :
    weightedAlphaVec μ S_T G θ ρ k = (ρ k : ℂ) • alphaVec μ S_T G θ k := by
  rfl

/-- Optimal WMMSE combiner $\bm{\psi}_k^{\mathrm{opt}} = \mathbf{A}_k^{-1}\bm{\alpha}_k$ at
receiver $k$. -/
@[nolint defsWithUnderscore]
noncomputable def optCombiner {K : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin 3)))
    (S_T : Set (EuclideanSpace ℝ (Fin 3)))
    (G : Fin K → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℂ)
    (θ : Fin K → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3))
    (σ : ℝ) (ρ : Fin K → ℝ) (k : Fin K) : EuclideanSpace ℂ (Fin 3) :=
  matVecMul (combinerMatrix μ S_T G θ σ ρ k)⁻¹ (weightedAlphaVec μ S_T G θ ρ k)

theorem optCombiner_def {K : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin 3)))
    (S_T : Set (EuclideanSpace ℝ (Fin 3)))
    (G : Fin K → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℂ)
    (θ : Fin K → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3))
    (σ : ℝ) (ρ : Fin K → ℝ) (k : Fin K) :
    optCombiner μ S_T G θ σ ρ k =
      matVecMul (combinerMatrix μ S_T G θ σ ρ k)⁻¹ (weightedAlphaVec μ S_T G θ ρ k) := by
  rfl

/-- Weight-independent linear MMSE combiner
$(\sum_{j=1}^K \mathbf{g}_{k,j}\mathbf{g}_{k,j}^{\mathrm{H}} + \sigma^2 \mathbf{I}_3)^{-1}
\mathbf{g}_{k,k}$ at receiver $k$. -/
@[nolint defsWithUnderscore]
noncomputable def mmseCombiner {K : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin 3)))
    (S_T : Set (EuclideanSpace ℝ (Fin 3)))
    (G : Fin K → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℂ)
    (θ : Fin K → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3))
    (σ : ℝ) (k : Fin K) : EuclideanSpace ℂ (Fin 3) :=
  matVecMul (totalCovMatrix μ S_T G θ σ k)⁻¹ (alphaVec μ S_T G θ k)

theorem mmseCombiner_def {K : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin 3)))
    (S_T : Set (EuclideanSpace ℝ (Fin 3)))
    (G : Fin K → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℂ)
    (θ : Fin K → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3))
    (σ : ℝ) (k : Fin K) :
    mmseCombiner μ S_T G θ σ k =
      matVecMul (totalCovMatrix μ S_T G θ σ k)⁻¹ (alphaVec μ S_T G θ k) := by
  rfl

private theorem inv_smul_matrix (c : ℂ) (M : Matrix (Fin 3) (Fin 3) ℂ) :
    (c • M)⁻¹ = c⁻¹ • M⁻¹ := by
  by_cases hc : c = 0
  · subst hc
    simp
  · by_cases hM : IsUnit M.det
    · refine Matrix.inv_eq_left_inv ?_
      rw [smul_mul_smul_comm, inv_mul_cancel₀ hc, Matrix.nonsing_inv_mul M hM, one_smul]
    · have hcM : ¬IsUnit (c • M).det := by
        rw [Matrix.det_smul, Fintype.card_fin]
        intro h
        exact hM (isUnit_of_mul_isUnit_right h)
      rw [Matrix.nonsing_inv_apply_not_isUnit _ hcM,
        Matrix.nonsing_inv_apply_not_isUnit _ hM, smul_zero]

/-- For any nonzero weight $\rho_k \neq 0$, the scalar factor $\rho_k$ cancels between
$\mathbf{A}_k^{-1}$ and the weighted channel vector, so $\bm{\psi}_k^{\mathrm{opt}}$ equals the
weight-independent MMSE combiner. -/
theorem optCombiner_eq_mmseCombiner {K : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin 3)))
    (S_T : Set (EuclideanSpace ℝ (Fin 3)))
    (G : Fin K → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℂ)
    (θ : Fin K → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3))
    (σ : ℝ) (ρ : Fin K → ℝ) {k : Fin K} (hρ : ρ k ≠ 0) :
    optCombiner μ S_T G θ σ ρ k = mmseCombiner μ S_T G θ σ k := by
  have hρc : (ρ k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ
  unfold optCombiner combinerMatrix weightedAlphaVec mmseCombiner
  rw [inv_smul_matrix, matVecMul_smul_left, matVecMul_smul, smul_smul,
    inv_mul_cancel₀ hρc, one_smul]

private theorem norm_one_sub_sq (z : ℂ) :
    ‖(1 : ℂ) - z‖ ^ 2 = 1 - 2 * z.re + ‖z‖ ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.one_re, Complex.sub_im,
    Complex.one_im, zero_sub]
  ring

private theorem matVecMul_sum {ι : Type*} (s : Finset ι) (f : ι → Matrix (Fin 3) (Fin 3) ℂ)
    (v : EuclideanSpace ℂ (Fin 3)) :
    matVecMul (∑ j ∈ s, f j) v = ∑ j ∈ s, matVecMul (f j) v := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simp
  · intro j t hj ht
    rw [Finset.sum_insert hj, Finset.sum_insert hj, matVecMul_add_left, ht]

private theorem re_inner_totalCovMatrix_self {K : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin 3)))
    (S_T : Set (EuclideanSpace ℝ (Fin 3)))
    (G : Fin K → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℂ)
    (θ : Fin K → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3))
    (σ : ℝ) (k : Fin K) (v : EuclideanSpace ℂ (Fin 3)) :
    (⟪v, matVecMul (totalCovMatrix μ S_T G θ σ k) v⟫_ℂ).re =
      (∑ j : Fin K, ‖⟪v, channelGainVec μ S_T (G k) (θ j)⟫_ℂ‖ ^ 2) + σ ^ 2 * ‖v‖ ^ 2 := by
  unfold totalCovMatrix
  rw [matVecMul_add_left, inner_add_right, Complex.add_re]
  congr 1
  · rw [matVecMul_sum, inner_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [inner_matVecMul_outerProd_self]
    norm_cast
  · rw [matVecMul_smul_left, matVecMul_one, inner_smul_right, inner_self_eq_norm_sq_to_K]
    have hcast : ((σ : ℂ) ^ 2) * (‖v‖ : ℂ) ^ 2 = ((σ ^ 2 * ‖v‖ ^ 2 : ℝ) : ℂ) := by
      push_cast
      ring
    exact (congrArg Complex.re hcast).trans (Complex.ofReal_re _)

/-- Quadratic form representation of the mean-square error $E_k$ in terms of the total received
covariance matrix and desired channel vector $\bm{\alpha}_k$. -/
theorem userMSE_eq_quadratic {K : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin 3)))
    (S_T : Set (EuclideanSpace ℝ (Fin 3)))
    (G : Fin K → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℂ)
    (θ : Fin K → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3))
    (σ : ℝ) (ψ : Fin K → EuclideanSpace ℂ (Fin 3)) (k : Fin K) :
    userMSE μ S_T G θ σ ψ k =
      1 - 2 * (⟪ψ k, alphaVec μ S_T G θ k⟫_ℂ).re +
        (⟪ψ k, matVecMul (totalCovMatrix μ S_T G θ σ k) (ψ k)⟫_ℂ).re := by
  rw [userMSE_def, alphaVec_def, norm_one_sub_sq, re_inner_totalCovMatrix_self]
  have hsum := Finset.add_sum_erase Finset.univ
    (fun j ↦ ‖⟪ψ k, channelGainVec μ S_T (G k) (θ j)⟫_ℂ‖ ^ 2) (Finset.mem_univ k)
  linarith

/-- For $\sigma \neq 0$, multiplying the MMSE combiner by the total received covariance matrix
recovers $\bm{\alpha}_k$. -/
theorem matVecMul_totalCovMatrix_mmseCombiner {K : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin 3)))
    (S_T : Set (EuclideanSpace ℝ (Fin 3)))
    (G : Fin K → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℂ)
    (θ : Fin K → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3))
    {σ : ℝ} (hσ : σ ≠ 0) (k : Fin K) :
    matVecMul (totalCovMatrix μ S_T G θ σ k) (mmseCombiner μ S_T G θ σ k) =
      alphaVec μ S_T G θ k := by
  unfold mmseCombiner
  rw [← matVecMul_mul,
    Matrix.mul_nonsing_inv _ (isUnit_det_totalCovMatrix μ S_T G θ hσ k), matVecMul_one]

private theorem re_inner_hermitian_symm {M : Matrix (Fin 3) (Fin 3) ℂ} (hM : M.IsHermitian)
    (u v : EuclideanSpace ℂ (Fin 3)) :
    (⟪u, matVecMul M v⟫_ℂ).re = (⟪v, matVecMul M u⟫_ℂ).re := by
  rw [inner_matVecMul_right, hM.eq, ← inner_conj_symm, Complex.conj_re]

/-- Minimum mean-square error achieved by the MMSE combiner:
$E_k(\bm{\psi}^{\mathrm{mmse}}) = 1 - \mathrm{Re}\langle \bm{\alpha}_k,
(\sum_{j=1}^K \mathbf{g}_{k,j}\mathbf{g}_{k,j}^{\mathrm{H}} + \sigma^2 \mathbf{I}_3)^{-1}
\bm{\alpha}_k \rangle_{\mathbb{C}}$. -/
theorem userMSE_mmseCombiner_eq {K : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin 3)))
    (S_T : Set (EuclideanSpace ℝ (Fin 3)))
    (G : Fin K → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℂ)
    (θ : Fin K → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3))
    {σ : ℝ} (hσ : σ ≠ 0) (k : Fin K) :
    userMSE μ S_T G θ σ (mmseCombiner μ S_T G θ σ) k =
      1 - (⟪alphaVec μ S_T G θ k,
        matVecMul (totalCovMatrix μ S_T G θ σ k)⁻¹ (alphaVec μ S_T G θ k)⟫_ℂ).re := by
  rw [userMSE_eq_quadratic, matVecMul_totalCovMatrix_mmseCombiner μ S_T G θ hσ k]
  have hsymm :
      (⟪mmseCombiner μ S_T G θ σ k, alphaVec μ S_T G θ k⟫_ℂ).re =
        (⟪alphaVec μ S_T G θ k,
          matVecMul (totalCovMatrix μ S_T G θ σ k)⁻¹ (alphaVec μ S_T G θ k)⟫_ℂ).re := by
    rw [← inner_conj_symm, Complex.conj_re]
    rfl
  linarith

/-- Completing the square for receiver $k$'s mean-square error $E_k$ around the MMSE combiner. -/
theorem userMSE_eq_mmse_add_quad {K : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin 3)))
    (S_T : Set (EuclideanSpace ℝ (Fin 3)))
    (G : Fin K → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℂ)
    (θ : Fin K → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3))
    {σ : ℝ} (hσ : σ ≠ 0) (ψ : Fin K → EuclideanSpace ℂ (Fin 3)) (k : Fin K) :
    userMSE μ S_T G θ σ ψ k =
      userMSE μ S_T G θ σ (mmseCombiner μ S_T G θ σ) k +
        (⟪ψ k - mmseCombiner μ S_T G θ σ k,
          matVecMul (totalCovMatrix μ S_T G θ σ k) (ψ k - mmseCombiner μ S_T G θ σ k)⟫_ℂ).re := by
  let T := totalCovMatrix μ S_T G θ σ k
  let ψ₀ := mmseCombiner μ S_T G θ σ k
  have hT : T.IsHermitian := isHermitian_totalCovMatrix μ S_T G θ σ k
  have hTψ₀ : matVecMul T ψ₀ = alphaVec μ S_T G θ k :=
    matVecMul_totalCovMatrix_mmseCombiner μ S_T G θ hσ k
  have hexp :
      (⟪ψ k - ψ₀, matVecMul T (ψ k - ψ₀)⟫_ℂ).re =
        (⟪ψ k, matVecMul T (ψ k)⟫_ℂ).re - 2 * (⟪ψ k, alphaVec μ S_T G θ k⟫_ℂ).re +
          (⟪alphaVec μ S_T G θ k, ψ₀⟫_ℂ).re := by
    rw [matVecMul_sub, inner_sub_left, inner_sub_right, inner_sub_right]
    simp only [Complex.sub_re]
    have h1 : (⟪ψ k, matVecMul T ψ₀⟫_ℂ).re = (⟪ψ k, alphaVec μ S_T G θ k⟫_ℂ).re := by
      rw [hTψ₀]
    have h2 : (⟪ψ₀, matVecMul T (ψ k)⟫_ℂ).re = (⟪ψ k, alphaVec μ S_T G θ k⟫_ℂ).re := by
      rw [re_inner_hermitian_symm hT, hTψ₀]
    have h3 : (⟪ψ₀, matVecMul T ψ₀⟫_ℂ).re = (⟪alphaVec μ S_T G θ k, ψ₀⟫_ℂ).re := by
      rw [hTψ₀, ← inner_conj_symm, Complex.conj_re]
    linarith
  rw [userMSE_eq_quadratic, userMSE_mmseCombiner_eq μ S_T G θ hσ k]
  change 1 - 2 * (⟪ψ k, alphaVec μ S_T G θ k⟫_ℂ).re + (⟪ψ k, matVecMul T (ψ k)⟫_ℂ).re =
    1 - (⟪alphaVec μ S_T G θ k, ψ₀⟫_ℂ).re + (⟪ψ k - ψ₀, matVecMul T (ψ k - ψ₀)⟫_ℂ).re
  linarith

/-- Global optimality of the MMSE combiner for receiver $k$'s mean-square error $E_k$. -/
theorem userMSE_mmseCombiner_le {K : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin 3)))
    (S_T : Set (EuclideanSpace ℝ (Fin 3)))
    (G : Fin K → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℂ)
    (θ : Fin K → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3))
    {σ : ℝ} (hσ : σ ≠ 0) (ψ : Fin K → EuclideanSpace ℂ (Fin 3)) (k : Fin K) :
    userMSE μ S_T G θ σ (mmseCombiner μ S_T G θ σ) k ≤ userMSE μ S_T G θ σ ψ k := by
  rw [userMSE_eq_mmse_add_quad μ S_T G θ hσ ψ k]
  let d := ψ k - mmseCombiner μ S_T G θ σ k
  have hnonneg :
      0 ≤ (⟪d, matVecMul (totalCovMatrix μ S_T G θ σ k) d⟫_ℂ).re := by
    rw [inner_matVecMul_eq_dotProduct]
    exact (posSemidef_totalCovMatrix μ S_T G θ σ k).re_dotProduct_nonneg d.ofLp
  linarith

/-- Strict uniqueness of the MMSE combiner for receiver $k$'s mean-square error $E_k$. -/
theorem userMSE_eq_mmseCombiner_iff {K : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin 3)))
    (S_T : Set (EuclideanSpace ℝ (Fin 3)))
    (G : Fin K → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℂ)
    (θ : Fin K → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3))
    {σ : ℝ} (hσ : σ ≠ 0) (ψ : Fin K → EuclideanSpace ℂ (Fin 3)) (k : Fin K) :
    userMSE μ S_T G θ σ ψ k = userMSE μ S_T G θ σ (mmseCombiner μ S_T G θ σ) k ↔
      ψ k = mmseCombiner μ S_T G θ σ k := by
  constructor
  · intro heq
    rw [userMSE_eq_mmse_add_quad μ S_T G θ hσ ψ k] at heq
    let d := ψ k - mmseCombiner μ S_T G θ σ k
    have hquad : (⟪d, matVecMul (totalCovMatrix μ S_T G θ σ k) d⟫_ℂ).re = 0 := by
      linarith
    by_contra hne
    have hsub : d.ofLp ≠ 0 := by
      intro h0
      apply hne
      exact sub_eq_zero.mp (WithLp.ofLp_injective 2 h0)
    have hpos : 0 < (⟪d, matVecMul (totalCovMatrix μ S_T G θ σ k) d⟫_ℂ).re := by
      rw [inner_matVecMul_eq_dotProduct]
      exact (posDef_totalCovMatrix μ S_T G θ hσ k).re_dotProduct_pos hsub
    linarith
  · intro hψ
    rw [userMSE_eq_mmse_add_quad μ S_T G θ hσ ψ k, hψ, sub_self, matVecMul_zero,
      inner_zero_right, Complex.zero_re, add_zero]

/-- Global optimality of $\bm{\psi}_k^{\mathrm{opt}} = \mathbf{A}_k^{-1}\bm{\alpha}_k$ for the WMMSE
objective $R_{\mathrm{sum}}'$ with fixed positive weights $\bm{\rho} \in \mathbb{R}_{+}^K$ and
patterns $\bm{\theta}$. -/
theorem wmmseObjective_le_optCombiner {K : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin 3)))
    (S_T : Set (EuclideanSpace ℝ (Fin 3)))
    (G : Fin K → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℂ)
    (θ : Fin K → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3))
    {σ : ℝ} (hσ : σ ≠ 0) (ρ : Fin K → ℝ) (hρ : ∀ k, 0 < ρ k)
    (ψ : Fin K → EuclideanSpace ℂ (Fin 3)) :
    wmmseObjective μ S_T G θ σ ρ ψ ≤
      wmmseObjective μ S_T G θ σ ρ (optCombiner μ S_T G θ σ ρ) := by
  have hopt : optCombiner μ S_T G θ σ ρ = mmseCombiner μ S_T G θ σ := by
    funext k
    exact optCombiner_eq_mmseCombiner μ S_T G θ σ ρ (ne_of_gt (hρ k))
  rw [hopt]
  unfold wmmseObjective
  have hlog2 : 0 ≤ 1 / Real.log 2 := div_nonneg zero_le_one (le_of_lt (Real.log_pos (by norm_num)))
  have hsum :
      ∑ k : Fin K, ρ k * userMSE μ S_T G θ σ (mmseCombiner μ S_T G θ σ) k ≤
        ∑ k : Fin K, ρ k * userMSE μ S_T G θ σ ψ k :=
    Finset.sum_le_sum fun k _ ↦
      mul_le_mul_of_nonneg_left (userMSE_mmseCombiner_le μ S_T G θ hσ ψ k) (le_of_lt (hρ k))
  have hmul := mul_le_mul_of_nonneg_left hsum hlog2
  linarith

/-- Strict uniqueness of the optimal combiner $\bm{\psi}^{\mathrm{opt}}$ for $R_{\mathrm{sum}}'$
with fixed positive weights $\bm{\rho} \in \mathbb{R}_{+}^K$. -/
theorem wmmseObjective_eq_optCombiner_iff {K : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin 3)))
    (S_T : Set (EuclideanSpace ℝ (Fin 3)))
    (G : Fin K → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℂ)
    (θ : Fin K → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3))
    {σ : ℝ} (hσ : σ ≠ 0) (ρ : Fin K → ℝ) (hρ : ∀ k, 0 < ρ k)
    (ψ : Fin K → EuclideanSpace ℂ (Fin 3)) :
    wmmseObjective μ S_T G θ σ ρ ψ =
      wmmseObjective μ S_T G θ σ ρ (optCombiner μ S_T G θ σ ρ) ↔
      ψ = optCombiner μ S_T G θ σ ρ := by
  have hopt : optCombiner μ S_T G θ σ ρ = mmseCombiner μ S_T G θ σ := by
    funext k
    exact optCombiner_eq_mmseCombiner μ S_T G θ σ ρ (ne_of_gt (hρ k))
  rw [hopt]
  constructor
  · intro heq
    unfold wmmseObjective at heq
    have hlog2 : 1 / Real.log 2 ≠ 0 :=
      one_div_ne_zero (ne_of_gt (Real.log_pos (by norm_num)))
    have hsum_eq :
        ∑ k : Fin K, ρ k * userMSE μ S_T G θ σ (mmseCombiner μ S_T G θ σ) k =
          ∑ k : Fin K, ρ k * userMSE μ S_T G θ σ ψ k := by
      apply mul_left_cancel₀ hlog2
      linarith
    have hterm := (Finset.sum_eq_sum_iff_of_le fun k _ ↦
      mul_le_mul_of_nonneg_left (userMSE_mmseCombiner_le μ S_T G θ hσ ψ k)
        (le_of_lt (hρ k))).mp hsum_eq
    funext k
    have hk := mul_left_cancel₀ (ne_of_gt (hρ k)) (hterm k (Finset.mem_univ k)).symm
    exact (userMSE_eq_mmseCombiner_iff μ S_T G θ hσ ψ k).mp hk
  · rintro rfl
    rfl

/-! ### Sherman–Morrison–Woodbury Identity and Equivalence of $\mathcal{P}_o$ and $\mathcal{P}_1$ -/

/-- Action of the total received covariance matrix
$\mathbf{J}_k + \bm{\alpha}_k\bm{\alpha}_k^{\mathrm{H}}$ on $\mathbf{J}_k^{-1}\bm{\alpha}_k$:
$(\mathbf{J}_k + \bm{\alpha}_k\bm{\alpha}_k^{\mathrm{H}})\mathbf{J}_k^{-1}\bm{\alpha}_k =
(1 + \mathrm{SINR}_k)\bm{\alpha}_k$. -/
theorem matVecMul_totalCovMatrix_inv_interferenceNoiseCov {K : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin 3))) (S_T : Set (EuclideanSpace ℝ (Fin 3)))
    (G : Fin K → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℂ)
    (θ : Fin K → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3))
    {σ : ℝ} (hσ : σ ≠ 0) (k : Fin K) :
    matVecMul (totalCovMatrix μ S_T G θ σ k)
        (matVecMul (interferenceNoiseCov μ S_T G θ σ k)⁻¹ (alphaVec μ S_T G θ k)) =
      ((1 + userSINR μ S_T G θ σ k : ℝ) : ℂ) • alphaVec μ S_T G θ k := by
  rw [totalCovMatrix_eq_interferenceNoiseCov_add, matVecMul_add_left,
    ← matVecMul_mul, Matrix.mul_nonsing_inv _ (isUnit_det_interferenceNoiseCov μ S_T G θ hσ k),
    matVecMul_one, matVecMul_outerProd, inner_inv_interferenceNoiseCov_self_eq_userSINR]
  rw [Complex.ofReal_add, Complex.ofReal_one, add_smul, one_smul]

/-- Rank-one Sherman–Morrison–Woodbury formula for the MMSE combiner:
$(\mathbf{J}_k + \bm{\alpha}_k\bm{\alpha}_k^{\mathrm{H}})^{-1}\bm{\alpha}_k =
(1 + \mathrm{SINR}_k)^{-1}\mathbf{J}_k^{-1}\bm{\alpha}_k$. -/
theorem mmseCombiner_eq_inv_interferenceNoiseCov {K : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin 3))) (S_T : Set (EuclideanSpace ℝ (Fin 3)))
    (G : Fin K → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℂ)
    (θ : Fin K → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3))
    {σ : ℝ} (hσ : σ ≠ 0) (k : Fin K) :
    mmseCombiner μ S_T G θ σ k =
      (((1 + userSINR μ S_T G θ σ k)⁻¹ : ℝ) : ℂ) •
        matVecMul (interferenceNoiseCov μ S_T G θ σ k)⁻¹ (alphaVec μ S_T G θ k) := by
  have h1 : 0 < 1 + userSINR μ S_T G θ σ k := by
    linarith [userSINR_nonneg μ S_T G θ hσ k]
  have h1c : ((1 + userSINR μ S_T G θ σ k : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt h1)
  have hmul := congrArg (matVecMul (totalCovMatrix μ S_T G θ σ k)⁻¹)
    (matVecMul_totalCovMatrix_inv_interferenceNoiseCov μ S_T G θ hσ k)
  rw [← matVecMul_mul, Matrix.nonsing_inv_mul _ (isUnit_det_totalCovMatrix μ S_T G θ hσ k),
    matVecMul_one, matVecMul_smul] at hmul
  unfold mmseCombiner
  have hsmul := congrArg (fun v : EuclideanSpace ℂ (Fin 3) ↦
    (((1 + userSINR μ S_T G θ σ k : ℝ) : ℂ)⁻¹) • v) hmul.symm
  rw [smul_smul, inv_mul_cancel₀ h1c, one_smul] at hsmul
  rw [Complex.ofReal_inv]
  exact hsmul

/-- Fundamental MMSE–SINR identity:
$E_k(\bm{\psi}^{\mathrm{mmse}}) = (1 + \mathrm{SINR}_k)^{-1}$. -/
theorem userMSE_mmseCombiner_eq_inv_one_add_userSINR {K : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin 3))) (S_T : Set (EuclideanSpace ℝ (Fin 3)))
    (G : Fin K → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℂ)
    (θ : Fin K → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3))
    {σ : ℝ} (hσ : σ ≠ 0) (k : Fin K) :
    userMSE μ S_T G θ σ (mmseCombiner μ S_T G θ σ) k =
      (1 + userSINR μ S_T G θ σ k)⁻¹ := by
  have h1 : 1 + userSINR μ S_T G θ σ k ≠ 0 := by
    linarith [userSINR_nonneg μ S_T G θ hσ k]
  rw [userMSE_mmseCombiner_eq μ S_T G θ hσ k]
  change 1 - (⟪alphaVec μ S_T G θ k, mmseCombiner μ S_T G θ σ k⟫_ℂ).re = _
  rw [mmseCombiner_eq_inv_interferenceNoiseCov μ S_T G θ hσ k, inner_smul_right,
    inner_inv_interferenceNoiseCov_self_eq_userSINR, ← Complex.ofReal_mul, Complex.ofReal_re]
  apply mul_right_cancel₀ h1
  calc
    (1 - (1 + userSINR μ S_T G θ σ k)⁻¹ * userSINR μ S_T G θ σ k) *
        (1 + userSINR μ S_T G θ σ k)
        = (1 + userSINR μ S_T G θ σ k) -
            ((1 + userSINR μ S_T G θ σ k)⁻¹ * (1 + userSINR μ S_T G θ σ k)) *
              userSINR μ S_T G θ σ k := by ring
    _ = 1 := by
        rw [inv_mul_cancel₀ h1, one_mul]
        ring
    _ = (1 + userSINR μ S_T G θ σ k)⁻¹ * (1 + userSINR μ S_T G θ σ k) :=
        (inv_mul_cancel₀ h1).symm

/-- Under the MMSE combiner, the optimal WMMSE weight $\rho_k^{\mathrm{opt}} = E_k^{-1}$ equals
$1 + \mathrm{SINR}_k$. -/
theorem optWeight_mmseCombiner_eq_one_add_userSINR {K : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin 3))) (S_T : Set (EuclideanSpace ℝ (Fin 3)))
    (G : Fin K → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℂ)
    (θ : Fin K → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3))
    {σ : ℝ} (hσ : σ ≠ 0) (k : Fin K) :
    optWeight μ S_T G θ σ (mmseCombiner μ S_T G θ σ) k =
      1 + userSINR μ S_T G θ σ k := by
  rw [optWeight, userMSE_mmseCombiner_eq_inv_one_add_userSINR μ S_T G θ hσ k, inv_inv]

/-- Evaluating the WMMSE objective $R_{\mathrm{sum}}'$ at the MMSE combiners and optimal weights
recovers the exact CAP-MIMO sum-rate $R_{\mathrm{sum}}$. -/
theorem wmmseObjective_mmse_eq_sumRate {K : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin 3)))
    (S_T : Set (EuclideanSpace ℝ (Fin 3)))
    (G : Fin K → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℂ)
    (θ : Fin K → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3))
    {σ : ℝ} (hσ : σ ≠ 0) :
    wmmseObjective μ S_T G θ σ
        (optWeight μ S_T G θ σ (mmseCombiner μ S_T G θ σ))
        (mmseCombiner μ S_T G θ σ) =
      sumRate μ S_T G θ σ := by
  rw [wmmseObjective_optWeight_eq μ S_T G θ hσ, ← Finset.sum_neg_distrib, sumRate_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [userMSE_mmseCombiner_eq_inv_one_add_userSINR μ S_T G θ hσ k, Real.logb_inv, neg_neg,
    userRate_eq_logb_one_add_userSINR μ S_T G θ hσ k]

/-- For any positive weights $\bm{\rho} \in \mathbb{R}_{+}^K$ and any receiver combiners
$\bm{\psi}$, the WMMSE objective $R_{\mathrm{sum}}'(\bm{\rho}, \bm{\psi}, \bm{\theta})$ is bounded
above by the sum-rate $R_{\mathrm{sum}}(\bm{\theta})$. -/
theorem wmmseObjective_le_sumRate {K : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin 3)))
    (S_T : Set (EuclideanSpace ℝ (Fin 3)))
    (G : Fin K → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℂ)
    (θ : Fin K → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3))
    {σ : ℝ} (hσ : σ ≠ 0) (ρ : Fin K → ℝ) (hρ : ∀ k, 0 < ρ k)
    (ψ : Fin K → EuclideanSpace ℂ (Fin 3)) :
    wmmseObjective μ S_T G θ σ ρ ψ ≤ sumRate μ S_T G θ σ := by
  calc
    wmmseObjective μ S_T G θ σ ρ ψ
        ≤ wmmseObjective μ S_T G θ σ (optWeight μ S_T G θ σ ψ) ψ :=
          wmmseObjective_le_optWeight μ S_T G θ hσ ρ hρ ψ
    _ = -∑ k : Fin K, Real.logb 2 (userMSE μ S_T G θ σ ψ k) :=
          wmmseObjective_optWeight_eq μ S_T G θ hσ ψ
    _ ≤ -∑ k : Fin K, Real.logb 2 (userMSE μ S_T G θ σ (mmseCombiner μ S_T G θ σ) k) := by
          rw [← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib]
          refine Finset.sum_le_sum fun k _ ↦ neg_le_neg ?_
          exact Real.logb_le_logb_of_le (by norm_num)
            (userMSE_pos μ S_T G θ hσ (mmseCombiner μ S_T G θ σ) k)
            (userMSE_mmseCombiner_le μ S_T G θ hσ ψ k)
    _ = wmmseObjective μ S_T G θ σ
          (optWeight μ S_T G θ σ (mmseCombiner μ S_T G θ σ))
          (mmseCombiner μ S_T G θ σ) :=
          (wmmseObjective_optWeight_eq μ S_T G θ hσ (mmseCombiner μ S_T G θ σ)).symm
    _ = sumRate μ S_T G θ σ :=
          wmmseObjective_mmse_eq_sumRate μ S_T G θ hσ

/-- For $\bm{\rho} \in \mathbb{R}_{+}^K$, the WMMSE objective $R_{\mathrm{sum}}'(\bm{\rho},
\bm{\psi}, \bm{\theta})$ equals the sum-rate $R_{\mathrm{sum}}(\bm{\theta})$ if and only if
$\bm{\psi}$ is the MMSE combiner and $\bm{\rho}$ is the corresponding optimal weight vector. -/
theorem wmmseObjective_eq_sumRate_iff {K : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin 3)))
    (S_T : Set (EuclideanSpace ℝ (Fin 3)))
    (G : Fin K → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℂ)
    (θ : Fin K → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3))
    {σ : ℝ} (hσ : σ ≠ 0) (ρ : Fin K → ℝ) (hρ : ∀ k, 0 < ρ k)
    (ψ : Fin K → EuclideanSpace ℂ (Fin 3)) :
    wmmseObjective μ S_T G θ σ ρ ψ = sumRate μ S_T G θ σ ↔
      ψ = mmseCombiner μ S_T G θ σ ∧
        ρ = optWeight μ S_T G θ σ (mmseCombiner μ S_T G θ σ) := by
  constructor
  · intro heq
    have h1 : wmmseObjective μ S_T G θ σ ρ ψ ≤
        wmmseObjective μ S_T G θ σ (optWeight μ S_T G θ σ ψ) ψ :=
      wmmseObjective_le_optWeight μ S_T G θ hσ ρ hρ ψ
    have h2 : wmmseObjective μ S_T G θ σ (optWeight μ S_T G θ σ ψ) ψ ≤
        sumRate μ S_T G θ σ :=
      wmmseObjective_le_sumRate μ S_T G θ hσ (optWeight μ S_T G θ σ ψ)
        (optWeight_pos μ S_T G θ hσ ψ) ψ
    have hρ_eq : ρ = optWeight μ S_T G θ σ ψ :=
      (wmmseObjective_eq_optWeight_iff μ S_T G θ hσ ρ hρ ψ).mp (by linarith)
    have hψ_sum :
        -∑ k : Fin K, Real.logb 2 (userMSE μ S_T G θ σ ψ k) =
          -∑ k : Fin K, Real.logb 2 (userMSE μ S_T G θ σ (mmseCombiner μ S_T G θ σ) k) := by
      have hA := wmmseObjective_optWeight_eq μ S_T G θ hσ ψ
      have hB := (wmmseObjective_optWeight_eq μ S_T G θ hσ (mmseCombiner μ S_T G θ σ)).symm.trans
        (wmmseObjective_mmse_eq_sumRate μ S_T G θ hσ)
      linarith
    have hlog_le : ∀ k : Fin K,
        Real.logb 2 (userMSE μ S_T G θ σ (mmseCombiner μ S_T G θ σ) k) ≤
          Real.logb 2 (userMSE μ S_T G θ σ ψ k) := fun k ↦
      Real.logb_le_logb_of_le (by norm_num)
        (userMSE_pos μ S_T G θ hσ (mmseCombiner μ S_T G θ σ) k)
        (userMSE_mmseCombiner_le μ S_T G θ hσ ψ k)
    have hterm := (Finset.sum_eq_sum_iff_of_le fun k _ ↦ hlog_le k).mp (neg_inj.mp hψ_sum).symm
    have hψ_eq : ψ = mmseCombiner μ S_T G θ σ := by
      funext k
      have hk := hterm k (Finset.mem_univ k)
      have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
      unfold Real.logb at hk
      have hlog_eq := (div_left_inj₀ hlog2).mp hk
      have hMSE_eq :
          userMSE μ S_T G θ σ ψ k =
            userMSE μ S_T G θ σ (mmseCombiner μ S_T G θ σ) k := by
        have hexp := congrArg Real.exp hlog_eq.symm
        rwa [Real.exp_log (userMSE_pos μ S_T G θ hσ ψ k),
          Real.exp_log (userMSE_pos μ S_T G θ hσ (mmseCombiner μ S_T G θ σ) k)] at hexp
      exact (userMSE_eq_mmseCombiner_iff μ S_T G θ hσ ψ k).mp hMSE_eq
    exact ⟨hψ_eq, hψ_eq ▸ hρ_eq⟩
  · rintro ⟨rfl, rfl⟩
    exact wmmseObjective_mmse_eq_sumRate μ S_T G θ hσ

/-- Global optimality predicate for the WMMSE sum-rate maximization problem $\mathcal{P}_1$:
the triple $(\bm{\rho}_{\mathrm{opt}}, \bm{\psi}_{\mathrm{opt}}, \bm{\theta}_{\mathrm{opt}})$ has
strictly positive weights $\bm{\rho}_{\mathrm{opt}} \in \mathbb{R}_{+}^K$, satisfies the transmit
power constraint $P_{\mathrm{T}}$, and achieves at least the WMMSE objective $R_{\mathrm{sum}}'$ of
every positive weight vector $\bm{\rho} \in \mathbb{R}_{+}^K$, combiner $\bm{\psi}$, and
power-feasible pattern family $\bm{\theta}$. -/
@[nolint defsWithUnderscore]
def IsWmmseOptimal {K : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin 3)))
    (S_T : Set (EuclideanSpace ℝ (Fin 3)))
    (G : Fin K → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℂ)
    (σ P_T : ℝ)
    (ρ_opt : Fin K → ℝ) (ψ_opt : Fin K → EuclideanSpace ℂ (Fin 3))
    (θ_opt : Fin K → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3)) : Prop :=
  (∀ k, 0 < ρ_opt k) ∧
    IsPowerFeasible μ S_T P_T θ_opt ∧
    ∀ (ρ : Fin K → ℝ) (ψ : Fin K → EuclideanSpace ℂ (Fin 3))
      (θ : Fin K → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3)),
      (∀ k, 0 < ρ k) → IsPowerFeasible μ S_T P_T θ →
        wmmseObjective μ S_T G θ σ ρ ψ ≤ wmmseObjective μ S_T G θ_opt σ ρ_opt ψ_opt

@[simp, grind =]
theorem isWmmseOptimal_iff {K : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin 3)))
    (S_T : Set (EuclideanSpace ℝ (Fin 3)))
    (G : Fin K → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℂ)
    (σ P_T : ℝ)
    (ρ_opt : Fin K → ℝ) (ψ_opt : Fin K → EuclideanSpace ℂ (Fin 3))
    (θ_opt : Fin K → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3)) :
    IsWmmseOptimal μ S_T G σ P_T ρ_opt ψ_opt θ_opt ↔
      (∀ k, 0 < ρ_opt k) ∧
        IsPowerFeasible μ S_T P_T θ_opt ∧
        ∀ (ρ : Fin K → ℝ) (ψ : Fin K → EuclideanSpace ℂ (Fin 3))
          (θ : Fin K → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3)),
          (∀ k, 0 < ρ k) → IsPowerFeasible μ S_T P_T θ →
            wmmseObjective μ S_T G θ σ ρ ψ ≤ wmmseObjective μ S_T G θ_opt σ ρ_opt ψ_opt :=
  Iff.rfl

/-- Exact equivalence of the original sum-rate maximization problem $\mathcal{P}_o$ and the WMMSE
problem $\mathcal{P}_1$: a pattern family $\bm{\theta}_{\mathrm{opt}}$ is optimal for
$\mathcal{P}_o$ if and only if $(\bm{\rho}^{\mathrm{opt}}(\bm{\theta}_{\mathrm{opt}}),
\bm{\psi}^{\mathrm{mmse}}(\bm{\theta}_{\mathrm{opt}}), \bm{\theta}_{\mathrm{opt}})$ is optimal for
$\mathcal{P}_1$. -/
theorem isOriginalSumRateOptimal_iff_isWmmseOptimal {K : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin 3))) (S_T : Set (EuclideanSpace ℝ (Fin 3)))
    (G : Fin K → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℂ)
    {σ : ℝ} (hσ : σ ≠ 0) (P_T : ℝ)
    (θ_opt : Fin K → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3)) :
    IsOriginalSumRateOptimal μ S_T G σ P_T θ_opt ↔
      IsWmmseOptimal μ S_T G σ P_T
        (optWeight μ S_T G θ_opt σ (mmseCombiner μ S_T G θ_opt σ))
        (mmseCombiner μ S_T G θ_opt σ) θ_opt := by
  rw [isOriginalSumRateOptimal_iff]
  constructor
  · rintro ⟨hfeas, hmax⟩
    refine ⟨optWeight_pos μ S_T G θ_opt hσ (mmseCombiner μ S_T G θ_opt σ), hfeas, ?_⟩
    intro ρ ψ θ hρ hθ
    rw [wmmseObjective_mmse_eq_sumRate μ S_T G θ_opt hσ]
    exact (wmmseObjective_le_sumRate μ S_T G θ hσ ρ hρ ψ).trans (hmax θ hθ)
  · rintro ⟨_, hfeas, hmax⟩
    refine ⟨hfeas, fun θ hθ ↦ ?_⟩
    rw [← wmmseObjective_mmse_eq_sumRate μ S_T G θ hσ,
      ← wmmseObjective_mmse_eq_sumRate μ S_T G θ_opt hσ]
    exact hmax (optWeight μ S_T G θ σ (mmseCombiner μ S_T G θ σ))
      (mmseCombiner μ S_T G θ σ) θ
      (optWeight_pos μ S_T G θ hσ (mmseCombiner μ S_T G θ σ)) hθ

/-- Any globally optimal triple $(\bm{\rho}_{\mathrm{opt}}, \bm{\psi}_{\mathrm{opt}},
\bm{\theta}_{\mathrm{opt}})$ for the WMMSE problem $\mathcal{P}_1$ yields an optimal pattern
family $\bm{\theta}_{\mathrm{opt}}$ for the original sum-rate problem $\mathcal{P}_o$, together
with the unique MMSE combiners and optimal weights. -/
theorem isWmmseOptimal_imp_isOriginalSumRateOptimal_and_eq {K : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin 3))) (S_T : Set (EuclideanSpace ℝ (Fin 3)))
    (G : Fin K → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℂ)
    {σ : ℝ} (hσ : σ ≠ 0) (P_T : ℝ)
    {ρ_opt : Fin K → ℝ} {ψ_opt : Fin K → EuclideanSpace ℂ (Fin 3)}
    {θ_opt : Fin K → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3)}
    (hopt : IsWmmseOptimal μ S_T G σ P_T ρ_opt ψ_opt θ_opt) :
    IsOriginalSumRateOptimal μ S_T G σ P_T θ_opt ∧
      ψ_opt = mmseCombiner μ S_T G θ_opt σ ∧
      ρ_opt = optWeight μ S_T G θ_opt σ (mmseCombiner μ S_T G θ_opt σ) := by
  rcases hopt with ⟨hρ_opt, hfeas, hmax⟩
  have hle1 :
      wmmseObjective μ S_T G θ_opt σ ρ_opt ψ_opt ≤ sumRate μ S_T G θ_opt σ :=
    wmmseObjective_le_sumRate μ S_T G θ_opt hσ ρ_opt hρ_opt ψ_opt
  have hle2 :
      sumRate μ S_T G θ_opt σ ≤ wmmseObjective μ S_T G θ_opt σ ρ_opt ψ_opt := by
    rw [← wmmseObjective_mmse_eq_sumRate μ S_T G θ_opt hσ]
    exact hmax (optWeight μ S_T G θ_opt σ (mmseCombiner μ S_T G θ_opt σ))
      (mmseCombiner μ S_T G θ_opt σ) θ_opt
      (optWeight_pos μ S_T G θ_opt hσ (mmseCombiner μ S_T G θ_opt σ)) hfeas
  have heq : wmmseObjective μ S_T G θ_opt σ ρ_opt ψ_opt = sumRate μ S_T G θ_opt σ :=
    le_antisymm hle1 hle2
  have hpair := (wmmseObjective_eq_sumRate_iff μ S_T G θ_opt hσ ρ_opt hρ_opt ψ_opt).mp heq
  refine ⟨(isOriginalSumRateOptimal_iff μ S_T G σ P_T θ_opt).mpr ⟨hfeas, fun θ hθ ↦ ?_⟩,
    hpair.1, hpair.2⟩
  rw [← wmmseObjective_mmse_eq_sumRate μ S_T G θ hσ, ← heq]
  exact hmax (optWeight μ S_T G θ σ (mmseCombiner μ S_T G θ σ))
    (mmseCombiner μ S_T G θ σ) θ
    (optWeight_pos μ S_T G θ hσ (mmseCombiner μ S_T G θ σ)) hθ

/-! ### Section III-B.3: Step 3 — Continuous Pattern Subproblem $\mathcal{P}_3$ and Sign Analysis -/

/-- Pattern-dependent quadratic functional
$g_k(\bm{\theta}) = \sum_{j=1}^K \left|\langle \bm{\psi}_k, \mathbf{g}_{k,j}
\rangle_{\mathbb{C}}\right|^2 - 2\,\mathrm{Re}\langle \bm{\psi}_k, \mathbf{g}_{k,k}
\rangle_{\mathbb{C}}$ for receiver $k$ in subproblem $\mathcal{P}_3$. -/
@[nolint defsWithUnderscore]
noncomputable def patternSubObjG {K : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin 3)))
    (S_T : Set (EuclideanSpace ℝ (Fin 3)))
    (G : Fin K → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℂ)
    (ψ : Fin K → EuclideanSpace ℂ (Fin 3))
    (θ : Fin K → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3))
    (k : Fin K) : ℝ :=
  (∑ j : Fin K, ‖⟪ψ k, channelGainVec μ S_T (G k) (θ j)⟫_ℂ‖ ^ 2) -
    2 * (⟪ψ k, channelGainVec μ S_T (G k) (θ k)⟫_ℂ).re

theorem patternSubObjG_def {K : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin 3)))
    (S_T : Set (EuclideanSpace ℝ (Fin 3)))
    (G : Fin K → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℂ)
    (ψ : Fin K → EuclideanSpace ℂ (Fin 3))
    (θ : Fin K → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3))
    (k : Fin K) :
    patternSubObjG μ S_T G ψ θ k =
      (∑ j : Fin K, ‖⟪ψ k, channelGainVec μ S_T (G k) (θ j)⟫_ℂ‖ ^ 2) -
        2 * (⟪ψ k, channelGainVec μ S_T (G k) (θ k)⟫_ℂ).re := by
  rfl

/-- Exact decomposition of receiver $k$'s mean-square error $E_k$ into pattern-independent terms
$1 + \sigma^2 \|\bm{\psi}_k\|^2$ and the pattern-dependent functional $g_k(\bm{\theta})$. -/
theorem userMSE_eq_one_add_noise_add_patternSubObjG {K : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin 3))) (S_T : Set (EuclideanSpace ℝ (Fin 3)))
    (G : Fin K → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℂ)
    (θ : Fin K → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3))
    (σ : ℝ) (ψ : Fin K → EuclideanSpace ℂ (Fin 3)) (k : Fin K) :
    userMSE μ S_T G θ σ ψ k =
      1 + σ ^ 2 * ‖ψ k‖ ^ 2 + patternSubObjG μ S_T G ψ θ k := by
  unfold userMSE patternSubObjG
  rw [norm_one_sub_sq]
  have hsum := Finset.add_sum_erase Finset.univ
    (fun j ↦ ‖⟪ψ k, channelGainVec μ S_T (G k) (θ j)⟫_ℂ‖ ^ 2) (Finset.mem_univ k)
  linarith

/-- Exact decomposition of the WMMSE objective $R_{\mathrm{sum}}'$ into a $\bm{\theta}$-independent
constant and $-\frac{1}{\ln 2}\sum_{k=1}^K \rho_k g_k(\bm{\theta})$. -/
theorem wmmseObjective_eq_const_sub_sum_patternSubObjG {K : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin 3))) (S_T : Set (EuclideanSpace ℝ (Fin 3)))
    (G : Fin K → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℂ)
    (θ : Fin K → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3))
    (σ : ℝ) (ρ : Fin K → ℝ) (ψ : Fin K → EuclideanSpace ℂ (Fin 3)) :
    wmmseObjective μ S_T G θ σ ρ ψ =
      ((∑ k : Fin K, Real.logb 2 (ρ k)) + (K : ℝ) / Real.log 2 -
        (1 / Real.log 2) * ∑ k : Fin K, ρ k * (1 + σ ^ 2 * ‖ψ k‖ ^ 2)) -
        (1 / Real.log 2) * ∑ k : Fin K, ρ k * patternSubObjG μ S_T G ψ θ k := by
  unfold wmmseObjective
  have hsum :
      (∑ k : Fin K, ρ k * userMSE μ S_T G θ σ ψ k) =
        (∑ k : Fin K, ρ k * (1 + σ ^ 2 * ‖ψ k‖ ^ 2)) +
          ∑ k : Fin K, ρ k * patternSubObjG μ S_T G ψ θ k := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [userMSE_eq_one_add_noise_add_patternSubObjG, mul_add]
  rw [hsum]
  ring

/-- With fixed weights $\bm{\rho}$ and combiners $\bm{\psi}$, increasing the WMMSE objective
$R_{\mathrm{sum}}'$ is equivalent to **decreasing** the weighted sum
$\sum_{k=1}^K \rho_k g_k(\bm{\theta})$. -/
theorem wmmseObjective_le_wmmseObjective_iff_sum_patternSubObjG_le {K : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin 3))) (S_T : Set (EuclideanSpace ℝ (Fin 3)))
    (G : Fin K → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℂ)
    (θ₁ θ₂ : Fin K → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3))
    (σ : ℝ) (ρ : Fin K → ℝ) (ψ : Fin K → EuclideanSpace ℂ (Fin 3)) :
    wmmseObjective μ S_T G θ₁ σ ρ ψ ≤ wmmseObjective μ S_T G θ₂ σ ρ ψ ↔
      (∑ k : Fin K, ρ k * patternSubObjG μ S_T G ψ θ₂ k) ≤
        ∑ k : Fin K, ρ k * patternSubObjG μ S_T G ψ θ₁ k := by
  rw [wmmseObjective_eq_const_sub_sum_patternSubObjG μ S_T G θ₁ σ ρ ψ,
    wmmseObjective_eq_const_sub_sum_patternSubObjG μ S_T G θ₂ σ ρ ψ,
    sub_le_sub_iff_left]
  have hlog2 : 0 < 1 / Real.log 2 := one_div_pos.mpr (Real.log_pos (by norm_num))
  exact mul_le_mul_iff_right₀ hlog2

/-- Strict inequality form of `wmmseObjective_le_wmmseObjective_iff_sum_patternSubObjG_le`. -/
theorem wmmseObjective_lt_wmmseObjective_iff_sum_patternSubObjG_lt {K : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin 3))) (S_T : Set (EuclideanSpace ℝ (Fin 3)))
    (G : Fin K → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℂ)
    (θ₁ θ₂ : Fin K → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3))
    (σ : ℝ) (ρ : Fin K → ℝ) (ψ : Fin K → EuclideanSpace ℂ (Fin 3)) :
    wmmseObjective μ S_T G θ₁ σ ρ ψ < wmmseObjective μ S_T G θ₂ σ ρ ψ ↔
      (∑ k : Fin K, ρ k * patternSubObjG μ S_T G ψ θ₂ k) <
        ∑ k : Fin K, ρ k * patternSubObjG μ S_T G ψ θ₁ k := by
  rw [wmmseObjective_eq_const_sub_sum_patternSubObjG μ S_T G θ₁ σ ρ ψ,
    wmmseObjective_eq_const_sub_sum_patternSubObjG μ S_T G θ₂ σ ρ ψ,
    sub_lt_sub_iff_left]
  have hlog2 : 0 < 1 / Real.log 2 := one_div_pos.mpr (Real.log_pos (by norm_num))
  exact mul_lt_mul_iff_right₀ hlog2

/-- Repaired optimality predicate for the continuous pattern subproblem $\mathcal{P}_3$
(minimizing $\sum_{k=1}^K \rho_k g_k(\bm{\theta})$ subject to the transmit power constraint
$P_{\mathrm{T}}$). -/
@[nolint defsWithUnderscore]
def IsPatternSubproblemOptimal {K : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin 3)))
    (S_T : Set (EuclideanSpace ℝ (Fin 3)))
    (G : Fin K → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℂ)
    (P_T : ℝ) (ρ : Fin K → ℝ) (ψ : Fin K → EuclideanSpace ℂ (Fin 3))
    (θ_opt : Fin K → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3)) : Prop :=
  IsPowerFeasible μ S_T P_T θ_opt ∧
    ∀ θ, IsPowerFeasible μ S_T P_T θ →
      (∑ k : Fin K, ρ k * patternSubObjG μ S_T G ψ θ_opt k) ≤
        ∑ k : Fin K, ρ k * patternSubObjG μ S_T G ψ θ k

@[simp, grind =]
theorem isPatternSubproblemOptimal_iff {K : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin 3)))
    (S_T : Set (EuclideanSpace ℝ (Fin 3)))
    (G : Fin K → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℂ)
    (P_T : ℝ) (ρ : Fin K → ℝ) (ψ : Fin K → EuclideanSpace ℂ (Fin 3))
    (θ_opt : Fin K → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3)) :
    IsPatternSubproblemOptimal μ S_T G P_T ρ ψ θ_opt ↔
      IsPowerFeasible μ S_T P_T θ_opt ∧
        ∀ θ, IsPowerFeasible μ S_T P_T θ →
          (∑ k : Fin K, ρ k * patternSubObjG μ S_T G ψ θ_opt k) ≤
            ∑ k : Fin K, ρ k * patternSubObjG μ S_T G ψ θ k :=
  Iff.rfl

/-- Minimizing $\sum_{k=1}^K \rho_k g_k(\bm{\theta})$ over power-feasible patterns is equivalent
to maximizing the WMMSE objective $R_{\mathrm{sum}}'$ with fixed $\bm{\rho}$ and $\bm{\psi}$. -/
theorem isPatternSubproblemOptimal_iff_max_wmmseObjective {K : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin 3))) (S_T : Set (EuclideanSpace ℝ (Fin 3)))
    (G : Fin K → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℂ)
    (σ P_T : ℝ) (ρ : Fin K → ℝ) (ψ : Fin K → EuclideanSpace ℂ (Fin 3))
    (θ_opt : Fin K → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3)) :
    IsPatternSubproblemOptimal μ S_T G P_T ρ ψ θ_opt ↔
      IsPowerFeasible μ S_T P_T θ_opt ∧
        ∀ θ, IsPowerFeasible μ S_T P_T θ →
          wmmseObjective μ S_T G θ σ ρ ψ ≤ wmmseObjective μ S_T G θ_opt σ ρ ψ := by
  simp only [isPatternSubproblemOptimal_iff,
    wmmseObjective_le_wmmseObjective_iff_sum_patternSubObjG_le]

/-- Literal maximization predicate for $\sum_{k=1}^K \rho_k g_k(\bm{\theta})$ subject to the
transmit power budget $P_{\mathrm{T}}$. -/
@[nolint defsWithUnderscore]
def IsPatternSubproblemLiteralMax {K : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin 3)))
    (S_T : Set (EuclideanSpace ℝ (Fin 3)))
    (G : Fin K → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℂ)
    (P_T : ℝ) (ρ : Fin K → ℝ) (ψ : Fin K → EuclideanSpace ℂ (Fin 3))
    (θ_max : Fin K → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3)) : Prop :=
  IsPowerFeasible μ S_T P_T θ_max ∧
    ∀ θ, IsPowerFeasible μ S_T P_T θ →
      (∑ k : Fin K, ρ k * patternSubObjG μ S_T G ψ θ k) ≤
        ∑ k : Fin K, ρ k * patternSubObjG μ S_T G ψ θ_max k

@[simp, grind =]
theorem isPatternSubproblemLiteralMax_iff {K : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin 3)))
    (S_T : Set (EuclideanSpace ℝ (Fin 3)))
    (G : Fin K → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℂ)
    (P_T : ℝ) (ρ : Fin K → ℝ) (ψ : Fin K → EuclideanSpace ℂ (Fin 3))
    (θ_max : Fin K → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3)) :
    IsPatternSubproblemLiteralMax μ S_T G P_T ρ ψ θ_max ↔
      IsPowerFeasible μ S_T P_T θ_max ∧
        ∀ θ, IsPowerFeasible μ S_T P_T θ →
          (∑ k : Fin K, ρ k * patternSubObjG μ S_T G ψ θ k) ≤
            ∑ k : Fin K, ρ k * patternSubObjG μ S_T G ψ θ_max k :=
  Iff.rfl

/-- Maximizing $\sum_{k=1}^K \rho_k g_k(\bm{\theta})$ over power-feasible patterns is equivalent
to **minimizing** (rather than maximizing) the WMMSE objective $R_{\mathrm{sum}}'$ with fixed
$\bm{\rho}$ and $\bm{\psi}$. -/
theorem isPatternSubproblemLiteralMax_iff_min_wmmseObjective {K : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin 3))) (S_T : Set (EuclideanSpace ℝ (Fin 3)))
    (G : Fin K → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℂ)
    (σ P_T : ℝ) (ρ : Fin K → ℝ) (ψ : Fin K → EuclideanSpace ℂ (Fin 3))
    (θ_max : Fin K → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3)) :
    IsPatternSubproblemLiteralMax μ S_T G P_T ρ ψ θ_max ↔
      IsPowerFeasible μ S_T P_T θ_max ∧
        ∀ θ, IsPowerFeasible μ S_T P_T θ →
          wmmseObjective μ S_T G θ_max σ ρ ψ ≤ wmmseObjective μ S_T G θ σ ρ ψ := by
  simp only [isPatternSubproblemLiteralMax_iff,
    wmmseObjective_le_wmmseObjective_iff_sum_patternSubObjG_le]

/-- Concrete $K = 1$ counterexample on any unit-measure aperture $\mu(\mathcal{S}_{\mathrm{T}}) = 1$
demonstrating the opposite sign between maximizing $\sum_{k=1}^K \rho_k g_k(\bm{\theta})$ and
maximizing the WMMSE objective $R_{\mathrm{sum}}'$. With constant identity Green tensor
$\mathbf{G}_0(\mathbf{s}) = \mathbf{I}_3$, unit weight $\rho_0 = 1$, unit noise $\sigma = 1$, unit
power budget $P_{\mathrm{T}} = 1$, and combiner $\bm{\psi}_0 = \mathbf{e}_0$, the two constant
unit-power patterns $\bm{\theta}^{+}(\mathbf{s}) = \mathbf{e}_0$ and
$\bm{\theta}^{-}(\mathbf{s}) = -\mathbf{e}_0$ both satisfy the power constraint with exact power
$1$, and $\bm{\theta}^{-}$ achieves a strictly larger value of $\rho_0 g_0$ ($3 > -1$), yet
$\bm{\theta}^{-}$ yields a strictly smaller WMMSE objective $R_{\mathrm{sum}}'$
($-4 / \ln 2 < 0$) and a strictly larger MSE ($5 > 1$) than $\bm{\theta}^{+}$. -/
theorem errata_p3_max_vs_min_counterexample (μ : Measure (EuclideanSpace ℝ (Fin 3)))
    (S_T : Set (EuclideanSpace ℝ (Fin 3))) (hS : μ.real S_T = 1) :
    let e₀ : EuclideanSpace ℂ (Fin 3) := EuclideanSpace.single 0 (1 : ℂ)
    let G : Fin 1 → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℂ := fun _ _ ↦ 1
    let ρ : Fin 1 → ℝ := fun _ ↦ 1
    let ψ : Fin 1 → EuclideanSpace ℂ (Fin 3) := fun _ ↦ e₀
    let θ_plus : Fin 1 → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3) := fun _ _ ↦ e₀
    let θ_minus : Fin 1 → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3) := fun _ _ ↦ -e₀
    (∀ k : Fin 1, 0 < ρ k) ∧
      IsPowerFeasible μ S_T 1 θ_plus ∧
      IsPowerFeasible μ S_T 1 θ_minus ∧
      (∑ k : Fin 1, ρ k * patternSubObjG μ S_T G ψ θ_plus k) <
        (∑ k : Fin 1, ρ k * patternSubObjG μ S_T G ψ θ_minus k) ∧
      wmmseObjective μ S_T G θ_minus 1 ρ ψ < wmmseObjective μ S_T G θ_plus 1 ρ ψ ∧
      userMSE μ S_T G θ_plus 1 ψ 0 < userMSE μ S_T G θ_minus 1 ψ 0 := by
  dsimp only
  let e₀ : EuclideanSpace ℂ (Fin 3) := EuclideanSpace.single 0 (1 : ℂ)
  have he₀_norm : ‖e₀‖ = 1 := by
    simp [e₀, PiLp.norm_single]
  have he₀_inner : ⟪e₀, e₀⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, he₀_norm]
    norm_num
  have hgain_plus :
      channelGainVec μ S_T (fun _ ↦ (1 : Matrix (Fin 3) (Fin 3) ℂ)) (fun _ ↦ e₀) = e₀ := by
    rw [channelGainVec_def]
    simp [matVecMul_one, hS]
  have hgain_minus :
      channelGainVec μ S_T (fun _ ↦ (1 : Matrix (Fin 3) (Fin 3) ℂ)) (fun _ ↦ -e₀) = -e₀ := by
    rw [channelGainVec_def]
    simp [matVecMul_one, hS]
  have hpow_plus : totalTransmitPower μ S_T (fun _ : Fin 1 ↦ fun _ ↦ e₀) = 1 := by
    rw [totalTransmitPower_def]
    simp [patternPower_def, he₀_norm, hS]
  have hpow_minus : totalTransmitPower μ S_T (fun _ : Fin 1 ↦ fun _ ↦ -e₀) = 1 := by
    rw [totalTransmitPower_def]
    simp [patternPower_def, norm_neg, he₀_norm, hS]
  have hg_plus :
      patternSubObjG μ S_T (fun (_ : Fin 1) _ ↦ (1 : Matrix (Fin 3) (Fin 3) ℂ))
        (fun _ ↦ e₀) (fun _ _ ↦ e₀) (0 : Fin 1) = -1 := by
    unfold patternSubObjG
    rw [Fin.sum_univ_one, hgain_plus, he₀_inner]
    norm_num
  have hg_minus :
      patternSubObjG μ S_T (fun (_ : Fin 1) _ ↦ (1 : Matrix (Fin 3) (Fin 3) ℂ))
        (fun _ ↦ e₀) (fun _ _ ↦ -e₀) (0 : Fin 1) = 3 := by
    unfold patternSubObjG
    rw [Fin.sum_univ_one, hgain_minus, inner_neg_right, he₀_inner]
    norm_num
  have hMSE_plus :
      userMSE μ S_T (fun (_ : Fin 1) _ ↦ (1 : Matrix (Fin 3) (Fin 3) ℂ))
        (fun _ _ ↦ e₀) 1 (fun _ ↦ e₀) (0 : Fin 1) = 1 := by
    rw [userMSE_eq_one_add_noise_add_patternSubObjG, hg_plus, he₀_norm]
    norm_num
  have hMSE_minus :
      userMSE μ S_T (fun (_ : Fin 1) _ ↦ (1 : Matrix (Fin 3) (Fin 3) ℂ))
        (fun _ _ ↦ -e₀) 1 (fun _ ↦ e₀) (0 : Fin 1) = 5 := by
    rw [userMSE_eq_one_add_noise_add_patternSubObjG, hg_minus, he₀_norm]
    norm_num
  have hμ_ne_top : μ S_T ≠ ⊤ := fun h ↦ by simp [Measure.real, h] at hS
  refine ⟨fun _ ↦ zero_lt_one, ?_, ?_, ?_, ?_, ?_⟩
  · exact isPowerFeasible_const_of_ne_top hμ_ne_top (fun _ ↦ e₀) hpow_plus.le
  · exact isPowerFeasible_const_of_ne_top hμ_ne_top (fun _ ↦ -e₀) hpow_minus.le
  · rw [Fin.sum_univ_one, Fin.sum_univ_one, hg_plus, hg_minus]
    norm_num
  · rw [wmmseObjective_lt_wmmseObjective_iff_sum_patternSubObjG_lt,
      Fin.sum_univ_one, Fin.sum_univ_one, hg_plus, hg_minus]
    norm_num
  · rw [hMSE_plus, hMSE_minus]
    norm_num

end Papers.arxiv_2203_14264
