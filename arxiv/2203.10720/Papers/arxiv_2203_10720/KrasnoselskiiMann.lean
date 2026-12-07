module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hui Ouyang, "Linear Convergence of
   Generalized Proximal Point Algorithms for Monotone Inclusion Problems", arXiv:2203.10720,
   https://arxiv.org/abs/2203.10720. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_10720.Preliminaries

import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Inexact Non-Stationary Krasnosel'skiĭ–Mann Iterations

This module formalizes Section 4 ("Inexact Version of the Non-stationary Krasnosel'skiĭ–Mann
iterations") of Hui Ouyang, *Linear Convergence of Generalized Proximal Point Algorithms for
Monotone Inclusion Problems* (`arXiv:2203.10720v2`), under standard Lean axioms:

- **Iteration scheme and auxiliary quantities** (`nonstationaryInexactKM`, `kmExactStep`,
  `kmPerturbError`, `kmBeta`, `kmPiecewiseRho`), together with closedness and convexity of the
  common fixed-point set $\bigcap_{k \in \mathbb{N}} \mathrm{Fix}\, T_k$ of $\alpha_k$-averaged
  operators.
- **Quasi-Fejér boundedness, anchor-distance convergence, and residual summability**
  (`norm_nonstationaryInexactKM_sub_le`, `norm_nonstationaryInexactKM_sub_le_tsum`,
  `exists_tendsto_norm_nonstationaryInexactKM_sub`, `summable_km_residual_weighted_sq`,
  `summable_and_tendsto_km_residual_sq`, `pos_liminf_mul_sub_of_pos_liminf_and_limsup_lt`).
- **One-step squared-distance recurrence to the common fixed-point set**
  (`infDist_nonstationaryInexactKM_succ_sq_le`, `summable_kmPerturbError`).
- **Local ball invariance, step-difference $\ell^2$-summability, and linear convergence under
  metric subregularity** of $\mathrm{Id} - T_k$ at $\bar{x}$ for $0$, including both inexact and
  exact ($e_k = 0$, $\eta_k = 0$) regimes.

## Main declarations

- Iteration and rate quantities: `nonstationaryInexactKM`, `kmExactStep`, `kmPerturbError`,
  `kmBeta`, `kmPiecewiseRho`, `isClosed_iInter_fixedPoints_of_isAveragedOn`,
  `convex_iInter_fixedPoints_of_isAveragedOn`.
- Quasi-Fejér estimates and residual summability: `norm_nonstationaryInexactKM_sub_le`,
  `norm_nonstationaryInexactKM_sub_le_tsum`, `exists_tendsto_norm_nonstationaryInexactKM_sub`,
  `summable_km_residual_weighted_sq`, `summable_and_tendsto_km_residual_sq`,
  `pos_liminf_mul_sub_of_pos_liminf_and_limsup_lt`.
- Distance-to-fixed-points recurrence and local ball invariance:
  `infDist_nonstationaryInexactKM_succ_sq_le`, `summable_kmPerturbError`,
  `nonstationaryInexactKM_mem_closedBall`, `summable_and_tendsto_infDist_sq_of_bddAbove_gamma`,
  `ereal_iSup_lt_top_iff_bddAbove_range`.
- Step-difference $\ell^2$-summability: `limsup_div_one_div_sub_lt_top`,
  `exists_norm_nonstationaryInexactKM_succ_sub_sq_le`,
  `summable_and_tendsto_norm_nonstationaryInexactKM_succ_sub_sq`.
- Linear convergence of distances and iterates under metric subregularity:
  `infDist_sq_le_one_sub_kmBeta_mul_add`, `infDist_sq_le_kmPiecewiseRho_mul_add`,
  `infDist_sq_le_prodPrefix_add_convolvedProdSum`,
  `summable_and_tendsto_infDist_sq_of_antitone_kmPiecewiseRho`,
  `summable_and_tendsto_infDist_sq_of_antitone_kmPiecewiseRho_real_limsup`,
  `counterexample_prop_Tkdistlinear_rho_zero`, `infDist_sq_le_pow_sup_kmPiecewiseRho_divFree`,
  `infDist_sq_le_pow_sup_kmPiecewiseRho_of_pos`,
  `convergesRLinearlyTo_infDist_sq_of_pos_sup_kmPiecewiseRho`,
  `counterexample_cor_Tkdistlinear_beta_gt_one`, `kmBeta_le_one_of_not_closedBall_subset`,
  `exact_km_infDist_le_and_exists_tendsto_of_kmBeta_le_one`,
  `exact_km_exists_convergesRLinearlyTo_of_kmBeta_le_one`,
  `exact_km_infDist_le_max_and_exists_tendsto`, `exact_km_exists_convergesRLinearlyTo_max`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2203.10720v2`,
, lines 1114–1382):
-  (`main.tex:1116–1123`): `nonstationaryInexactKM`, `kmExactStep`,
  `isClosed_iInter_fixedPoints_of_isAveragedOn`, `convex_iInter_fixedPoints_of_isAveragedOn`.
-  (`main.tex:1128–1144`): `norm_nonstationaryInexactKM_sub_le`,
  `norm_nonstationaryInexactKM_sub_le_tsum`, `exists_tendsto_norm_nonstationaryInexactKM_sub`,
  `summable_km_residual_weighted_sq`, `summable_and_tendsto_km_residual_sq`,
  `pos_liminf_mul_sub_of_pos_liminf_and_limsup_lt`.
-  (`main.tex:1151–1178`): `kmPerturbError`,
  `infDist_nonstationaryInexactKM_succ_sq_le`, `summable_kmPerturbError`.
-  (`main.tex:1187–1215`): `nonstationaryInexactKM_mem_closedBall`,
  `summable_and_tendsto_infDist_sq_of_bddAbove_gamma`.
-  (`main.tex:1218–1247`): `limsup_div_one_div_sub_lt_top`,
  `exists_norm_nonstationaryInexactKM_succ_sub_sq_le`,
  `summable_and_tendsto_norm_nonstationaryInexactKM_succ_sub_sq`.
-  (`main.tex:1252–1333`): `kmBeta`, `kmPiecewiseRho`,
  `infDist_sq_le_one_sub_kmBeta_mul_add`, `infDist_sq_le_kmPiecewiseRho_mul_add`,
  `infDist_sq_le_prodPrefix_add_convolvedProdSum`,
  `summable_and_tendsto_infDist_sq_of_antitone_kmPiecewiseRho`,
  `counterexample_prop_Tkdistlinear_rho_zero`, `infDist_sq_le_pow_sup_kmPiecewiseRho_divFree`,
  `infDist_sq_le_pow_sup_kmPiecewiseRho_of_pos`,
  `convergesRLinearlyTo_infDist_sq_of_pos_sup_kmPiecewiseRho`.
-  (`main.tex:1336–1381`):
  `counterexample_cor_Tkdistlinear_beta_gt_one`, `kmBeta_le_one_of_not_closedBall_subset`,
  `exact_km_infDist_le_and_exists_tendsto_of_kmBeta_le_one`,
  `exact_km_exists_convergesRLinearlyTo_of_kmBeta_le_one`,
  `exact_km_infDist_le_max_and_exists_tendsto`, `exact_km_exists_convergesRLinearlyTo_max`.

## Formalization Notes

Two statement discrepancies in Section 4 of `arXiv:2203.10720v2` are documented with compiling
counterexamples and repaired statements:
1. (iii)(b) (`main.tex:1281–1286`): divides $\varepsilon_i$ by
   $\rho^i$ under $\rho := \sup_{k \in \mathbb{N}} \rho_k < 1$ without excluding $\rho = 0$.
   When $\beta_k = 1$ for every $k$ (for instance on $\mathbb{R}$ with $T_k = 0$,
   $\alpha_k = 1/2$, $\lambda_k = 1$, $C = \{0\}$, $\gamma_k = 1$, $\delta_k = 1$, $\tau = 1/2$,
   $x_0 = 0$, and a single nonzero error at $k = 1$), $\rho_k = 0$ for all $k$ so $\rho = 0$,
   while $\varepsilon_1 > 0$ yields $\mathrm{dist}^2(x_2, C) = \varepsilon_1 > 0$
   (`counterexample_prop_Tkdistlinear_rho_zero`). Repaired via the division-free bound
   $\mathrm{dist}^2(x_{k+1}, C) \le \rho^{k+1}\mathrm{dist}^2(x_0, C) +
   \sum_{i=0}^k \rho^{k-i}\varepsilon_i$ for all $\rho \in [0, 1)$
   (`infDist_sq_le_pow_sup_kmPiecewiseRho_divFree`) and via the $\rho^k$-factored bound and
   $R$-linear convergence criterion under $0 < \rho < 1$
   (`infDist_sq_le_pow_sup_kmPiecewiseRho_of_pos`,
   `convergesRLinearlyTo_infDist_sq_of_pos_sup_kmPiecewiseRho`).
2. (i)–(ii) (`main.tex:1336–1362`, proof line 1365): concludes
   $1 - \beta_k \ge 0$ from $\mathrm{dist}^2(x_{k+1}, C) \le (1 - \beta_k)\mathrm{dist}^2(x_k, C)$
   when $e_k = 0$ and $\eta_k = 0$. When $x_k \in C$, $\mathrm{dist}^2(x_k, C) = 0$ so this
   inequality holds for arbitrary $\beta_k$; in particular, on $\mathbb{R}$ with $C = [-2, 2]$,
   $T_k = P_C$, $\alpha_k = 1/2$, $\lambda_k = 1$, $\bar{x} = 0$, $\delta_k = 1$,
   $\gamma_k = 1/2$, and $x_0 = 0$, the closed ball $B[\bar{x}; \delta_k] \subseteq C$ satisfies
   metric subregularity with $\gamma_k = 1/2$ while $\beta_0 = 4 > 1$ and
   $1 - \beta_0 = -3 \notin [0, 1]$ (`counterexample_cor_Tkdistlinear_beta_gt_one`). Repaired by
   showing $\beta_k \le 1$ whenever $B[\bar{x}; \delta_k] \not\subseteq C$
   (`kmBeta_le_one_of_not_closedBall_subset`), proving the exact statement under explicit
   $\forall k,\, \beta_k \le 1$ (`exact_km_infDist_le_and_exists_tendsto_of_kmBeta_le_one`,
   `exact_km_exists_convergesRLinearlyTo_of_kmBeta_le_one`), and proving the unconditional
   statement with $\max(1 - \beta_k, 0)$ (`exact_km_infDist_le_max_and_exists_tendsto`,
   `exact_km_exists_convergesRLinearlyTo_max`).
-/

@[expose] public section

open Filter Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2203_10720

/-! ### Iteration Scheme, Auxiliary Quantities, and Common Fixed Points -/

section IterationAndAuxiliaries

/-- Inexact non-stationary Krasnosel'skiĭ–Mann iteration sequence generated from $x_0 \in E$ by
$x_{k+1} = (1 - \lambda_k) x_k + \lambda_k T_k x_k + \eta_k e_k$. -/
def nonstationaryInexactKM {E : Type*} [AddCommGroup E] [Module ℝ E]
    (T : ℕ → E → E) (lam η : ℕ → ℝ) (e : ℕ → E) (x₀ : E) : ℕ → E
  | 0 => x₀
  | k + 1 => inexactRelaxedStep (lam k) (η k) (T k)
      (nonstationaryInexactKM T lam η e x₀ k) (e k)

/-- Definitional recursion formula for `nonstationaryInexactKM`. -/
theorem nonstationaryInexactKM_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (T : ℕ → E → E) (lam η : ℕ → ℝ) (e : ℕ → E) (x₀ : E) (k : ℕ) :
    nonstationaryInexactKM T lam η e x₀ k =
      match k with
      | 0 => x₀
      | k + 1 => inexactRelaxedStep (lam k) (η k) (T k)
          (nonstationaryInexactKM T lam η e x₀ k) (e k) := by cases k <;> rfl

@[simp, grind =]
theorem nonstationaryInexactKM_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    (T : ℕ → E → E) (lam η : ℕ → ℝ) (e : ℕ → E) (x₀ : E) :
    nonstationaryInexactKM T lam η e x₀ 0 = x₀ := rfl

@[simp, grind =]
theorem nonstationaryInexactKM_succ {E : Type*} [AddCommGroup E] [Module ℝ E]
    (T : ℕ → E → E) (lam η : ℕ → ℝ) (e : ℕ → E) (x₀ : E) (k : ℕ) :
    nonstationaryInexactKM T lam η e x₀ (k + 1) =
      inexactRelaxedStep (lam k) (η k) (T k) (nonstationaryInexactKM T lam η e x₀ k) (e k) := rfl

/-- Explicit affine-perturbation expansion
$x_{k+1} = (1 - \lambda_k) x_k + \lambda_k T_k x_k + \eta_k e_k$ of `nonstationaryInexactKM`. -/
theorem nonstationaryInexactKM_succ_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    (T : ℕ → E → E) (lam η : ℕ → ℝ) (e : ℕ → E) (x₀ : E) (k : ℕ) :
    nonstationaryInexactKM T lam η e x₀ (k + 1) =
      (1 - lam k) • nonstationaryInexactKM T lam η e x₀ k +
        lam k • T k (nonstationaryInexactKM T lam η e x₀ k) + η k • e k := rfl

/-- Exact relaxed companion step $y_k = (1 - \lambda_k) x_k + \lambda_k T_k x_k$ along the inexact
non-stationary Krasnosel'skiĭ–Mann trajectory $x_k$. -/
def kmExactStep {E : Type*} [AddCommGroup E] [Module ℝ E]
    (T : ℕ → E → E) (lam η : ℕ → ℝ) (e : ℕ → E) (x₀ : E) (k : ℕ) : E :=
  krasnoselskiiAvg (lam k) (T k) (nonstationaryInexactKM T lam η e x₀ k)

/-- Definitional unfolding of `kmExactStep`. -/
theorem kmExactStep_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (T : ℕ → E → E) (lam η : ℕ → ℝ) (e : ℕ → E) (x₀ : E) :
    kmExactStep T lam η e x₀ =
      fun k ↦ krasnoselskiiAvg (lam k) (T k) (nonstationaryInexactKM T lam η e x₀ k) := rfl

@[simp, grind =]
theorem kmExactStep_apply {E : Type*} [AddCommGroup E] [Module ℝ E]
    (T : ℕ → E → E) (lam η : ℕ → ℝ) (e : ℕ → E) (x₀ : E) (k : ℕ) :
    kmExactStep T lam η e x₀ k =
      (1 - lam k) • nonstationaryInexactKM T lam η e x₀ k +
        lam k • T k (nonstationaryInexactKM T lam η e x₀ k) := rfl

/-- Squared-distance perturbation term
$\varepsilon_k = \eta_k \|e_k\| (2 \|y_k - P_C x_k\| + \eta_k \|e_k\|)$ associated with $C$. -/
noncomputable def kmPerturbError {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (C : Set H) (T : ℕ → H → H) (lam η : ℕ → ℝ) (e : ℕ → H) (x₀ : H) (k : ℕ) : ℝ :=
  η k * ‖e k‖ * (2 * ‖kmExactStep T lam η e x₀ k -
    Metric.nearestPointProj C (nonstationaryInexactKM T lam η e x₀ k)‖ + η k * ‖e k‖)

/-- Definitional unfolding of `kmPerturbError`. -/
theorem kmPerturbError_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (C : Set H) (T : ℕ → H → H) (lam η : ℕ → ℝ) (e : ℕ → H) (x₀ : H) (k : ℕ) :
    kmPerturbError C T lam η e x₀ k = η k * ‖e k‖ * (2 * ‖kmExactStep T lam η e x₀ k -
      Metric.nearestPointProj C (nonstationaryInexactKM T lam η e x₀ k)‖ + η k * ‖e k‖) := rfl

/-- Nonnegativity of `kmPerturbError` when $\eta_k \ge 0$. -/
theorem kmPerturbError_nonneg {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {C : Set H} {T : ℕ → H → H} {lam η : ℕ → ℝ} {e : ℕ → H} {x₀ : H}
    {k : ℕ} (hη : 0 ≤ η k) : 0 ≤ kmPerturbError C T lam η e x₀ k := by
  rw [kmPerturbError_def]; positivity

/-- Vanishing of `kmPerturbError` at step $k$ when $\eta_k = 0$ or $e_k = 0$. -/
theorem kmPerturbError_eq_zero_of_zero {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (C : Set H) (T : ℕ → H → H) (lam η : ℕ → ℝ) (e : ℕ → H) (x₀ : H)
    {k : ℕ} (h : η k = 0 ∨ e k = 0) : kmPerturbError C T lam η e x₀ k = 0 := by
  rw [kmPerturbError_def]
  rcases h with hη | he
  · simp [hη]
  · simp [he]

/-- Squared-distance dissipation ratio $\beta_k = \lambda_k (1 / \alpha_k - \lambda_k) /
\gamma_k^2$. -/
noncomputable def kmBeta (α lam γ : ℕ → ℝ) (k : ℕ) : ℝ := lam k * (1 / α k - lam k) / (γ k) ^ 2

/-- Definitional unfolding of `kmBeta`. -/
theorem kmBeta_def (α lam γ : ℕ → ℝ) (k : ℕ) :
    kmBeta α lam γ k = lam k * (1 / α k - lam k) / (γ k) ^ 2 := rfl

/-- Nonnegativity of `kmBeta α lam γ k` when $\lambda_k \in [0, 1 / \alpha_k]$. -/
theorem kmBeta_nonneg {α lam : ℕ → ℝ} (γ : ℕ → ℝ) {k : ℕ} (hlam : lam k ∈ Set.Icc 0 (1 / α k)) :
    0 ≤ kmBeta α lam γ k :=
  div_nonneg (mul_nonneg hlam.1 (sub_nonneg.mpr hlam.2)) (sq_nonneg _)

/-- Piecewise contraction factor $\rho_k = 1 - \beta_k$ for $\beta_k \le 1$ and
$\rho_k = 1 / (1 + \beta_k)$ for $\beta_k > 1$. -/
noncomputable def kmPiecewiseRho (α lam γ : ℕ → ℝ) (k : ℕ) : ℝ :=
  if kmBeta α lam γ k ≤ 1 then 1 - kmBeta α lam γ k else 1 / (1 + kmBeta α lam γ k)

/-- Definitional unfolding of `kmPiecewiseRho`. -/
theorem kmPiecewiseRho_def (α lam γ : ℕ → ℝ) (k : ℕ) :
    kmPiecewiseRho α lam γ k =
      if kmBeta α lam γ k ≤ 1 then 1 - kmBeta α lam γ k else 1 / (1 + kmBeta α lam γ k) := rfl

/-- For $\lambda_k \in [0, 1 / \alpha_k]$, `kmPiecewiseRho α lam γ k ∈ [0, 1]`. -/
theorem kmPiecewiseRho_mem_Icc {α lam : ℕ → ℝ} (γ : ℕ → ℝ) {k : ℕ}
    (hlam : lam k ∈ Set.Icc 0 (1 / α k)) : kmPiecewiseRho α lam γ k ∈ Set.Icc (0 : ℝ) 1 := by
  have hβ0 : 0 ≤ kmBeta α lam γ k := kmBeta_nonneg γ hlam
  rw [kmPiecewiseRho_def]; split_ifs with hβ1
  · exact ⟨by linarith, by linarith⟩
  · push Not at hβ1; exact ⟨by positivity, (div_le_one (by linarith)).mpr (by linarith)⟩

/-- Pointwise domination $1 - \beta_k \le \rho_k$ for all $k \in \mathbb{N}$. -/
theorem one_sub_kmBeta_le_kmPiecewiseRho (α lam γ : ℕ → ℝ) (k : ℕ) :
    1 - kmBeta α lam γ k ≤ kmPiecewiseRho α lam γ k := by
  rw [kmPiecewiseRho_def]; split_ifs with hβ1
  · exact le_rfl
  · push Not at hβ1
    exact (le_div_iff₀ (by linarith)).mpr (by nlinarith [sq_nonneg (kmBeta α lam γ k)])

/-- Closedness of the common fixed-point set $\bigcap_{k \in \mathbb{N}} \mathrm{Fix}\, T_k$ of a
family of $\alpha_k$-averaged operators on a real inner product space. -/
theorem isClosed_iInter_fixedPoints_of_isAveragedOn {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {α : ℕ → ℝ} {T : ℕ → H → H}
    (hT : ∀ k, Optimization.IsAveragedOn (α k) Set.univ (T k)) :
    IsClosed (⋂ k : ℕ, Function.fixedPoints (T k)) := by
  refine isClosed_iInter fun k ↦ ?_
  have hqne := Optimization.IsQuasiNonexpansiveOn.of_isNonexpansiveOn (hT k).isNonexpansiveOn
  simpa [fixedPointsOn_univ] using hqne.isClosed_fixedPointsOn isClosed_univ

/-- Convexity of the common fixed-point set $\bigcap_{k \in \mathbb{N}} \mathrm{Fix}\, T_k$ of a
family of $\alpha_k$-averaged operators on a real inner product space. -/
theorem convex_iInter_fixedPoints_of_isAveragedOn {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {α : ℕ → ℝ} {T : ℕ → H → H}
    (hT : ∀ k, Optimization.IsAveragedOn (α k) Set.univ (T k)) :
    Convex ℝ (⋂ k : ℕ, Function.fixedPoints (T k)) := by
  refine convex_iInter fun k ↦ ?_
  have hqne := Optimization.IsQuasiNonexpansiveOn.of_isNonexpansiveOn (hT k).isNonexpansiveOn
  simpa [fixedPointsOn_univ] using hqne.convex_fixedPointsOn convex_univ

end IterationAndAuxiliaries

/-! ### Quasi-Fejér Boundedness and Residual Summability -/

section KMBasicAndInfDist

private lemma ereal_pos_liminf_iff_exists_eventually_ge {u : ℕ → ℝ} :
    (0 : EReal) < Filter.liminf (fun k : ℕ ↦ (u k : EReal)) atTop ↔
      ∃ c > (0 : ℝ), ∀ᶠ k : ℕ in atTop, c ≤ u k := by
  constructor
  · intro hpos
    generalize hL : Filter.liminf (fun k : ℕ ↦ (u k : EReal)) atTop = L at hpos
    have hex : ∃ c > (0 : ℝ), (c : EReal) < L := by
      induction L using EReal.rec with
      | bot => exact absurd hpos (not_lt_of_ge bot_le)
      | coe m =>
        have hm : 0 < m := EReal.coe_pos.mp hpos
        exact ⟨m / 2, by linarith, EReal.coe_lt_coe_iff.mpr (by linarith)⟩
      | top => exact ⟨1, zero_lt_one, EReal.coe_lt_top 1⟩
    obtain ⟨c, hc0, hcL⟩ := hex
    rw [← hL] at hcL
    exact ⟨c, hc0, (Filter.eventually_lt_of_lt_liminf hcL
      (isBoundedUnder_of ⟨⊥, fun _ ↦ bot_le⟩)).mono fun _ hk ↦ (EReal.coe_lt_coe_iff.mp hk).le⟩
  · rintro ⟨c, hc0, hev⟩
    have hcobdd : IsCoboundedUnder (· ≥ ·) atTop (fun k : ℕ ↦ (u k : EReal)) :=
      IsCoboundedUnder.of_frequently_le
        (Eventually.of_forall fun _ ↦ (le_top : _ ≤ (⊤ : EReal))).frequently
    exact (EReal.coe_pos.mpr hc0).trans_le
      (Filter.le_liminf_of_le hcobdd (hev.mono fun _ hk ↦ EReal.coe_le_coe_iff.mpr hk))

private lemma ereal_limsup_lt_coe_exists_eventually_le {u : ℕ → ℝ} {c : ℝ}
    (hlt : Filter.limsup (fun k : ℕ ↦ (u k : EReal)) atTop < (c : EReal)) :
    ∃ r < c, ∀ᶠ k : ℕ in atTop, u k ≤ r := by
  generalize hM : Filter.limsup (fun k : ℕ ↦ (u k : EReal)) atTop = M at hlt
  have hex : ∃ r : ℝ, r < c ∧ M < (r : EReal) := by
    induction M using EReal.rec with
    | bot => exact ⟨c - 1, by linarith, EReal.bot_lt_coe (c - 1)⟩
    | coe m =>
      have hmc : m < c := EReal.coe_lt_coe_iff.mp hlt
      exact ⟨(m + c) / 2, by linarith, EReal.coe_lt_coe_iff.mpr (by linarith)⟩
    | top => exact absurd hlt (not_lt_of_ge le_top)
  obtain ⟨r, hrc, hMr⟩ := hex
  rw [← hM] at hMr
  exact ⟨r, hrc, (Filter.eventually_lt_of_limsup_lt hMr
    (isBoundedUnder_of ⟨⊤, fun _ ↦ le_top⟩)).mono fun _ hk ↦ (EReal.coe_lt_coe_iff.mp hk).le⟩

section InnerProductKM

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma norm_km_succ_sub_le_step {α lam η : ℕ → ℝ} {T : ℕ → H → H} (e : ℕ → H) (x₀ : H)
    {xBar : H} (hlam : ∀ k, lam k ∈ Set.Icc 0 (1 / α k)) (hη : ∀ k, 0 ≤ η k)
    (hT : ∀ k, Optimization.IsAveragedOn (α k) Set.univ (T k))
    (hxBar : xBar ∈ ⋂ k, Function.fixedPoints (T k)) (k : ℕ) :
    ‖nonstationaryInexactKM T lam η e x₀ (k + 1) - xBar‖ ≤
      ‖nonstationaryInexactKM T lam η e x₀ k - xBar‖ + η k * ‖e k‖ := by
  set xk := nonstationaryInexactKM T lam η e x₀ k
  set yk := krasnoselskiiAvg (lam k) (T k) xk
  have hyk : ‖yk - xBar‖ ≤ ‖xk - xBar‖ :=
    (hT k).norm_krasnoselskiiAvg_sub_le (hlam k).1 (hlam k).2 xk (Set.mem_iInter.mp hxBar k)
  have hdecomp : nonstationaryInexactKM T lam η e x₀ (k + 1) - xBar = (yk - xBar) + η k • e k := by
    simp only [nonstationaryInexactKM_succ, inexactRelaxedStep_eq_krasnoselskiiAvg_add, yk, xk]
    abel
  rw [hdecomp]
  exact ((norm_add_le _ _).trans_eq (by rw [norm_smul_of_nonneg (hη k)])).trans (by linarith)

private lemma norm_nonstationaryInexactKM_sub_le_range {α lam η : ℕ → ℝ} {T : ℕ → H → H}
    (e : ℕ → H) (x₀ : H) {xBar : H}
    (hlam : ∀ k, lam k ∈ Set.Icc 0 (1 / α k)) (hη : ∀ k, 0 ≤ η k)
    (hT : ∀ k, Optimization.IsAveragedOn (α k) Set.univ (T k))
    (hxBar : xBar ∈ ⋂ k, Function.fixedPoints (T k)) (k : ℕ) :
    ‖nonstationaryInexactKM T lam η e x₀ k - xBar‖ ≤
      ‖x₀ - xBar‖ + ∑ i ∈ Finset.range k, η i * ‖e i‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]; linarith [norm_km_succ_sub_le_step e x₀ hlam hη hT hxBar k]

/-- Finite-horizon error-accumulation bound for the inexact non-stationary Krasnosel'skiĭ–Mann
iteration relative to any $\bar{x} \in \bigcap_{k \in \mathbb{N}} \mathrm{Fix}\, T_k$:
$\|x_{k+1} - \bar{x}\| \le \|x_0 - \bar{x}\| + \sum_{i=0}^k \eta_i \|e_i\|$. -/
theorem norm_nonstationaryInexactKM_sub_le {α lam η : ℕ → ℝ} {T : ℕ → H → H} (e : ℕ → H)
    (x₀ : H) {xBar : H} (hlam : ∀ k, lam k ∈ Set.Icc 0 (1 / α k)) (hη : ∀ k, 0 ≤ η k)
    (hT : ∀ k, Optimization.IsAveragedOn (α k) Set.univ (T k))
    (hxBar : xBar ∈ ⋂ k, Function.fixedPoints (T k)) (k : ℕ) :
    ‖nonstationaryInexactKM T lam η e x₀ (k + 1) - xBar‖ ≤
      ‖x₀ - xBar‖ + ∑ i ∈ Finset.range (k + 1), η i * ‖e i‖ :=
  norm_nonstationaryInexactKM_sub_le_range e x₀ hlam hη hT hxBar (k + 1)

/-- Uniform series bound $\|x_k - \bar{x}\| \le \|x_0 - \bar{x}\| + \sum_{i=0}^\infty \eta_i
\|e_i\|$ for all $k \in \mathbb{N}$ when $\sum_{i=0}^\infty \eta_i \|e_i\| < \infty$. -/
theorem norm_nonstationaryInexactKM_sub_le_tsum {α lam η : ℕ → ℝ} {T : ℕ → H → H} (e : ℕ → H)
    (x₀ : H) {xBar : H} (hlam : ∀ k, lam k ∈ Set.Icc 0 (1 / α k)) (hη : ∀ k, 0 ≤ η k)
    (hT : ∀ k, Optimization.IsAveragedOn (α k) Set.univ (T k))
    (hxBar : xBar ∈ ⋂ k, Function.fixedPoints (T k))
    (he_sum : Summable (fun i ↦ η i * ‖e i‖)) (k : ℕ) :
    ‖nonstationaryInexactKM T lam η e x₀ k - xBar‖ ≤ ‖x₀ - xBar‖ + ∑' i, η i * ‖e i‖ := by
  linarith [norm_nonstationaryInexactKM_sub_le_range e x₀ hlam hη hT hxBar k,
    he_sum.sum_le_tsum (Finset.range k) fun i _ ↦ mul_nonneg (hη i) (norm_nonneg _)]

/-- Convergence of the anchor distances $\|x_k - \bar{x}\|$ to a finite nonnegative limit for every
$\bar{x} \in \bigcap_{k \in \mathbb{N}} \mathrm{Fix}\, T_k$ when
$\sum_{i=0}^\infty \eta_i \|e_i\| < \infty$. -/
theorem exists_tendsto_norm_nonstationaryInexactKM_sub {α lam η : ℕ → ℝ} {T : ℕ → H → H}
    (e : ℕ → H) (x₀ : H) {xBar : H}
    (hlam : ∀ k, lam k ∈ Set.Icc 0 (1 / α k)) (hη : ∀ k, 0 ≤ η k)
    (hT : ∀ k, Optimization.IsAveragedOn (α k) Set.univ (T k))
    (hxBar : xBar ∈ ⋂ k, Function.fixedPoints (T k))
    (he_sum : Summable (fun i ↦ η i * ‖e i‖)) :
    ∃ l ≥ 0, Tendsto (fun k ↦ ‖nonstationaryInexactKM T lam η e x₀ k - xBar‖) atTop (𝓝 l) := by
  refine robbins_siegmund_exists_tendsto (α := fun _ ↦ 0) (b := fun _ ↦ 0)
    (ε := fun i ↦ η i * ‖e i‖)
    (fun _ ↦ norm_nonneg _) (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)
    (fun i ↦ mul_nonneg (hη i) (norm_nonneg _)) (fun k ↦ ?_) summable_zero he_sum
  simpa using norm_km_succ_sub_le_step e x₀ hlam hη hT hxBar k

/-- Weighted squared-residual summability
$\sum_{k=0}^\infty \lambda_k (1 / \alpha_k - \lambda_k) \|x_k - T_k x_k\|^2 < \infty$ under
nonempty common fixed-point set and $\sum_{k=0}^\infty \eta_k \|e_k\| < \infty$. -/
theorem summable_km_residual_weighted_sq {α lam η : ℕ → ℝ} {T : ℕ → H → H} (e : ℕ → H) (x₀ : H)
    (hlam : ∀ k, lam k ∈ Set.Icc 0 (1 / α k)) (hη : ∀ k, 0 ≤ η k)
    (hT : ∀ k, Optimization.IsAveragedOn (α k) Set.univ (T k))
    (hfix : (⋂ k, Function.fixedPoints (T k)).Nonempty)
    (he_sum : Summable (fun k ↦ η k * ‖e k‖)) :
    Summable (fun k ↦ lam k * (1 / α k - lam k) *
      ‖nonstationaryInexactKM T lam η e x₀ k -
        T k (nonstationaryInexactKM T lam η e x₀ k)‖ ^ 2) := by
  obtain ⟨xBar, hxBar⟩ := hfix
  set x := nonstationaryInexactKM T lam η e x₀
  set S : ℝ := ∑' i, η i * ‖e i‖
  set B : ℝ := ‖x₀ - xBar‖ + S
  let b : ℕ → ℝ := fun k ↦ lam k * (1 / α k - lam k) * ‖x k - T k (x k)‖ ^ 2
  let δ : ℕ → ℝ := fun k ↦ η k * ‖e k‖ * (2 * ‖krasnoselskiiAvg (lam k) (T k) (x k) - xBar‖ +
    η k * ‖e k‖)
  have hb_nn : ∀ k, 0 ≤ b k := fun k ↦
    mul_nonneg (mul_nonneg (hlam k).1 (sub_nonneg.mpr (hlam k).2)) (sq_nonneg _)
  have hδ_nn : ∀ k, 0 ≤ δ k := fun k ↦ by
    dsimp only [δ]
    have := hη k
    positivity
  have hδ_le : ∀ k, δ k ≤ (2 * B + S) * (η k * ‖e k‖) := fun k ↦ by
    have hxFix : xBar ∈ Function.fixedPoints (T k) := Set.mem_iInter.mp hxBar k
    have hyk : ‖krasnoselskiiAvg (lam k) (T k) (x k) - xBar‖ ≤ B :=
      ((hT k).norm_krasnoselskiiAvg_sub_le (hlam k).1 (hlam k).2 (x k) hxFix).trans
        (norm_nonstationaryInexactKM_sub_le_tsum e x₀ hlam hη hT hxBar he_sum k)
    have hηe_le : η k * ‖e k‖ ≤ S :=
      he_sum.le_tsum k fun i _ ↦ mul_nonneg (hη i) (norm_nonneg _)
    have hηe_nn : 0 ≤ η k * ‖e k‖ := mul_nonneg (hη k) (norm_nonneg _)
    dsimp only [δ]
    nlinarith
  have hδ_sum : Summable δ :=
    Summable.of_nonneg_of_le hδ_nn hδ_le (he_sum.mul_left (2 * B + S))
  have hrec : ∀ k, ‖x (k + 1) - xBar‖ ^ 2 ≤ ‖x k - xBar‖ ^ 2 - b k + δ k := fun k ↦
    norm_inexactRelaxedStep_sub_sq_le (hT k) (hlam k).1 (hη k) (x k) (e k)
      (Set.mem_iInter.mp hxBar k)
  exact (quasi_fejer_additive (u := fun k ↦ ‖x k - xBar‖ ^ 2) (fun _ ↦ sq_nonneg _) hb_nn hδ_nn
    hrec hδ_sum).1

/-- Sufficient asymptotic relaxation condition: if $\alpha_k \in (0, 1]$,
$\limsup_{k \to \infty} \alpha_k > 0$, $\liminf_{k \to \infty} \lambda_k > 0$ in `EReal`, and
$\limsup_{k \to \infty} \lambda_k < 1 / \limsup_{k \to \infty} \alpha_k$ in `EReal`, then
$\liminf_{k \to \infty} \lambda_k (1 / \alpha_k - \lambda_k) > 0$ in `EReal`. -/
theorem pos_liminf_mul_sub_of_pos_liminf_and_limsup_lt {α lam : ℕ → ℝ}
    (hα : ∀ k, α k ∈ Set.Ioc (0 : ℝ) 1)
    (hα_limsup : 0 < Filter.limsup α atTop)
    (hlam_liminf : (0 : EReal) < Filter.liminf (fun k ↦ (lam k : EReal)) atTop)
    (hlam_limsup : Filter.limsup (fun k ↦ (lam k : EReal)) atTop <
      ((1 / Filter.limsup α atTop : ℝ) : EReal)) :
    (0 : EReal) <
      Filter.liminf (fun k ↦ ((lam k * (1 / α k - lam k) : ℝ) : EReal)) atTop := by
  obtain ⟨c₁, hc₁, hev_ge⟩ := ereal_pos_liminf_iff_exists_eventually_ge.mp hlam_liminf
  obtain ⟨r, hr_lt, hev_le⟩ := ereal_limsup_lt_coe_exists_eventually_le hlam_limsup
  obtain ⟨K₀, hK₀⟩ := (hev_ge.and hev_le).exists
  have hr_pos : 0 < r := hc₁.trans_le (hK₀.1.trans hK₀.2)
  set A := Filter.limsup α atTop
  have hA_lt : A < 1 / r := by
    rw [lt_div_iff₀ hr_pos, mul_comm]
    exact (lt_div_iff₀ hα_limsup).mp hr_lt
  set A₁ : ℝ := (A + 1 / r) / 2
  have hA₁_gt : A < A₁ := by dsimp only [A₁]; linarith
  have hA₁_lt : A₁ < 1 / r := by dsimp only [A₁]; linarith
  have hA₁_pos : 0 < A₁ := hα_limsup.trans hA₁_gt
  have hα_bdd : IsBoundedUnder (· ≤ ·) atTop α := isBoundedUnder_of ⟨1, fun k ↦ (hα k).2⟩
  have hev_α : ∀ᶠ k in atTop, α k < A₁ := Filter.eventually_lt_of_limsup_lt hA₁_gt hα_bdd
  have hgap_pos : 0 < 1 / A₁ - r := by
    have : r < 1 / A₁ := by
      rw [lt_div_iff₀ hA₁_pos, mul_comm]
      exact (lt_div_iff₀ hr_pos).mp hA₁_lt
    linarith
  refine ereal_pos_liminf_iff_exists_eventually_ge.mpr ⟨c₁ * (1 / A₁ - r), mul_pos hc₁ hgap_pos, ?_⟩
  filter_upwards [hev_ge, hev_le, hev_α] with k hk_ge hk_le hk_α
  have hinv_le : 1 / A₁ ≤ 1 / α k := one_div_le_one_div_of_le (hα k).1 hk_α.le
  have hsub_ge : 1 / A₁ - r ≤ 1 / α k - lam k := by linarith
  exact mul_le_mul hk_ge hsub_ge hgap_pos.le (hc₁.le.trans hk_ge)

/-- Unweighted squared-residual summability $\sum_{k=0}^\infty \|x_k - T_k x_k\|^2 < \infty$ and
asymptotic regularity $\|x_k - T_k x_k\| \to 0$ when
$\liminf_{k \to \infty} \lambda_k (1 / \alpha_k - \lambda_k) > 0$ in `EReal` and
$\sum_{k=0}^\infty \eta_k \|e_k\| < \infty$. -/
theorem summable_and_tendsto_km_residual_sq {α lam η : ℕ → ℝ} {T : ℕ → H → H} (e : ℕ → H) (x₀ : H)
    (hlam : ∀ k, lam k ∈ Set.Icc 0 (1 / α k)) (hη : ∀ k, 0 ≤ η k)
    (hT : ∀ k, Optimization.IsAveragedOn (α k) Set.univ (T k))
    (hfix : (⋂ k, Function.fixedPoints (T k)).Nonempty)
    (he_sum : Summable (fun k ↦ η k * ‖e k‖))
    (hliminf : (0 : EReal) <
      Filter.liminf (fun k ↦ ((lam k * (1 / α k - lam k) : ℝ) : EReal)) atTop) :
    Summable (fun k ↦ ‖nonstationaryInexactKM T lam η e x₀ k -
        T k (nonstationaryInexactKM T lam η e x₀ k)‖ ^ 2) ∧
      Tendsto (fun k ↦ ‖nonstationaryInexactKM T lam η e x₀ k -
        T k (nonstationaryInexactKM T lam η e x₀ k)‖) atTop (𝓝 0) := by
  set x := nonstationaryInexactKM T lam η e x₀
  have hw_sum := summable_km_residual_weighted_sq e x₀ hlam hη hT hfix he_sum
  obtain ⟨c, hc0, hev⟩ := ereal_pos_liminf_iff_exists_eventually_ge.mp hliminf
  obtain ⟨K, hK⟩ := eventually_atTop.mp hev
  have hsum : Summable (fun k ↦ ‖x k - T k (x k)‖ ^ 2) := by
    rw [← summable_nat_add_iff K]
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun m ↦ ?_)
      (((summable_nat_add_iff K).mpr hw_sum).mul_left c⁻¹)
    have hcm : c ≤ lam (m + K) * (1 / α (m + K) - lam (m + K)) := hK (m + K) (Nat.le_add_left K m)
    have hmul : c * ‖x (m + K) - T (m + K) (x (m + K))‖ ^ 2 ≤
        lam (m + K) * (1 / α (m + K) - lam (m + K)) *
          ‖x (m + K) - T (m + K) (x (m + K))‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hcm (sq_nonneg _)
    exact (le_inv_mul_iff₀ hc0).mpr hmul
  have hlim_sq : Tendsto (fun k ↦ ‖x k - T k (x k)‖ ^ 2) atTop (𝓝 0) := hsum.tendsto_atTop_zero
  have hlim_norm : Tendsto (fun k ↦ ‖x k - T k (x k)‖) atTop (𝓝 0) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hlim_sq
    rw [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun k ↦ Real.sqrt_sq (norm_nonneg _)
  exact ⟨hsum, hlim_norm⟩

end InnerProductKM

section HilbertInfDist

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- One-step squared-distance recurrence to $C = \bigcap_{k \in \mathbb{N}} \mathrm{Fix}\, T_k$:
$\mathrm{infDist}(x_{k+1}, C)^2 \le \mathrm{infDist}(x_k, C)^2 -
\lambda_k (1 / \alpha_k - \lambda_k) \|x_k - T_k x_k\|^2 + \varepsilon_k$. -/
theorem infDist_nonstationaryInexactKM_succ_sq_le {α lam η : ℕ → ℝ} {T : ℕ → H → H} (e : ℕ → H)
    (x₀ : H)
    (hlam : ∀ k, lam k ∈ Set.Icc 0 (1 / α k)) (hη : ∀ k, 0 ≤ η k)
    (hT : ∀ k, Optimization.IsAveragedOn (α k) Set.univ (T k))
    (hC : (⋂ k, Function.fixedPoints (T k)).Nonempty) (k : ℕ) :
    let C := ⋂ i, Function.fixedPoints (T i)
    Metric.infDist (nonstationaryInexactKM T lam η e x₀ (k + 1)) C ^ 2 ≤
      Metric.infDist (nonstationaryInexactKM T lam η e x₀ k) C ^ 2 -
        lam k * (1 / α k - lam k) *
          ‖nonstationaryInexactKM T lam η e x₀ k -
            T k (nonstationaryInexactKM T lam η e x₀ k)‖ ^ 2 +
        kmPerturbError C T lam η e x₀ k := by
  intro C
  have hC_cl : IsClosed C := isClosed_iInter_fixedPoints_of_isAveragedOn hT
  have hC_cv : Convex ℝ C := convex_iInter_fixedPoints_of_isAveragedOn hT
  set xk := nonstationaryInexactKM T lam η e x₀ k
  set pk := Metric.nearestPointProj C xk
  have hpk_mem : pk ∈ C := nearestPointProj_mem_of_isClosed_convex hC hC_cl hC_cv xk
  have hpk_fix : pk ∈ Function.fixedPoints (T k) := Set.mem_iInter.mp hpk_mem k
  have hdist_xk : ‖xk - pk‖ = Metric.infDist xk C :=
    norm_sub_nearestPointProj_eq_infDist hC hC_cl hC_cv xk
  have hinf_le : Metric.infDist (nonstationaryInexactKM T lam η e x₀ (k + 1)) C ≤
      ‖nonstationaryInexactKM T lam η e x₀ (k + 1) - pk‖ := by
    simpa [dist_eq_norm] using Metric.infDist_le_dist_of_mem hpk_mem
  have hsq_le : Metric.infDist (nonstationaryInexactKM T lam η e x₀ (k + 1)) C ^ 2 ≤
      ‖nonstationaryInexactKM T lam η e x₀ (k + 1) - pk‖ ^ 2 :=
    pow_le_pow_left₀ Metric.infDist_nonneg hinf_le 2
  have hstep :=
    norm_inexactRelaxedStep_sub_sq_le (hT k) (hlam k).1 (hη k) xk (e k) hpk_fix
  rw [hdist_xk] at hstep
  exact hsq_le.trans hstep

/-- Summability of `kmPerturbError C T lam η e x₀` for $C = \bigcap_{k \in \mathbb{N}}
\mathrm{Fix}\, T_k$ whenever $C$ is nonempty and $\sum_{k=0}^\infty \eta_k \|e_k\| < \infty$. -/
theorem summable_kmPerturbError {α lam η : ℕ → ℝ} {T : ℕ → H → H} (e : ℕ → H) (x₀ : H)
    (hlam : ∀ k, lam k ∈ Set.Icc 0 (1 / α k)) (hη : ∀ k, 0 ≤ η k)
    (hT : ∀ k, Optimization.IsAveragedOn (α k) Set.univ (T k))
    (hC : (⋂ k, Function.fixedPoints (T k)).Nonempty)
    (he_sum : Summable (fun k ↦ η k * ‖e k‖)) :
    Summable (kmPerturbError (⋂ i, Function.fixedPoints (T i)) T lam η e x₀) := by
  set C := ⋂ i, Function.fixedPoints (T i)
  have hC_cl : IsClosed C := isClosed_iInter_fixedPoints_of_isAveragedOn hT
  have hC_cv : Convex ℝ C := convex_iInter_fixedPoints_of_isAveragedOn hT
  obtain ⟨xBar, hxBar⟩ := id hC
  set S : ℝ := ∑' i, η i * ‖e i‖
  set B : ℝ := ‖x₀ - xBar‖ + S
  refine Summable.of_nonneg_of_le
    (fun k ↦ kmPerturbError_nonneg (C := C) (T := T) (lam := lam) (e := e) (x₀ := x₀) (hη k))
    (fun k ↦ ?_) (he_sum.mul_left (2 * B + S))
  set xk := nonstationaryInexactKM T lam η e x₀ k
  set pk := Metric.nearestPointProj C xk
  have hpk_mem : pk ∈ C := nearestPointProj_mem_of_isClosed_convex hC hC_cl hC_cv xk
  have hpk_fix : pk ∈ Function.fixedPoints (T k) := Set.mem_iInter.mp hpk_mem k
  have hy_le : ‖kmExactStep T lam η e x₀ k - pk‖ ≤ ‖xk - pk‖ :=
    (hT k).norm_krasnoselskiiAvg_sub_le (hlam k).1 (hlam k).2 xk hpk_fix
  have hxk_pk : ‖xk - pk‖ ≤ B := by
    rw [norm_sub_nearestPointProj_eq_infDist hC hC_cl hC_cv xk]
    exact (by simpa [dist_eq_norm] using Metric.infDist_le_dist_of_mem hxBar :
      Metric.infDist xk C ≤ ‖xk - xBar‖).trans
        (norm_nonstationaryInexactKM_sub_le_tsum e x₀ hlam hη hT hxBar he_sum k)
  have hηe_le : η k * ‖e k‖ ≤ S :=
    he_sum.le_tsum k fun i _ ↦ mul_nonneg (hη i) (norm_nonneg _)
  have hηe_nn : 0 ≤ η k * ‖e k‖ := mul_nonneg (hη k) (norm_nonneg _)
  rw [kmPerturbError_def]
  nlinarith

end HilbertInfDist

end KMBasicAndInfDist

/-! ### Local Ball Invariance and Step-Difference Summability -/

section BallInvarianceAndStepDiff

/-- Equivalence between extended-real supremum finiteness
$(\sup_{k \in \mathbb{N}} \gamma_k) < \infty$ in `EReal` and `BddAbove (Set.range γ)`. -/
theorem ereal_iSup_lt_top_iff_bddAbove_range {γ : ℕ → ℝ} :
    (⨆ k : ℕ, (γ k : EReal)) < ⊤ ↔ BddAbove (Set.range γ) := by
  constructor
  · intro hlt
    generalize hS : (⨆ k : ℕ, (γ k : EReal)) = S at hlt
    induction S using EReal.rec with
    | bot =>
      have h0 : (γ 0 : EReal) ≤ ⊥ := hS ▸ le_iSup (fun k : ℕ ↦ (γ k : EReal)) 0
      exact absurd h0 (not_le_of_gt (EReal.bot_lt_coe (γ 0)))
    | coe m =>
      refine ⟨m, ?_⟩
      rintro _ ⟨k, rfl⟩
      have hk : (γ k : EReal) ≤ (m : EReal) := hS ▸ le_iSup (fun i : ℕ ↦ (γ i : EReal)) k
      exact EReal.coe_le_coe_iff.mp hk
    | top => exact absurd hlt (not_lt_of_ge le_top)
  · rintro ⟨m, hm⟩
    have hle : (⨆ k : ℕ, (γ k : EReal)) ≤ (m : EReal) :=
      iSup_le fun k ↦ EReal.coe_le_coe_iff.mpr (hm (Set.mem_range_self k))
    exact hle.trans_lt (EReal.coe_lt_top m)

section LocalBallAndStep

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Closed-ball invariance of the inexact non-stationary Krasnosel'skiĭ–Mann iterates: if
$\bar{x} \in \bigcap_{k \in \mathbb{N}} \mathrm{Fix}\, T_k$, $\delta_i > 0$ for all $i$,
$\sum_{k=0}^\infty \eta_k \|e_k\| < \infty$, $\tau \le (\inf_{i \in \mathbb{N}} \delta_i) -
\sum_{k=0}^\infty \eta_k \|e_k\|$, and $x_0 \in B[\bar{x}; \tau]$, then
$x_k \in B[\bar{x}; \inf_{i \in \mathbb{N}} \delta_i]$ (hence $x_k \in B[\bar{x}; \delta_i]$ for
all $i \in \mathbb{N}$) for every $k \in \mathbb{N}$. -/
theorem nonstationaryInexactKM_mem_closedBall {α lam η δ : ℕ → ℝ} {T : ℕ → H → H} (e : ℕ → H)
    {x₀ xBar : H} {τ : ℝ}
    (hlam : ∀ k, lam k ∈ Set.Icc 0 (1 / α k)) (hη : ∀ k, 0 ≤ η k)
    (hT : ∀ k, Optimization.IsAveragedOn (α k) Set.univ (T k))
    (hxBar : xBar ∈ ⋂ k, Function.fixedPoints (T k))
    (hδ_pos : ∀ i, 0 < δ i)
    (he_sum : Summable (fun k ↦ η k * ‖e k‖))
    (hτ_le : τ ≤ (⨅ i, δ i) - ∑' k, η k * ‖e k‖)
    (hx₀ : x₀ ∈ Metric.closedBall xBar τ) (k : ℕ) :
    nonstationaryInexactKM T lam η e x₀ k ∈ Metric.closedBall xBar (⨅ i, δ i) ∧
      ∀ i, nonstationaryInexactKM T lam η e x₀ k ∈ Metric.closedBall xBar (δ i) := by
  have hδ_bdd : BddBelow (Set.range δ) := ⟨0, by rintro _ ⟨i, rfl⟩; exact (hδ_pos i).le⟩
  have hmem : nonstationaryInexactKM T lam η e x₀ k ∈ Metric.closedBall xBar (⨅ i, δ i) := by
    rw [Metric.mem_closedBall, dist_eq_norm] at hx₀ ⊢
    have hbound := norm_nonstationaryInexactKM_sub_le_tsum e x₀ hlam hη hT hxBar he_sum k
    linarith
  exact ⟨hmem, fun i ↦ Metric.closedBall_subset_closedBall (ciInf_le hδ_bdd i) hmem⟩

/-- Squared-distance summability $\sum_{k=0}^\infty \mathrm{infDist}(x_k, C)^2 < \infty$ and
convergence $\mathrm{infDist}(x_k, C) \to 0$ when $\mathrm{Fix}\, T_k = C$ for all $k$,
$\mathrm{Id} - T_k$ is metrically subregular on $B[\bar{x}; \delta_k]$ with uniformly bounded
moduli $\gamma_k > 0$, $x_0 \in B[\bar{x}; \tau]$ with
$\tau \le (\inf_{i \in \mathbb{N}} \delta_i) - \sum_{k=0}^\infty \eta_k \|e_k\|$, and
$\liminf_{k \to \infty} \lambda_k (1 / \alpha_k - \lambda_k) > 0$ in `EReal`. -/
theorem summable_and_tendsto_infDist_sq_of_bddAbove_gamma {α lam η γ δ : ℕ → ℝ} {T : ℕ → H → H}
    (e : ℕ → H) {C : Set H} {x₀ xBar : H} {τ : ℝ}
    (hlam : ∀ k, lam k ∈ Set.Icc 0 (1 / α k)) (hη : ∀ k, 0 ≤ η k)
    (hT : ∀ k, Optimization.IsAveragedOn (α k) Set.univ (T k))
    (hxBar : xBar ∈ C) (hC_eq : ∀ k, Function.fixedPoints (T k) = C)
    (hγ_pos : ∀ k, 0 < γ k) (hδ_pos : ∀ k, 0 < δ k)
    (hsub : ∀ k, ∀ x ∈ Metric.closedBall xBar (δ k),
      Metric.infDist x (Function.fixedPoints (T k)) ≤ γ k * ‖x - T k x‖)
    (he_sum : Summable (fun k ↦ η k * ‖e k‖))
    (hτ_le : τ ≤ (⨅ i, δ i) - ∑' k, η k * ‖e k‖)
    (hx₀ : x₀ ∈ Metric.closedBall xBar τ)
    (hγ_sup : (⨆ k : ℕ, (γ k : EReal)) < ⊤)
    (hliminf : (0 : EReal) <
      Filter.liminf (fun k ↦ ((lam k * (1 / α k - lam k) : ℝ) : EReal)) atTop) :
    Summable (fun k ↦ Metric.infDist (nonstationaryInexactKM T lam η e x₀ k) C ^ 2) ∧
      Tendsto (fun k ↦ Metric.infDist (nonstationaryInexactKM T lam η e x₀ k) C) atTop (𝓝 0) := by
  have hxBar_inter : xBar ∈ ⋂ k, Function.fixedPoints (T k) :=
    Set.mem_iInter.mpr fun k ↦ (hC_eq k).symm ▸ hxBar
  have hres_sum : Summable (fun k ↦ ‖nonstationaryInexactKM T lam η e x₀ k -
      T k (nonstationaryInexactKM T lam η e x₀ k)‖ ^ 2) :=
    (summable_and_tendsto_km_residual_sq e x₀ hlam hη hT ⟨xBar, hxBar_inter⟩ he_sum hliminf).1
  have hγ_bdd : BddAbove (Set.range γ) := ereal_iSup_lt_top_iff_bddAbove_range.mp hγ_sup
  set G : ℝ := ⨆ k, γ k
  have hG_nn : 0 ≤ G := (hγ_pos 0).le.trans (le_ciSup hγ_bdd 0)
  set x := nonstationaryInexactKM T lam η e x₀
  have hsum : Summable (fun k ↦ Metric.infDist (x k) C ^ 2) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _)
      (fun k ↦ ?_) (hres_sum.mul_left (G ^ 2))
    have hmem_δ : x k ∈ Metric.closedBall xBar (δ k) :=
      (nonstationaryInexactKM_mem_closedBall e hlam hη hT hxBar_inter hδ_pos he_sum hτ_le hx₀ k).2 k
    have hdist_le : Metric.infDist (x k) C ≤ G * ‖x k - T k (x k)‖ := by
      calc Metric.infDist (x k) C
          = Metric.infDist (x k) (Function.fixedPoints (T k)) := by rw [hC_eq k]
        _ ≤ γ k * ‖x k - T k (x k)‖ := hsub k (x k) hmem_δ
        _ ≤ G * ‖x k - T k (x k)‖ :=
            mul_le_mul_of_nonneg_right (le_ciSup hγ_bdd k) (norm_nonneg _)
    calc Metric.infDist (x k) C ^ 2
        ≤ (G * ‖x k - T k (x k)‖) ^ 2 := pow_le_pow_left₀ Metric.infDist_nonneg hdist_le 2
      _ = G ^ 2 * ‖x k - T k (x k)‖ ^ 2 := by ring
  have hlim_sq := hsum.tendsto_atTop_zero
  have hlim : Tendsto (fun k ↦ Metric.infDist (x k) C) atTop (𝓝 0) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hlim_sq
    rw [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun k ↦ Real.sqrt_sq Metric.infDist_nonneg
  exact ⟨hsum, hlim⟩

/-- Finiteness and nonnegativity of $M := \limsup_{k \to \infty}
\frac{\lambda_k}{1 / \alpha_k - \lambda_k}$ when $\alpha_k \in (0, 1]$,
$\lambda_k \in [0, 1 / \alpha_k)$, $\limsup_{k \to \infty} \alpha_k > 0$, and
$\limsup_{k \to \infty} \lambda_k < 1 / \limsup_{k \to \infty} \alpha_k$ in `EReal`. -/
theorem limsup_div_one_div_sub_lt_top {α lam : ℕ → ℝ}
    (hα : ∀ k, α k ∈ Set.Ioc (0 : ℝ) 1)
    (hlam : ∀ k, lam k ∈ Set.Ico (0 : ℝ) (1 / α k))
    (hα_limsup : 0 < Filter.limsup α atTop)
    (hlam_limsup : Filter.limsup (fun k ↦ (lam k : EReal)) atTop <
      ((1 / Filter.limsup α atTop : ℝ) : EReal)) :
    Filter.limsup (fun k ↦ ((lam k / (1 / α k - lam k) : ℝ) : EReal)) atTop < ⊤ ∧
      IsBoundedUnder (· ≤ ·) atTop (fun k ↦ lam k / (1 / α k - lam k)) ∧
      0 ≤ Filter.limsup (fun k ↦ lam k / (1 / α k - lam k)) atTop := by
  obtain ⟨r, hr_lt, hev_r⟩ := ereal_limsup_lt_coe_exists_eventually_le hlam_limsup
  set A := Filter.limsup α atTop
  have h1A_pos : 0 < 1 / A := one_div_pos.mpr hα_limsup
  have hmax_lt : max r 0 < 1 / A := max_lt hr_lt h1A_pos
  set s : ℝ := (max r 0 + 1 / A) / 2
  have hs_pos : 0 < s := by dsimp only [s]; linarith [le_max_right r 0]
  have hrs : r ≤ s := by dsimp only [s]; linarith [le_max_left r 0]
  have hs_lt : s < 1 / A := by dsimp only [s]; linarith
  have hA_lt : A < 1 / s := by
    rw [lt_div_iff₀ hs_pos, mul_comm]
    exact (lt_div_iff₀ hα_limsup).mp hs_lt
  set A₁ : ℝ := (A + 1 / s) / 2
  have hA₁_gt : A < A₁ := by dsimp only [A₁]; linarith
  have hA₁_lt : A₁ < 1 / s := by dsimp only [A₁]; linarith
  have hA₁_pos : 0 < A₁ := hα_limsup.trans hA₁_gt
  have hα_bdd : IsBoundedUnder (· ≤ ·) atTop α := isBoundedUnder_of ⟨1, fun k ↦ (hα k).2⟩
  have hev_α : ∀ᶠ k in atTop, α k < A₁ := Filter.eventually_lt_of_limsup_lt hA₁_gt hα_bdd
  have hgap_pos : 0 < 1 / A₁ - s := by
    have : s < 1 / A₁ := by
      rw [lt_div_iff₀ hA₁_pos, mul_comm]
      exact (lt_div_iff₀ hs_pos).mp hA₁_lt
    linarith
  set U : ℝ := s / (1 / A₁ - s)
  have hev_U : ∀ᶠ k in atTop, lam k / (1 / α k - lam k) ≤ U := by
    filter_upwards [hev_r, hev_α] with k hk_r hk_α
    have hlam_s : lam k ≤ s := hk_r.trans hrs
    have hinv_le : 1 / A₁ ≤ 1 / α k := one_div_le_one_div_of_le (hα k).1 hk_α.le
    have hden_ge : 1 / A₁ - s ≤ 1 / α k - lam k := by linarith
    have hden_pos : 0 < 1 / α k - lam k := sub_pos.mpr (hlam k).2
    calc lam k / (1 / α k - lam k)
        ≤ s / (1 / α k - lam k) := div_le_div_of_nonneg_right hlam_s hden_pos.le
      _ ≤ s / (1 / A₁ - s) := div_le_div_of_nonneg_left hs_pos.le hgap_pos hden_ge
  have hbdd : IsBoundedUnder (· ≤ ·) atTop (fun k ↦ lam k / (1 / α k - lam k)) :=
    isBoundedUnder_of_eventually_le hev_U
  have hcobdd_ereal : IsCoboundedUnder (· ≤ ·) atTop
      (fun k : ℕ ↦ ((lam k / (1 / α k - lam k) : ℝ) : EReal)) :=
    IsCoboundedUnder.of_frequently_ge
      (Eventually.of_forall fun _ ↦ (bot_le : (⊥ : EReal) ≤ _)).frequently
  have hlt_top : Filter.limsup (fun k ↦ ((lam k / (1 / α k - lam k) : ℝ) : EReal)) atTop < ⊤ :=
    (Filter.limsup_le_of_le hcobdd_ereal
      (hev_U.mono fun _ hk ↦ EReal.coe_le_coe_iff.mpr hk)).trans_lt (EReal.coe_lt_top U)
  have hnn : ∀ k, 0 ≤ lam k / (1 / α k - lam k) := fun k ↦
    div_nonneg (hlam k).1 (sub_pos.mpr (hlam k).2).le
  have h0_le : 0 ≤ Filter.limsup (fun k ↦ lam k / (1 / α k - lam k)) atTop :=
    Filter.le_limsup_of_frequently_le (Eventually.of_forall hnn).frequently hbdd
  exact ⟨hlt_top, hbdd, h0_le⟩

/-- Eventual step-difference squared-norm bound
$\|x_{k+1} - x_k\|^2 \le 2(M + 1)\lambda_k(1 / \alpha_k - \lambda_k)\|x_k - T_k x_k\|^2 +
2\eta_k^2 \|e_k\|^2$ with
$M = \limsup_{k \to \infty} \frac{\lambda_k}{1 / \alpha_k - \lambda_k}$. -/
theorem exists_norm_nonstationaryInexactKM_succ_sub_sq_le {α lam : ℕ → ℝ} (η : ℕ → ℝ)
    (T : ℕ → H → H) (e : ℕ → H) (x₀ : H)
    (hα : ∀ k, α k ∈ Set.Ioc (0 : ℝ) 1)
    (hlam : ∀ k, lam k ∈ Set.Ico (0 : ℝ) (1 / α k))
    (hα_limsup : 0 < Filter.limsup α atTop)
    (hlam_limsup : Filter.limsup (fun k ↦ (lam k : EReal)) atTop <
      ((1 / Filter.limsup α atTop : ℝ) : EReal)) :
    let M := Filter.limsup (fun k ↦ lam k / (1 / α k - lam k)) atTop
    ∃ K : ℕ, ∀ k ≥ K,
      ‖nonstationaryInexactKM T lam η e x₀ (k + 1) -
          nonstationaryInexactKM T lam η e x₀ k‖ ^ 2 ≤
        2 * (M + 1) *
          (lam k * (1 / α k - lam k) *
            ‖nonstationaryInexactKM T lam η e x₀ k -
              T k (nonstationaryInexactKM T lam η e x₀ k)‖ ^ 2) +
          2 * η k ^ 2 * ‖e k‖ ^ 2 := by
  intro M
  have hbdd := (limsup_div_one_div_sub_lt_top hα hlam hα_limsup hlam_limsup).2.1
  have hev : ∀ᶠ k in atTop, lam k / (1 / α k - lam k) < M + 1 :=
    Filter.eventually_lt_of_limsup_lt (lt_add_one M) hbdd
  obtain ⟨K, hK⟩ := eventually_atTop.mp hev
  refine ⟨K, fun k hk ↦ ?_⟩
  set xk := nonstationaryInexactKM T lam η e x₀ k
  have hstep_diff : nonstationaryInexactKM T lam η e x₀ (k + 1) - xk =
      lam k • (T k xk - xk) + η k • e k := by
    rw [nonstationaryInexactKM_succ_eq]
    module
  have htri_sq : ‖lam k • (T k xk - xk) + η k • e k‖ ^ 2 ≤
      2 * (lam k ^ 2 * ‖xk - T k xk‖ ^ 2) + 2 * η k ^ 2 * ‖e k‖ ^ 2 := by
    have htri := norm_add_le (lam k • (T k xk - xk)) (η k • e k)
    have hsq1 : ‖lam k • (T k xk - xk) + η k • e k‖ ^ 2 ≤
        (‖lam k • (T k xk - xk)‖ + ‖η k • e k‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    have h1 : ‖lam k • (T k xk - xk)‖ ^ 2 = lam k ^ 2 * ‖xk - T k xk‖ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_sub_rev]
    have h2 : ‖η k • e k‖ ^ 2 = η k ^ 2 * ‖e k‖ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    nlinarith [sq_nonneg (‖lam k • (T k xk - xk)‖ - ‖η k • e k‖)]
  have hden_ne : 1 / α k - lam k ≠ 0 := (sub_pos.mpr (hlam k).2).ne'
  have hfac : lam k ^ 2 * ‖xk - T k xk‖ ^ 2 =
      (lam k / (1 / α k - lam k)) * (lam k * (1 / α k - lam k) * ‖xk - T k xk‖ ^ 2) := by
    field_simp [hden_ne]
  have hM_le : lam k / (1 / α k - lam k) ≤ M + 1 := (hK k hk).le
  have hw_nn : 0 ≤ lam k * (1 / α k - lam k) * ‖xk - T k xk‖ ^ 2 :=
    mul_nonneg (mul_nonneg (hlam k).1 (sub_pos.mpr (hlam k).2).le) (sq_nonneg _)
  rw [hstep_diff]
  linarith [htri_sq, hfac, mul_le_mul_of_nonneg_right hM_le hw_nn]

/-- Summability $\sum_{k=0}^\infty \|x_{k+1} - x_k\|^2 < \infty$ and asymptotic step-size
vanishing $\|x_{k+1} - x_k\| \to 0$ when $\lambda_k \in [0, 1 / \alpha_k)$,
$\sum_{k=0}^\infty \eta_k \|e_k\| < \infty$, $\limsup_{k \to \infty} \alpha_k > 0$, and
$\limsup_{k \to \infty} \lambda_k < 1 / \limsup_{k \to \infty} \alpha_k$ in `EReal`. -/
theorem summable_and_tendsto_norm_nonstationaryInexactKM_succ_sub_sq {α lam η : ℕ → ℝ}
    {T : ℕ → H → H} (e : ℕ → H) (x₀ : H)
    (hlam : ∀ k, lam k ∈ Set.Ico (0 : ℝ) (1 / α k)) (hη : ∀ k, 0 ≤ η k)
    (hT : ∀ k, Optimization.IsAveragedOn (α k) Set.univ (T k))
    (hfix : (⋂ k, Function.fixedPoints (T k)).Nonempty)
    (he_sum : Summable (fun k ↦ η k * ‖e k‖))
    (hα_limsup : 0 < Filter.limsup α atTop)
    (hlam_limsup : Filter.limsup (fun k ↦ (lam k : EReal)) atTop <
      ((1 / Filter.limsup α atTop : ℝ) : EReal)) :
    Summable (fun k ↦ ‖nonstationaryInexactKM T lam η e x₀ (k + 1) -
        nonstationaryInexactKM T lam η e x₀ k‖ ^ 2) ∧
      Tendsto (fun k ↦ ‖nonstationaryInexactKM T lam η e x₀ (k + 1) -
        nonstationaryInexactKM T lam η e x₀ k‖) atTop (𝓝 0) := by
  have hα : ∀ k, α k ∈ Set.Ioc (0 : ℝ) 1 := fun k ↦ (hT k).1
  have hlam_Icc : ∀ k, lam k ∈ Set.Icc (0 : ℝ) (1 / α k) := fun k ↦ ⟨(hlam k).1, (hlam k).2.le⟩
  obtain ⟨K, hK⟩ := exists_norm_nonstationaryInexactKM_succ_sub_sq_le η T e x₀ hα hlam hα_limsup
    hlam_limsup
  set M := Filter.limsup (fun k ↦ lam k / (1 / α k - lam k)) atTop
  have hw_sum := summable_km_residual_weighted_sq e x₀ hlam_Icc hη hT hfix he_sum
  have he_sq_sum : Summable (fun k ↦ 2 * η k ^ 2 * ‖e k‖ ^ 2) := by
    set S : ℝ := ∑' i, η i * ‖e i‖
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity)
      (fun k ↦ ?_) (he_sum.mul_left (2 * S))
    have hle : η k * ‖e k‖ ≤ S := he_sum.le_tsum k fun i _ ↦ mul_nonneg (hη i) (norm_nonneg _)
    have hnn : 0 ≤ η k * ‖e k‖ := mul_nonneg (hη k) (norm_nonneg _)
    nlinarith
  set x := nonstationaryInexactKM T lam η e x₀
  have hrhs_sum : Summable (fun k ↦
      2 * (M + 1) * (lam k * (1 / α k - lam k) * ‖x k - T k (x k)‖ ^ 2) +
        2 * η k ^ 2 * ‖e k‖ ^ 2) :=
    (hw_sum.mul_left (2 * (M + 1))).add he_sq_sum
  have hsum : Summable (fun k ↦ ‖x (k + 1) - x k‖ ^ 2) := by
    rw [← summable_nat_add_iff K]
    exact Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _)
      (fun m ↦ hK (m + K) (Nat.le_add_left K m))
      ((summable_nat_add_iff K).mpr hrhs_sum)
  have hlim_sq := hsum.tendsto_atTop_zero
  have hlim_norm : Tendsto (fun k ↦ ‖x (k + 1) - x k‖) atTop (𝓝 0) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hlim_sq
    rw [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun k ↦ Real.sqrt_sq (norm_nonneg _)
  exact ⟨hsum, hlim_norm⟩

end LocalBallAndStep

end BallInvarianceAndStepDiff

/-! ### Inexact Linear Convergence of Squared Distances under Metric Subregularity -/

section InexactSubregularRate

private lemma prod_range_le_pow {f : ℕ → ℝ} {c : ℝ} (n : ℕ) (hf0 : ∀ m < n, 0 ≤ f m)
    (hfc : ∀ m < n, f m ≤ c) : ∏ m ∈ Finset.range n, f m ≤ c ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, pow_succ]
    have hc0 : 0 ≤ c := (hf0 n (Nat.lt_succ_self n)).trans (hfc n (Nat.lt_succ_self n))
    exact mul_le_mul
      (ih (fun m hm ↦ hf0 m (Nat.lt_succ_of_lt hm)) (fun m hm ↦ hfc m (Nat.lt_succ_of_lt hm)))
      (hfc n (Nat.lt_succ_self n)) (hf0 n (Nat.lt_succ_self n)) (pow_nonneg hc0 n)

private lemma prod_Icc_le_pow {ρ : ℕ → ℝ} {c : ℝ} (hρ0 : ∀ j, 0 ≤ ρ j) (hρc : ∀ j, ρ j ≤ c)
    {i k : ℕ} (hik : i ≤ k) : ∏ j ∈ Finset.Icc (i + 1) k, ρ j ≤ c ^ (k - i) := by
  have himg : Finset.Icc (i + 1) k = (Finset.range (k - i)).image (fun m ↦ i + 1 + m) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    exact ⟨fun ⟨hj1, hj2⟩ ↦ ⟨j - (i + 1), by omega, by omega⟩, fun ⟨m, hm, hm_eq⟩ ↦ by omega⟩
  rw [himg, Finset.prod_image fun a _ b _ hab ↦ by omega]
  exact prod_range_le_pow (k - i) (fun _ _ ↦ hρ0 _) (fun _ _ ↦ hρc _)

private lemma iInter_fixedPoints_eq_of_forall_eq {X : Type*} {T : ℕ → X → X} {C : Set X}
    (hC_eq : ∀ k : ℕ, Function.fixedPoints (T k) = C) :
    (⋂ k : ℕ, Function.fixedPoints (T k)) = C := by
  simp [hC_eq, Set.iInter_const]

section HilbertSubregularInexact

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- One-step squared-distance contraction with raw coefficient $1 - \beta_k$:
$\mathrm{infDist}(x_{k+1}, C)^2 \le (1 - \beta_k)\mathrm{infDist}(x_k, C)^2 + \varepsilon_k$. -/
theorem infDist_sq_le_one_sub_kmBeta_mul_add {α lam η γ δ : ℕ → ℝ} {T : ℕ → H → H} (e : ℕ → H)
    {C : Set H} {x₀ xBar : H} {τ : ℝ}
    (hlam : ∀ k, lam k ∈ Set.Icc 0 (1 / α k)) (hη : ∀ k, 0 ≤ η k)
    (hT : ∀ k, Optimization.IsAveragedOn (α k) Set.univ (T k))
    (hxBar : xBar ∈ C) (hC_eq : ∀ k, Function.fixedPoints (T k) = C)
    (hγ_pos : ∀ k, 0 < γ k) (hδ_pos : ∀ k, 0 < δ k)
    (hsub : ∀ k, ∀ x ∈ Metric.closedBall xBar (δ k),
      Metric.infDist x (Function.fixedPoints (T k)) ≤ γ k * ‖x - T k x‖)
    (he_sum : Summable (fun k ↦ η k * ‖e k‖))
    (hτ_le : τ ≤ (⨅ i, δ i) - ∑' k, η k * ‖e k‖)
    (hx₀ : x₀ ∈ Metric.closedBall xBar τ) (k : ℕ) :
    Metric.infDist (nonstationaryInexactKM T lam η e x₀ (k + 1)) C ^ 2 ≤
      (1 - kmBeta α lam γ k) * Metric.infDist (nonstationaryInexactKM T lam η e x₀ k) C ^ 2 +
        kmPerturbError C T lam η e x₀ k := by
  have hInter : (⋂ i, Function.fixedPoints (T i)) = C := iInter_fixedPoints_eq_of_forall_eq hC_eq
  have hxBar_inter : xBar ∈ ⋂ i, Function.fixedPoints (T i) := hInter.symm ▸ hxBar
  set xk := nonstationaryInexactKM T lam η e x₀ k
  have hmem_δ : xk ∈ Metric.closedBall xBar (δ k) :=
    (nonstationaryInexactKM_mem_closedBall e hlam hη hT hxBar_inter hδ_pos he_sum hτ_le hx₀ k).2 k
  have hdist_le : Metric.infDist xk C ≤ γ k * ‖xk - T k xk‖ := hC_eq k ▸ hsub k xk hmem_δ
  have hsq_div : Metric.infDist xk C ^ 2 / (γ k) ^ 2 ≤ ‖xk - T k xk‖ ^ 2 := by
    have hsq := pow_le_pow_left₀ Metric.infDist_nonneg hdist_le 2
    rw [mul_pow] at hsq
    exact (div_le_iff₀ (sq_pos_of_pos (hγ_pos k))).mpr (by linarith)
  have hmul : kmBeta α lam γ k * Metric.infDist xk C ^ 2 ≤
      lam k * (1 / α k - lam k) * ‖xk - T k xk‖ ^ 2 :=
    (by rw [kmBeta_def]; ring : kmBeta α lam γ k * Metric.infDist xk C ^ 2 =
      lam k * (1 / α k - lam k) * (Metric.infDist xk C ^ 2 / (γ k) ^ 2)).trans_le
      (mul_le_mul_of_nonneg_left hsq_div (mul_nonneg (hlam k).1 (sub_nonneg.mpr (hlam k).2)))
  have hstep := infDist_nonstationaryInexactKM_succ_sq_le e x₀ hlam hη hT ⟨xBar, hxBar_inter⟩ k
  dsimp only at hstep; rw [hInter] at hstep; linarith

/-- Nonnegative piecewise rate bound: for all $k \in \mathbb{N}$, $\rho_k \in [0, 1]$ and
$\mathrm{infDist}(x_{k+1}, C)^2 \le \rho_k \mathrm{infDist}(x_k, C)^2 + \varepsilon_k$. -/
theorem infDist_sq_le_kmPiecewiseRho_mul_add {α lam η γ δ : ℕ → ℝ} {T : ℕ → H → H} (e : ℕ → H)
    {C : Set H} {x₀ xBar : H} {τ : ℝ}
    (hlam : ∀ k, lam k ∈ Set.Icc 0 (1 / α k)) (hη : ∀ k, 0 ≤ η k)
    (hT : ∀ k, Optimization.IsAveragedOn (α k) Set.univ (T k))
    (hxBar : xBar ∈ C) (hC_eq : ∀ k, Function.fixedPoints (T k) = C)
    (hγ_pos : ∀ k, 0 < γ k) (hδ_pos : ∀ k, 0 < δ k)
    (hsub : ∀ k, ∀ x ∈ Metric.closedBall xBar (δ k),
      Metric.infDist x (Function.fixedPoints (T k)) ≤ γ k * ‖x - T k x‖)
    (he_sum : Summable (fun k ↦ η k * ‖e k‖))
    (hτ_le : τ ≤ (⨅ i, δ i) - ∑' k, η k * ‖e k‖)
    (hx₀ : x₀ ∈ Metric.closedBall xBar τ) (k : ℕ) :
    kmPiecewiseRho α lam γ k ∈ Set.Icc (0 : ℝ) 1 ∧
      Metric.infDist (nonstationaryInexactKM T lam η e x₀ (k + 1)) C ^ 2 ≤
        kmPiecewiseRho α lam γ k * Metric.infDist (nonstationaryInexactKM T lam η e x₀ k) C ^ 2 +
          kmPerturbError C T lam η e x₀ k :=
  ⟨kmPiecewiseRho_mem_Icc γ (hlam k), by
    linarith [infDist_sq_le_one_sub_kmBeta_mul_add e hlam hη hT hxBar hC_eq hγ_pos hδ_pos hsub
      he_sum hτ_le hx₀ k,
      mul_le_mul_of_nonneg_right (one_sub_kmBeta_le_kmPiecewiseRho α lam γ k)
        (sq_nonneg (Metric.infDist (nonstationaryInexactKM T lam η e x₀ k) C))]⟩

/-- Unrolled prefix-product and convolved perturbation bound:
$\mathrm{infDist}(x_{k+1}, C)^2 \le (\prod_{i=0}^k \rho_i)\mathrm{infDist}(x_0, C)^2 +
\sum_{i=0}^k (\prod_{j=i+1}^k \rho_j)\varepsilon_i$. -/
theorem infDist_sq_le_prodPrefix_add_convolvedProdSum {α lam η γ δ : ℕ → ℝ} {T : ℕ → H → H}
    (e : ℕ → H) {C : Set H} {x₀ xBar : H} {τ : ℝ}
    (hlam : ∀ k, lam k ∈ Set.Icc 0 (1 / α k)) (hη : ∀ k, 0 ≤ η k)
    (hT : ∀ k, Optimization.IsAveragedOn (α k) Set.univ (T k))
    (hxBar : xBar ∈ C) (hC_eq : ∀ k, Function.fixedPoints (T k) = C)
    (hγ_pos : ∀ k, 0 < γ k) (hδ_pos : ∀ k, 0 < δ k)
    (hsub : ∀ k, ∀ x ∈ Metric.closedBall xBar (δ k),
      Metric.infDist x (Function.fixedPoints (T k)) ≤ γ k * ‖x - T k x‖)
    (he_sum : Summable (fun k ↦ η k * ‖e k‖))
    (hτ_le : τ ≤ (⨅ i, δ i) - ∑' k, η k * ‖e k‖)
    (hx₀ : x₀ ∈ Metric.closedBall xBar τ) (k : ℕ) :
    Metric.infDist (nonstationaryInexactKM T lam η e x₀ (k + 1)) C ^ 2 ≤
      prodPrefix (kmPiecewiseRho α lam γ) k * Metric.infDist x₀ C ^ 2 +
        convolvedProdSum (kmPiecewiseRho α lam γ) (kmPerturbError C T lam η e x₀) k := by
  induction k with
  | zero =>
    simpa using (infDist_sq_le_kmPiecewiseRho_mul_add e hlam hη hT hxBar hC_eq hγ_pos hδ_pos hsub
      he_sum hτ_le hx₀ 0).2
  | succ k ih =>
    obtain ⟨⟨hρ0, _⟩, hstep⟩ := infDist_sq_le_kmPiecewiseRho_mul_add e hlam hη hT hxBar hC_eq
      hγ_pos hδ_pos hsub he_sum hτ_le hx₀ (k + 1)
    rw [prodPrefix_succ, convolvedProdSum_succ]
    linarith [mul_le_mul_of_nonneg_left ih hρ0]

/-- Summability $\sum_{k=0}^\infty \mathrm{infDist}(x_k, C)^2 < \infty$ and convergence
$\mathrm{infDist}(x_k, C) \to 0$ when $\rho_k$ is antitone and
$\limsup_{k \to \infty} (\prod_{i=0}^k \rho_i)^{1/k} < 1$ in `EReal`. -/
theorem summable_and_tendsto_infDist_sq_of_antitone_kmPiecewiseRho {α lam η γ δ : ℕ → ℝ}
    {T : ℕ → H → H} (e : ℕ → H) {C : Set H} {x₀ xBar : H} {τ : ℝ}
    (hlam : ∀ k, lam k ∈ Set.Icc 0 (1 / α k)) (hη : ∀ k, 0 ≤ η k)
    (hT : ∀ k, Optimization.IsAveragedOn (α k) Set.univ (T k))
    (hxBar : xBar ∈ C) (hC_eq : ∀ k, Function.fixedPoints (T k) = C)
    (hγ_pos : ∀ k, 0 < γ k) (hδ_pos : ∀ k, 0 < δ k)
    (hsub : ∀ k, ∀ x ∈ Metric.closedBall xBar (δ k),
      Metric.infDist x (Function.fixedPoints (T k)) ≤ γ k * ‖x - T k x‖)
    (he_sum : Summable (fun k ↦ η k * ‖e k‖))
    (hτ_le : τ ≤ (⨅ i, δ i) - ∑' k, η k * ‖e k‖)
    (hx₀ : x₀ ∈ Metric.closedBall xBar τ)
    (hρ_anti : Antitone (kmPiecewiseRho α lam γ))
    (hlim : Filter.limsup (fun k : ℕ ↦
      ((prodPrefix (kmPiecewiseRho α lam γ) k ^ ((1 : ℝ) / (k : ℝ)) : ℝ) : EReal)) atTop < 1) :
    Summable (fun k ↦ Metric.infDist (nonstationaryInexactKM T lam η e x₀ k) C ^ 2) ∧
      Tendsto (fun k ↦ Metric.infDist (nonstationaryInexactKM T lam η e x₀ k) C) atTop (𝓝 0) := by
  set ρ := kmPiecewiseRho α lam γ
  set ε := kmPerturbError C T lam η e x₀
  have hρ0 : ∀ k, 0 ≤ ρ k := fun k ↦ (kmPiecewiseRho_mem_Icc γ (hlam k)).1
  have hInter : (⋂ i, Function.fixedPoints (T i)) = C := iInter_fixedPoints_eq_of_forall_eq hC_eq
  have hε_sum : Summable ε := by
    have hs := summable_kmPerturbError e x₀ hlam hη hT ⟨xBar, hInter.symm ▸ hxBar⟩ he_sum
    rwa [hInter] at hs
  have hrhs_sum : Summable (fun k ↦ prodPrefix ρ k * Metric.infDist x₀ C ^ 2 +
      convolvedProdSum ρ ε k) :=
    ((summable_and_tendsto_prodPrefix hρ0 hlim).1.mul_right (Metric.infDist x₀ C ^ 2)).add
      (summable_convolvedProdSum_of_antitone hρ0 hρ_anti (fun k ↦ kmPerturbError_nonneg (hη k))
        hε_sum hlim)
  set x := nonstationaryInexactKM T lam η e x₀
  have hsum : Summable (fun k ↦ Metric.infDist (x k) C ^ 2) :=
    (summable_nat_add_iff 1).mp <| Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _)
      (fun k ↦ infDist_sq_le_prodPrefix_add_convolvedProdSum e hlam hη hT hxBar hC_eq hγ_pos
        hδ_pos hsub he_sum hτ_le hx₀ k) hrhs_sum
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsum.tendsto_atTop_zero
  rw [Real.sqrt_zero] at hsqrt
  exact ⟨hsum, hsqrt.congr fun _ ↦ Real.sqrt_sq Metric.infDist_nonneg⟩

/-- Real-`limsup` wrapper for `summable_and_tendsto_infDist_sq_of_antitone_kmPiecewiseRho`. -/
theorem summable_and_tendsto_infDist_sq_of_antitone_kmPiecewiseRho_real_limsup
    {α lam η γ δ : ℕ → ℝ} {T : ℕ → H → H} (e : ℕ → H) {C : Set H} {x₀ xBar : H} {τ : ℝ}
    (hlam : ∀ k, lam k ∈ Set.Icc 0 (1 / α k)) (hη : ∀ k, 0 ≤ η k)
    (hT : ∀ k, Optimization.IsAveragedOn (α k) Set.univ (T k))
    (hxBar : xBar ∈ C) (hC_eq : ∀ k, Function.fixedPoints (T k) = C)
    (hγ_pos : ∀ k, 0 < γ k) (hδ_pos : ∀ k, 0 < δ k)
    (hsub : ∀ k, ∀ x ∈ Metric.closedBall xBar (δ k),
      Metric.infDist x (Function.fixedPoints (T k)) ≤ γ k * ‖x - T k x‖)
    (he_sum : Summable (fun k ↦ η k * ‖e k‖))
    (hτ_le : τ ≤ (⨅ i, δ i) - ∑' k, η k * ‖e k‖)
    (hx₀ : x₀ ∈ Metric.closedBall xBar τ)
    (hρ_anti : Antitone (kmPiecewiseRho α lam γ))
    (hlim : Filter.limsup (fun k : ℕ ↦
      prodPrefix (kmPiecewiseRho α lam γ) k ^ ((1 : ℝ) / (k : ℝ))) atTop < 1) :
    Summable (fun k ↦ Metric.infDist (nonstationaryInexactKM T lam η e x₀ k) C ^ 2) ∧
      Tendsto (fun k ↦ Metric.infDist (nonstationaryInexactKM T lam η e x₀ k) C) atTop (𝓝 0) :=
  summable_and_tendsto_infDist_sq_of_antitone_kmPiecewiseRho e hlam hη hT hxBar hC_eq hγ_pos
    hδ_pos hsub he_sum hτ_le hx₀ hρ_anti
    ((prodPrefix_ereal_limsup_lt_one_iff
      (fun k ↦ (kmPiecewiseRho_mem_Icc γ (hlam k)).1)
      (fun k ↦ (kmPiecewiseRho_mem_Icc γ (hlam k)).2)).mpr hlim)

/-- Division-free geometric squared-distance bound for $\rho := \sup_{k \in \mathbb{N}} \rho_k < 1$
(valid across $\rho \in [0, 1)$, including $\rho = 0$):
$\mathrm{infDist}(x_{k+1}, C)^2 \le \rho^{k+1}\mathrm{infDist}(x_0, C)^2 +
\sum_{i=0}^k \rho^{k-i}\varepsilon_i$. -/
theorem infDist_sq_le_pow_sup_kmPiecewiseRho_divFree {α lam η γ δ : ℕ → ℝ} {T : ℕ → H → H}
    (e : ℕ → H) {C : Set H} {x₀ xBar : H} {τ : ℝ}
    (hlam : ∀ k, lam k ∈ Set.Icc 0 (1 / α k)) (hη : ∀ k, 0 ≤ η k)
    (hT : ∀ k, Optimization.IsAveragedOn (α k) Set.univ (T k))
    (hxBar : xBar ∈ C) (hC_eq : ∀ k, Function.fixedPoints (T k) = C)
    (hγ_pos : ∀ k, 0 < γ k) (hδ_pos : ∀ k, 0 < δ k)
    (hsub : ∀ k, ∀ x ∈ Metric.closedBall xBar (δ k),
      Metric.infDist x (Function.fixedPoints (T k)) ≤ γ k * ‖x - T k x‖)
    (he_sum : Summable (fun k ↦ η k * ‖e k‖))
    (hτ_le : τ ≤ (⨅ i, δ i) - ∑' k, η k * ‖e k‖)
    (hx₀ : x₀ ∈ Metric.closedBall xBar τ) (k : ℕ) :
    let ρ := ⨆ i, kmPiecewiseRho α lam γ i
    Metric.infDist (nonstationaryInexactKM T lam η e x₀ (k + 1)) C ^ 2 ≤
      ρ ^ (k + 1) * Metric.infDist x₀ C ^ 2 +
        ∑ i ∈ Finset.range (k + 1), ρ ^ (k - i) * kmPerturbError C T lam η e x₀ i := by
  intro ρ
  have hρ_bdd : BddAbove (Set.range (kmPiecewiseRho α lam γ)) :=
    ⟨1, by rintro _ ⟨i, rfl⟩; exact (kmPiecewiseRho_mem_Icc γ (hlam i)).2⟩
  have hρ_le : ∀ j, kmPiecewiseRho α lam γ j ≤ ρ := fun j ↦ le_ciSup hρ_bdd j
  have hρ0 : ∀ j, 0 ≤ kmPiecewiseRho α lam γ j := fun j ↦ (kmPiecewiseRho_mem_Icc γ (hlam j)).1
  have hpref : prodPrefix (kmPiecewiseRho α lam γ) k ≤ ρ ^ (k + 1) :=
    prod_range_le_pow (k + 1) (fun i _ ↦ hρ0 i) (fun i _ ↦ hρ_le i)
  have hconv : convolvedProdSum (kmPiecewiseRho α lam γ) (kmPerturbError C T lam η e x₀) k ≤
      ∑ i ∈ Finset.range (k + 1), ρ ^ (k - i) * kmPerturbError C T lam η e x₀ i :=
    Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_right
      (prod_Icc_le_pow hρ0 hρ_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))
      (kmPerturbError_nonneg (hη i))
  linarith [infDist_sq_le_prodPrefix_add_convolvedProdSum e hlam hη hT hxBar hC_eq hγ_pos hδ_pos
    hsub he_sum hτ_le hx₀ k, mul_le_mul_of_nonneg_right hpref (sq_nonneg (Metric.infDist x₀ C))]

/-- Factored geometric squared-distance bound for $0 < \rho := \sup_{k \in \mathbb{N}} \rho_k$:
$\mathrm{infDist}(x_{k+1}, C)^2 \le \rho^k (\rho\,\mathrm{infDist}(x_0, C)^2 +
\sum_{i=0}^k \varepsilon_i / \rho^i)$. -/
theorem infDist_sq_le_pow_sup_kmPiecewiseRho_of_pos {α lam η γ δ : ℕ → ℝ} {T : ℕ → H → H}
    (e : ℕ → H) {C : Set H} {x₀ xBar : H} {τ : ℝ}
    (hlam : ∀ k, lam k ∈ Set.Icc 0 (1 / α k)) (hη : ∀ k, 0 ≤ η k)
    (hT : ∀ k, Optimization.IsAveragedOn (α k) Set.univ (T k))
    (hxBar : xBar ∈ C) (hC_eq : ∀ k, Function.fixedPoints (T k) = C)
    (hγ_pos : ∀ k, 0 < γ k) (hδ_pos : ∀ k, 0 < δ k)
    (hsub : ∀ k, ∀ x ∈ Metric.closedBall xBar (δ k),
      Metric.infDist x (Function.fixedPoints (T k)) ≤ γ k * ‖x - T k x‖)
    (he_sum : Summable (fun k ↦ η k * ‖e k‖))
    (hτ_le : τ ≤ (⨅ i, δ i) - ∑' k, η k * ‖e k‖)
    (hx₀ : x₀ ∈ Metric.closedBall xBar τ)
    (hρ_pos : 0 < ⨆ i, kmPiecewiseRho α lam γ i) (k : ℕ) :
    let ρ := ⨆ i, kmPiecewiseRho α lam γ i
    Metric.infDist (nonstationaryInexactKM T lam η e x₀ (k + 1)) C ^ 2 ≤
      ρ ^ k * (ρ * Metric.infDist x₀ C ^ 2 +
        ∑ i ∈ Finset.range (k + 1), kmPerturbError C T lam η e x₀ i / ρ ^ i) := by
  intro ρ
  have hdiv := infDist_sq_le_pow_sup_kmPiecewiseRho_divFree e hlam hη hT hxBar hC_eq hγ_pos hδ_pos
    hsub he_sum hτ_le hx₀ k
  dsimp only at hdiv
  have hrhs_eq : ρ ^ (k + 1) * Metric.infDist x₀ C ^ 2 +
      ∑ i ∈ Finset.range (k + 1), ρ ^ (k - i) * kmPerturbError C T lam η e x₀ i =
      ρ ^ k * (ρ * Metric.infDist x₀ C ^ 2 +
        ∑ i ∈ Finset.range (k + 1), kmPerturbError C T lam η e x₀ i / ρ ^ i) := by
    rw [mul_add, ← mul_assoc, ← pow_succ, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hpow : ρ ^ k = ρ ^ (k - i) * ρ ^ i := by
      rw [← pow_add, Nat.sub_add_cancel (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]
    have hne : ρ ^ i ≠ 0 := pow_ne_zero i hρ_pos.ne'
    rw [hpow]; field_simp [hne]
  rwa [hrhs_eq] at hdiv

/-- Repaired $R$-linear convergence of $(\mathrm{infDist}(x_k, C)^2)_{k \in \mathbb{N}}$ to $0$
when $0 < \rho := \sup_{k \in \mathbb{N}} \rho_k < 1$ and
$\sum_{k=0}^\infty \varepsilon_k / \rho^k < \infty$. -/
theorem convergesRLinearlyTo_infDist_sq_of_pos_sup_kmPiecewiseRho {α lam η γ δ : ℕ → ℝ}
    {T : ℕ → H → H} (e : ℕ → H) {C : Set H} {x₀ xBar : H} {τ : ℝ}
    (hlam : ∀ k, lam k ∈ Set.Icc 0 (1 / α k)) (hη : ∀ k, 0 ≤ η k)
    (hT : ∀ k, Optimization.IsAveragedOn (α k) Set.univ (T k))
    (hxBar : xBar ∈ C) (hC_eq : ∀ k, Function.fixedPoints (T k) = C)
    (hγ_pos : ∀ k, 0 < γ k) (hδ_pos : ∀ k, 0 < δ k)
    (hsub : ∀ k, ∀ x ∈ Metric.closedBall xBar (δ k),
      Metric.infDist x (Function.fixedPoints (T k)) ≤ γ k * ‖x - T k x‖)
    (he_sum : Summable (fun k ↦ η k * ‖e k‖))
    (hτ_le : τ ≤ (⨅ i, δ i) - ∑' k, η k * ‖e k‖)
    (hx₀ : x₀ ∈ Metric.closedBall xBar τ)
    (hρ_pos : 0 < ⨆ i, kmPiecewiseRho α lam γ i)
    (hρ_lt : ⨆ i, kmPiecewiseRho α lam γ i < 1)
    (hε_rho_sum : Summable (fun k ↦
      kmPerturbError C T lam η e x₀ k / (⨆ i, kmPiecewiseRho α lam γ i) ^ k)) :
    Optimization.ConvergesRLinearlyTo
      (fun k ↦ Metric.infDist (nonstationaryInexactKM T lam η e x₀ k) C ^ 2) (0 : ℝ) := by
  set ρ := ⨆ i, kmPiecewiseRho α lam γ i
  set ε := kmPerturbError C T lam η e x₀
  have hε_rho_nn : ∀ i, 0 ≤ ε i / ρ ^ i := fun i ↦
    div_nonneg (kmPerturbError_nonneg (hη i)) (pow_nonneg hρ_pos.le i)
  set A_const : ℝ := ρ * Metric.infDist x₀ C ^ 2 + ∑' i, ε i / ρ ^ i
  refine convergesRLinearlyTo_of_tail_geom ⟨A_const,
    add_nonneg (mul_nonneg hρ_pos.le (sq_nonneg _)) (tsum_nonneg hε_rho_nn),
    ρ, ⟨hρ_pos.le, hρ_lt⟩, 1, fun k hk ↦ ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_comm 1 m, Nat.add_sub_cancel, sub_zero, Real.norm_of_nonneg (sq_nonneg _)]
  have hstep := infDist_sq_le_pow_sup_kmPiecewiseRho_of_pos e hlam hη hT hxBar hC_eq hγ_pos hδ_pos
    hsub he_sum hτ_le hx₀ hρ_pos m
  dsimp only at hstep
  have hsum_le := hε_rho_sum.sum_le_tsum (Finset.range (m + 1)) fun i _ ↦ hε_rho_nn i
  exact (hstep.trans (mul_le_mul_of_nonneg_left (by dsimp [A_const]; linarith)
    (pow_nonneg hρ_pos.le m))).trans_eq (mul_comm _ _)

end HilbertSubregularInexact

/-- Counterexample on $\mathbb{R}$ to dividing by $\rho^i$ under $\rho := \sup_k \rho_k < 1$
without $\rho > 0$: taking $T_k = 0$, $\alpha_k = 1/2$, $\lambda_k = 1$, $C = \{0\}$,
$\bar{x} = 0$, $\gamma_k = 1$, $\delta_k = 1$, $\tau = 1/4$, $x_0 = 0$, and a single nonzero
perturbation $\eta_1 = 1/2$, $e_1 = 1$ satisfies every standing and local hypothesis with
$\rho = 0 < 1$, yet $\varepsilon_1 = 1/4 > 0$ and $\mathrm{infDist}(x_2, C)^2 = 1/4 > 0$. -/
theorem counterexample_prop_Tkdistlinear_rho_zero :
    ∃ (T : ℕ → ℝ → ℝ) (α lam η γ δ : ℕ → ℝ) (e : ℕ → ℝ) (C : Set ℝ) (x₀ xBar τ : ℝ),
      (∀ k, α k ∈ Set.Ioc (0 : ℝ) 1) ∧ (∀ k, lam k ∈ Set.Icc (0 : ℝ) (1 / α k)) ∧
      (∀ k, 0 ≤ η k) ∧ (∀ k, Optimization.IsAveragedOn (α k) Set.univ (T k)) ∧
      (∀ k, Function.fixedPoints (T k) = C) ∧ xBar ∈ C ∧
      (∀ k, 0 < γ k) ∧ (∀ k, 0 < δ k) ∧
      (∀ k, ∀ x ∈ Metric.closedBall xBar (δ k),
        Metric.infDist x (Function.fixedPoints (T k)) ≤ γ k * ‖x - T k x‖) ∧
      0 < (⨅ k, δ k) ∧ Summable (fun k ↦ η k * ‖e k‖) ∧
      (∑' k, η k * ‖e k‖) < (⨅ k, δ k) ∧
      0 < τ ∧ τ ≤ (⨅ k, δ k) - (∑' k, η k * ‖e k‖) ∧
      x₀ ∈ Metric.closedBall xBar τ ∧ (⨆ k, kmPiecewiseRho α lam γ k) = 0 ∧
      kmPerturbError C T lam η e x₀ 1 = 1 / 4 ∧
      ¬ (let ρ := ⨆ k, kmPiecewiseRho α lam γ k
         Metric.infDist (nonstationaryInexactKM T lam η e x₀ 2) C ^ 2 ≤
           ρ ^ (1 : ℕ) * (ρ * Metric.infDist x₀ C ^ 2 +
             ∑ i ∈ Finset.range 2, kmPerturbError C T lam η e x₀ i / ρ ^ i)) := by
  let T : ℕ → ℝ → ℝ := fun _ _ ↦ 0
  let α : ℕ → ℝ := fun _ ↦ 1 / 2
  let lam : ℕ → ℝ := fun _ ↦ 1
  let η : ℕ → ℝ := fun k ↦ if k = 1 then 1 / 2 else 0
  let γ : ℕ → ℝ := fun _ ↦ 1
  let δ : ℕ → ℝ := fun _ ↦ 1
  let e : ℕ → ℝ := fun k ↦ if k = 1 then 1 else 0
  let C : Set ℝ := {0}
  have hT_avg : ∀ k, Optimization.IsAveragedOn (α k) Set.univ (T k) := fun _ ↦
    ⟨⟨by norm_num, by norm_num⟩, fun x ↦ -x, fun x _ y _ ↦ by rw [neg_sub_neg, norm_sub_rev],
      fun x _ ↦ by dsimp only [T, α]; ring⟩
  have hC_eq : ∀ k, Function.fixedPoints (T k) = C := fun _ ↦ by
    ext x; simp [T, C, Function.mem_fixedPoints, Function.IsFixedPt, eq_comm]
  have hsum_has : HasSum (fun k ↦ η k * ‖e k‖) (1 / 2 : ℝ) := by
    convert hasSum_ite_eq 1 (1 / 2 : ℝ) using 1
    ext k; by_cases hk : k = 1 <;> simp [η, e, hk]
  have hδ_inf : (⨅ k : ℕ, δ k) = 1 := ciInf_const
  have hρ_zero : ∀ k, kmPiecewiseRho α lam γ k = 0 := fun k ↦ by
    have hβ : kmBeta α lam γ k = 1 := by norm_num [kmBeta_def, α, lam, γ]
    simp [kmPiecewiseRho_def, hβ]
  have hρ_sup : (⨆ k, kmPiecewiseRho α lam γ k) = 0 := by simp [hρ_zero]
  have hx1 : nonstationaryInexactKM T lam η e 0 1 = 0 := by simp [T, lam, η, e]
  have hx2 : nonstationaryInexactKM T lam η e 0 2 = 1 / 2 := by
    simp [nonstationaryInexactKM_succ, T, lam, η, e]
  have hproj0 : Metric.nearestPointProj C (0 : ℝ) = 0 :=
    Metric.nearestPointProj_of_mem (Set.mem_singleton (0 : ℝ))
  have hε1 : kmPerturbError C T lam η e 0 1 = 1 / 4 := by
    rw [kmPerturbError_def, kmExactStep_apply, hx1, hproj0]; norm_num [T, lam, η, e]
  refine ⟨T, α, lam, η, γ, δ, e, C, 0, 0, 1 / 4,
    fun _ ↦ ⟨by norm_num, by norm_num⟩, fun _ ↦ ⟨by norm_num, by norm_num [lam, α]⟩,
    fun k ↦ by dsimp [η]; split_ifs <;> norm_num, hT_avg, hC_eq, Set.mem_singleton 0,
    fun _ ↦ zero_lt_one, fun _ ↦ zero_lt_one,
    fun k x _ ↦ by rw [hC_eq k]; simp [C, T, γ],
    by rw [hδ_inf]; exact zero_lt_one, hsum_has.summable,
    by rw [hsum_has.tsum_eq, hδ_inf]; norm_num, by norm_num,
    by rw [hsum_has.tsum_eq, hδ_inf]; norm_num, by simp, hρ_sup, hε1, ?_⟩
  dsimp only; rw [hρ_sup, hx2]; simp [C]

end InexactSubregularRate

/-! ### Exact Non-Stationary Krasnosel'skiĭ–Mann Linear Convergence -/

section ExactSubregularRate

/-- When every perturbation term $\eta_k e_k$ vanishes, `nonstationaryInexactKM T lam η e x₀`
coincides with `nonstationaryInexactKM T lam 0 0 x₀`. -/
theorem nonstationaryInexactKM_eq_zero_of_smul_eq_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    (T : ℕ → E → E) (lam η : ℕ → ℝ) (e : ℕ → E) (x₀ : E) (h : ∀ k, η k • e k = 0) :
    nonstationaryInexactKM T lam η e x₀ = nonstationaryInexactKM T lam 0 0 x₀ := by
  funext k; induction k with | zero => rfl | succ k ih => simp [ih, h k]

private lemma isFejerMonotone_exact_km {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {α lam : ℕ → ℝ} {T : ℕ → H → H} {C : Set H} (x₀ : H)
    (hlam : ∀ k, lam k ∈ Set.Icc 0 (1 / α k))
    (hT : ∀ k, Optimization.IsAveragedOn (α k) Set.univ (T k))
    (hC_eq : ∀ k, Function.fixedPoints (T k) = C) :
    Metric.IsFejerMonotone C (nonstationaryInexactKM T lam 0 0 x₀) := by
  rw [Metric.isFejerMonotone_iff]
  intro z hz k
  simpa [dist_eq_norm] using
    (hT k).norm_krasnoselskiiAvg_sub_le (hlam k).1 (hlam k).2
      (nonstationaryInexactKM T lam 0 0 x₀ k) ((hC_eq k).symm ▸ hz)

section HilbertSubregularExact

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Geometric sufficiency for $\beta_k \le 1$: if $B[\bar{x}; \delta_k] \not\subseteq C$, then
$\beta_k \le 1$ and $1 - \beta_k \in [0, 1]$. -/
theorem kmBeta_le_one_of_not_closedBall_subset {α lam γ δ : ℕ → ℝ} {T : ℕ → H → H} {C : Set H}
    {xBar : H} {k : ℕ} (hlam : lam k ∈ Set.Icc 0 (1 / α k))
    (hT : Optimization.IsAveragedOn (α k) Set.univ (T k))
    (hC_ne : C.Nonempty) (hC_eq : Function.fixedPoints (T k) = C) (hγ_pos : 0 < γ k)
    (hsub : ∀ x ∈ Metric.closedBall xBar (δ k),
      Metric.infDist x (Function.fixedPoints (T k)) ≤ γ k * ‖x - T k x‖)
    (hnot : ¬ Metric.closedBall xBar (δ k) ⊆ C) :
    kmBeta α lam γ k ≤ 1 ∧ 1 - kmBeta α lam γ k ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨x, hx_ball, hx_not⟩ := Set.not_subset.mp hnot
  have hqne := Optimization.IsQuasiNonexpansiveOn.of_isNonexpansiveOn hT.isNonexpansiveOn
  have hC_cl : IsClosed C := by
    simpa [fixedPointsOn_univ, hC_eq] using hqne.isClosed_fixedPointsOn isClosed_univ
  have hC_cv : Convex ℝ C := by
    simpa [fixedPointsOn_univ, hC_eq] using hqne.convex_fixedPointsOn convex_univ
  have hd_pos : 0 < Metric.infDist x C := by
    rcases (Metric.infDist_nonneg (x := x) (s := C)).eq_or_lt with h0 | hpos
    · exact absurd ((hC_cl.mem_iff_infDist_zero hC_ne).mpr h0.symm) hx_not
    · exact hpos
  set p := Metric.nearestPointProj C x
  have hp_fix : p ∈ Function.fixedPoints (T k) :=
    hC_eq.symm ▸ nearestPointProj_mem_of_isClosed_convex hC_ne hC_cl hC_cv x
  have hstep := hT.norm_krasnoselskiiAvg_sub_sq_le hlam.1 x hp_fix
  rw [norm_sub_nearestPointProj_eq_infDist hC_ne hC_cl hC_cv x] at hstep
  have hdist_le : Metric.infDist x C ≤ γ k * ‖x - T k x‖ := hC_eq ▸ hsub x hx_ball
  have hsq_div : Metric.infDist x C ^ 2 / (γ k) ^ 2 ≤ ‖x - T k x‖ ^ 2 := by
    have hsq := pow_le_pow_left₀ Metric.infDist_nonneg hdist_le 2
    rw [mul_pow] at hsq; exact (div_le_iff₀ (sq_pos_of_pos hγ_pos)).mpr (by linarith)
  have hmul : kmBeta α lam γ k * Metric.infDist x C ^ 2 ≤
      lam k * (1 / α k - lam k) * ‖x - T k x‖ ^ 2 :=
    (by rw [kmBeta_def]; ring : kmBeta α lam γ k * Metric.infDist x C ^ 2 =
      lam k * (1 / α k - lam k) * (Metric.infDist x C ^ 2 / (γ k) ^ 2)).trans_le
      (mul_le_mul_of_nonneg_left hsq_div (mul_nonneg hlam.1 (sub_nonneg.mpr hlam.2)))
  have hprod_nn : 0 ≤ (1 - kmBeta α lam γ k) * Metric.infDist x C ^ 2 := by
    linarith [sq_nonneg ‖krasnoselskiiAvg (lam k) (T k) x - p‖]
  have h1_sub_nn := nonneg_of_mul_nonneg_left hprod_nn (sq_pos_of_pos hd_pos)
  exact ⟨by linarith, ⟨h1_sub_nn, by linarith [kmBeta_nonneg γ hlam]⟩⟩

/-- Unconditional exact-KM distance contraction with $\tilde{\rho}_k := \max(1 - \beta_k, 0)$:
$\tilde{\rho}_k \in [0, 1]$, $\mathrm{infDist}(x_{k+1}, C) \le \tilde{\rho}_k^{1/2}
\mathrm{infDist}(x_k, C)$, and $\lim_{k \to \infty} \mathrm{infDist}(x_k, C)$ exists. -/
theorem exact_km_infDist_le_max_and_exists_tendsto {α lam γ δ : ℕ → ℝ} {T : ℕ → H → H}
    {C : Set H} {x₀ xBar : H}
    (hlam : ∀ k, lam k ∈ Set.Icc 0 (1 / α k))
    (hT : ∀ k, Optimization.IsAveragedOn (α k) Set.univ (T k))
    (hxBar : xBar ∈ C) (hC_eq : ∀ k, Function.fixedPoints (T k) = C)
    (hγ_pos : ∀ k, 0 < γ k) (hδ_pos : ∀ k, 0 < δ k)
    (hsub : ∀ k, ∀ x ∈ Metric.closedBall xBar (δ k),
      Metric.infDist x (Function.fixedPoints (T k)) ≤ γ k * ‖x - T k x‖)
    (hx₀ : x₀ ∈ Metric.closedBall xBar (⨅ i, δ i)) :
    (∀ k, max (1 - kmBeta α lam γ k) 0 ∈ Set.Icc (0 : ℝ) 1 ∧
      Metric.infDist (nonstationaryInexactKM T lam 0 0 x₀ (k + 1)) C ≤
        max (1 - kmBeta α lam γ k) 0 ^ ((1 : ℝ) / 2) *
          Metric.infDist (nonstationaryInexactKM T lam 0 0 x₀ k) C) ∧
      ∃ l ≥ 0, Tendsto (fun k ↦ Metric.infDist (nonstationaryInexactKM T lam 0 0 x₀ k) C)
        atTop (𝓝 l) := by
  refine ⟨fun k ↦ ?_,
    (isFejerMonotone_exact_km x₀ hlam hT hC_eq).exists_tendsto_infDist ⟨xBar, hxBar⟩⟩
  have hmax_mem : max (1 - kmBeta α lam γ k) 0 ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨le_max_right _ _, max_le (by linarith [kmBeta_nonneg γ (hlam k)]) zero_le_one⟩
  refine ⟨hmax_mem, ?_⟩
  have hsq := infDist_sq_le_one_sub_kmBeta_mul_add (0 : ℕ → H) hlam (fun _ ↦ le_rfl) hT hxBar
    hC_eq hγ_pos hδ_pos hsub (by simp) (by simp) hx₀ k
  rw [kmPerturbError_eq_zero_of_zero _ _ _ _ _ _ (Or.inl rfl), add_zero] at hsq
  have hsqrt := Real.sqrt_le_sqrt
    (hsq.trans (mul_le_mul_of_nonneg_right (le_max_left _ (0 : ℝ)) (sq_nonneg _)))
  rwa [Real.sqrt_sq Metric.infDist_nonneg, Real.sqrt_mul hmax_mem.1,
    Real.sqrt_sq Metric.infDist_nonneg, Real.sqrt_eq_rpow] at hsqrt

/-- Unconditional exact-KM $R$-linear convergence with $\rho := \sup_k \max(1 - \beta_k, 0)$:
$\rho \in [0, 1)$ and there exists $\hat{x} \in C$ with
$\|x_k - \hat{x}\| \le 2 \rho^{k/2} \mathrm{infDist}(x_0, C)$ and
`Optimization.ConvergesRLinearlyTo x xHat`. -/
theorem exact_km_exists_convergesRLinearlyTo_max {α lam γ δ : ℕ → ℝ} {T : ℕ → H → H}
    {C : Set H} {x₀ xBar : H}
    (hlam : ∀ k, lam k ∈ Set.Icc 0 (1 / α k))
    (hT : ∀ k, Optimization.IsAveragedOn (α k) Set.univ (T k))
    (hxBar : xBar ∈ C) (hC_eq : ∀ k, Function.fixedPoints (T k) = C)
    (hγ_pos : ∀ k, 0 < γ k) (hδ_pos : ∀ k, 0 < δ k)
    (hsub : ∀ k, ∀ x ∈ Metric.closedBall xBar (δ k),
      Metric.infDist x (Function.fixedPoints (T k)) ≤ γ k * ‖x - T k x‖)
    (hx₀ : x₀ ∈ Metric.closedBall xBar (⨅ i, δ i))
    (hlam_inf : 0 < ⨅ k, lam k) (hlam_bdd : BddAbove (Set.range lam))
    (hlam_sup : ⨆ k, lam k < 1 / (⨆ k, α k)) (hγ_bdd : BddAbove (Set.range γ)) :
    let ρ := ⨆ k, max (1 - kmBeta α lam γ k) 0
    ρ ∈ Set.Ico (0 : ℝ) 1 ∧
      ∃ xHat ∈ C,
        (∀ k, ‖nonstationaryInexactKM T lam 0 0 x₀ k - xHat‖ ≤
          2 * ρ ^ ((k : ℝ) / 2) * Metric.infDist x₀ C) ∧
        Optimization.ConvergesRLinearlyTo (nonstationaryInexactKM T lam 0 0 x₀) xHat := by
  intro ρ
  have hα_bdd : BddAbove (Set.range α) := ⟨1, by rintro _ ⟨i, rfl⟩; exact (hT i).1.2⟩
  have hlam_bddB : BddBelow (Set.range lam) := ⟨0, by rintro _ ⟨i, rfl⟩; exact (hlam i).1⟩
  set c : ℝ := (⨅ i, lam i) * (1 / (⨆ i, α i) - (⨆ i, lam i)) / (⨆ i, γ i) ^ 2
  have hγ_sup_pos : 0 < ⨆ i, γ i := (hγ_pos 0).trans_le (le_ciSup hγ_bdd 0)
  have hc_pos : 0 < c :=
    div_pos (mul_pos hlam_inf (sub_pos.mpr hlam_sup)) (sq_pos_of_pos hγ_sup_pos)
  have hβ_ge : ∀ k, c ≤ kmBeta α lam γ k := fun k ↦ by
    have h1α : 1 / (⨆ i, α i) ≤ 1 / α k := one_div_le_one_div_of_le (hT k).1.1 (le_ciSup hα_bdd k)
    have hnum : (⨅ i, lam i) * (1 / (⨆ i, α i) - (⨆ i, lam i)) ≤ lam k * (1 / α k - lam k) :=
      mul_le_mul (ciInf_le hlam_bddB k) (by linarith [le_ciSup hlam_bdd k])
        (sub_pos.mpr hlam_sup).le (hlam k).1
    have hden : (γ k) ^ 2 ≤ (⨆ i, γ i) ^ 2 :=
      pow_le_pow_left₀ (hγ_pos k).le (le_ciSup hγ_bdd k) 2
    exact (div_le_div_of_nonneg_left
      (mul_nonneg hlam_inf.le (sub_pos.mpr hlam_sup).le) (sq_pos_of_pos (hγ_pos k)) hden).trans
      (div_le_div_of_nonneg_right hnum (sq_nonneg _))
  have hrmax_bdd : BddAbove (Set.range fun k ↦ max (1 - kmBeta α lam γ k) 0) :=
    ⟨1, by rintro _ ⟨k, rfl⟩; exact max_le (by linarith [kmBeta_nonneg γ (hlam k)]) zero_le_one⟩
  have hρ0 : 0 ≤ ρ := (le_max_right _ _).trans (le_ciSup hrmax_bdd 0)
  have hρ_le_max : ρ ≤ max (1 - c) 0 :=
    ciSup_le fun k ↦ max_le ((by linarith [hβ_ge k] : 1 - kmBeta α lam γ k ≤ 1 - c).trans
      (le_max_left _ _)) (le_max_right _ _)
  have hρ1 : ρ < 1 := hρ_le_max.trans_lt (max_lt (by linarith) zero_lt_one)
  refine ⟨⟨hρ0, hρ1⟩, ?_⟩
  set μ : ℝ := ρ ^ ((1 : ℝ) / 2)
  have hμ0 : 0 ≤ μ := Real.rpow_nonneg hρ0 _
  have hμ1 : μ < 1 := Real.rpow_lt_one hρ0 hρ1 (by norm_num)
  have hC_cl : IsClosed C :=
    iInter_fixedPoints_eq_of_forall_eq hC_eq ▸ isClosed_iInter_fixedPoints_of_isAveragedOn hT
  have hstep_all := (exact_km_infDist_le_max_and_exists_tendsto hlam hT hxBar hC_eq hγ_pos hδ_pos
    hsub hx₀).1
  have hcontr : ∀ k ≥ 0, Metric.infDist (nonstationaryInexactKM T lam 0 0 x₀ (k + 1)) C ≤
      μ * Metric.infDist (nonstationaryInexactKM T lam 0 0 x₀ k) C := fun k _ ↦
    (hstep_all k).2.trans (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (le_max_right _ _) (le_ciSup hrmax_bdd k) (by positivity))
      Metric.infDist_nonneg)
  obtain ⟨xHat, hxHat_mem, hrlin, hbound, -⟩ :=
    exists_mem_and_convergesRLinearlyTo_of_isFejerMonotone_tail_infDist ⟨xBar, hxBar⟩ hC_cl
      (isFejerMonotone_exact_km x₀ hlam hT hC_eq) hμ0 hμ1 hcontr
  refine ⟨xHat, hxHat_mem, fun k ↦ ?_, hrlin⟩
  have hμk : μ ^ k = ρ ^ ((k : ℝ) / 2) := by
    rw [← Real.rpow_natCast μ k, ← Real.rpow_mul hρ0]; ring_nf
  simpa [hμk] using hbound k (Nat.zero_le k)

/-- Repaired exact-KM distance contraction under explicit $\forall k,\, \beta_k \le 1$. -/
theorem exact_km_infDist_le_and_exists_tendsto_of_kmBeta_le_one {α lam γ δ : ℕ → ℝ}
    {T : ℕ → H → H} {C : Set H} {x₀ xBar : H}
    (hlam : ∀ k, lam k ∈ Set.Icc 0 (1 / α k))
    (hT : ∀ k, Optimization.IsAveragedOn (α k) Set.univ (T k))
    (hxBar : xBar ∈ C) (hC_eq : ∀ k, Function.fixedPoints (T k) = C)
    (hγ_pos : ∀ k, 0 < γ k) (hδ_pos : ∀ k, 0 < δ k)
    (hsub : ∀ k, ∀ x ∈ Metric.closedBall xBar (δ k),
      Metric.infDist x (Function.fixedPoints (T k)) ≤ γ k * ‖x - T k x‖)
    (hx₀ : x₀ ∈ Metric.closedBall xBar (⨅ i, δ i)) (hβ : ∀ k, kmBeta α lam γ k ≤ 1) :
    (∀ k, 1 - kmBeta α lam γ k ∈ Set.Icc (0 : ℝ) 1 ∧
      Metric.infDist (nonstationaryInexactKM T lam 0 0 x₀ (k + 1)) C ≤
        (1 - kmBeta α lam γ k) ^ ((1 : ℝ) / 2) *
          Metric.infDist (nonstationaryInexactKM T lam 0 0 x₀ k) C) ∧
      ∃ l ≥ 0, Tendsto (fun k ↦ Metric.infDist (nonstationaryInexactKM T lam 0 0 x₀ k) C)
        atTop (𝓝 l) := by
  have hmax_eq : ∀ k, max (1 - kmBeta α lam γ k) 0 = 1 - kmBeta α lam γ k := fun k ↦
    max_eq_left (sub_nonneg.mpr (hβ k))
  simpa only [hmax_eq] using
    exact_km_infDist_le_max_and_exists_tendsto hlam hT hxBar hC_eq hγ_pos hδ_pos hsub hx₀

/-- Repaired exact-KM $R$-linear convergence to a common fixed point $\hat{x} \in C$ under explicit
$\forall k,\, \beta_k \le 1$. -/
theorem exact_km_exists_convergesRLinearlyTo_of_kmBeta_le_one {α lam γ δ : ℕ → ℝ}
    {T : ℕ → H → H} {C : Set H} {x₀ xBar : H}
    (hlam : ∀ k, lam k ∈ Set.Icc 0 (1 / α k))
    (hT : ∀ k, Optimization.IsAveragedOn (α k) Set.univ (T k))
    (hxBar : xBar ∈ C) (hC_eq : ∀ k, Function.fixedPoints (T k) = C)
    (hγ_pos : ∀ k, 0 < γ k) (hδ_pos : ∀ k, 0 < δ k)
    (hsub : ∀ k, ∀ x ∈ Metric.closedBall xBar (δ k),
      Metric.infDist x (Function.fixedPoints (T k)) ≤ γ k * ‖x - T k x‖)
    (hx₀ : x₀ ∈ Metric.closedBall xBar (⨅ i, δ i)) (hβ : ∀ k, kmBeta α lam γ k ≤ 1)
    (hlam_inf : 0 < ⨅ k, lam k) (hlam_bdd : BddAbove (Set.range lam))
    (hlam_sup : ⨆ k, lam k < 1 / (⨆ k, α k)) (hγ_bdd : BddAbove (Set.range γ)) :
    let ρ := ⨆ k, (1 - kmBeta α lam γ k)
    ρ ∈ Set.Ico (0 : ℝ) 1 ∧
      ∃ xHat ∈ C,
        (∀ k, ‖nonstationaryInexactKM T lam 0 0 x₀ k - xHat‖ ≤
          2 * ρ ^ ((k : ℝ) / 2) * Metric.infDist x₀ C) ∧
        Optimization.ConvergesRLinearlyTo (nonstationaryInexactKM T lam 0 0 x₀) xHat := by
  have hmax_eq : (fun k ↦ max (1 - kmBeta α lam γ k) 0) = fun k ↦ 1 - kmBeta α lam γ k :=
    funext fun k ↦ max_eq_left (sub_nonneg.mpr (hβ k))
  have hres := exact_km_exists_convergesRLinearlyTo_max hlam hT hxBar hC_eq hγ_pos hδ_pos hsub hx₀
    hlam_inf hlam_bdd hlam_sup hγ_bdd
  dsimp only at hres ⊢; rwa [hmax_eq] at hres

end HilbertSubregularExact

/-- Counterexample on $\mathbb{R}$ showing that $1 - \beta_k \in [0, 1]$ can fail in the exact
regime when $B[\bar{x}; \delta_k] \subseteq C$: taking $C = [-2, 2]$, $T_k = P_C$,
$\alpha_k = 1/2$, $\lambda_k = 1$, $\bar{x} = 0$, $\delta_k = 1$, $\gamma_k = 1/2$, and $x_0 = 0$
satisfies every hypothesis of both parts, yet $\beta_0 = 4 > 1$ and $1 - \beta_0 = -3 \notin
[0, 1]$. -/
theorem counterexample_cor_Tkdistlinear_beta_gt_one :
    ∃ (T : ℕ → ℝ → ℝ) (α lam γ δ : ℕ → ℝ) (C : Set ℝ) (x₀ xBar : ℝ),
      (∀ k, α k ∈ Set.Ioc (0 : ℝ) 1) ∧ (∀ k, lam k ∈ Set.Icc (0 : ℝ) (1 / α k)) ∧
      (∀ k, Optimization.IsAveragedOn (α k) Set.univ (T k)) ∧
      (∀ k, Function.fixedPoints (T k) = C) ∧
      xBar ∈ C ∧ (∀ k, 0 < γ k) ∧ (∀ k, 0 < δ k) ∧
      (∀ k, ∀ x ∈ Metric.closedBall xBar (δ k),
        Metric.infDist x (Function.fixedPoints (T k)) ≤ γ k * ‖x - T k x‖) ∧
      0 < (⨅ k, δ k) ∧ x₀ ∈ Metric.closedBall xBar (⨅ k, δ k) ∧
      0 < (⨅ k, lam k) ∧ BddAbove (Set.range lam) ∧
      (⨆ k, lam k) < 1 / (⨆ k, α k) ∧ 0 < (⨆ k, α k) ∧
      BddAbove (Set.range γ) ∧ 0 < (⨆ k, γ k) ∧
      kmBeta α lam γ 0 = 4 ∧ 1 - kmBeta α lam γ 0 ∉ Set.Icc (0 : ℝ) 1 := by
  let C : Set ℝ := Set.Icc (-2 : ℝ) 2
  let T : ℕ → ℝ → ℝ := fun _ ↦ Metric.nearestPointProj C
  let α : ℕ → ℝ := fun _ ↦ 1 / 2
  let lam : ℕ → ℝ := fun _ ↦ 1
  let γ : ℕ → ℝ := fun _ ↦ 1 / 2
  let δ : ℕ → ℝ := fun _ ↦ 1
  have hC_ne : C.Nonempty := ⟨0, by simp [C]⟩
  have hT_avg : ∀ k, Optimization.IsAveragedOn (α k) Set.univ (T k) := fun _ ↦
    Optimization.isFirmlyNonexpansiveOn_iff_isAveragedOn_half.mp
      (Optimization.isFirmlyNonexpansiveOn_univ_iff.mpr
        (isFirmlyNonexpansive_nearestPointProj hC_ne isClosed_Icc (convex_Icc (-2) 2)))
  have hC_eq : ∀ k, Function.fixedPoints (T k) = C := fun _ ↦ by
    ext x
    refine ⟨fun hx ↦ hx ▸ nearestPointProj_mem_of_isClosed_convex hC_ne isClosed_Icc
      (convex_Icc (-2) 2) x, fun hx ↦ Metric.nearestPointProj_of_mem hx⟩
  have hβ0 : kmBeta α lam γ 0 = 4 := by norm_num [kmBeta_def, α, lam, γ]
  refine ⟨T, α, lam, γ, δ, C, 0, 0,
    fun _ ↦ ⟨by norm_num, by norm_num⟩, fun _ ↦ ⟨by norm_num, by norm_num [lam, α]⟩,
    hT_avg, hC_eq, by simp [C], fun _ ↦ by norm_num, fun _ ↦ zero_lt_one,
    fun k x hx ↦ ?_, by simp [δ], by simp [δ],
    by simp [lam], ⟨1, by rintro _ ⟨_, rfl⟩; rfl⟩,
    by simp [lam, α], by simp [α],
    ⟨1 / 2, by rintro _ ⟨_, rfl⟩; rfl⟩, by simp [γ],
    hβ0, by rw [hβ0]; simp⟩
  rw [hC_eq k]
  have hx_mem : x ∈ C := by
    rw [Real.closedBall_eq_Icc, zero_sub, zero_add] at hx
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  rw [Metric.infDist_zero_of_mem hx_mem]; positivity

end ExactSubregularRate

end Papers.arxiv_2203_10720
