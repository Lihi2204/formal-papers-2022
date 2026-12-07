module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Nicolò Dal Fabbro, Subhrakanti Dey,
Michele Rossi, and Luca Schenato, "SHED: A Newton-type algorithm for federated learning
based on incremental Hessian eigenvector sharing", arXiv:2202.05800 (v2),
https://arxiv.org/abs/2202.05800.
Original paper copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2202_05800.LineSearchPeriodic
public import Papers.arxiv_2202_05800.LogisticRegression
public import Papers.arxiv_2202_05800.StepSizeConvex

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

/-!
# Linear and Superlinear Convergence Rates of SHED for Smooth Strongly Convex Objectives

Local entry invariance, global R-linear convergence, asymptotic optimizer Lyapunov bounds,
periodic convex contraction bounds, R-superlinear convergence under sublinear-gap exact spectral
matching, concrete periodic and `Fib-SHED` superlinear instantiations (including federated
`ℓ²`-regularized logistic regression), and a 3D counterexample clarifying the optimum-eigenvalue
condition in the asymptotic Lyapunov bound (`arXiv:2202.05800v2`, under standard Lean axioms).

## Main declarations

* **Part 1**: `shedUnitStepRate`, `shedUnitStepRate_def`, `shedUnitStepRate_nonneg`,
  `norm_shedTrajectory_succ_sub_le_shedUnitStepRate`, `shed_invariance_of_entry_of_smoothBound`,
  `shed_invariance_of_entry`, `shed_invariance_of_div_entry`,
  `shed_linear_convergence_of_strict_entry`, `shed_linear_convergence_of_entry_of_smoothBound`,
  `shed_linear_convergence_of_entry`, `shed_linear_convergence_of_div_entry`,
  `shed_eventually_linear_of_boundedDelay`.
* **Part 2**: `shedExactMatchSet`, `shedExactMatchSet_def`, `mem_shedExactMatchSet`,
  `shedOptRhoBar`, `shedOptRhoBar_def`, `shedOptMinEigBar`, `shedOptMinEigBar_def`,
  `shedOptExactMatchSet`, `shedOptExactMatchSet_def`, `mem_shedOptExactMatchSet`,
  `forall_card_shedOptExactMatchSet_eq_zero_iff`, `abs_shedRhoBar_sub_shedOptRhoBar_le`,
  `abs_shedMinEigBar_sub_shedOptMinEigBar_le`, `one_sub_shedMinEigBar_div_shedRhoBar_le`,
  `shed_rootConvergenceFactor_le_optLyapunovBound_of_lt`,
  `shed_rootConvergenceFactor_le_optLyapunovBound`, `hasBoundedRenewalDelay_periodicRenewalSet`,
  `shed_rootConvergenceFactor_periodic_le`, `part2CounterexampleCost`,
  `part2CounterexampleCost_isFedSmoothStronglyConvex`,
  `shed_part2_iterate_vs_optimum_counterexample`.
* **Part 3**: `shed_superlinear_convergence_of_card_exactMatch`,
  `shed_superlinear_convergence_of_forall_card_exactMatch`, `mem_shedExactMatchSet_of_forall_ge`,
  `shed_superlinear_of_periodic_ge_dim`, `shed_superlinear_of_fibRenewalSet`,
  `logistic_fibSHED_superlinear`, `gnShed_eventually_linear`.

## Source correspondence

Corresponds to `JMLR/section_5.tex` (`lines 116–158`) and `JMLR/Appendix_A.tex` (`lines 29–81`) in
`arXiv:2202.05800v2` (Theorem 10 Parts 1–3, Eqs. (33)–(36), Eqs. (42)–(45), and Section 5.1).

## Formalization Notes

* **`JMLR/section_5.tex:130–138` and `JMLR/Appendix_A.tex:70–74` (Theorem 10, Part 2)**:
  `section_5.tex:130` writes $|\mathcal{X}_t| = 0$ on $\mathcal{X}_t = \{k \le t :
  \bar{\rho}_k = \bar{\lambda}_{n,k}\}$, whereas `Appendix_A.tex:72–74` factors out
  $1 - \bar{\lambda}_n^o / \bar{\rho}_k^o$ at $\boldsymbol{\theta}^*$. Under a repeated trailing
  eigenvalue at $\boldsymbol{\theta}^*$, $|\mathcal{X}_t| = 0$ can hold for all $t$ while the
  Part 2 bound is $0 < 4/5 \le a_*$ (`shed_part2_iterate_vs_optimum_counterexample`); using
  `shedOptExactMatchSet` yields `shed_rootConvergenceFactor_le_optLyapunovBound`.
-/

public section

namespace Papers.arxiv_2202_05800

open Filter InnerProductSpace Matrix Optimization Set
open scoped ENNReal MatrixOrder Matrix.Norms.L2Operator RealInnerProductSpace Topology

/-! ### Part 1: Unit-Step Contraction Rate, Entry Invariance, and R-Linear Convergence -/

section FixedSchedule

variable {M n : ℕ} [NeZero M] [NeZero n]
  {f : Fin M → EuclideanSpace ℝ (Fin n) → ℝ} {κ K L : Fin M → ℝ}
  (hf : IsFedSmoothStronglyConvex f κ K L) (I : Set ℕ) (d : ℕ → Fin M → ℕ)

/-- Unit-step error contraction factor $c_t$ of SHED at iteration `t`, bounding
`‖θ (t + 1) - θ*‖ ≤ c_t * ‖θ t - θ*‖` whenever `shedStepSize ... t = 1`. -/
@[expose] noncomputable def shedUnitStepRate
    (α β : ℝ) (θ₀ : EuclideanSpace ℝ (Fin n)) (t : ℕ) : ℝ :=
  let θStar := minimizerOfStrongConvex (fedCost f) hf.isLocalSmoothStronglyConvex
  (1 - shedMinEigBar hf I d α β θ₀ t / shedRhoBar hf I d α β θ₀ t) +
    (avgLip L / shedRhoBar hf I d α β θ₀ t) *
      ‖shedTrajectory hf I d α β θ₀ (lastRenewal I t) - θStar‖ +
    (3 * avgLip L / (2 * shedRhoBar hf I d α β θ₀ t)) * ‖shedTrajectory hf I d α β θ₀ t - θStar‖

/-- Definitional expansion of `shedUnitStepRate`. -/
theorem shedUnitStepRate_def (α β : ℝ) (θ₀ : EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    shedUnitStepRate hf I d α β θ₀ t =
      let θStar := minimizerOfStrongConvex (fedCost f) hf.isLocalSmoothStronglyConvex
      (1 - shedMinEigBar hf I d α β θ₀ t / shedRhoBar hf I d α β θ₀ t) +
        (avgLip L / shedRhoBar hf I d α β θ₀ t) *
          ‖shedTrajectory hf I d α β θ₀ (lastRenewal I t) - θStar‖ +
        (3 * avgLip L / (2 * shedRhoBar hf I d α β θ₀ t)) *
          ‖shedTrajectory hf I d α β θ₀ t - θStar‖ := rfl
omit [NeZero M] in
private lemma avgKappa_le_shedMinEigBar (α β : ℝ) (θ₀ : EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    avgKappa κ ≤ shedMinEigBar hf I d α β θ₀ t :=
  avgKappa_le_cvxMinEigBar (fun i ↦ (hf i).posDef_hessianMat _) (fun i ↦ (hf i).hessian_lower _)

/-- `shedUnitStepRate` is nonnegative at every iteration `t`. -/
theorem shedUnitStepRate_nonneg (α β : ℝ) (θ₀ : EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    0 ≤ shedUnitStepRate hf I d α β θ₀ t := by
  rw [shedUnitStepRate_def]; dsimp only
  have hρ := shedRhoBar_pos hf I d α β θ₀ t
  have h1 := sub_nonneg.mpr ((div_le_one hρ).mpr (cvxMinEigBar_le_cvxRhoBar _ _ _))
  have hL := avgLip_nonneg hf; exact add_nonneg (add_nonneg h1 (by positivity)) (by positivity)

/-- When `shedStepSize ... t = 1`, `‖θ (t + 1) - θ*‖ ≤ shedUnitStepRate ... t * ‖θ t - θ*‖`. -/
theorem norm_shedTrajectory_succ_sub_le_shedUnitStepRate
    (α β : ℝ) (θ₀ : EuclideanSpace ℝ (Fin n)) (t : ℕ) (hstep : shedStepSize hf I d α β θ₀ t = 1) :
    let θStar := minimizerOfStrongConvex (fedCost f) hf.isLocalSmoothStronglyConvex
    ‖shedTrajectory hf I d α β θ₀ (t + 1) - θStar‖ ≤
      shedUnitStepRate hf I d α β θ₀ t * ‖shedTrajectory hf I d α β θ₀ t - θStar‖ := by
  intro θStar
  have hbase := norm_shedTrajectory_succ_sub_minimizer_le_of_step_eq_one hf I d α β θ₀ t hstep
  dsimp only at hbase
  let θt := shedTrajectory hf I d α β θ₀ t
  let θk := shedTrajectory hf I d α β θ₀ (lastRenewal I t)
  let ρbar := shedRhoBar hf I d α β θ₀ t; have hρ := shedRhoBar_pos hf I d α β θ₀ t
  have htri : ‖θt - θk‖ ≤ ‖θt - θStar‖ + ‖θk - θStar‖ := by
    simpa only [sub_sub_sub_cancel_right] using norm_sub_le (θt - θStar) (θk - θStar)
  have hmul := mul_le_mul_of_nonneg_left htri (div_nonneg (avgLip_nonneg hf) hρ.le)
  have hrate : (1 - shedMinEigBar hf I d α β θ₀ t / ρbar) + (avgLip L / ρbar) * ‖θt - θk‖ +
      (avgLip L / (2 * ρbar)) * ‖θt - θStar‖ ≤ shedUnitStepRate hf I d α β θ₀ t := by
    rw [shedUnitStepRate_def]; dsimp only
    linarith [show (avgLip L / ρbar) * (‖θt - θStar‖ + ‖θk - θStar‖) +
      (avgLip L / (2 * ρbar)) * ‖θt - θStar‖ = (avgLip L / ρbar) * ‖θk - θStar‖ +
      (3 * avgLip L / (2 * ρbar)) * ‖θt - θStar‖ by field_simp [hρ.ne']; ring]
  exact hbase.trans (mul_le_mul_of_nonneg_right hrate (norm_nonneg _))
private lemma shedTrajectory_eq_minimizer_of_ge (α β : ℝ) (θ₀ : EuclideanSpace ℝ (Fin n)) {T₀ : ℕ}
    (hT₀ : shedTrajectory hf I d α β θ₀ T₀ =
      minimizerOfStrongConvex (fedCost f) hf.isLocalSmoothStronglyConvex) :
    ∀ t ≥ T₀, shedTrajectory hf I d α β θ₀ t =
      minimizerOfStrongConvex (fedCost f) hf.isLocalSmoothStronglyConvex := by
  intro t ht; obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le ht; clear ht
  induction m with
  | zero => exact hT₀
  | succ m ih =>
    rw [← add_assoc, shedTrajectory_succ, ih, ntUpdate_def, gradient_minimizerOfStrongConvex]
    simp
private lemma rootConvergenceFactor_eq_zero_of_exists_eq_minimizer
    (α β : ℝ) (θ₀ : EuclideanSpace ℝ (Fin n)) (hex : ∃ T₀ : ℕ, shedTrajectory hf I d α β θ₀ T₀ =
      minimizerOfStrongConvex (fedCost f) hf.isLocalSmoothStronglyConvex) :
    Optimization.rootConvergenceFactor (shedTrajectory hf I d α β θ₀)
      (minimizerOfStrongConvex (fedCost f) hf.isLocalSmoothStronglyConvex) = 0 := by
  obtain ⟨T₀, hT₀⟩ := hex
  have hev : ∀ᶠ t : ℕ in atTop, dist (shedTrajectory hf I d α β θ₀ t)
      (minimizerOfStrongConvex (fedCost f) hf.isLocalSmoothStronglyConvex) ≤ (0 : ℝ) ^ t := by
    filter_upwards [eventually_ge_atTop (max T₀ 1)] with t ht
    rw [shedTrajectory_eq_minimizer_of_ge hf I d α β θ₀ hT₀ t ((le_max_left T₀ 1).trans ht),
      dist_self, zero_pow (by have := (le_max_right T₀ 1).trans ht; omega)]
  exact nonpos_iff_eq_zero.mp
    (by simpa using Optimization.rootConvergenceFactor_le_of_eventually_le_pow le_rfl hev)
private lemma shedUnitStepRate_le_one_sub_div (α β : ℝ) (θ₀ : EuclideanSpace ℝ (Fin n)) (t : ℕ)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : (3 / 2 : ℝ) * avgLip L * ‖shedTrajectory hf I d α β θ₀ t -
      minimizerOfStrongConvex (fedCost f) hf.isLocalSmoothStronglyConvex‖ +
      avgLip L * shedDelayMaxError hf I d α β θ₀ t ≤ avgKappa κ - δ) :
    shedUnitStepRate hf I d α β θ₀ t ≤ 1 - δ / avgSmooth K := by
  let θStar := minimizerOfStrongConvex (fedCost f) hf.isLocalSmoothStronglyConvex
  let θt := shedTrajectory hf I d α β θ₀ t
  let θk := shedTrajectory hf I d α β θ₀ (lastRenewal I t)
  let ρbar := shedRhoBar hf I d α β θ₀ t; have hρ_pos := shedRhoBar_pos hf I d α β θ₀ t
  have hρ_hi := shedRhoBar_le_avgSmooth hf I d α β θ₀ t
  have hlam_lo := avgKappa_le_shedMinEigBar hf I d α β θ₀ t
  have hk_le : ‖θk - θStar‖ ≤ shedDelayMaxError hf I d α β θ₀ t := by
    rw [shedDelayMaxError_def]; exact le_max_right _ _
  have hnum : avgLip L * ‖θk - θStar‖ + (3 / 2 : ℝ) * avgLip L * ‖θt - θStar‖ -
      shedMinEigBar hf I d α β θ₀ t ≤ -δ := by
    have hm := mul_le_mul_of_nonneg_left hk_le (avgLip_nonneg hf); linarith
  have hrew : shedUnitStepRate hf I d α β θ₀ t = 1 +
      (avgLip L * ‖θk - θStar‖ + (3 / 2 : ℝ) * avgLip L * ‖θt - θStar‖ -
        shedMinEigBar hf I d α β θ₀ t) / ρbar := by
    rw [shedUnitStepRate_def]; dsimp only [ρbar, θk, θt, θStar]; field_simp [hρ_pos.ne']; ring
  have hdiv1 : (avgLip L * ‖θk - θStar‖ + (3 / 2 : ℝ) * avgLip L * ‖θt - θStar‖ -
      shedMinEigBar hf I d α β θ₀ t) / ρbar ≤ -(δ / ρbar) := by
    simpa only [neg_div] using div_le_div_of_nonneg_right hnum hρ_pos.le
  linarith [hrew, hdiv1, div_le_div_of_nonneg_left hδ0 hρ_pos hρ_hi]
private lemma shedDelayMaxError_succ_le (α β : ℝ) (θ₀ : EuclideanSpace ℝ (Fin n)) (t : ℕ)
    (hstep_le : ‖shedTrajectory hf I d α β θ₀ (t + 1) -
        minimizerOfStrongConvex (fedCost f) hf.isLocalSmoothStronglyConvex‖ ≤
      ‖shedTrajectory hf I d α β θ₀ t -
        minimizerOfStrongConvex (fedCost f) hf.isLocalSmoothStronglyConvex‖) :
    shedDelayMaxError hf I d α β θ₀ (t + 1) ≤ shedDelayMaxError hf I d α β θ₀ t := by
  let θStar := minimizerOfStrongConvex (fedCost f) hf.isLocalSmoothStronglyConvex
  rw [shedDelayMaxError_def, shedDelayMaxError_def]
  have h1 := hstep_le.trans (le_max_left ‖shedTrajectory hf I d α β θ₀ t - θStar‖
    ‖shedTrajectory hf I d α β θ₀ (lastRenewal I t) - θStar‖)
  rcases lastRenewal_succ_cases I t with hren | hren
  · rw [hren]; exact max_le h1 (le_max_right _ _)
  · rw [hren, max_self]; exact h1
private lemma step_cond_mono (α β : ℝ) {K_glob : ℝ} (θ₀ : EuclideanSpace ℝ (Fin n)) {tBar t : ℕ}
    (hK_glob : ∀ θ, hessianMat (fedCost f) θ ≤ K_glob • (1 : Matrix (Fin n) (Fin n) ℝ))
    (hθt : ‖shedTrajectory hf I d α β θ₀ t -
        minimizerOfStrongConvex (fedCost f) hf.isLocalSmoothStronglyConvex‖ ≤
      ‖shedTrajectory hf I d α β θ₀ tBar -
        minimizerOfStrongConvex (fedCost f) hf.isLocalSmoothStronglyConvex‖)
    (hMt : shedDelayMaxError hf I d α β θ₀ t ≤ shedDelayMaxError hf I d α β θ₀ tBar) :
    let θStar := minimizerOfStrongConvex (fedCost f) hf.isLocalSmoothStronglyConvex
    avgLip L * (3 * avgKappa κ * (shedDelayMaxError hf I d α β θ₀ t +
        ‖shedTrajectory hf I d α β θ₀ t - θStar‖) +
      K_glob * ‖shedTrajectory hf I d α β θ₀ t - θStar‖) ≤
    avgLip L * (3 * avgKappa κ * (shedDelayMaxError hf I d α β θ₀ tBar +
        ‖shedTrajectory hf I d α β θ₀ tBar - θStar‖) +
      K_glob * ‖shedTrajectory hf I d α β θ₀ tBar - θStar‖) := by
  intro θStar
  have hg_K : IsLocalSmoothStronglyConvex (fedCost f) (avgKappa κ) K_glob (avgLip L) :=
    { hf.isLocalSmoothStronglyConvex with hessian_upper := hK_glob }
  have h1 := mul_le_mul_of_nonneg_left (add_le_add hMt hθt)
    (mul_nonneg zero_le_three (avgKappa_pos hf).le)
  exact mul_le_mul_of_nonneg_left
    (add_le_add h1 (mul_le_mul_of_nonneg_left hθt hg_K.K_pos.le)) (avgLip_nonneg hf)

/-- Forward invariance of unit step-size acceptance and error monotonicity from `tBar` under a
global smoothness bound `K_glob` of `fedCost f`. -/
theorem shed_invariance_of_entry_of_smoothBound (α β : ℝ) {K_glob : ℝ}
    (θ₀ : EuclideanSpace ℝ (Fin n)) {tBar : ℕ}
    (hK_glob : ∀ θ, hessianMat (fedCost f) θ ≤ K_glob • (1 : Matrix (Fin n) (Fin n) ℝ))
    (hstep_cond : let θStar := minimizerOfStrongConvex (fedCost f) hf.isLocalSmoothStronglyConvex
      let θBar := shedTrajectory hf I d α β θ₀ tBar
      avgLip L * (3 * avgKappa κ * (shedDelayMaxError hf I d α β θ₀ tBar + ‖θBar - θStar‖) +
        K_glob * ‖θBar - θStar‖) ≤ 3 * avgKappa κ ^ 2 * (1 - 2 * α))
    (hcontract : let θStar := minimizerOfStrongConvex (fedCost f) hf.isLocalSmoothStronglyConvex
      (3 / 2 : ℝ) * avgLip L * ‖shedTrajectory hf I d α β θ₀ tBar - θStar‖ +
        avgLip L * shedDelayMaxError hf I d α β θ₀ tBar ≤ avgKappa κ) :
    let θStar := minimizerOfStrongConvex (fedCost f) hf.isLocalSmoothStronglyConvex
    ∀ t ≥ tBar, shedStepSize hf I d α β θ₀ t = 1 ∧ shedUnitStepRate hf I d α β θ₀ t ≤ 1 ∧
      ‖shedTrajectory hf I d α β θ₀ (t + 1) - θStar‖ ≤ ‖shedTrajectory hf I d α β θ₀ t - θStar‖ ∧
      ‖shedTrajectory hf I d α β θ₀ t - θStar‖ ≤ ‖shedTrajectory hf I d α β θ₀ tBar - θStar‖ ∧
      shedDelayMaxError hf I d α β θ₀ (t + 1) ≤ shedDelayMaxError hf I d α β θ₀ t ∧
      shedDelayMaxError hf I d α β θ₀ t ≤ shedDelayMaxError hf I d α β θ₀ tBar := by
  intro θStar; have hL_nn := avgLip_nonneg hf
  have hstep_at : ∀ t : ℕ,
      ‖shedTrajectory hf I d α β θ₀ t - θStar‖ ≤ ‖shedTrajectory hf I d α β θ₀ tBar - θStar‖ →
      shedDelayMaxError hf I d α β θ₀ t ≤ shedDelayMaxError hf I d α β θ₀ tBar →
      shedStepSize hf I d α β θ₀ t = 1 ∧ shedUnitStepRate hf I d α β θ₀ t ≤ 1 ∧
        ‖shedTrajectory hf I d α β θ₀ (t + 1) - θStar‖ ≤
          ‖shedTrajectory hf I d α β θ₀ t - θStar‖ ∧
        shedDelayMaxError hf I d α β θ₀ (t + 1) ≤ shedDelayMaxError hf I d α β θ₀ t := by
    intro t hθt hMt
    have hηt := shedStepSize_eq_one_of_cond_of_smoothBound hf I d α β θ₀ t hK_glob
      ((step_cond_mono hf I d α β θ₀ hK_glob hθt hMt).trans hstep_cond)
    have hct : (3 / 2 : ℝ) * avgLip L * ‖shedTrajectory hf I d α β θ₀ t - θStar‖ +
        avgLip L * shedDelayMaxError hf I d α β θ₀ t ≤ avgKappa κ - 0 := by
      have h1 := mul_le_mul_of_nonneg_left hθt (by positivity : 0 ≤ (3 / 2 : ℝ) * avgLip L)
      have h2 := mul_le_mul_of_nonneg_left hMt hL_nn; linarith [hcontract]
    have hrate_t : shedUnitStepRate hf I d α β θ₀ t ≤ 1 := by
      simpa using shedUnitStepRate_le_one_sub_div hf I d α β θ₀ t le_rfl hct
    have hsucc_le := (norm_shedTrajectory_succ_sub_le_shedUnitStepRate hf I d α β θ₀ t hηt).trans
      (mul_le_of_le_one_left (norm_nonneg _) hrate_t)
    exact ⟨hηt, hrate_t, hsucc_le, shedDelayMaxError_succ_le hf I d α β θ₀ t hsucc_le⟩
  have haux : ∀ m : ℕ, ‖shedTrajectory hf I d α β θ₀ (tBar + m) - θStar‖ ≤
      ‖shedTrajectory hf I d α β θ₀ tBar - θStar‖ ∧
      shedDelayMaxError hf I d α β θ₀ (tBar + m) ≤ shedDelayMaxError hf I d α β θ₀ tBar := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      obtain ⟨-, -, hs, hMs⟩ := hstep_at (tBar + m) ih.1 ih.2
      rw [← add_assoc]; exact ⟨hs.trans ih.1, hMs.trans ih.2⟩
  intro t ht; obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le ht
  obtain ⟨hθm, hMm⟩ := haux m; obtain ⟨hη, hr, hs, hMs⟩ := hstep_at (tBar + m) hθm hMm
  exact ⟨hη, hr, hs, hθm, hMs, hMm⟩
/-- Forward invariance of unit step-size acceptance and error monotonicity from `tBar` using
`avgSmooth K` (valid for all `0 ≤ avgLip L`). -/
theorem shed_invariance_of_entry (α β : ℝ) (θ₀ : EuclideanSpace ℝ (Fin n)) {tBar : ℕ}
    (hstep_cond : let θStar := minimizerOfStrongConvex (fedCost f) hf.isLocalSmoothStronglyConvex
      let θBar := shedTrajectory hf I d α β θ₀ tBar
      avgLip L * (3 * avgKappa κ * (shedDelayMaxError hf I d α β θ₀ tBar + ‖θBar - θStar‖) +
        avgSmooth K * ‖θBar - θStar‖) ≤ 3 * avgKappa κ ^ 2 * (1 - 2 * α))
    (hcontract : let θStar := minimizerOfStrongConvex (fedCost f) hf.isLocalSmoothStronglyConvex
      (3 / 2 : ℝ) * avgLip L * ‖shedTrajectory hf I d α β θ₀ tBar - θStar‖ +
        avgLip L * shedDelayMaxError hf I d α β θ₀ tBar ≤ avgKappa κ) :
    let θStar := minimizerOfStrongConvex (fedCost f) hf.isLocalSmoothStronglyConvex
    ∀ t ≥ tBar, shedStepSize hf I d α β θ₀ t = 1 ∧ shedUnitStepRate hf I d α β θ₀ t ≤ 1 ∧
      ‖shedTrajectory hf I d α β θ₀ (t + 1) - θStar‖ ≤ ‖shedTrajectory hf I d α β θ₀ t - θStar‖ ∧
      ‖shedTrajectory hf I d α β θ₀ t - θStar‖ ≤ ‖shedTrajectory hf I d α β θ₀ tBar - θStar‖ ∧
      shedDelayMaxError hf I d α β θ₀ (t + 1) ≤ shedDelayMaxError hf I d α β θ₀ t ∧
      shedDelayMaxError hf I d α β θ₀ t ≤ shedDelayMaxError hf I d α β θ₀ tBar :=
  shed_invariance_of_entry_of_smoothBound hf I d α β θ₀
    hf.isLocalSmoothStronglyConvex.hessian_upper hstep_cond hcontract
/-- Division-form forward invariance from `tBar` when `0 < avgLip L`. -/
theorem shed_invariance_of_div_entry (α β : ℝ) (θ₀ : EuclideanSpace ℝ (Fin n)) {tBar : ℕ}
    (hL : 0 < avgLip L)
    (hstep_cond : 3 * avgKappa κ * (shedDelayMaxError hf I d α β θ₀ tBar +
          ‖shedTrajectory hf I d α β θ₀ tBar -
            minimizerOfStrongConvex (fedCost f) hf.isLocalSmoothStronglyConvex‖) +
        avgSmooth K * ‖shedTrajectory hf I d α β θ₀ tBar -
          minimizerOfStrongConvex (fedCost f) hf.isLocalSmoothStronglyConvex‖ ≤
      (3 * avgKappa κ ^ 2 / avgLip L) * (1 - 2 * α))
    (hcontract : (3 / 2 : ℝ) * avgLip L * ‖shedTrajectory hf I d α β θ₀ tBar -
          minimizerOfStrongConvex (fedCost f) hf.isLocalSmoothStronglyConvex‖ +
        avgLip L * shedDelayMaxError hf I d α β θ₀ tBar ≤ avgKappa κ)
    {t : ℕ} (ht : t ≥ tBar) :
    let θStar := minimizerOfStrongConvex (fedCost f) hf.isLocalSmoothStronglyConvex
    shedStepSize hf I d α β θ₀ t = 1 ∧ shedUnitStepRate hf I d α β θ₀ t ≤ 1 ∧
      ‖shedTrajectory hf I d α β θ₀ (t + 1) - θStar‖ ≤
        ‖shedTrajectory hf I d α β θ₀ t - θStar‖ ∧
      ‖shedTrajectory hf I d α β θ₀ t - θStar‖ ≤ ‖shedTrajectory hf I d α β θ₀ tBar - θStar‖ ∧
      shedDelayMaxError hf I d α β θ₀ (t + 1) ≤ shedDelayMaxError hf I d α β θ₀ t ∧
      shedDelayMaxError hf I d α β θ₀ t ≤ shedDelayMaxError hf I d α β θ₀ tBar := by
  refine shed_invariance_of_entry hf I d α β θ₀ ?_ hcontract t ht
  dsimp only; have hm := mul_le_mul_of_nonneg_left hstep_cond hL.le
  linarith [show avgLip L * ((3 * avgKappa κ ^ 2 / avgLip L) * (1 - 2 * α)) =
    3 * avgKappa κ ^ 2 * (1 - 2 * α) by field_simp [hL.ne']]
private lemma shed_linear_of_strict_entry_of_smoothBound (α β : ℝ) {K_glob : ℝ}
    (θ₀ : EuclideanSpace ℝ (Fin n)) {tBar : ℕ}
    (hK_glob : ∀ θ, hessianMat (fedCost f) θ ≤ K_glob • (1 : Matrix (Fin n) (Fin n) ℝ))
    (hstep_cond : let θStar := minimizerOfStrongConvex (fedCost f) hf.isLocalSmoothStronglyConvex
      let θBar := shedTrajectory hf I d α β θ₀ tBar
      avgLip L * (3 * avgKappa κ * (shedDelayMaxError hf I d α β θ₀ tBar + ‖θBar - θStar‖) +
        K_glob * ‖θBar - θStar‖) ≤ 3 * avgKappa κ ^ 2 * (1 - 2 * α))
    (hcontract : let θStar := minimizerOfStrongConvex (fedCost f) hf.isLocalSmoothStronglyConvex
      (3 / 2 : ℝ) * avgLip L * ‖shedTrajectory hf I d α β θ₀ tBar - θStar‖ +
        avgLip L * shedDelayMaxError hf I d α β θ₀ tBar < avgKappa κ) :
    let θStar := minimizerOfStrongConvex (fedCost f) hf.isLocalSmoothStronglyConvex
    let δ := avgKappa κ - ((3 / 2 : ℝ) * avgLip L * ‖shedTrajectory hf I d α β θ₀ tBar - θStar‖ +
      avgLip L * shedDelayMaxError hf I d α β θ₀ tBar)
    let r := 1 - δ / avgSmooth K
    0 ≤ r ∧ r < 1 ∧ (∀ t ≥ tBar, shedUnitStepRate hf I d α β θ₀ t ≤ r) ∧
      (∀ t ≥ tBar, ‖shedTrajectory hf I d α β θ₀ t - θStar‖ ≤
        r ^ (t - tBar) * ‖shedTrajectory hf I d α β θ₀ tBar - θStar‖) ∧
      Optimization.ConvergesRLinearlyTo (shedTrajectory hf I d α β θ₀) θStar := by
  intro θStar δ r
  have hinv :=
    shed_invariance_of_entry_of_smoothBound hf I d α β θ₀ hK_glob hstep_cond hcontract.le
  have hδ_pos : 0 < δ := sub_pos.mpr hcontract
  have hL_nn := avgLip_nonneg hf; have hK_pos := avgSmooth_pos hf
  have hM_nn : 0 ≤ shedDelayMaxError hf I d α β θ₀ tBar := by
    rw [shedDelayMaxError_def]; exact (norm_nonneg _).trans (le_max_left _ _)
  have hδ_le_K : δ ≤ avgSmooth K := by
    have : 0 ≤ (3 / 2 : ℝ) * avgLip L * ‖shedTrajectory hf I d α β θ₀ tBar - θStar‖ +
      avgLip L * shedDelayMaxError hf I d α β θ₀ tBar := by positivity
    dsimp only [δ]; linarith [avgKappa_le_avgSmooth hf]
  have hr0 : 0 ≤ r := sub_nonneg.mpr ((div_le_one hK_pos).mpr hδ_le_K)
  have hr1 : r < 1 := sub_lt_self 1 (div_pos hδ_pos hK_pos)
  have hrate : ∀ t ≥ tBar, shedUnitStepRate hf I d α β θ₀ t ≤ r := fun t ht ↦ by
    obtain ⟨-, -, -, hθt, -, hMt⟩ := hinv t ht
    have h1 := mul_le_mul_of_nonneg_left hθt (by positivity : 0 ≤ (3 / 2 : ℝ) * avgLip L)
    have h2 := mul_le_mul_of_nonneg_left hMt hL_nn
    exact shedUnitStepRate_le_one_sub_div hf I d α β θ₀ t hδ_pos.le (by dsimp [δ]; linarith)
  have hgeom : ∀ t ≥ tBar, ‖shedTrajectory hf I d α β θ₀ t - θStar‖ ≤
      r ^ (t - tBar) * ‖shedTrajectory hf I d α β θ₀ tBar - θStar‖ := by
    intro t ht; obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le ht; clear ht
    rw [Nat.add_sub_cancel_left]; induction m with
    | zero => simp
    | succ m ih =>
      rw [← add_assoc]
      have h1 := norm_shedTrajectory_succ_sub_le_shedUnitStepRate hf I d α β θ₀ (tBar + m)
        (hinv (tBar + m) (Nat.le_add_right tBar m)).1
      have h2 := mul_le_mul_of_nonneg_right (hrate (tBar + m) (Nat.le_add_right tBar m))
        (norm_nonneg (shedTrajectory hf I d α β θ₀ (tBar + m) - θStar))
      exact (h1.trans h2).trans ((mul_le_mul_of_nonneg_left ih hr0).trans_eq
        (by rw [pow_succ']; ring))
  refine ⟨hr0, hr1, hrate, hgeom, ?_⟩
  let r' : ℝ := max r (1 / 2)
  have hr'_pos : 0 < r' := lt_of_lt_of_le (by norm_num) (le_max_right r (1 / 2))
  have hev : ∀ᶠ t : ℕ in atTop, dist (shedTrajectory hf I d α β θ₀ t) θStar ≤
      (‖shedTrajectory hf I d α β θ₀ tBar - θStar‖ / r' ^ tBar) * r' ^ t := by
    filter_upwards [eventually_ge_atTop tBar] with t ht
    rw [dist_eq_norm]; have hpow := pow_le_pow_left₀ hr0 (le_max_left r (1 / 2)) (t - tBar)
    have hsplit : r' ^ (t - tBar) * r' ^ tBar = r' ^ t := by rw [← pow_add, Nat.sub_add_cancel ht]
    exact (hgeom t ht).trans ((mul_le_mul_of_nonneg_right hpow (norm_nonneg _)).trans_eq
      (by rw [← hsplit]; field_simp [(pow_pos hr'_pos tBar).ne']; dsimp [r']; ring))
  rw [Optimization.convergesRLinearlyTo_iff_rootConvergenceFactor_lt_one]
  exact (Optimization.rootConvergenceFactor_le_of_eventually_le_mul_pow hr'_pos.le hev).trans_lt
    (by rw [← ENNReal.ofReal_one]
        exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (max_lt hr1 (by norm_num)))
/-- Strict-margin R-linear convergence from `tBar` using `avgSmooth K`. -/
theorem shed_linear_convergence_of_strict_entry (α β : ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin n)) {tBar : ℕ}
    (hstep_cond : let θStar := minimizerOfStrongConvex (fedCost f) hf.isLocalSmoothStronglyConvex
      let θBar := shedTrajectory hf I d α β θ₀ tBar
      avgLip L * (3 * avgKappa κ * (shedDelayMaxError hf I d α β θ₀ tBar + ‖θBar - θStar‖) +
        avgSmooth K * ‖θBar - θStar‖) ≤ 3 * avgKappa κ ^ 2 * (1 - 2 * α))
    (hcontract : let θStar := minimizerOfStrongConvex (fedCost f) hf.isLocalSmoothStronglyConvex
      (3 / 2 : ℝ) * avgLip L * ‖shedTrajectory hf I d α β θ₀ tBar - θStar‖ +
        avgLip L * shedDelayMaxError hf I d α β θ₀ tBar < avgKappa κ) :
    let θStar := minimizerOfStrongConvex (fedCost f) hf.isLocalSmoothStronglyConvex
    let δ := avgKappa κ - ((3 / 2 : ℝ) * avgLip L * ‖shedTrajectory hf I d α β θ₀ tBar - θStar‖ +
      avgLip L * shedDelayMaxError hf I d α β θ₀ tBar)
    0 ≤ 1 - δ / avgSmooth K ∧ 1 - δ / avgSmooth K < 1 ∧
      (∀ t ≥ tBar, shedUnitStepRate hf I d α β θ₀ t ≤ 1 - δ / avgSmooth K) ∧
      (∀ t ≥ tBar, ‖shedTrajectory hf I d α β θ₀ t - θStar‖ ≤
        (1 - δ / avgSmooth K) ^ (t - tBar) * ‖shedTrajectory hf I d α β θ₀ tBar - θStar‖) ∧
      Optimization.ConvergesRLinearlyTo (shedTrajectory hf I d α β θ₀) θStar :=
  shed_linear_of_strict_entry_of_smoothBound hf I d α β θ₀
    hf.isLocalSmoothStronglyConvex.hessian_upper hstep_cond hcontract
/-- Non-strict R-linear convergence from `tBar` under `K_glob`: if both entry inequalities hold
with `≤` at `tBar` (`0 < α < 1 / 2`, `0 < β < 1`), SHED converges R-linearly to `θStar`. -/
theorem shed_linear_convergence_of_entry_of_smoothBound {α β K_glob : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1 / 2) (hβ₀ : 0 < β) (hβ₁ : β < 1)
    (θ₀ : EuclideanSpace ℝ (Fin n)) {tBar : ℕ}
    (hK_glob : ∀ θ, hessianMat (fedCost f) θ ≤ K_glob • (1 : Matrix (Fin n) (Fin n) ℝ))
    (hstep_cond : let θStar := minimizerOfStrongConvex (fedCost f) hf.isLocalSmoothStronglyConvex
      let θBar := shedTrajectory hf I d α β θ₀ tBar
      avgLip L * (3 * avgKappa κ * (shedDelayMaxError hf I d α β θ₀ tBar + ‖θBar - θStar‖) +
        K_glob * ‖θBar - θStar‖) ≤ 3 * avgKappa κ ^ 2 * (1 - 2 * α))
    (hcontract : let θStar := minimizerOfStrongConvex (fedCost f) hf.isLocalSmoothStronglyConvex
      (3 / 2 : ℝ) * avgLip L * ‖shedTrajectory hf I d α β θ₀ tBar - θStar‖ +
        avgLip L * shedDelayMaxError hf I d α β θ₀ tBar ≤ avgKappa κ) :
    Optimization.ConvergesRLinearlyTo (shedTrajectory hf I d α β θ₀)
      (minimizerOfStrongConvex (fedCost f) hf.isLocalSmoothStronglyConvex) := by
  let θStar := minimizerOfStrongConvex (fedCost f) hf.isLocalSmoothStronglyConvex
  by_cases hθ0 : shedTrajectory hf I d α β θ₀ tBar = θStar
  · rw [Optimization.convergesRLinearlyTo_iff_rootConvergenceFactor_lt_one,
      rootConvergenceFactor_eq_zero_of_exists_eq_minimizer hf I d α β θ₀ ⟨tBar, hθ0⟩]
    exact zero_lt_one
  · rcases eq_or_lt_of_le (avgLip_nonneg hf) with hL0 | hL_pos
    · refine (shed_linear_of_strict_entry_of_smoothBound hf I d α β θ₀ hK_glob
        hstep_cond ?_).2.2.2.2
      change (3 / 2 : ℝ) * avgLip L * ‖shedTrajectory hf I d α β θ₀ tBar - θStar‖ +
        avgLip L * shedDelayMaxError hf I d α β θ₀ tBar < avgKappa κ
      rw [← hL0]; simpa using avgKappa_pos hf
    · have hinv :=
        shed_invariance_of_entry_of_smoothBound hf I d α β θ₀ hK_glob hstep_cond hcontract
      have hnorm_pos : 0 < ‖shedTrajectory hf I d α β θ₀ tBar - θStar‖ :=
        norm_pos_iff.mpr (sub_ne_zero.mpr hθ0)
      obtain ⟨t₁, ht₁_ge, ht₁_lt⟩ := ((eventually_ge_atTop tBar).and
        ((shed_tendsto_minimizer hf I d hα₀ hα₁ hβ₀ hβ₁ θ₀).1.eventually
          (gt_mem_nhds hnorm_pos))).exists
      obtain ⟨-, -, -, hθ₁, -, hM₁⟩ := hinv t₁ ht₁_ge
      have hstrict₁ : (3 / 2 : ℝ) * avgLip L * ‖shedTrajectory hf I d α β θ₀ t₁ - θStar‖ +
          avgLip L * shedDelayMaxError hf I d α β θ₀ t₁ < avgKappa κ := by
        have h1 := mul_lt_mul_of_pos_left ht₁_lt (by positivity : 0 < (3 / 2 : ℝ) * avgLip L)
        have h2 := mul_le_mul_of_nonneg_left hM₁ hL_pos.le; linarith [hcontract]
      exact (shed_linear_of_strict_entry_of_smoothBound hf I d α β θ₀ hK_glob
        ((step_cond_mono hf I d α β θ₀ hK_glob hθ₁ hM₁).trans hstep_cond) hstrict₁).2.2.2.2
/-- Cleared-denominator R-linear convergence of SHED from `tBar` using `avgSmooth K`. -/
theorem shed_linear_convergence_of_entry {α β : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1 / 2) (hβ₀ : 0 < β) (hβ₁ : β < 1)
    (θ₀ : EuclideanSpace ℝ (Fin n)) {tBar : ℕ}
    (hstep_cond : let θStar := minimizerOfStrongConvex (fedCost f) hf.isLocalSmoothStronglyConvex
      let θBar := shedTrajectory hf I d α β θ₀ tBar
      avgLip L * (3 * avgKappa κ * (shedDelayMaxError hf I d α β θ₀ tBar + ‖θBar - θStar‖) +
        avgSmooth K * ‖θBar - θStar‖) ≤ 3 * avgKappa κ ^ 2 * (1 - 2 * α))
    (hcontract : let θStar := minimizerOfStrongConvex (fedCost f) hf.isLocalSmoothStronglyConvex
      (3 / 2 : ℝ) * avgLip L * ‖shedTrajectory hf I d α β θ₀ tBar - θStar‖ +
        avgLip L * shedDelayMaxError hf I d α β θ₀ tBar ≤ avgKappa κ) :
    Optimization.ConvergesRLinearlyTo (shedTrajectory hf I d α β θ₀)
      (minimizerOfStrongConvex (fedCost f) hf.isLocalSmoothStronglyConvex) :=
  shed_linear_convergence_of_entry_of_smoothBound hf I d hα₀ hα₁ hβ₀ hβ₁ θ₀
    hf.isLocalSmoothStronglyConvex.hessian_upper hstep_cond hcontract
/-- Division-form R-linear convergence of SHED from `tBar` (`0 < avgLip L`). -/
theorem shed_linear_convergence_of_div_entry {α β : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1 / 2) (hβ₀ : 0 < β) (hβ₁ : β < 1)
    (θ₀ : EuclideanSpace ℝ (Fin n)) {tBar : ℕ} (hL : 0 < avgLip L)
    (hstep_cond : let θStar := minimizerOfStrongConvex (fedCost f) hf.isLocalSmoothStronglyConvex
      let θBar := shedTrajectory hf I d α β θ₀ tBar
      3 * avgKappa κ * (shedDelayMaxError hf I d α β θ₀ tBar + ‖θBar - θStar‖) +
        avgSmooth K * ‖θBar - θStar‖ ≤ (3 * avgKappa κ ^ 2 / avgLip L) * (1 - 2 * α))
    (hcontract : let θStar := minimizerOfStrongConvex (fedCost f) hf.isLocalSmoothStronglyConvex
      (3 / 2 : ℝ) * avgLip L * ‖shedTrajectory hf I d α β θ₀ tBar - θStar‖ +
        avgLip L * shedDelayMaxError hf I d α β θ₀ tBar ≤ avgKappa κ) :
    Optimization.ConvergesRLinearlyTo (shedTrajectory hf I d α β θ₀)
      (minimizerOfStrongConvex (fedCost f) hf.isLocalSmoothStronglyConvex) := by
  refine shed_linear_convergence_of_entry hf I d hα₀ hα₁ hβ₀ hβ₁ θ₀ ?_ hcontract
  dsimp only at hstep_cond ⊢; have hm := mul_le_mul_of_nonneg_left hstep_cond hL.le
  linarith [show avgLip L * ((3 * avgKappa κ ^ 2 / avgLip L) * (1 - 2 * α)) =
    3 * avgKappa κ ^ 2 * (1 - 2 * α) by field_simp [hL.ne']]
end FixedSchedule
/-- Under bounded renewal delay `HasBoundedRenewalDelay I lBar` (`0 < α < 1 / 2`, `0 < β < 1`),
SHED from any initial point `θ₀` eventually accepts unit step size `1` at every iteration and
satisfies a global geometric error bound `‖θ t - θ*‖ ≤ C * a ^ t` (`C > 0`, `a ∈ (0, 1)`). -/
theorem shed_eventually_linear_of_boundedDelay {M n : ℕ} [NeZero M] [NeZero n]
    {f : Fin M → EuclideanSpace ℝ (Fin n) → ℝ} {κ K L : Fin M → ℝ}
    (hf : IsFedSmoothStronglyConvex f κ K L) {I : Set ℕ} {lBar : ℕ}
    (hI : HasBoundedRenewalDelay I lBar) (d : ℕ → Fin M → ℕ)
    {α β : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1 / 2) (hβ₀ : 0 < β) (hβ₁ : β < 1)
    (θ₀ : EuclideanSpace ℝ (Fin n)) :
    let θStar := minimizerOfStrongConvex (fedCost f) hf.isLocalSmoothStronglyConvex
    ∃ tBar : ℕ, ∃ C > 0, ∃ a ∈ Set.Ioo (0 : ℝ) 1,
      (∀ t ≥ tBar, shedStepSize hf I d α β θ₀ t = 1) ∧
      (∀ t : ℕ, ‖shedTrajectory hf I d α β θ₀ t - θStar‖ ≤ C * a ^ t) ∧
      Optimization.ConvergesRLinearlyTo (shedTrajectory hf I d α β θ₀) θStar := by
  intro θStar
  have hM_zero := tendsto_shedDelayMaxError_zero hf hI d hα₀ hα₁ hβ₀ hβ₁ θ₀
  have hκ_pos := avgKappa_pos hf; have hK_pos := avgSmooth_pos hf; have hL_nn := avgLip_nonneg hf
  have hrhs1 : 0 < 3 * avgKappa κ ^ 2 * (1 - 2 * α) := mul_pos (by positivity) (by linarith)
  have hlim (c : ℝ) : Tendsto (fun t ↦ c * shedDelayMaxError hf I d α β θ₀ t) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul hM_zero
  obtain ⟨tBar, ht1, ht2⟩ := (((hlim (avgLip L * (6 * avgKappa κ + avgSmooth K))).eventually
    (gt_mem_nhds hrhs1)).and ((hlim ((5 / 2 : ℝ) * avgLip L)).eventually
      (gt_mem_nhds hκ_pos))).exists
  have hθ_le_M : ‖shedTrajectory hf I d α β θ₀ tBar - θStar‖ ≤
      shedDelayMaxError hf I d α β θ₀ tBar := by
    rw [shedDelayMaxError_def]; exact le_max_left _ _
  have hstep_cond : avgLip L * (3 * avgKappa κ *
        (shedDelayMaxError hf I d α β θ₀ tBar + ‖shedTrajectory hf I d α β θ₀ tBar - θStar‖) +
        avgSmooth K * ‖shedTrajectory hf I d α β θ₀ tBar - θStar‖) ≤
      3 * avgKappa κ ^ 2 * (1 - 2 * α) := by
    have hkM := mul_le_mul_of_nonneg_left hθ_le_M hκ_pos.le
    have hKM := mul_le_mul_of_nonneg_left hθ_le_M hK_pos.le
    have h1 := mul_le_mul_of_nonneg_left (show 3 * avgKappa κ *
          (shedDelayMaxError hf I d α β θ₀ tBar + ‖shedTrajectory hf I d α β θ₀ tBar - θStar‖) +
          avgSmooth K * ‖shedTrajectory hf I d α β θ₀ tBar - θStar‖ ≤
        (6 * avgKappa κ + avgSmooth K) * shedDelayMaxError hf I d α β θ₀ tBar by linarith) hL_nn
    linarith [show avgLip L * ((6 * avgKappa κ + avgSmooth K) *
      shedDelayMaxError hf I d α β θ₀ tBar) = avgLip L * (6 * avgKappa κ + avgSmooth K) *
      shedDelayMaxError hf I d α β θ₀ tBar by ring]
  have hcontract : (3 / 2 : ℝ) * avgLip L * ‖shedTrajectory hf I d α β θ₀ tBar - θStar‖ +
      avgLip L * shedDelayMaxError hf I d α β θ₀ tBar < avgKappa κ := by
    have h1 := mul_le_mul_of_nonneg_left hθ_le_M (by positivity : 0 ≤ (3 / 2 : ℝ) * avgLip L)
    linarith
  have hinv := shed_invariance_of_entry hf I d α β θ₀ hstep_cond hcontract.le
  have hlin :=
    (shed_linear_convergence_of_strict_entry hf I d α β θ₀ hstep_cond hcontract).2.2.2.2
  obtain ⟨a, ha, C, hC, hdist⟩ :=
    Optimization.rootConvergenceFactor_lt_one_iff_exists_forall_le_mul_pow.mp
      (Optimization.convergesRLinearlyTo_iff_rootConvergenceFactor_lt_one.mp hlin)
  exact ⟨tBar, C, hC, a, ha, fun t ht ↦ (hinv t ht).1,
    fun t ↦ by simpa only [dist_eq_norm] using hdist t, hlin⟩

/-! ### Part 2: Asymptotic Lyapunov Bound, Periodic Closed Form, and Iterate-vs-Optimum Witness -/
section MatchDefs
variable {M n : ℕ} [NeZero n] {f : Fin M → EuclideanSpace ℝ (Fin n) → ℝ} {κ K L : Fin M → ℝ}
/-- Prefix subset of iterations `k < t` where `shedRhoBar ... k = shedMinEigBar ... k`. -/
@[expose] noncomputable def shedExactMatchSet (hf : IsFedSmoothStronglyConvex f κ K L) (I : Set ℕ)
    (d : ℕ → Fin M → ℕ) (α β : ℝ) (θ₀ : EuclideanSpace ℝ (Fin n)) (t : ℕ) : Finset ℕ :=
  (Finset.range t).filter (fun k ↦ shedRhoBar hf I d α β θ₀ k = shedMinEigBar hf I d α β θ₀ k)
/-- Definitional expansion of `shedExactMatchSet`. -/
theorem shedExactMatchSet_def (hf : IsFedSmoothStronglyConvex f κ K L) (I : Set ℕ)
    (d : ℕ → Fin M → ℕ) (α β : ℝ) (θ₀ : EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    shedExactMatchSet hf I d α β θ₀ t = (Finset.range t).filter
      (fun k ↦ shedRhoBar hf I d α β θ₀ k = shedMinEigBar hf I d α β θ₀ k) := rfl
/-- Membership characterization for `shedExactMatchSet`. -/
@[simp, grind =]
theorem mem_shedExactMatchSet (hf : IsFedSmoothStronglyConvex f κ K L) (I : Set ℕ)
    (d : ℕ → Fin M → ℕ) (α β : ℝ) (θ₀ : EuclideanSpace ℝ (Fin n)) {t k : ℕ} :
    k ∈ shedExactMatchSet hf I d α β θ₀ t ↔
      k < t ∧ shedRhoBar hf I d α β θ₀ k = shedMinEigBar hf I d α β θ₀ k := by
  rw [shedExactMatchSet_def, Finset.mem_filter, Finset.mem_range]
variable [NeZero M]
/-- Average tail approximation parameter $\bar{\rho}_k^o$ at the global minimizer `θStar`. -/
@[expose] noncomputable def shedOptRhoBar (hf : IsFedSmoothStronglyConvex f κ K L) (I : Set ℕ)
    (d : ℕ → Fin M → ℕ) (k : ℕ) : ℝ :=
  let θStar := minimizerOfStrongConvex (fedCost f) hf.isLocalSmoothStronglyConvex
  cvxRhoBar (fun i ↦ hessianMat (f i) θStar) (fun i ↦ (hf i).posDef_hessianMat θStar)
    (shedEEPCount I d k)
/-- Definitional expansion of `shedOptRhoBar`. -/
theorem shedOptRhoBar_def (hf : IsFedSmoothStronglyConvex f κ K L) (I : Set ℕ)
    (d : ℕ → Fin M → ℕ) (k : ℕ) :
    shedOptRhoBar hf I d k =
      let θStar := minimizerOfStrongConvex (fedCost f) hf.isLocalSmoothStronglyConvex
      cvxRhoBar (fun i ↦ hessianMat (f i) θStar) (fun i ↦ (hf i).posDef_hessianMat θStar)
        (shedEEPCount I d k) := rfl
/-- Average smallest local eigenvalue $\bar{\lambda}_n^o$ at the global minimizer `θStar`. -/
@[expose] noncomputable def shedOptMinEigBar (hf : IsFedSmoothStronglyConvex f κ K L) : ℝ :=
  let θStar := minimizerOfStrongConvex (fedCost f) hf.isLocalSmoothStronglyConvex
  cvxMinEigBar (fun i ↦ hessianMat (f i) θStar) (fun i ↦ (hf i).posDef_hessianMat θStar)
/-- Definitional expansion of `shedOptMinEigBar`. -/
theorem shedOptMinEigBar_def (hf : IsFedSmoothStronglyConvex f κ K L) :
    shedOptMinEigBar hf =
      let θStar := minimizerOfStrongConvex (fedCost f) hf.isLocalSmoothStronglyConvex
      cvxMinEigBar (fun i ↦ hessianMat (f i) θStar)
        (fun i ↦ (hf i).posDef_hessianMat θStar) := rfl
/-- Prefix subset of iterations `k < t` where `shedOptRhoBar hf I d k = shedOptMinEigBar hf`. -/
@[expose] noncomputable def shedOptExactMatchSet
    (hf : IsFedSmoothStronglyConvex f κ K L) (I : Set ℕ)
    (d : ℕ → Fin M → ℕ) (t : ℕ) : Finset ℕ :=
  (Finset.range t).filter (fun k ↦ shedOptRhoBar hf I d k = shedOptMinEigBar hf)
/-- Definitional expansion of `shedOptExactMatchSet`. -/
theorem shedOptExactMatchSet_def (hf : IsFedSmoothStronglyConvex f κ K L) (I : Set ℕ)
    (d : ℕ → Fin M → ℕ) (t : ℕ) :
    shedOptExactMatchSet hf I d t =
      (Finset.range t).filter (fun k ↦ shedOptRhoBar hf I d k = shedOptMinEigBar hf) := rfl
/-- Membership characterization for `shedOptExactMatchSet`. -/
@[simp, grind =]
theorem mem_shedOptExactMatchSet (hf : IsFedSmoothStronglyConvex f κ K L)
    (I : Set ℕ) (d : ℕ → Fin M → ℕ) {t k : ℕ} :
    k ∈ shedOptExactMatchSet hf I d t ↔ k < t ∧ shedOptRhoBar hf I d k = shedOptMinEigBar hf := by
  rw [shedOptExactMatchSet_def, Finset.mem_filter, Finset.mem_range]
end MatchDefs
section PerturbationAndPart2
variable {M n : ℕ} [NeZero M] [NeZero n]
  {f : Fin M → EuclideanSpace ℝ (Fin n) → ℝ} {κ K L : Fin M → ℝ}
  (hf : IsFedSmoothStronglyConvex f κ K L)
private lemma avgKappa_le_shedOptMinEigBar : avgKappa κ ≤ shedOptMinEigBar hf :=
  avgKappa_le_cvxMinEigBar (fun i ↦ (hf i).posDef_hessianMat _) (fun i ↦ (hf i).hessian_lower _)
private lemma shedOptRhoBar_pos (I : Set ℕ) (d : ℕ → Fin M → ℕ) (k : ℕ) :
    0 < shedOptRhoBar hf I d k :=
  cvxRhoBar_pos (fun i ↦ hessianMat (f i) _) (fun i ↦ (hf i).posDef_hessianMat _) _
/-- Equivalence between `(∀ t, (shedOptExactMatchSet hf I d t).card = 0)` and
`(∀ k, shedOptMinEigBar hf < shedOptRhoBar hf I d k)`. -/
theorem forall_card_shedOptExactMatchSet_eq_zero_iff (I : Set ℕ) (d : ℕ → Fin M → ℕ) :
    (∀ t : ℕ, (shedOptExactMatchSet hf I d t).card = 0) ↔
      ∀ k : ℕ, shedOptMinEigBar hf < shedOptRhoBar hf I d k := by
  refine ⟨fun h k ↦ ?_, fun h t ↦ Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr
    fun k hk ↦ (h k).ne' (mem_shedOptExactMatchSet hf I d |>.mp hk).2)⟩
  have hnot : k ∉ shedOptExactMatchSet hf I d (k + 1) := by
    simp [Finset.card_eq_zero.mp (h (k + 1))]
  exact lt_of_le_of_ne (cvxMinEigBar_le_cvxRhoBar _ _ _) fun heq ↦
    hnot ((mem_shedOptExactMatchSet hf I d).mpr ⟨Nat.lt_succ_self k, heq.symm⟩)
omit [NeZero M] [NeZero n] in
private lemma abs_avg_eigenvalues₀_sub_le (θ θ' : EuclideanSpace ℝ (Fin n))
    (idx : Fin M → Fin (Fintype.card (Fin n))) :
    |(M : ℝ)⁻¹ * ∑ i : Fin M, ((hf i).posDef_hessianMat θ).isHermitian.eigenvalues₀ (idx i) -
      (M : ℝ)⁻¹ * ∑ i : Fin M, ((hf i).posDef_hessianMat θ').isHermitian.eigenvalues₀ (idx i)| ≤
      avgLip L * ‖θ - θ'‖ := by
  rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg (by positivity)]
  calc (M : ℝ)⁻¹ * |∑ i : Fin M, (((hf i).posDef_hessianMat θ).isHermitian.eigenvalues₀ (idx i) -
        ((hf i).posDef_hessianMat θ').isHermitian.eigenvalues₀ (idx i))|
      ≤ (M : ℝ)⁻¹ * ∑ i : Fin M, L i * ‖θ - θ'‖ :=
        mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum
          fun i _ ↦ (((hf i).posDef_hessianMat θ).isHermitian.abs_eigenvalues₀_sub_le_norm
            ((hf i).posDef_hessianMat θ').isHermitian (idx i)).trans
            ((hf i).hessian_lipschitz θ θ'))) (by positivity)
    _ = avgLip L * ‖θ - θ'‖ := by rw [← Finset.sum_mul, ← mul_assoc, ← avgLip_def]
/-- Local Lipschitz perturbation bound between `shedRhoBar` and `shedOptRhoBar`. -/
theorem abs_shedRhoBar_sub_shedOptRhoBar_le (I : Set ℕ) (d : ℕ → Fin M → ℕ)
    (α β : ℝ) (θ₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    let θStar := minimizerOfStrongConvex (fedCost f) hf.isLocalSmoothStronglyConvex
    |shedRhoBar hf I d α β θ₀ k - shedOptRhoBar hf I d k| ≤
      avgLip L * ‖shedTrajectory hf I d α β θ₀ (lastRenewal I k) - θStar‖ := by
  intro θStar; rw [shedRhoBar_def, shedOptRhoBar_def]; dsimp only
  simp only [cvxRhoBar_def, cvxTailRho_def]; exact abs_avg_eigenvalues₀_sub_le hf _ θStar _
/-- Local Lipschitz perturbation bound between `shedMinEigBar` and `shedOptMinEigBar`. -/
theorem abs_shedMinEigBar_sub_shedOptMinEigBar_le (I : Set ℕ) (d : ℕ → Fin M → ℕ)
    (α β : ℝ) (θ₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    let θStar := minimizerOfStrongConvex (fedCost f) hf.isLocalSmoothStronglyConvex
    |shedMinEigBar hf I d α β θ₀ k - shedOptMinEigBar hf| ≤
      avgLip L * ‖shedTrajectory hf I d α β θ₀ (lastRenewal I k) - θStar‖ := by
  intro θStar; rw [shedMinEigBar_def, shedOptMinEigBar_def]; dsimp only
  simp only [cvxMinEigBar_def]; exact abs_avg_eigenvalues₀_sub_le hf _ θStar _
/-- Perturbation bound relating `1 - shedMinEigBar / shedRhoBar` to
`1 - shedOptMinEigBar / shedOptRhoBar`. -/
theorem one_sub_shedMinEigBar_div_shedRhoBar_le (I : Set ℕ) (d : ℕ → Fin M → ℕ)
    (α β : ℝ) (θ₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    let θStar := minimizerOfStrongConvex (fedCost f) hf.isLocalSmoothStronglyConvex
    (1 - shedMinEigBar hf I d α β θ₀ k / shedRhoBar hf I d α β θ₀ k) ≤
      (1 - shedOptMinEigBar hf / shedOptRhoBar hf I d k) +
        (2 * avgLip L / avgKappa κ) *
          ‖shedTrajectory hf I d α β θ₀ (lastRenewal I k) - θStar‖ := by
  intro θStar
  let lam_k := shedMinEigBar hf I d α β θ₀ k; let ρ_k := shedRhoBar hf I d α β θ₀ k
  let lam_o := shedOptMinEigBar hf; let ρ_o := shedOptRhoBar hf I d k
  let E := avgLip L * ‖shedTrajectory hf I d α β θ₀ (lastRenewal I k) - θStar‖
  have hκ_pos := avgKappa_pos hf; have hρk_lo := avgKappa_le_shedRhoBar hf I d α β θ₀ k
  have hρk_pos : 0 < ρ_k := hκ_pos.trans_le hρk_lo
  have hρo_pos : 0 < ρ_o := shedOptRhoBar_pos hf I d k
  have hlamo_pos : 0 < lam_o := hκ_pos.trans_le (avgKappa_le_shedOptMinEigBar hf)
  have hratio_le : lam_o / ρ_o ≤ 1 := (div_le_one hρo_pos).mpr (cvxMinEigBar_le_cvxRhoBar _ _ _)
  have hE_nn : 0 ≤ E := mul_nonneg (avgLip_nonneg hf) (norm_nonneg _)
  have hdiff_ρ : ρ_k - ρ_o ≤ E :=
    (le_abs_self _).trans (abs_shedRhoBar_sub_shedOptRhoBar_le hf I d α β θ₀ k)
  have hdiff_lam : lam_o - lam_k ≤ E := by
    rw [← neg_sub]; exact (neg_le_abs _).trans
      (abs_shedMinEigBar_sub_shedOptMinEigBar_le hf I d α β θ₀ k)
  have hid : lam_o / ρ_o - lam_k / ρ_k =
      (lam_o / ρ_o) * ((ρ_k - ρ_o) / ρ_k) + (lam_o - lam_k) / ρ_k := by
    field_simp [hρo_pos.ne', hρk_pos.ne']; ring
  have hterm1 : (lam_o / ρ_o) * ((ρ_k - ρ_o) / ρ_k) ≤ E / avgKappa κ := by
    have h2 : (lam_o / ρ_o) * ((ρ_k - ρ_o) / ρ_k) ≤ 1 * (E / ρ_k) :=
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hdiff_ρ hρk_pos.le) (by positivity))
        |>.trans (mul_le_mul_of_nonneg_right hratio_le (div_nonneg hE_nn hρk_pos.le))
    rw [one_mul] at h2; exact h2.trans (div_le_div_of_nonneg_left hE_nn hκ_pos hρk_lo)
  have hterm2 : (lam_o - lam_k) / ρ_k ≤ E / avgKappa κ :=
    (div_le_div_of_nonneg_right hdiff_lam hρk_pos.le).trans
      (div_le_div_of_nonneg_left hE_nn hκ_pos hρk_lo)
  linarith [hid, show E / avgKappa κ + E / avgKappa κ =
    (2 * avgLip L / avgKappa κ) * ‖shedTrajectory hf I d α β θ₀ (lastRenewal I k) - θStar‖ by
      dsimp [E]; field_simp [hκ_pos.ne']; ring]
private lemma exists_shedStepMajorant (I : Set ℕ) (d : ℕ → Fin M → ℕ)
    (α β : ℝ) (θ₀ : EuclideanSpace ℝ (Fin n)) {tBar : ℕ}
    (hstep1 : ∀ k ≥ tBar, shedStepSize hf I d α β θ₀ k = 1)
    (hne : ∀ k : ℕ, shedTrajectory hf I d α β θ₀ k ≠
      minimizerOfStrongConvex (fedCost f) hf.isLocalSmoothStronglyConvex) :
    ∃ cBar : ℕ → ℝ, (∀ k, 0 ≤ cBar k) ∧
      (∀ k ≥ tBar, cBar k = shedUnitStepRate hf I d α β θ₀ k) ∧
      Optimization.rootConvergenceFactor (shedTrajectory hf I d α β θ₀)
        (minimizerOfStrongConvex (fedCost f) hf.isLocalSmoothStronglyConvex) ≤
        scalarProductLyapunovBound cBar := by
  let θStar := minimizerOfStrongConvex (fedCost f) hf.isLocalSmoothStronglyConvex
  let cBar : ℕ → ℝ := fun k ↦ if k < tBar then
    ‖shedTrajectory hf I d α β θ₀ (k + 1) - θStar‖ / ‖shedTrajectory hf I d α β θ₀ k - θStar‖
    else shedUnitStepRate hf I d α β θ₀ k
  have hc_nn : ∀ k, 0 ≤ cBar k := fun k ↦ by
    dsimp only [cBar]; split_ifs
    exacts [div_nonneg (norm_nonneg _) (norm_nonneg _), shedUnitStepRate_nonneg hf I d α β θ₀ k]
  have hc_step : ∀ k, ‖shedTrajectory hf I d α β θ₀ (k + 1) - θStar‖ ≤
      cBar k * ‖shedTrajectory hf I d α β θ₀ k - θStar‖ := fun k ↦ by
    dsimp only [cBar]; split_ifs with hk
    · rw [div_mul_cancel₀ _ (norm_pos_iff.mpr (sub_ne_zero.mpr (hne k))).ne']
    · exact norm_shedTrajectory_succ_sub_le_shedUnitStepRate hf I d α β θ₀ k
        (hstep1 k (Nat.le_of_not_lt hk))
  exact ⟨cBar, hc_nn, fun k hk ↦ ite_eq_right_iff.mpr fun hlt ↦ False.elim (not_lt.mpr hk hlt),
    rootConvergenceFactor_le_scalarProductLyapunovBound hc_nn hc_step⟩
private lemma exists_pos_lower_bound_opt_contraction (I : Set ℕ) (d : ℕ → Fin M → ℕ)
    (hlt : ∀ k : ℕ, shedOptMinEigBar hf < shedOptRhoBar hf I d k) :
    ∃ d_min > 0, ∀ k : ℕ, d_min ≤ 1 - shedOptMinEigBar hf / shedOptRhoBar hf I d k := by
  classical
  let θStar := minimizerOfStrongConvex (fedCost f) hf.isLocalSmoothStronglyConvex
  let truncQ : ℕ → Fin M → Fin n := fun k i ↦
    ⟨min (shedEEPCount I d k i) (n - 1),
      (min_le_right _ _).trans_lt (Nat.sub_lt (NeZero.pos n) Nat.one_pos)⟩
  let valOnTuple : (Fin M → Fin n) → ℝ := fun p ↦ 1 - shedOptMinEigBar hf /
    cvxRhoBar (fun i ↦ hessianMat (f i) θStar) (fun i ↦ (hf i).posDef_hessianMat θStar)
      (fun i ↦ (p i : ℕ))
  have heq : ∀ k : ℕ, 1 - shedOptMinEigBar hf / shedOptRhoBar hf I d k = valOnTuple (truncQ k) :=
      fun k ↦ by
    dsimp only [valOnTuple]; rw [shedOptRhoBar_def]; dsimp only; congr 2
    rw [cvxRhoBar_def, cvxRhoBar_def]; congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [cvxTailRho_def, cvxTailRho_def]; congr 1; ext; exact (min_eq_left (min_le_right _ _)).symm
  let S : Finset (Fin M → Fin n) := Finset.univ.filter (fun p ↦ ∃ k : ℕ, truncQ k = p)
  have hne : S.Nonempty := ⟨truncQ 0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, rfl⟩⟩
  refine ⟨S.inf' hne valOnTuple, (Finset.lt_inf'_iff hne).mpr fun p hp ↦ ?_, fun k ↦ ?_⟩
  · obtain ⟨_, k, rfl⟩ := Finset.mem_filter.mp hp
    rw [← heq k]; exact sub_pos.mpr ((div_lt_one (shedOptRhoBar_pos hf I d k)).mpr (hlt k))
  · rw [heq k]
    exact Finset.inf'_le valOnTuple (Finset.mem_filter.mpr ⟨Finset.mem_univ _, k, rfl⟩)
/-- Asymptotic Lyapunov exponent bound at the optimizer under strict inequality
`∀ k, shedOptMinEigBar hf < shedOptRhoBar hf I d k` and bounded renewal delay. -/
theorem shed_rootConvergenceFactor_le_optLyapunovBound_of_lt
    {I : Set ℕ} {lBar : ℕ} (hI : HasBoundedRenewalDelay I lBar) (d : ℕ → Fin M → ℕ)
    {α β : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1 / 2) (hβ₀ : 0 < β) (hβ₁ : β < 1)
    (θ₀ : EuclideanSpace ℝ (Fin n))
    (hlt : ∀ k : ℕ, shedOptMinEigBar hf < shedOptRhoBar hf I d k) :
    let θStar := minimizerOfStrongConvex (fedCost f) hf.isLocalSmoothStronglyConvex
    Optimization.ConvergesRLinearlyTo (shedTrajectory hf I d α β θ₀) θStar ∧
      Optimization.rootConvergenceFactor (shedTrajectory hf I d α β θ₀) θStar ≤
        scalarProductLyapunovBound
          (fun k ↦ 1 - shedOptMinEigBar hf / shedOptRhoBar hf I d k) := by
  intro θStar
  obtain ⟨tBar, -, -, -, -, hstep1, -, hlin⟩ :=
    shed_eventually_linear_of_boundedDelay hf hI d hα₀ hα₁ hβ₀ hβ₁ θ₀
  refine ⟨hlin, ?_⟩
  by_cases hex : ∃ T₀ : ℕ, shedTrajectory hf I d α β θ₀ T₀ = θStar
  · rw [rootConvergenceFactor_eq_zero_of_exists_eq_minimizer hf I d α β θ₀ hex]; exact zero_le
  · push Not at hex
    obtain ⟨cBar, hcBar_nn, hcBar_eq, hrcf_le⟩ := exists_shedStepMajorant hf I d α β θ₀ hstep1 hex
    let dSeq : ℕ → ℝ := fun k ↦ 1 - shedOptMinEigBar hf / shedOptRhoBar hf I d k
    obtain ⟨d_min, hd_min_pos, hd_min⟩ := exists_pos_lower_bound_opt_contraction hf I d hlt
    have hd_max : ∀ k : ℕ, dSeq k ≤ 1 := fun k ↦
      sub_le_self 1 (div_pos ((avgKappa_pos hf).trans_le (avgKappa_le_shedOptMinEigBar hf))
        (shedOptRhoBar_pos hf I d k)).le
    let ε : ℕ → ℝ := fun k ↦
      (3 * avgLip L / avgKappa κ) * ‖shedTrajectory hf I d α β θ₀ (lastRenewal I k) - θStar‖ +
        (3 * avgLip L / (2 * avgKappa κ)) * ‖shedTrajectory hf I d α β θ₀ k - θStar‖
    have hε_lim : Tendsto ε atTop (𝓝 0) := by
      have h1 := tendsto_norm_shedTrajectory_lastRenewal_sub_minimizer hf hI d hα₀ hα₁ hβ₀ hβ₁ θ₀
      have h2 := (shed_tendsto_minimizer hf I d hα₀ hα₁ hβ₀ hβ₁ θ₀).1
      simpa only [ε, mul_zero, add_zero] using
        (tendsto_const_nhds.mul h1).add (tendsto_const_nhds.mul h2)
    have hev_le : ∀ᶠ k : ℕ in atTop, cBar k ≤ dSeq k + ε k := by
      filter_upwards [eventually_ge_atTop tBar] with k hk
      rw [hcBar_eq k hk, shedUnitStepRate_def]; dsimp only [dSeq, ε]
      have hpert := one_sub_shedMinEigBar_div_shedRhoBar_le hf I d α β θ₀ k
      have hκ_pos := avgKappa_pos hf; have hρ_lo := avgKappa_le_shedRhoBar hf I d α β θ₀ k
      have ht1 := mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left (avgLip_nonneg hf) hκ_pos hρ_lo)
        (norm_nonneg (shedTrajectory hf I d α β θ₀ (lastRenewal I k) - θStar))
      have ht2 := mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left (by have := avgLip_nonneg hf; positivity : 0 ≤ 3 * avgLip L)
          (by positivity) (by linarith : 2 * avgKappa κ ≤ 2 * shedRhoBar hf I d α β θ₀ k))
        (norm_nonneg (shedTrajectory hf I d α β θ₀ k - θStar))
      linarith [show (2 * avgLip L / avgKappa κ) *
            ‖shedTrajectory hf I d α β θ₀ (lastRenewal I k) - θStar‖ +
          (avgLip L / avgKappa κ) * ‖shedTrajectory hf I d α β θ₀ (lastRenewal I k) - θStar‖ =
        (3 * avgLip L / avgKappa κ) *
          ‖shedTrajectory hf I d α β θ₀ (lastRenewal I k) - θStar‖ by
        field_simp [hκ_pos.ne']; ring]
    exact hrcf_le.trans (scalarProductLyapunovBound_le_of_eventually_le_add
      hcBar_nn hd_min_pos hd_min hd_max hε_lim hev_le)
/-- Asymptotic Lyapunov exponent bound at the optimizer under
`∀ t, (shedOptExactMatchSet hf I d t).card = 0` and bounded renewal delay. -/
theorem shed_rootConvergenceFactor_le_optLyapunovBound
    {I : Set ℕ} {lBar : ℕ} (hI : HasBoundedRenewalDelay I lBar) (d : ℕ → Fin M → ℕ)
    {α β : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1 / 2) (hβ₀ : 0 < β) (hβ₁ : β < 1)
    (θ₀ : EuclideanSpace ℝ (Fin n))
    (hnoMatch : ∀ t : ℕ, (shedOptExactMatchSet hf I d t).card = 0) :
    let θStar := minimizerOfStrongConvex (fedCost f) hf.isLocalSmoothStronglyConvex
    Optimization.ConvergesRLinearlyTo (shedTrajectory hf I d α β θ₀) θStar ∧
      Optimization.rootConvergenceFactor (shedTrajectory hf I d α β θ₀) θStar ≤
        scalarProductLyapunovBound (fun k ↦ 1 - shedOptMinEigBar hf / shedOptRhoBar hf I d k) :=
  shed_rootConvergenceFactor_le_optLyapunovBound_of_lt hf hI d hα₀ hα₁ hβ₀ hβ₁ θ₀
    ((forall_card_shedOptExactMatchSet_eq_zero_iff hf I d).mp hnoMatch)
/-- `periodicRenewalSet T` (`0 < T`) satisfies `HasBoundedRenewalDelay` with bound `T - 1`. -/
theorem hasBoundedRenewalDelay_periodicRenewalSet {T : ℕ} (hT : 0 < T) :
    HasBoundedRenewalDelay (periodicRenewalSet T) (T - 1) :=
  fun t ↦ sub_lastRenewal_periodicRenewalSet_le hT t
/-- Closed-form cycle geometric-mean Lyapunov upper bound for unit-increment periodic-renewal SHED
in the strongly convex smooth setting (`0 < T`). -/
theorem shed_rootConvergenceFactor_periodic_le
    {T : ℕ} (hT : 0 < T) {α β : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1 / 2) (hβ₀ : 0 < β) (hβ₁ : β < 1)
    (θ₀ : EuclideanSpace ℝ (Fin n))
    (hlt : let θStar := minimizerOfStrongConvex (fedCost f) hf.isLocalSmoothStronglyConvex
      ∀ k < T, shedOptMinEigBar hf < cvxRhoBar (fun i ↦ hessianMat (f i) θStar)
        (fun i ↦ (hf i).posDef_hessianMat θStar) (fun _ ↦ k + 1)) :
    let θStar := minimizerOfStrongConvex (fedCost f) hf.isLocalSmoothStronglyConvex
    Optimization.ConvergesRLinearlyTo
      (shedTrajectory hf (periodicRenewalSet T) (fun _ _ ↦ 1) α β θ₀) θStar ∧
    Optimization.rootConvergenceFactor
      (shedTrajectory hf (periodicRenewalSet T) (fun _ _ ↦ 1) α β θ₀) θStar ≤
      ENNReal.ofReal ((∏ k ∈ Finset.range T,
        (1 - shedOptMinEigBar hf / cvxRhoBar (fun i ↦ hessianMat (f i) θStar)
          (fun i ↦ (hf i).posDef_hessianMat θStar) (fun _ ↦ k + 1))) ^ (1 / (T : ℝ))) := by
  intro θStar
  have hq_eq : ∀ k : ℕ, shedEEPCount (periodicRenewalSet T) (fun _ _ ↦ 1) k =
      fun _ : Fin M ↦ k % T + 1 := fun k ↦
    funext fun i ↦ shedEEPCount_periodicRenewalSet_const_one hT k i
  have hlt_all : ∀ k : ℕ, shedOptMinEigBar hf <
      shedOptRhoBar hf (periodicRenewalSet T) (fun _ _ ↦ 1) k := fun k ↦ by
    rw [shedOptRhoBar_def]; dsimp only; rw [hq_eq k]; exact hlt (k % T) (Nat.mod_lt k hT)
  obtain ⟨hlin, hbound⟩ := shed_rootConvergenceFactor_le_optLyapunovBound_of_lt hf
    (hasBoundedRenewalDelay_periodicRenewalSet hT) (fun _ _ ↦ 1) hα₀ hα₁ hβ₀ hβ₁ θ₀ hlt_all
  let dSeq : ℕ → ℝ :=
    fun k ↦ 1 - shedOptMinEigBar hf / shedOptRhoBar hf (periodicRenewalSet T) (fun _ _ ↦ 1) k
  have hd_nn : ∀ k : ℕ, 0 ≤ dSeq k := fun k ↦
    sub_nonneg.mpr
      ((div_le_one (shedOptRhoBar_pos hf _ _ k)).mpr (cvxMinEigBar_le_cvxRhoBar _ _ _))
  have hd_per : ∀ k : ℕ, dSeq (k + T) = dSeq k := fun k ↦ by
    dsimp only [dSeq]; rw [shedOptRhoBar_def, shedOptRhoBar_def]; dsimp only
    rw [shedEEPCount_periodicRenewalSet_periodic hT (fun _ _ ↦ rfl) k]
  refine ⟨hlin, hbound.trans_eq ?_⟩
  rw [scalarProductLyapunovBound_periodic hT hd_nn hd_per]; congr 2
  refine Finset.prod_congr rfl fun k hk ↦ ?_
  dsimp only [dSeq]; rw [shedOptRhoBar_def]; dsimp only
  rw [hq_eq k, Nat.mod_eq_of_lt (Finset.mem_range.mp hk)]
end PerturbationAndPart2
/-! #### Three-Dimensional Counterexample Separating Iterate and Optimum Exact-Match Sets -/
section Part2Counterexample
/-- Single-agent (`M = 1, n = 3`) smooth strongly convex Hessian-Lipschitz cost
$5 \theta_0^2 + (\frac{5}{4}\theta_1^2 + \frac{1}{2}\cos\theta_1 - \frac{1}{2}) + \theta_2^2$. -/
noncomputable def part2CounterexampleCost (_ : Fin 1) (θ : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  5 * θ 0 ^ 2 + ((5 / 4 : ℝ) * θ 1 ^ 2 + (1 / 2 : ℝ) * Real.cos (θ 1) - 1 / 2) + θ 2 ^ 2
private noncomputable abbrev basis3 (i : Fin 3) : EuclideanSpace ℝ (Fin 3) :=
  EuclideanSpace.single i 1
private lemma coord_fin3_eq_inner (i : Fin 3) :
    (fun θ : EuclideanSpace ℝ (Fin 3) ↦ θ i) = ⇑(innerSL ℝ (basis3 i)) :=
  funext fun θ ↦ by simp [basis3, EuclideanSpace.inner_single_left]
private lemma hasFDerivAt_coord_fin3 (i : Fin 3) (θ : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 3) ↦ w i) (innerSL ℝ (basis3 i)) θ :=
  coord_fin3_eq_inner i ▸ (innerSL ℝ (basis3 i)).hasFDerivAt
private lemma part2Cost_contDiff : ContDiff ℝ 2 (part2CounterexampleCost 0) := by
  have hc : ∀ i : Fin 3, ContDiff ℝ 2 fun θ : EuclideanSpace ℝ (Fin 3) ↦ θ i := fun i ↦
    coord_fin3_eq_inner i ▸ (innerSL ℝ (basis3 i)).contDiff
  change ContDiff ℝ 2 fun θ : EuclideanSpace ℝ (Fin 3) ↦
    5 * θ 0 ^ 2 + ((5 / 4 : ℝ) * θ 1 ^ 2 + (1 / 2 : ℝ) * Real.cos (θ 1) - 1 / 2) + θ 2 ^ 2
  exact ((contDiff_const.mul ((hc 0).pow 2)).add
    (((contDiff_const.mul ((hc 1).pow 2)).add
      (contDiff_const.mul (Real.contDiff_cos.comp (hc 1)))).sub contDiff_const)).add
    ((hc 2).pow 2)
private lemma hasGradientAt_part2Cost (θ : EuclideanSpace ℝ (Fin 3)) :
    HasGradientAt (part2CounterexampleCost 0) ((10 * θ 0) • basis3 0 +
      ((5 / 2 : ℝ) * θ 1 - (1 / 2 : ℝ) * Real.sin (θ 1)) • basis3 1 +
      (2 * θ 2) • basis3 2) θ := by
  have h0 := (((hasDerivAt_id (θ 0)).pow 2).const_mul 5).comp_hasFDerivAt θ
    (hasFDerivAt_coord_fin3 0 θ)
  have h1 := (((((hasDerivAt_id (θ 1)).pow 2).const_mul (5 / 4 : ℝ)).add
    ((Real.hasDerivAt_cos (θ 1)).const_mul (1 / 2 : ℝ))).sub_const
    (1 / 2 : ℝ)).comp_hasFDerivAt θ (hasFDerivAt_coord_fin3 1 θ)
  have h2 := ((hasDerivAt_id (θ 2)).pow 2).comp_hasFDerivAt θ (hasFDerivAt_coord_fin3 2 θ)
  rw [hasGradientAt_iff_hasFDerivAt]
  exact ((h0.add h1).add h2).congr_fderiv (by ext v; simp [toDual_apply_apply]; ring)
private lemma gradient_part2Cost_coord2 (θ : EuclideanSpace ℝ (Fin 3)) :
    (gradient (part2CounterexampleCost 0) θ) 2 = 2 * θ 2 := by
  rw [(hasGradientAt_part2Cost θ).gradient]; simp [basis3]
private lemma hessianMat_part2Cost (θ : EuclideanSpace ℝ (Fin 3)) :
    hessianMat (part2CounterexampleCost 0) θ =
      Matrix.diagonal ![10, (5 / 2 : ℝ) - (1 / 2 : ℝ) * Real.cos (θ 1), 2] := by
  have hgrad_fun : gradient (part2CounterexampleCost 0) = fun w ↦ (10 * w 0) • basis3 0 +
      ((5 / 2 : ℝ) * w 1 - (1 / 2 : ℝ) * Real.sin (w 1)) • basis3 1 + (2 * w 2) • basis3 2 :=
    funext fun w ↦ (hasGradientAt_part2Cost w).gradient
  have hs0 := (((hasDerivAt_id (θ 0)).const_mul 10).comp_hasFDerivAt θ
    (hasFDerivAt_coord_fin3 0 θ)).smul_const (basis3 0)
  have hs1 := ((((hasDerivAt_id (θ 1)).const_mul (5 / 2 : ℝ)).sub
    ((Real.hasDerivAt_sin (θ 1)).const_mul (1 / 2 : ℝ))).comp_hasFDerivAt θ
    (hasFDerivAt_coord_fin3 1 θ)).smul_const (basis3 1)
  have hs2 := (((hasDerivAt_id (θ 2)).const_mul 2).comp_hasFDerivAt θ
    (hasFDerivAt_coord_fin3 2 θ)).smul_const (basis3 2)
  have hop := ((hs0.add hs1).add hs2).fderiv
  change fderiv ℝ (fun w : EuclideanSpace ℝ (Fin 3) ↦ (10 * w 0) • basis3 0 +
    ((5 / 2 : ℝ) * w 1 - (1 / 2 : ℝ) * Real.sin (w 1)) • basis3 1 + (2 * w 2) • basis3 2) θ = _
    at hop
  ext i j; rw [hessianMat_apply, ← TauCeti.inner_hessianOperator_left,
    ← TauCeti.fderiv_gradient, hgrad_fun, hop]
  fin_cases i <;> fin_cases j <;> simp [basis3, EuclideanSpace.inner_single_right]
private lemma l2_opNorm_le_of_isSymm_abs_quad {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) {C : ℝ} (hC : 0 ≤ C)
    (hquad : ∀ v : EuclideanSpace ℝ (Fin n), |v.ofLp ⬝ᵥ (A *ᵥ v.ofLp)| ≤ C * ‖v‖ ^ 2) :
    ‖A‖ ≤ C := by
  have hHerm : A.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hA
  rw [hHerm.l2_opNorm_eq_norm_eigenvalues, pi_norm_le_iff_of_nonneg hC]; intro j
  let v := hHerm.eigenvectorBasis j; have hv : ‖v‖ = 1 := hHerm.eigenvectorBasis.norm_eq_one j
  have hdot : v.ofLp ⬝ᵥ v.ofLp = ‖v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  have hvv : v.ofLp ⬝ᵥ (A *ᵥ v.ofLp) = hHerm.eigenvalues j := by
    rw [hHerm.mulVec_eigenvectorBasis j, dotProduct_smul, smul_eq_mul, hdot, hv, one_pow, mul_one]
  rw [Real.norm_eq_abs, ← hvv]; simpa [hv] using hquad v
private lemma abs_apply_le_norm_fin3 (v : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    |v i| ≤ ‖v‖ := by
  have hsq : (v i) ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    fin_cases i <;> dsimp <;> nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (norm_nonneg v)]; exact Real.sqrt_le_sqrt hsq
/-- `part2CounterexampleCost` satisfies `IsFedSmoothStronglyConvex` with `κ = ![2]`,
`K = ![10]`, and `L = ![1 / 2]`. -/
theorem part2CounterexampleCost_isFedSmoothStronglyConvex :
    IsFedSmoothStronglyConvex part2CounterexampleCost ![2] ![10] ![1 / 2] := fun i ↦ by
  fin_cases i; change IsLocalSmoothStronglyConvex (part2CounterexampleCost 0) 2 10 (1 / 2)
  have hsymm : ∀ θ, (hessianMat (part2CounterexampleCost 0) θ).IsSymm := fun θ ↦
    isSymm_hessianMat (part2Cost_contDiff.contDiffAt (x := θ))
  have hsmul_diag : ∀ c : ℝ, c • (1 : Matrix (Fin 3) (Fin 3) ℝ) = Matrix.diagonal ![c, c, c] :=
    fun c ↦ by ext r s; fin_cases r <;> fin_cases s <;> simp
  refine ⟨part2Cost_contDiff, by norm_num, by norm_num, fun θ ↦ ?_, fun θ ↦ ?_, fun θ θ' ↦ ?_⟩
  · rw [hessianMat_part2Cost, hsmul_diag 2, Matrix.le_iff, Matrix.diagonal_sub,
      Matrix.posSemidef_diagonal_iff]
    intro r; fin_cases r <;> dsimp <;> linarith [Real.cos_le_one (θ 1)]
  · rw [hessianMat_part2Cost, hsmul_diag 10, Matrix.le_iff, Matrix.diagonal_sub,
      Matrix.posSemidef_diagonal_iff]
    intro r; fin_cases r <;> dsimp <;> linarith [Real.neg_one_le_cos (θ 1)]
  · refine l2_opNorm_le_of_isSymm_abs_quad ((hsymm θ).sub (hsymm θ'))
      (mul_nonneg (by norm_num) (norm_nonneg _)) fun v ↦ ?_
    rw [hessianMat_part2Cost, hessianMat_part2Cost, Matrix.sub_mulVec, dotProduct_sub]
    have hquad : v.ofLp ⬝ᵥ (Matrix.diagonal
          ![10, (5 / 2 : ℝ) - (1 / 2 : ℝ) * Real.cos (θ 1), 2] *ᵥ v.ofLp) -
        v.ofLp ⬝ᵥ (Matrix.diagonal
          ![10, (5 / 2 : ℝ) - (1 / 2 : ℝ) * Real.cos (θ' 1), 2] *ᵥ v.ofLp) =
        -((1 / 2 : ℝ) * (Real.cos (θ 1) - Real.cos (θ' 1))) * (v 1) ^ 2 := by
      simp [dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_three]; ring
    have hv1_sq : (v 1) ^ 2 ≤ ‖v‖ ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (abs_apply_le_norm_fin3 v 1) 2
    have hcos := (Real.abs_cos_sub_cos_le (θ 1) (θ' 1)).trans (abs_apply_le_norm_fin3 (θ - θ') 1)
    rw [hquad, abs_mul, abs_neg, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
      abs_of_nonneg (sq_nonneg (v 1))]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hcos (by norm_num)) hv1_sq (sq_nonneg _)
      (mul_nonneg (by norm_num) (norm_nonneg _))
private lemma eigenvalues₀_diag_ten_mid_two {D : Matrix (Fin 3) (Fin 3) ℝ} (hD : D.PosDef)
    {m : ℝ} (hm2 : 2 ≤ m) (hm3 : m ≤ 3) (hDeq : D = Matrix.diagonal ![10, m, 2]) :
    hD.isHermitian.eigenvalues₀ ⟨0, by simp⟩ = 10 ∧
      hD.isHermitian.eigenvalues₀ ⟨1, by simp⟩ = m ∧
      hD.isHermitian.eigenvalues₀ ⟨2, by simp⟩ = 2 := by
  subst hDeq
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 3)))
  let e' : Fin 3 ≃ Fin (Fintype.card (Fin 3)) := finCongr (Fintype.card_fin 3).symm
  have hroot : ∀ k : Fin (Fintype.card (Fin 3)), hD.isHermitian.eigenvalues₀ k = 10 ∨
      hD.isHermitian.eigenvalues₀ k = m ∨ hD.isHermitian.eigenvalues₀ k = 2 := fun k ↦ by
    let v : EuclideanSpace ℝ (Fin 3) := hD.isHermitian.eigenvectorBasis (e k)
    have hn : ‖v‖ = 1 := hD.isHermitian.eigenvectorBasis.norm_eq_one (e k)
    have hv_ne : v.ofLp ≠ 0 := fun h0 ↦
      zero_ne_one ((norm_zero (E := EuclideanSpace ℝ (Fin 3))).symm.trans
        (((WithLp.ofLp_eq_zero _).mp h0) ▸ hn))
    obtain ⟨j, hvj⟩ := Function.ne_iff.mp hv_ne; rw [Pi.zero_apply] at hvj
    have hm0 := hD.isHermitian.mulVec_eigenvectorBasis (e k)
    rw [Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq] at hm0
    have hj := congrFun hm0 j; rw [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at hj
    have hlam : hD.isHermitian.eigenvalues₀ k = ![10, m, 2] j := mul_right_cancel₀ hvj hj.symm
    fin_cases j <;> simp [hlam]
  let k₀ : Fin (Fintype.card (Fin 3)) := ⟨0, by simp⟩
  let k₁ : Fin (Fintype.card (Fin 3)) := ⟨1, by simp⟩
  let k₂ : Fin (Fintype.card (Fin 3)) := ⟨2, by simp⟩
  have hsum : hD.isHermitian.eigenvalues₀ k₀ + hD.isHermitian.eigenvalues₀ k₁ +
      hD.isHermitian.eigenvalues₀ k₂ = 10 + m + 2 := by
    have ht := hD.isHermitian.trace_eq_sum_eigenvalues
    simp only [RCLike.ofReal_real_eq_id, id_eq] at ht
    rw [show (Matrix.diagonal ![10, m, 2]).trace = 10 + m + 2 by
          simp [Matrix.trace, Fin.sum_univ_three],
      ← Equiv.sum_comp (e'.trans e) hD.isHermitian.eigenvalues] at ht
    dsimp only [e, Equiv.trans_apply] at ht
    simp only [Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq, Fin.sum_univ_three] at ht
    exact ht.symm
  have h01 := hD.isHermitian.eigenvalues₀_antitone (show k₀ ≤ k₁ by simp [k₀, k₁])
  have h12 := hD.isHermitian.eigenvalues₀_antitone (show k₁ ≤ k₂ by simp [Fin.le_def, k₁, k₂])
  rcases hroot k₀ with h0 | h0 | h0 <;> rcases hroot k₁ with h1 | h1 | h1 <;>
    rcases hroot k₂ with h2 | h2 | h2
  all_goals refine ⟨?_, ?_, ?_⟩ <;> linarith
private lemma cvxRho_minEig_fin1_3 (H : Fin 1 → Matrix (Fin 3) (Fin 3) ℝ)
    (hH : ∀ i, (H i).PosDef) (q : Fin 1 → ℕ) :
    cvxRhoBar H hH q = (hH 0).isHermitian.eigenvalues₀ ⟨min (q 0) 2, by simp⟩ ∧
      cvxMinEigBar H hH = (hH 0).isHermitian.eigenvalues₀ ⟨2, by simp⟩ :=
  ⟨by simp only [cvxRhoBar_def, cvxTailRho_def, Fin.sum_univ_one, Nat.cast_one, inv_one, one_mul],
   by simp only [cvxMinEigBar_def, Fin.sum_univ_one, Nat.cast_one, inv_one, one_mul]⟩
/-- Counterexample showing that `∀ t, (shedExactMatchSet ... t).card = 0` does not suffice for the
optimizer Lyapunov upper bound: on `part2CounterexampleCost` (`M = 1, n = 3`), unit steps
`η_t = 1` and `(shedExactMatchSet ... t).card = 0` hold for all `t`, while the optimizer Lyapunov
bound is `0` and `ENNReal.ofReal (4 / 5) ≤ rootConvergenceFactor (shedTrajectory ...) θStar`. -/
theorem shed_part2_iterate_vs_optimum_counterexample :
    let hf := part2CounterexampleCost_isFedSmoothStronglyConvex
    let I : Set ℕ := Set.univ
    let d : ℕ → Fin 1 → ℕ := fun k _ ↦ if k = 1 then 1 else 0
    let α : ℝ := 1 / 4; let β : ℝ := 1 / 2
    let θ₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 1 / 100, 1 / 100]
    let θStar := minimizerOfStrongConvex (fedCost part2CounterexampleCost)
      hf.isLocalSmoothStronglyConvex
    HasBoundedRenewalDelay I 0 ∧ θStar = 0 ∧
      (∀ t : ℕ, shedStepSize hf I d α β θ₀ t = 1) ∧
      (∀ t : ℕ, (shedExactMatchSet hf I d α β θ₀ t).card = 0) ∧
      scalarProductLyapunovBound (fun k ↦ 1 - shedOptMinEigBar hf / shedOptRhoBar hf I d k) = 0 ∧
      ENNReal.ofReal (4 / 5) ≤
        Optimization.rootConvergenceFactor (shedTrajectory hf I d α β θ₀) θStar ∧
      ¬ (Optimization.rootConvergenceFactor (shedTrajectory hf I d α β θ₀) θStar ≤
          scalarProductLyapunovBound
            (fun k ↦ 1 - shedOptMinEigBar hf / shedOptRhoBar hf I d k)) := by
  intro hf I d α β θ₀ θStar
  have hren_id : ∀ t : ℕ, lastRenewal I t = t :=
    fun | 0 => rfl | m + 1 => lastRenewal_succ_of_mem (Set.mem_univ (m + 1))
  have hdelay : HasBoundedRenewalDelay I 0 := fun t ↦ by rw [hren_id]; simp
  have hfed_eq : fedCost part2CounterexampleCost = part2CounterexampleCost 0 :=
    funext fun w ↦ by simp [fedCost_def]
  have hgrad0 : gradient (fedCost part2CounterexampleCost) 0 = 0 := by
    rw [hfed_eq, (hasGradientAt_part2Cost 0).gradient]; simp [basis3]
  have hθStar : θStar = 0 :=
    (eq_minimizerOfStrongConvex_of_gradient_eq_zero hf.isLocalSmoothStronglyConvex hgrad0).symm
  have hnorm_θ₀ : ‖θ₀ - θStar‖ ≤ 1 / 50 := by
    rw [hθStar, sub_zero, ← Real.sqrt_sq (norm_nonneg θ₀), EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_three]
    exact (Real.sqrt_le_sqrt (by norm_num [θ₀] : θ₀ 0 ^ 2 + θ₀ 1 ^ 2 + θ₀ 2 ^ 2 ≤ (1 / 50) ^ 2))
      |>.trans_eq (Real.sqrt_sq (by norm_num))
  have hM0 : shedDelayMaxError hf I d α β θ₀ 0 ≤ 1 / 50 := by
    rw [shedDelayMaxError_def, lastRenewal_zero, shedTrajectory_zero, max_self]; exact hnorm_θ₀
  have hκ_eq : avgKappa ![2] = 2 := by simp [avgKappa_def]
  have hK_eq : avgSmooth ![10] = 10 := by simp [avgSmooth_def]
  have hL_eq : avgLip ![1 / 2] = 1 / 2 := by simp [avgLip_def]
  have hinv := shed_invariance_of_entry hf I d α β θ₀ (tBar := 0)
    (by change avgLip ![1 / 2] * (3 * avgKappa ![2] *
            (shedDelayMaxError hf I d α β θ₀ 0 + ‖shedTrajectory hf I d α β θ₀ 0 - θStar‖) +
          avgSmooth ![10] * ‖shedTrajectory hf I d α β θ₀ 0 - θStar‖) ≤
          3 * avgKappa ![2] ^ 2 * (1 - 2 * α)
        rw [shedTrajectory_zero, hκ_eq, hK_eq, hL_eq]; dsimp [α]; linarith [hnorm_θ₀, hM0])
    (by change (3 / 2 : ℝ) * avgLip ![1 / 2] * ‖shedTrajectory hf I d α β θ₀ 0 - θStar‖ +
          avgLip ![1 / 2] * shedDelayMaxError hf I d α β θ₀ 0 ≤ avgKappa ![2]
        rw [shedTrajectory_zero, hκ_eq, hL_eq]; linarith [hnorm_θ₀, hM0])
  have hstep1 : ∀ t : ℕ, shedStepSize hf I d α β θ₀ t = 1 := fun t ↦ (hinv t (Nat.zero_le t)).1
  have heig_at : ∀ w : EuclideanSpace ℝ (Fin 3),
      ((hf 0).posDef_hessianMat w).isHermitian.eigenvalues₀ ⟨0, by simp⟩ = 10 ∧
      ((hf 0).posDef_hessianMat w).isHermitian.eigenvalues₀ ⟨1, by simp⟩ =
        (5 / 2 : ℝ) - (1 / 2 : ℝ) * Real.cos (w 1) ∧
      ((hf 0).posDef_hessianMat w).isHermitian.eigenvalues₀ ⟨2, by simp⟩ = 2 := fun w ↦
    eigenvalues₀_diag_ten_mid_two ((hf 0).posDef_hessianMat w)
      (by linarith [Real.cos_le_one (w 1)]) (by linarith [Real.neg_one_le_cos (w 1)])
      (hessianMat_part2Cost w)
  have hfedAvg1 : ∀ A : Fin 1 → Matrix (Fin 3) (Fin 3) ℝ, fedAvgMatrix A = A 0 :=
    fun A ↦ by simp [fedAvgMatrix_def]
  have hinv_10 : ((10 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ))⁻¹ =
      (1 / 10 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    let _ : Invertible (10 : ℝ) := invertibleOfNonzero (by norm_num)
    rw [Matrix.inv_smul _ (10 : ℝ) (by simp), inv_one, invOf_eq_inv]; norm_num
  have hq_eq : ∀ k : ℕ, shedEEPCount I d k 0 = d k 0 :=
    fun | 0 => rfl | m + 1 => shedEEPCount_succ_of_mem d (Set.mem_univ (m + 1)) 0
  have hq1 : shedEEPCount I d 1 0 = 1 := by rw [hq_eq]; rfl
  have hq_ne1 : ∀ k, k ≠ 1 → shedEEPCount I d k 0 = 0 := fun k hk ↦ by rw [hq_eq]; simp [d, hk]
  have hstep_q0 : ∀ k : ℕ, shedEEPCount I d k 0 = 0 →
      shedTrajectory hf I d α β θ₀ (k + 1) = shedTrajectory hf I d α β θ₀ k -
        (1 / 10 : ℝ) • gradient (part2CounterexampleCost 0) (shedTrajectory hf I d α β θ₀ k) :=
      fun k hqk ↦ by
    have hHhat : shedHessianApprox hf I d α β θ₀ k =
        (10 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
      rw [shedHessianApprox_def, cvxGlobalApprox_def, hfedAvg1, hqk, cvxLocalApprox_def,
        spectralTruncApprox_zero, cvxTailRho_def]
      simpa using congrArg (· • (1 : Matrix (Fin 3) (Fin 3) ℝ))
        (heig_at (shedTrajectory hf I d α β θ₀ (lastRenewal I k))).1
    rw [shedTrajectory_succ, hstep1 k, ntUpdate_def, hHhat, hinv_10, one_smul, hfed_eq]
    apply WithLp.ofLp_injective 2; simp [Matrix.smul_mulVec]
  let θ₁ := shedTrajectory hf I d α β θ₀ 1
  have hθ₁_eq := hstep_q0 0 (hq_ne1 0 (by decide))
  have hθ₁_12 : θ₁ 1 = (3 / 400 : ℝ) + (1 / 20 : ℝ) * Real.sin (1 / 100) ∧ θ₁ 2 = 1 / 125 := by
    dsimp only [θ₁]; rw [hθ₁_eq, shedTrajectory_zero, (hasGradientAt_part2Cost θ₀).gradient]
    constructor <;> (simp [θ₀, basis3]; ring)
  have hsin_bd : |Real.sin (1 / 100 : ℝ)| ≤ 1 / 100 := by
    simpa [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 100)] using Real.abs_sin_le_abs (x := 1 / 100)
  have hcos_θ₁ : Real.cos (θ₁ 1) < 1 := by
    simpa only [Real.cos_zero] using Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl
      (by rw [hθ₁_12.1]; linarith [(abs_le.mp hsin_bd).2, Real.two_le_pi])
      (by rw [hθ₁_12.1]; linarith [(abs_le.mp hsin_bd).1])
  have hno_match_iter : ∀ t : ℕ, (shedExactMatchSet hf I d α β θ₀ t).card = 0 := fun t ↦ by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro k hk; obtain ⟨_, heq⟩ := (mem_shedExactMatchSet hf I d α β θ₀).mp hk
    let θk := shedTrajectory hf I d α β θ₀ k
    rw [shedRhoBar_def, shedMinEigBar_def, hren_id, (cvxRho_minEig_fin1_3 _ _ _).1,
      (cvxRho_minEig_fin1_3 _ _ 0).2, (heig_at θk).2.2] at heq
    by_cases hk1 : k = 1
    · subst hk1; simp only [hq1, Nat.min_eq_left (by decide : 1 ≤ 2)] at heq
      linarith [(heig_at θ₁).2.1, hcos_θ₁]
    · simp only [hq_ne1 k hk1, Nat.zero_min] at heq; linarith [(heig_at θk).1]
  have hopt_zero : scalarProductLyapunovBound
      (fun k ↦ 1 - shedOptMinEigBar hf / shedOptRhoBar hf I d k) = 0 := by
    have hfactor1 : 1 - shedOptMinEigBar hf / shedOptRhoBar hf I d 1 = 0 := by
      have hcos0 : Real.cos (θStar 1) = 1 := by rw [hθStar]; simp
      have hmid_s :
          ((hf 0).posDef_hessianMat θStar).isHermitian.eigenvalues₀ ⟨1, by simp⟩ = 2 := by
        linarith [(heig_at θStar).2.1, hcos0]
      rw [shedOptMinEigBar_def, shedOptRhoBar_def]; dsimp only
      rw [(cvxRho_minEig_fin1_3 _ _ _).1, (cvxRho_minEig_fin1_3 _ _ 0).2, (heig_at θStar).2.2]
      simp only [hq1, Nat.min_eq_left (by decide : 1 ≤ 2), hmid_s]; norm_num
    have hev0 : (fun t : ℕ ↦ ENNReal.ofReal
        ((∏ k ∈ Finset.range t, (1 - shedOptMinEigBar hf / shedOptRhoBar hf I d k)) ^
          (1 / (t : ℝ)))) =ᶠ[atTop] fun _ ↦ 0 := by
      filter_upwards [eventually_ge_atTop 2] with t ht
      rw [Finset.prod_eq_zero (Finset.mem_range.mpr (by omega)) hfactor1,
        Real.zero_rpow (one_div_ne_zero (Nat.cast_ne_zero.mpr (by omega))), ENNReal.ofReal_zero]
    rw [scalarProductLyapunovBound_def, Filter.limsup_congr hev0, Filter.limsup_const]
  let θ₂ := shedTrajectory hf I d α β θ₀ 2
  have hθ₂_pos : 0 < θ₂ 2 := by
    let hD₁ := (hf 0).posDef_hessianMat θ₁
    let m₁ : ℝ := (5 / 2 : ℝ) - (1 / 2 : ℝ) * Real.cos (θ₁ 1)
    have hm₁_gt2 : 2 < m₁ := by dsimp [m₁]; linarith [hcos_θ₁]
    have hm₁_pos : 0 < m₁ := by linarith
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 3)))
    let k₀ : Fin (Fintype.card (Fin 3)) := ⟨0, by simp⟩
    let v₀ : EuclideanSpace ℝ (Fin 3) := hD₁.isHermitian.eigenvectorBasis (e k₀)
    have hv₀2 : v₀ 2 = 0 := by
      have hc := congrFun (hD₁.isHermitian.mulVec_eigenvectorBasis (e k₀)) 2
      rw [Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq, (heig_at θ₁).1] at hc
      change (hessianMat (part2CounterexampleCost 0) θ₁ *ᵥ v₀.ofLp) 2 = (10 • v₀.ofLp) 2 at hc
      rw [hessianMat_part2Cost θ₁, Matrix.mulVec_diagonal] at hc
      simp only [Pi.smul_apply, smul_eq_mul] at hc; change 2 * v₀ 2 = 10 * v₀ 2 at hc; linarith
    have hfilt : (Finset.univ.filter
        (fun k : Fin (Fintype.card (Fin 3)) ↦ (k : ℕ) < 1)) = {k₀} := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Fin.ext_iff, k₀]; omega
    let Hhat₁ := shedHessianApprox hf I d α β θ₀ 1
    have hHhat₁_row2 : ∀ w : Fin 3 → ℝ, (Hhat₁ *ᵥ w) 2 = m₁ * w 2 := fun w ↦ by
      have hrho : cvxTailRho (hessianMat (part2CounterexampleCost 0) θ₁) hD₁ 1 = m₁ := by
        rw [cvxTailRho_def]; exact (heig_at θ₁).2.1
      dsimp only [Hhat₁]; rw [shedHessianApprox_def, cvxGlobalApprox_def, hfedAvg1, hren_id, hq1,
        cvxLocalApprox_def, hrho, spectralTruncApprox_eq_sum_outer, hfilt, Finset.sum_singleton,
        (heig_at θ₁).1]
      change (((10 - m₁) • Matrix.vecMulVec v₀ v₀ + m₁ • (1 : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ w) 2 =
        m₁ * w 2
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.vecMulVec_apply, hv₀2]
    have hHp₁ : Hhat₁ *ᵥ (Hhat₁⁻¹ *ᵥ (gradient (part2CounterexampleCost 0) θ₁).ofLp) =
        (gradient (part2CounterexampleCost 0) θ₁).ofLp := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp
        (shedHessianApprox_posDef hf I d α β θ₀ 1).isUnit), Matrix.one_mulVec]
    have hp₂ := (hHhat₁_row2 _).symm.trans
      ((congrFun hHp₁ 2).trans (gradient_part2Cost_coord2 θ₁))
    have hθ₂_step : θ₂ 2 = θ₁ 2 -
        (Hhat₁⁻¹ *ᵥ (gradient (part2CounterexampleCost 0) θ₁).ofLp) 2 := by
      have hs : θ₂ = ntUpdate (fedCost part2CounterexampleCost) Hhat₁ 1 θ₁ := by
        simpa only [θ₂, θ₁, Hhat₁, hstep1 1] using shedTrajectory_succ hf I d α β θ₀ 1
      rw [hs, ntUpdate_def, one_smul, hfed_eq]; rfl
    have hinv_g2 : (Hhat₁⁻¹ *ᵥ (gradient (part2CounterexampleCost 0) θ₁).ofLp) 2 =
        2 * θ₁ 2 / m₁ := (eq_div_iff hm₁_pos.ne').mpr (by linarith [hp₂])
    have hθ₂_2 : θ₂ 2 = ((m₁ - 2) / m₁) * θ₁ 2 := by
      rw [hθ₂_step, hinv_g2]; field_simp [hm₁_pos.ne']
    rw [hθ₂_2, hθ₁_12.2]; exact mul_pos (div_pos (by linarith) hm₁_pos) (by norm_num)
  have hrec_coord2 : ∀ m : ℕ,
      (shedTrajectory hf I d α β θ₀ (m + 2)) 2 = (4 / 5 : ℝ) ^ m * θ₂ 2 := by
    intro m; induction m with
    | zero => simp [θ₂]
    | succ m ih =>
      have hc2 : (shedTrajectory hf I d α β θ₀ (m + 3)) 2 =
          (shedTrajectory hf I d α β θ₀ (m + 2)) 2 - (1 / 10 : ℝ) *
            (gradient (part2CounterexampleCost 0) (shedTrajectory hf I d α β θ₀ (m + 2))) 2 := by
        simpa only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] using
          congrArg (· 2) (hstep_q0 (m + 2) (hq_ne1 (m + 2) (by omega)))
      rw [show m + 1 + 2 = m + 3 by omega, hc2, gradient_part2Cost_coord2, ih, pow_succ']; ring
  have hrcf_lo : ENNReal.ofReal (4 / 5) ≤
      Optimization.rootConvergenceFactor (shedTrajectory hf I d α β θ₀) θStar := by
    let c : ℝ := θ₂ 2 * (5 / 4 : ℝ) ^ 2; have hc_pos : 0 < c := by dsimp [c]; positivity
    have hev : ∀ᶠ t : ℕ in atTop,
        c * (4 / 5 : ℝ) ^ t ≤ dist (shedTrajectory hf I d α β θ₀ (1 * t)) θStar := by
      filter_upwards [eventually_ge_atTop 2] with t ht
      rw [one_mul, dist_eq_norm, hθStar, sub_zero]
      obtain ⟨m, rfl⟩ : ∃ m : ℕ, t = m + 2 := ⟨t - 2, by omega⟩
      linarith [show c * (4 / 5 : ℝ) ^ (m + 2) = (shedTrajectory hf I d α β θ₀ (m + 2)) 2 by
        rw [hrec_coord2 m]; dsimp [c]; ring,
        (le_abs_self _).trans (abs_apply_le_norm_fin3 (shedTrajectory hf I d α β θ₀ (m + 2)) 2)]
    simpa using Optimization.le_rootConvergenceFactor_of_subseq_geom_lower
      one_pos hc_pos (by norm_num : (0 : ℝ) < 4 / 5) hev
  exact ⟨hdelay, hθStar, hstep1, hno_match_iter, hopt_zero, hrcf_lo, fun hle ↦
    not_lt_of_ge (hrcf_lo.trans (hopt_zero ▸ hle)) (ENNReal.ofReal_pos.mpr (by norm_num))⟩
end Part2Counterexample
/-! ### Part 3: Superlinear Convergence and Concrete Schedule Instantiations -/
section GeneralSuperlinear
variable {M n : ℕ} [NeZero M] [NeZero n]
  {f : Fin M → EuclideanSpace ℝ (Fin n) → ℝ} {κ K L : Fin M → ℝ}
  (hf : IsFedSmoothStronglyConvex f κ K L)

/-- Sufficient condition for R-superlinear convergence of SHED: under bounded renewal delay, if
`(shedExactMatchSet ... t).card` eventually dominates `√t * h(t)` for some `h(t) → ∞`, then the
root-convergence factor is `0` and `shedTrajectory` converges R-superlinearly to `θStar`. -/
theorem shed_superlinear_convergence_of_card_exactMatch
    {I : Set ℕ} {lBar : ℕ} (hI : HasBoundedRenewalDelay I lBar) (d : ℕ → Fin M → ℕ)
    {α β : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1 / 2) (hβ₀ : 0 < β) (hβ₁ : β < 1)
    (θ₀ : EuclideanSpace ℝ (Fin n)) {h : ℕ → ℝ} (hh : Tendsto h atTop atTop)
    (hcard : ∀ᶠ t : ℕ in atTop,
      Real.sqrt (t : ℝ) * h t ≤ ((shedExactMatchSet hf I d α β θ₀ t).card : ℝ)) :
    let θStar := minimizerOfStrongConvex (fedCost f) hf.isLocalSmoothStronglyConvex
    Optimization.rootConvergenceFactor (shedTrajectory hf I d α β θ₀) θStar = 0 ∧
      Optimization.ConvergesRSuperlinearlyTo (shedTrajectory hf I d α β θ₀) θStar := by
  intro θStar
  suffices hrcf : Optimization.rootConvergenceFactor (shedTrajectory hf I d α β θ₀) θStar = 0 from
    ⟨hrcf, Optimization.convergesRSuperlinearlyTo_iff.mpr hrcf⟩
  by_cases hex : ∃ T₀ : ℕ, shedTrajectory hf I d α β θ₀ T₀ = θStar
  · exact rootConvergenceFactor_eq_zero_of_exists_eq_minimizer hf I d α β θ₀ hex
  · push Not at hex
    obtain ⟨tBar, C, hC_pos, a, ⟨ha0, ha1⟩, hstep1, hgeom, _⟩ :=
      shed_eventually_linear_of_boundedDelay hf hI d hα₀ hα₁ hβ₀ hβ₁ θ₀
    obtain ⟨cBar, hcBar_nn, hcBar_eq, hrcf_le⟩ := exists_shedStepMajorant hf I d α β θ₀ hstep1 hex
    have hκ_pos := avgKappa_pos hf; have hL_nn := avgLip_nonneg hf
    let C_hi : ℝ := (∑ j ∈ Finset.range tBar, cBar j) + 1 + (5 * avgLip L / (2 * avgKappa κ)) * C
    have hsum_nn : 0 ≤ ∑ j ∈ Finset.range tBar, cBar j := Finset.sum_nonneg fun j _ ↦ hcBar_nn j
    have hC_hi_pos : 0 < C_hi := by dsimp [C_hi]; positivity
    have hbd : ∀ m, ‖shedTrajectory hf I d α β θ₀ m - θStar‖ ≤ C := fun m ↦
      (hgeom m).trans (mul_le_of_le_one_right hC_pos.le (pow_le_one₀ ha0.le ha1.le))
    have hcBar_le : ∀ k : ℕ, cBar k ≤ C_hi := fun k ↦ by
      by_cases hk : k < tBar
      · have hle_sum := Finset.single_le_sum (fun j _ ↦ hcBar_nn j) (Finset.mem_range.mpr hk)
        have hextra : 0 ≤ 1 + (5 * avgLip L / (2 * avgKappa κ)) * C := by positivity
        dsimp [C_hi]; linarith
      · rw [hcBar_eq k (Nat.le_of_not_lt hk), shedUnitStepRate_def]; dsimp only
        have h1 : 1 - shedMinEigBar hf I d α β θ₀ k / shedRhoBar hf I d α β θ₀ k ≤ 1 :=
          sub_le_self 1 (div_pos (hκ_pos.trans_le (avgKappa_le_shedMinEigBar hf I d α β θ₀ k))
            (shedRhoBar_pos hf I d α β θ₀ k)).le
        have hρ_lo := avgKappa_le_shedRhoBar hf I d α β θ₀ k
        have ht1 := mul_le_mul (div_le_div_of_nonneg_left hL_nn hκ_pos hρ_lo)
          (hbd (lastRenewal I k)) (norm_nonneg _) (div_nonneg hL_nn hκ_pos.le)
        have ht2 := mul_le_mul (div_le_div_of_nonneg_left (by positivity : 0 ≤ 3 * avgLip L)
          (by positivity) (by linarith : 2 * avgKappa κ ≤ 2 * shedRhoBar hf I d α β θ₀ k))
          (hbd k) (norm_nonneg _) (by positivity)
        dsimp [C_hi]; linarith [show (avgLip L / avgKappa κ) * C +
          (3 * avgLip L / (2 * avgKappa κ)) * C =
          (5 * avgLip L / (2 * avgKappa κ)) * C by field_simp [hκ_pos.ne']; ring]
    let X : ℕ → Finset ℕ := fun t ↦ (shedExactMatchSet hf I d α β θ₀ t).filter (tBar ≤ ·)
    have hX_sub : ∀ t : ℕ, X t ⊆ Finset.range t := fun t ↦
      (Finset.filter_subset _ _).trans
        (by rw [shedExactMatchSet_def]; exact Finset.filter_subset _ _)
    let B : ℝ :=
      (avgLip L / avgKappa κ) * (C / a ^ lBar) + (3 * avgLip L / (2 * avgKappa κ)) * C + 1
    have hB_pos : 0 < B := by dsimp [B]; positivity
    have hX_bound : ∀ t : ℕ, ∀ k ∈ X t, cBar k ≤ B * a ^ k := fun t k hk ↦ by
      obtain ⟨hmem, hk_ge⟩ := Finset.mem_filter.mp hk
      obtain ⟨_, hmatch⟩ := (mem_shedExactMatchSet hf I d α β θ₀).mp hmem
      rw [hcBar_eq k hk_ge, shedUnitStepRate_def]; dsimp only
      have hρ_pos := shedRhoBar_pos hf I d α β θ₀ k
      have hρ_lo := avgKappa_le_shedRhoBar hf I d α β θ₀ k
      have h1_zero : 1 - shedMinEigBar hf I d α β θ₀ k / shedRhoBar hf I d α β θ₀ k = 0 := by
        rw [← hmatch, div_self hρ_pos.ne', sub_self]
      have ha_pow : a ^ (lastRenewal I k) ≤ a ^ k / a ^ lBar := by
        rw [le_div_iff₀ (pow_pos ha0 lBar), ← pow_add]
        exact pow_le_pow_of_le_one ha0.le ha1.le
          (by have := hI k; have := lastRenewal_le I k; omega)
      have hnk : ‖shedTrajectory hf I d α β θ₀ (lastRenewal I k) - θStar‖ ≤
          (C / a ^ lBar) * a ^ k :=
        (hgeom _).trans ((mul_le_mul_of_nonneg_left ha_pow hC_pos.le).trans_eq
          (by field_simp [(pow_pos ha0 lBar).ne']))
      have ht1 := mul_le_mul (div_le_div_of_nonneg_left hL_nn hκ_pos hρ_lo) hnk (norm_nonneg _)
        (div_nonneg hL_nn hκ_pos.le)
      have ht2 := mul_le_mul (div_le_div_of_nonneg_left (by positivity : 0 ≤ 3 * avgLip L)
        (by positivity) (by linarith : 2 * avgKappa κ ≤ 2 * shedRhoBar hf I d α β θ₀ k))
        (hgeom k) (norm_nonneg _) (by positivity)
      rw [h1_zero, zero_add]; have hextra : 0 ≤ a ^ k := pow_nonneg ha0.le k
      dsimp [B]; linarith [show ((avgLip L / avgKappa κ) * (C / a ^ lBar) +
          (3 * avgLip L / (2 * avgKappa κ)) * C + 1) * a ^ k =
        (avgLip L / avgKappa κ) * ((C / a ^ lBar) * a ^ k) +
          (3 * avgLip L / (2 * avgKappa κ)) * (C * a ^ k) + a ^ k by ring]
    let h' : ℕ → ℝ := fun t ↦ h t - (tBar : ℝ) / Real.sqrt (t : ℝ)
    have hh' : Tendsto h' atTop atTop := by
      refine tendsto_atTop_mono' atTop ?_ (tendsto_atTop_add_const_right atTop (-(tBar : ℝ)) hh)
      filter_upwards [eventually_ge_atTop 1] with t ht1
      have := div_le_self (Nat.cast_nonneg tBar) (Real.one_le_sqrt.mpr (Nat.one_le_cast.mpr ht1))
      dsimp [h']; linarith
    have hcard_X : ∀ᶠ t : ℕ in atTop, Real.sqrt (t : ℝ) * h' t ≤ ((X t).card : ℝ) := by
      filter_upwards [eventually_ge_atTop 1, hcard] with t ht1 hct
      have hsqrt_pos : 0 < Real.sqrt (t : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr ht1)
      have hcov : shedExactMatchSet hf I d α β θ₀ t ⊆ X t ∪ Finset.range tBar := fun k hk ↦
        if hk_ge : tBar ≤ k then Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hk, hk_ge⟩)
        else Finset.mem_union_right _ (Finset.mem_range.mpr (Nat.lt_of_not_ge hk_ge))
      have hcard_real : ((shedExactMatchSet hf I d α β θ₀ t).card : ℝ) ≤
          ((X t).card : ℝ) + (tBar : ℝ) := by
        exact_mod_cast (Finset.card_le_card hcov).trans
          ((Finset.card_union_le _ _).trans (by rw [Finset.card_range]))
      dsimp [h'] at *; rw [mul_sub, mul_div_cancel₀ _ hsqrt_pos.ne']; linarith
    exact nonpos_iff_eq_zero.mp (hrcf_le.trans_eq
      (scalarProductLyapunovBound_eq_zero_of_superlinear_set hC_hi_pos hcBar_nn hcBar_le hB_pos
        ha0 ha1 hX_sub hX_bound (tendsto_card_sq_div_of_sqrt_mul hh' hcard_X)))
/-- Pointwise (`∀ t ≥ 1`) form of `shed_superlinear_convergence_of_card_exactMatch`. -/
theorem shed_superlinear_convergence_of_forall_card_exactMatch
    {I : Set ℕ} {lBar : ℕ} (hI : HasBoundedRenewalDelay I lBar) (d : ℕ → Fin M → ℕ)
    {α β : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1 / 2) (hβ₀ : 0 < β) (hβ₁ : β < 1)
    (θ₀ : EuclideanSpace ℝ (Fin n)) {h : ℕ → ℝ} (hh : Tendsto h atTop atTop)
    (hcard : ∀ t : ℕ, 1 ≤ t →
      Real.sqrt (t : ℝ) * h t ≤ ((shedExactMatchSet hf I d α β θ₀ t).card : ℝ)) :
    let θStar := minimizerOfStrongConvex (fedCost f) hf.isLocalSmoothStronglyConvex
    Optimization.rootConvergenceFactor (shedTrajectory hf I d α β θ₀) θStar = 0 ∧
      Optimization.ConvergesRSuperlinearlyTo (shedTrajectory hf I d α β θ₀) θStar :=
  shed_superlinear_convergence_of_card_exactMatch hf hI d hα₀ hα₁ hβ₀ hβ₁ θ₀ hh
    (by filter_upwards [eventually_ge_atTop 1] with t ht using hcard t ht)
omit [NeZero M] in
/-- Whenever `k < t` and every agent has shared at least `n - 1` eigenpairs (`n - 1 ≤ q_k^{(i)}`),
iteration `k` belongs to `shedExactMatchSet`. -/
theorem mem_shedExactMatchSet_of_forall_ge
    (I : Set ℕ) (d : ℕ → Fin M → ℕ) (α β : ℝ) (θ₀ : EuclideanSpace ℝ (Fin n))
    {t k : ℕ} (hkt : k < t) (hq : ∀ i : Fin M, n - 1 ≤ shedEEPCount I d k i) :
    k ∈ shedExactMatchSet hf I d α β θ₀ t := by
  refine (mem_shedExactMatchSet hf I d α β θ₀).mpr ⟨hkt, ?_⟩
  rw [shedRhoBar_def, shedMinEigBar_def, cvxRhoBar_def, cvxMinEigBar_def]; congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [cvxTailRho_def]; congr 1; ext; exact min_eq_right (hq i)
end GeneralSuperlinear
/-! #### Concrete Superlinear Instantiations: Periodic Renewals, `Fib-SHED`, and Logistic Loss -/
private lemma tendsto_div_const_sub_div_sqrt {a b : ℕ} (hb : 0 < b) :
    Tendsto (fun t : ℕ ↦ (((t - a) / b : ℕ) : ℝ) / Real.sqrt (t : ℝ)) atTop atTop := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  refine tendsto_atTop_mono' atTop ?_ (Tendsto.const_mul_atTop (by positivity)
    ((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop) :
      Tendsto (fun t : ℕ ↦ Real.sqrt (t : ℝ)) atTop atTop) :
    Tendsto (fun t : ℕ ↦ (1 / (4 * (b : ℝ))) * Real.sqrt (t : ℝ)) atTop atTop)
  filter_upwards [eventually_ge_atTop (4 * a + 4 * b + 1)] with t ht
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrt_pos : 0 < Real.sqrt (t : ℝ) := Real.sqrt_pos.mpr ht_pos
  have hmod_lt : (((t - a) % b : ℕ) : ℝ) < (b : ℝ) := Nat.cast_lt.mpr (Nat.mod_lt (t - a) hb)
  have hdiv_mod : (b : ℝ) * (((t - a) / b : ℕ) : ℝ) + (((t - a) % b : ℕ) : ℝ) =
      ((t - a : ℕ) : ℝ) := by exact_mod_cast Nat.div_add_mod (t - a) b
  rw [Nat.cast_sub (by omega : a ≤ t)] at hdiv_mod
  have h4ab : 4 * (a : ℝ) + 4 * (b : ℝ) ≤ (t : ℝ) := by
    exact_mod_cast (by omega : 4 * a + 4 * b ≤ t)
  have hnum : (t : ℝ) / (4 * (b : ℝ)) ≤ (((t - a) / b : ℕ) : ℝ) := by
    rw [div_le_iff₀ (by positivity)]; linarith
  rw [le_div_iff₀ hsqrt_pos]
  linarith [show (1 / (4 * (b : ℝ))) * Real.sqrt (t : ℝ) * Real.sqrt (t : ℝ) =
    (t : ℝ) / (4 * (b : ℝ)) by rw [mul_assoc, Real.mul_self_sqrt ht_pos.le]; ring]
private lemma superlinear_of_arith_prog_match {M n : ℕ} [NeZero M] [NeZero n]
    {f : Fin M → EuclideanSpace ℝ (Fin n) → ℝ} {κ K L : Fin M → ℝ}
    (hf : IsFedSmoothStronglyConvex f κ K L) {I : Set ℕ} {lBar : ℕ}
    (hI : HasBoundedRenewalDelay I lBar) (d : ℕ → Fin M → ℕ)
    {α β : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1 / 2) (hβ₀ : 0 < β) (hβ₁ : β < 1)
    (θ₀ : EuclideanSpace ℝ (Fin n)) {c₀ b r : ℕ} (hrb : r < b)
    (hmatch : ∀ m : ℕ, ∀ i : Fin M, n - 1 ≤ shedEEPCount I d (c₀ + m * b + r) i) :
    let θStar := minimizerOfStrongConvex (fedCost f) hf.isLocalSmoothStronglyConvex
    (∀ t : ℕ, ((t - c₀) / b : ℕ) ≤ (shedExactMatchSet hf I d α β θ₀ t).card) ∧
      Optimization.rootConvergenceFactor (shedTrajectory hf I d α β θ₀) θStar = 0 ∧
      Optimization.ConvergesRSuperlinearlyTo (shedTrajectory hf I d α β θ₀) θStar := by
  intro θStar; have hb_pos : 0 < b := Nat.zero_le r |>.trans_lt hrb
  have hcard_nat : ∀ t : ℕ, (t - c₀) / b ≤ (shedExactMatchSet hf I d α β θ₀ t).card := fun t ↦ by
    let idx : ℕ → ℕ := fun m ↦ c₀ + m * b + r
    have hinj : Function.Injective idx := fun m₁ m₂ hm ↦
      Nat.eq_of_mul_eq_mul_right hb_pos (Nat.add_left_cancel (Nat.add_right_cancel hm))
    have hsub : (Finset.range ((t - c₀) / b)).image idx ⊆ shedExactMatchSet hf I d α β θ₀ t := by
      intro k hk; obtain ⟨m, hm_mem, rfl⟩ := Finset.mem_image.mp hk
      have h1 : m * b + r < (m + 1) * b := by rw [add_mul, one_mul]; omega
      have h2 : (m + 1) * b ≤ t - c₀ :=
        (Nat.mul_le_mul_right b (Finset.mem_range.mp hm_mem)).trans
          (Nat.div_mul_le_self (t - c₀) b)
      have : 1 ≤ (m + 1) * b := by omega
      exact mem_shedExactMatchSet_of_forall_ge hf I d α β θ₀ (by dsimp [idx]; omega) (hmatch m)
    simpa [Finset.card_image_of_injective _ hinj] using Finset.card_le_card hsub
  let h : ℕ → ℝ := fun t ↦ (((t - c₀) / b : ℕ) : ℝ) / Real.sqrt (t : ℝ)
  have hdom : ∀ᶠ t : ℕ in atTop, Real.sqrt (t : ℝ) * h t ≤
      ((shedExactMatchSet hf I d α β θ₀ t).card : ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with t ht1
    have hsqrt_pos : 0 < Real.sqrt (t : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr ht1)
    dsimp [h]; rw [mul_div_cancel₀ _ hsqrt_pos.ne']; exact_mod_cast hcard_nat t
  obtain ⟨hrcf, hsup⟩ := shed_superlinear_convergence_of_card_exactMatch hf hI d
    hα₀ hα₁ hβ₀ hβ₁ θ₀ (tendsto_div_const_sub_div_sqrt hb_pos) hdom
  exact ⟨hcard_nat, hrcf, hsup⟩
/-- For unit-increment periodic renewals with period `T ≥ n`, `shedExactMatchSet` has cardinality
at least `t / T` for every `t : ℕ`, and SHED converges R-superlinearly to `θStar`. -/
theorem shed_superlinear_of_periodic_ge_dim {M n : ℕ} [NeZero M] [NeZero n]
    {f : Fin M → EuclideanSpace ℝ (Fin n) → ℝ} {κ K L : Fin M → ℝ}
    (hf : IsFedSmoothStronglyConvex f κ K L) {T : ℕ} (hTn : n ≤ T)
    {α β : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1 / 2) (hβ₀ : 0 < β) (hβ₁ : β < 1)
    (θ₀ : EuclideanSpace ℝ (Fin n)) :
    let θStar := minimizerOfStrongConvex (fedCost f) hf.isLocalSmoothStronglyConvex
    (∀ t : ℕ, ((t / T : ℕ) : ℝ) ≤
      ((shedExactMatchSet hf (periodicRenewalSet T) (fun _ _ ↦ 1) α β θ₀ t).card : ℝ)) ∧
    Optimization.rootConvergenceFactor
      (shedTrajectory hf (periodicRenewalSet T) (fun _ _ ↦ 1) α β θ₀) θStar = 0 ∧
    Optimization.ConvergesRSuperlinearlyTo
      (shedTrajectory hf (periodicRenewalSet T) (fun _ _ ↦ 1) α β θ₀) θStar := by
  have hT_pos : 0 < T := (NeZero.pos n).trans_le hTn
  have hmatch : ∀ m : ℕ, ∀ i : Fin M,
      n - 1 ≤ shedEEPCount (periodicRenewalSet T) (fun _ _ ↦ 1) (0 + m * T + (n - 1)) i :=
      fun m i ↦ by
    rw [zero_add, shedEEPCount_periodicRenewalSet_const_one hT_pos _ i,
      Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega : n - 1 < T)]; omega
  obtain ⟨hc, hrcf, hsup⟩ := superlinear_of_arith_prog_match hf
    (hasBoundedRenewalDelay_periodicRenewalSet hT_pos) (fun _ _ ↦ 1) hα₀ hα₁ hβ₀ hβ₁ θ₀
    (c₀ := 0) (b := T) (r := n - 1) (by omega) hmatch
  exact ⟨fun t ↦ by simpa using (Nat.cast_le (α := ℝ)).mpr (hc t), hrcf, hsup⟩
private lemma fibRenewalSeq_add_mul {n : ℕ} (m : ℕ) :
    fibRenewalSeq n (n + m) = fibRenewalSeq n n + m * (n - 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← add_assoc, fibRenewalSeq_succ_eq_add_pred_of_le n (Nat.le_add_right n m), ih, add_mul,
      one_mul, add_assoc]
private lemma shedEEPCount_fibRenewalSet_block {M n : ℕ} (hn : 2 ≤ n) {j : ℕ} (hj : n ≤ j)
    {r : ℕ} (hr : r ≤ n - 2) (i : Fin M) :
    shedEEPCount (fibRenewalSet n) (fun _ _ ↦ 1) (fibRenewalSeq n j + r) i = r + 1 := by
  induction r with
  | zero =>
    rw [add_zero]
    have hj_pos : 0 < fibRenewalSeq n j := by
      simpa [fibRenewalSeq_zero] using fibRenewalSeq_strictMono hn (by omega : 0 < j)
    obtain ⟨u, hu⟩ := Nat.exists_eq_succ_of_ne_zero hj_pos.ne'
    have hmem : u + 1 ∈ fibRenewalSet n := ⟨j, by omega⟩
    rw [show fibRenewalSeq n j = u + 1 by omega, shedEEPCount_succ_of_mem (fun _ _ ↦ 1) hmem i]
  | succ r ih =>
    have hnext_eq := fibRenewalSeq_succ_eq_add_pred_of_le n hj
    have hnot_mem : fibRenewalSeq n j + r + 1 ∉ fibRenewalSet n := by
      rintro ⟨m, hm⟩; have hstrict := fibRenewalSeq_strictMono hn
      rcases lt_or_ge m (j + 1) with hlt | hge
      · have := hstrict.monotone (Nat.lt_succ_iff.mp hlt); omega
      · have := hstrict.monotone hge; omega
    rw [show fibRenewalSeq n j + (r + 1) = (fibRenewalSeq n j + r) + 1 by omega,
      shedEEPCount_succ_of_not_mem (fun _ _ ↦ 1) hnot_mem i, ih (by omega)]
/-- For `2 ≤ n` and unit-increment `Fib-SHED` (`I = fibRenewalSet n`, `d = fun _ _ ↦ 1`), once the
Fibonacci gap saturates at `n - 1`, every block contributes an exact spectral match and SHED
converges R-superlinearly to `θStar` from any initial `θ₀`. -/
theorem shed_superlinear_of_fibRenewalSet {M n : ℕ} [NeZero M] [NeZero n] (hn : 2 ≤ n)
    {f : Fin M → EuclideanSpace ℝ (Fin n) → ℝ} {κ K L : Fin M → ℝ}
    (hf : IsFedSmoothStronglyConvex f κ K L)
    {α β : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1 / 2) (hβ₀ : 0 < β) (hβ₁ : β < 1)
    (θ₀ : EuclideanSpace ℝ (Fin n)) :
    let θStar := minimizerOfStrongConvex (fedCost f) hf.isLocalSmoothStronglyConvex
    Optimization.rootConvergenceFactor
      (shedTrajectory hf (fibRenewalSet n) (fun _ _ ↦ 1) α β θ₀) θStar = 0 ∧
    Optimization.ConvergesRSuperlinearlyTo
      (shedTrajectory hf (fibRenewalSet n) (fun _ _ ↦ 1) α β θ₀) θStar := by
  have hmatch : ∀ m : ℕ, ∀ i : Fin M, n - 1 ≤
      shedEEPCount (fibRenewalSet n) (fun _ _ ↦ 1)
        (fibRenewalSeq n n + m * (n - 1) + (n - 2)) i := fun m i ↦ by
    rw [← fibRenewalSeq_add_mul, shedEEPCount_fibRenewalSet_block hn (Nat.le_add_right n m)
      le_rfl i]; omega
  obtain ⟨_, hrcf, hsup⟩ := superlinear_of_arith_prog_match hf
    (hasBoundedRenewalDelay_fibRenewalSet hn) (fun _ _ ↦ 1) hα₀ hα₁ hβ₀ hβ₁ θ₀
    (c₀ := fibRenewalSeq n n) (b := n - 1) (r := n - 2) (by omega) hmatch
  exact ⟨hrcf, hsup⟩
/-- Unconditional global and R-superlinear convergence of unit-increment `Fib-SHED` on federated
`ℓ²`-regularized empirical logistic regression (`0 < μ`, `2 ≤ n`). -/
theorem logistic_fibSHED_superlinear {M n : ℕ} [NeZero M] [NeZero n] (hn : 2 ≤ n)
    (N : Fin M → ℕ) (X : ∀ i : Fin M, Fin (N i) → EuclideanSpace ℝ (Fin n))
    (y : ∀ i : Fin M, Fin (N i) → ℝ) {μ : ℝ} (hμ : 0 < μ)
    {α β : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1 / 2) (hβ₀ : 0 < β) (hβ₁ : β < 1)
    (θ₀ : EuclideanSpace ℝ (Fin n)) :
    let hf := isFedSmoothStronglyConvex_logisticAgentCost N X y hμ
    let θStar := minimizerOfStrongConvex (fedCost (fun i ↦ logisticAgentCost (X i) (y i) μ))
      hf.isLocalSmoothStronglyConvex
    let θ := shedTrajectory hf (fibRenewalSet n) (fun _ _ ↦ 1) α β θ₀
    Tendsto θ atTop (𝓝 θStar) ∧
      Optimization.rootConvergenceFactor θ θStar = 0 ∧
      Optimization.ConvergesRSuperlinearlyTo θ θStar := by
  intro hf θStar θ
  obtain ⟨hrcf, hsup⟩ := shed_superlinear_of_fibRenewalSet hn hf hα₀ hα₁ hβ₀ hβ₁ θ₀
  exact ⟨hsup.tendsto, hrcf, hsup⟩

/-- Under the coupled `GN-SHED` schedule (`JMLR/section_5.tex:151`), the `n`-iteration renewal cap
ensures bounded renewal delay `n` and guarantees eventual unit step sizes, a global geometric error
bound `‖gnShedTrajectory ... t - θStar‖ ≤ C * a ^ t`, and R-linear convergence to `θStar` from
any initial `θ₀` and threshold parameter `b : ℝ`. -/
theorem gnShed_eventually_linear {M n : ℕ} [NeZero M] [NeZero n]
    {f : Fin M → EuclideanSpace ℝ (Fin n) → ℝ} {κ K L : Fin M → ℝ}
    (hf : IsFedSmoothStronglyConvex f κ K L) (d : ℕ → Fin M → ℕ)
    {α β : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1 / 2) (hβ₀ : 0 < β) (hβ₁ : β < 1)
    (b : ℝ) (θ₀ : EuclideanSpace ℝ (Fin n)) :
    let θStar := minimizerOfStrongConvex (fedCost f) hf.isLocalSmoothStronglyConvex
    HasBoundedRenewalDelay (gnShedRenewalSet hf d α β b θ₀) n ∧
      ∃ tBar : ℕ, ∃ C > 0, ∃ a ∈ Set.Ioo (0 : ℝ) 1,
        (∀ t ≥ tBar, shedStepSize hf (gnShedRenewalSet hf d α β b θ₀) d α β θ₀ t = 1) ∧
        (∀ t : ℕ, ‖gnShedTrajectory hf d α β b θ₀ t - θStar‖ ≤ C * a ^ t) ∧
        Optimization.ConvergesRLinearlyTo (gnShedTrajectory hf d α β b θ₀) θStar := by
  have hdelay := hasBoundedRenewalDelay_gnShedRenewalSet hf d α β b θ₀
  have hlin := shed_eventually_linear_of_boundedDelay hf hdelay d hα₀ hα₁ hβ₀ hβ₁ θ₀
  have htraj : gnShedTrajectory hf d α β b θ₀ =
      shedTrajectory hf (gnShedRenewalSet hf d α β b θ₀) d α β θ₀ :=
    funext (gnShedTrajectory_eq_shedTrajectory hf d α β b θ₀)
  refine ⟨hdelay, ?_⟩
  rw [htraj]
  exact hlin

end Papers.arxiv_2202_05800
