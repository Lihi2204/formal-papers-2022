/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weijie Lu, Manuel Pinto, Y-H Xia, "Higher
   regularity of homeomorphisms in the Hartman-Grobman theorem and a conjecture on its
   sharpness", arXiv:2201.12945, https://arxiv.org/abs/2201.12945. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2201_12945.Defs

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Counterexample to Global Lipschitz Regularity of the Forward Conjugacy `H`

Formalization of a one-dimensional autonomous hyperbolic counterexample showing that the forward
linearization homeomorphism `H` in Theorem 2.11 and Corollary 2.13 of Weijie Lu, Manuel Pinto,
and Y-H Xia, *"Higher regularity of homeomorphisms in the Hartman-Grobman theorem and a conjecture
on its sharpness"* (`arXiv:2201.12945v1`), is in general not globally Lipschitz continuous (only
Hölder continuous with exponent `α₂ / (α + K M_μ)`).

On `EuclideanSpace ℝ (Fin 1)`, consider the autonomous hyperbolic system
`x'(t) = -x(t) + f(x(t))` with `f(x) = -(1 / 8) max(-1, min(1, x))`. Every standing hypothesis
of Theorem 2.11 and Corollary 2.13 holds with `K = 1`, `α = 1`, `α₁ = 1 / 2`,
`α₂ = 1 / 2`, `r = 1 / 8`, `μ = 1 / 8`, `θ = 1 / 4 < 1`, and `θ̃ = 1 / 2 < 1`. Yet every
global topological conjugacy `(H, G)` to `y'(t) = -y(t)` satisfies `H(0, 0) = 0` and
`H(0, ξ) = (9 / 8) ξ^{8 / 9}` for all `ξ ∈ (0, 1)`, so `H(0, ·)` fails to be globally Lipschitz
continuous. All results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2201_12945.counterexampleA`, `Papers.arxiv_2201_12945.counterexampleP`,
  `Papers.arxiv_2201_12945.counterexampleF`: the 1D linear hyperbolic operator `-id`, dichotomy
  projection `id`, and globally bounded `1 / 8`-Lipschitz perturbation `-(1 / 8) clamp(x, -1, 1)`.
* `Papers.arxiv_2201_12945.counterexampleTime`,
  `Papers.arxiv_2201_12945.counterexampleTraj`: switching time `T(ξ) = (8 / 9) log(1 / ξ)` and
  explicit `C¹` global solution `x_ξ` passing through `ξ ∈ (0, 1)` at `t = 0`.
* `Papers.arxiv_2201_12945.counterexample_satisfies_hypotheses`: verification of all uniform
  exponential dichotomy, Green-kernel, and autonomous unit-integral hypotheses of Theorem 2.11
  and Corollary 2.13.
* `Papers.arxiv_2201_12945.counterexample_trajectory_sol`: verification that `counterexampleTraj`
  is differentiable everywhere on `ℝ` and solves `x' = counterexampleA x + counterexampleF x`.
* `Papers.arxiv_2201_12945.counterexample_any_conjugacy_exact_formula`: exact values `H(0, 0) = 0`
  and `H(0, ξ) = (9 / 8) ξ^{8 / 9}` (`0 < ξ < 1`) for every global topological conjugacy `(H, G)`.
* `Papers.arxiv_2201_12945.counterexample_not_lipschitz`,
  `Papers.arxiv_2201_12945.counterexample_not_local_lipschitz`: non-existence of any globally
  or locally Lipschitz forward conjugacy `H` for this system.
* `Papers.arxiv_2201_12945.not_global_holder_of_bdd_disp`: refutation of global sublinear Hölder
  regularity `‖G y - G y_bar‖ ≤ q ‖y - y_bar‖ ^ β` (`0 < β < 1`) for any bounded-displacement
  conjugacy `G` on `ℝⁿ` (`0 < n`).

## Source correspondence

* Source: `main.tex` (`arXiv:2201.12945v1`).
* Theorem 2.11, Corollaries 2.13–2.14: refutation of the global Lipschitz bound claimed for `H`
  and the global sublinear Hölder bound claimed for `G`; see `README.md#formalization-notes`.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped NNReal Topology

namespace Papers.arxiv_2201_12945

section CounterexampleDefinitions

/-- Linear hyperbolic operator `A₀ = -id` on `EuclideanSpace ℝ (Fin 1)`. -/
@[expose] def counterexampleA : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
  -ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))

/-- Stable dichotomy projection `P₀ = id` on `EuclideanSpace ℝ (Fin 1)`. -/
@[expose] def counterexampleP : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
  ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))

/-- Autonomous perturbation `f(x) = -(1 / 8) max(-1, min(1, x₀))` on
`EuclideanSpace ℝ (Fin 1)`. -/
@[expose] def counterexampleF (x : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 fun _ ↦ -(1 / 8 : ℝ) * max (-1) (min 1 (x.ofLp 0))

/-- Definitional unfolding of `counterexampleF`. -/
theorem counterexampleF_def (x : EuclideanSpace ℝ (Fin 1)) :
    counterexampleF x =
      WithLp.toLp 2 fun _ ↦ -(1 / 8 : ℝ) * max (-1) (min 1 (x.ofLp 0)) := rfl

/-- Coordinate evaluation of `counterexampleF`. -/
@[simp]
theorem counterexampleF_apply (x : EuclideanSpace ℝ (Fin 1)) (i : Fin 1) :
    (counterexampleF x).ofLp i = -(1 / 8 : ℝ) * max (-1) (min 1 (x.ofLp 0)) := rfl

/-- Saturation time `T(ξ) = (8 / 9) log (1 / ξ)` at which the trajectory through `ξ ∈ (0, 1)`
crosses `x = 1`. -/
@[expose] def counterexampleTime (ξ : ℝ) : ℝ :=
  (8 / 9 : ℝ) * Real.log (1 / ξ)

/-- Explicit global `C¹` trajectory `x_ξ : ℝ → EuclideanSpace ℝ (Fin 1)` solving
`x'(t) = counterexampleA (x(t)) + counterexampleF (x(t))` with `x_ξ(0) = ξ` for `0 < ξ < 1`. -/
@[expose] def counterexampleTraj (ξ t : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 fun _ ↦
    if -counterexampleTime ξ ≤ t then
      ξ * Real.exp (-(9 / 8 : ℝ) * t)
    else
      (9 / 8 : ℝ) * Real.exp (-(t + counterexampleTime ξ)) - 1 / 8

/-- Definitional unfolding of `counterexampleTraj`. -/
theorem counterexampleTraj_def (ξ t : ℝ) :
    counterexampleTraj ξ t =
      WithLp.toLp 2 fun _ ↦
        if -counterexampleTime ξ ≤ t then
          ξ * Real.exp (-(9 / 8 : ℝ) * t)
        else
          (9 / 8 : ℝ) * Real.exp (-(t + counterexampleTime ξ)) - 1 / 8 := rfl

/-- Coordinate evaluation of `counterexampleTraj`. -/
@[simp]
theorem counterexampleTraj_apply (ξ t : ℝ) (i : Fin 1) :
    (counterexampleTraj ξ t).ofLp i =
      if -counterexampleTime ξ ≤ t then
        ξ * Real.exp (-(9 / 8 : ℝ) * t)
      else
        (9 / 8 : ℝ) * Real.exp (-(t + counterexampleTime ξ)) - 1 / 8 := rfl

end CounterexampleDefinitions

section Helpers

private def clampOne (u : ℝ) : ℝ :=
  max (-1) (min 1 u)

private def counterexampleScalarTraj (ξ t : ℝ) : ℝ :=
  (counterexampleTraj ξ t).ofLp 0

private lemma norm_fin1_eq (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ = |x.ofLp 0| := by
  rw [EuclideanSpace.norm_eq, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    Real.norm_eq_abs, Real.sqrt_sq (abs_nonneg _)]

private lemma abs_clampOne_le_one (u : ℝ) : |clampOne u| ≤ 1 := by
  rw [abs_le]
  exact ⟨le_max_left (-1) _, max_le (by norm_num) (min_le_left 1 u)⟩

private lemma clampOne_eq_self {u : ℝ} (hu0 : -1 ≤ u) (hu1 : u ≤ 1) : clampOne u = u := by
  unfold clampOne
  rw [min_eq_right hu1, max_eq_right hu0]

private lemma clampOne_eq_one {u : ℝ} (hu : 1 ≤ u) : clampOne u = 1 := by
  unfold clampOne
  rw [min_eq_left hu, max_eq_right (by norm_num)]

private lemma abs_min_one_sub_le (u v : ℝ) : |min (1 : ℝ) u - min 1 v| ≤ |u - v| := by
  rcases le_total 1 u with hu | hu <;> rcases le_total 1 v with hv | hv
  · rw [min_eq_left hu, min_eq_left hv, sub_self, abs_zero]
    exact abs_nonneg _
  · rw [min_eq_left hu, min_eq_right hv, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    linarith
  · rw [min_eq_right hu, min_eq_left hv, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    linarith
  · rw [min_eq_right hu, min_eq_right hv]

private lemma abs_max_neg_one_sub_le (u v : ℝ) : |max (-1 : ℝ) u - max (-1) v| ≤ |u - v| := by
  rcases le_total (-1) u with hu | hu <;> rcases le_total (-1) v with hv | hv
  · rw [max_eq_right hu, max_eq_right hv]
  · rw [max_eq_right hu, max_eq_left hv, abs_of_nonneg (by linarith),
      abs_of_nonneg (by linarith)]
    linarith
  · rw [max_eq_left hu, max_eq_right hv, abs_of_nonpos (by linarith),
      abs_of_nonpos (by linarith)]
    linarith
  · rw [max_eq_left hu, max_eq_left hv, sub_self, abs_zero]
    exact abs_nonneg _

private lemma abs_clampOne_sub_le (u v : ℝ) : |clampOne u - clampOne v| ≤ |u - v| :=
  (abs_max_neg_one_sub_le _ _).trans (abs_min_one_sub_le u v)

private lemma norm_counterexampleF_le (x : EuclideanSpace ℝ (Fin 1)) :
    ‖counterexampleF x‖ ≤ 1 / 8 := by
  rw [norm_fin1_eq]
  change |-(1 / 8 : ℝ) * clampOne (x.ofLp 0)| ≤ 1 / 8
  rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]
  calc (1 / 8 : ℝ) * |clampOne (x.ofLp 0)| ≤ (1 / 8 : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left (abs_clampOne_le_one _) (by norm_num)
    _ = 1 / 8 := mul_one _

private lemma norm_counterexampleF_sub_le (x y : EuclideanSpace ℝ (Fin 1)) :
    ‖counterexampleF x - counterexampleF y‖ ≤ (1 / 8 : ℝ) * ‖x - y‖ := by
  rw [norm_fin1_eq, norm_fin1_eq]
  change |-(1 / 8 : ℝ) * clampOne (x.ofLp 0) - -(1 / 8 : ℝ) * clampOne (y.ofLp 0)| ≤
    (1 / 8 : ℝ) * |x.ofLp 0 - y.ofLp 0|
  have hfac : -(1 / 8 : ℝ) * clampOne (x.ofLp 0) - -(1 / 8 : ℝ) * clampOne (y.ofLp 0) =
      -(1 / 8 : ℝ) * (clampOne (x.ofLp 0) - clampOne (y.ofLp 0)) := by ring
  rw [hfac, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]
  exact mul_le_mul_of_nonneg_left (abs_clampOne_sub_le _ _) (by norm_num)

private lemma continuous_counterexampleF : Continuous counterexampleF := by
  refine (LipschitzWith.of_dist_le_mul (K := (1 / 8 : ℝ≥0)) fun x y ↦ ?_).continuous
  rw [dist_eq_norm, dist_eq_norm]
  push_cast
  exact norm_counterexampleF_sub_le x y

private lemma exp_smul_counterexampleA (t : ℝ) (v : EuclideanSpace ℝ (Fin 1)) :
    NormedSpace.exp (t • counterexampleA) v = Real.exp (-t) • v := by
  let x : ℝ → EuclideanSpace ℝ (Fin 1) := fun s ↦ Real.exp (-s) • v
  have hx_deriv (s : ℝ) : HasDerivAt x (counterexampleA (x s)) s := by
    have hd : HasDerivAt (fun τ : ℝ ↦ Real.exp (-τ)) (-Real.exp (-s)) s := by
      refine ((hasDerivAt_neg s).exp).congr_deriv ?_
      ring
    refine (hd.smul_const v).congr_deriv ?_
    simp [x, counterexampleA, neg_smul]
  have heq := TauCeti.eq_linearPropagator_apply (M := fun _ : ℝ ↦ counterexampleA)
    continuous_const hx_deriv t 0
  rw [TauCeti.linearPropagator_const, sub_zero] at heq
  have hx0 : x 0 = v := by simp [x]
  rw [hx0] at heq
  exact heq.symm

end Helpers

section MainResults

/-- **Verification of all Theorem 2.11 and Corollary 2.13 hypotheses**: the 1D system
`x' = counterexampleA x + counterexampleF x` admits a uniform exponential dichotomy with `K = 1`,
`α = 1`, satisfies `IsGlobalPerturbation` with `r = μ = 1 / 8` and `θ = 1 / 4 < 1`, satisfies
the Theorem 2.11 contraction condition `ℒ_{1/2}(r)(t) ≤ 1 / 2 < 1` (`α₁ = α₂ = 1 / 2`), and
satisfies the autonomous unit-integral conditions of Corollary 2.13. -/
theorem counterexample_satisfies_hypotheses :
    ODE.HasUniformExpDichotomy (fun _ ↦ counterexampleA) (fun _ ↦ counterexampleP) 1 1 ∧
    IsGlobalPerturbation (fun _ ↦ counterexampleA) (fun _ ↦ counterexampleP)
      (fun _ ↦ counterexampleF) (fun _ ↦ 1 / 8) (fun _ ↦ 1 / 8) 1 1 (1 / 4) (1 / 4) ∧
    (∀ t : ℝ, ODE.expKernelOp (1 / 2) (fun _ ↦ (1 / 8 : ℝ)) t ≤ 1 / 2) ∧
    (2 * (1 / 8 : ℝ) * 1 < 1 ∧ ‖counterexampleA‖ ≤ 1 ∧
      ∀ t : ℝ, (∫ _ in t..(t + 1), (1 / 8 : ℝ)) ≤ 1 / 8) := by
  have hD : ODE.HasUniformExpDichotomy (fun _ ↦ counterexampleA) (fun _ ↦ counterexampleP) 1 1 := by
    refine ODE.hasUniformExpDichotomy_const_of_pointwise_bounds one_pos one_pos
      IsIdempotentElem.one (Commute.one_right _) (fun t _ v ↦ ?_) (fun t _ v ↦ ?_)
    · rw [exp_smul_counterexampleA, norm_smul, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _)]
      simp [counterexampleP]
    · have hsub : v - counterexampleP v = 0 := sub_self v
      rw [hsub, map_zero, norm_zero]
      positivity
  have hG : IsGlobalPerturbation (fun _ ↦ counterexampleA) (fun _ ↦ counterexampleP)
      (fun _ ↦ counterexampleF) (fun _ ↦ 1 / 8) (fun _ ↦ 1 / 8) 1 1 (1 / 4) (1 / 4) := by
    refine ⟨continuous_const, hD, continuous_counterexampleF.comp continuous_snd,
      locallyIntegrable_const _, fun _ ↦ by norm_num, fun _ ↦ by norm_num,
      fun _ x y ↦ norm_counterexampleF_sub_le x y, fun _ x ↦ norm_counterexampleF_le x,
      fun t ↦ ODE.integrable_exp_neg_mul_abs_mul_of_bdd_unit_integral one_pos
        (locallyIntegrable_const _) (Eventually.of_forall fun _ ↦ by norm_num)
        (fun τ ↦ by rw [intervalIntegral.integral_const, smul_eq_mul]; linarith) t,
      fun t ↦ by rw [ODE.expKernelOp_const one_pos]; norm_num,
      fun t ↦ by rw [ODE.expKernelOp_const one_pos]; norm_num,
      by norm_num⟩
  have h_tilde : ∀ t : ℝ, ODE.expKernelOp (1 / 2) (fun _ ↦ (1 / 8 : ℝ)) t ≤ 1 / 2 := by
    intro t
    rw [ODE.expKernelOp_const (by norm_num)]
    norm_num
  have h_normA : ‖counterexampleA‖ ≤ 1 := by
    rw [counterexampleA, norm_neg]
    exact ContinuousLinearMap.norm_id_le
  refine ⟨hD, hG, h_tilde, by norm_num, h_normA, fun _ ↦ ?_⟩
  rw [intervalIntegral.integral_const, smul_eq_mul]
  linarith

private lemma counterexampleTime_pos {ξ : ℝ} (hξ : ξ ∈ Ioo (0 : ℝ) 1) :
    0 < counterexampleTime ξ := by
  have h1 : 1 < 1 / ξ := (one_lt_div hξ.1).mpr hξ.2
  exact mul_pos (by norm_num) (Real.log_pos h1)

private lemma exp_nine_eighths_time {ξ : ℝ} (hξ : ξ ∈ Ioo (0 : ℝ) 1) :
    Real.exp ((9 / 8 : ℝ) * counterexampleTime ξ) = 1 / ξ := by
  have harg : (9 / 8 : ℝ) * counterexampleTime ξ = Real.log (1 / ξ) := by
    unfold counterexampleTime
    ring
  rw [harg, Real.exp_log (one_div_pos.mpr hξ.1)]

private lemma exp_neg_nine_eighths_time {ξ : ℝ} (hξ : ξ ∈ Ioo (0 : ℝ) 1) :
    Real.exp (-(9 / 8 : ℝ) * counterexampleTime ξ) = ξ := by
  have hneg : -(9 / 8 : ℝ) * counterexampleTime ξ = -((9 / 8 : ℝ) * counterexampleTime ξ) := by
    ring
  rw [hneg, Real.exp_neg, exp_nine_eighths_time hξ, one_div, inv_inv]

private lemma exp_neg_time {ξ : ℝ} (hξ : ξ ∈ Ioo (0 : ℝ) 1) :
    Real.exp (-counterexampleTime ξ) = ξ ^ (8 / 9 : ℝ) := by
  have harg : -counterexampleTime ξ = Real.log ξ * (8 / 9 : ℝ) := by
    unfold counterexampleTime
    rw [one_div, Real.log_inv]
    ring
  rw [harg, ← Real.rpow_def_of_pos hξ.1]

private lemma scalarTraj_hasDerivAt {ξ : ℝ} (hξ : ξ ∈ Ioo (0 : ℝ) 1) (t : ℝ) :
    HasDerivAt (counterexampleScalarTraj ξ)
      (-counterexampleScalarTraj ξ t -
        (1 / 8 : ℝ) * clampOne (counterexampleScalarTraj ξ t)) t := by
  set T := counterexampleTime ξ
  let g₁ : ℝ → ℝ := fun s ↦ (9 / 8 : ℝ) * Real.exp (-(s + T)) - 1 / 8
  let g₂ : ℝ → ℝ := fun s ↦ ξ * Real.exp (-(9 / 8 : ℝ) * s)
  have hg₁_deriv (s : ℝ) : HasDerivAt g₁ (-(9 / 8 : ℝ) * Real.exp (-(s + T))) s := by
    have h1 : HasDerivAt (fun τ : ℝ ↦ -(τ + T)) (-1) s := ((hasDerivAt_id s).add_const T).neg
    have h2 : HasDerivAt (fun τ : ℝ ↦ Real.exp (-(τ + T))) (Real.exp (-(s + T)) * -1) s :=
      Real.hasDerivAt_exp _ |>.comp s h1
    refine ((h2.const_mul (9 / 8 : ℝ)).sub_const (1 / 8 : ℝ)).congr_deriv ?_
    ring
  have hg₂_deriv (s : ℝ) : HasDerivAt g₂ (-(9 / 8 : ℝ) * g₂ s) s := by
    have h1 : HasDerivAt (fun τ : ℝ ↦ -(9 / 8 : ℝ) * τ) (-(9 / 8 : ℝ)) s :=
      ((hasDerivAt_id s).const_mul (-(9 / 8 : ℝ))).congr_deriv (mul_one _)
    have h2 : HasDerivAt (fun τ : ℝ ↦ Real.exp (-(9 / 8 : ℝ) * τ))
        (Real.exp (-(9 / 8 : ℝ) * s) * -(9 / 8 : ℝ)) s :=
      Real.hasDerivAt_exp _ |>.comp s h1
    refine (h2.const_mul ξ).congr_deriv ?_
    dsimp only [g₂]
    ring
  have hg₁_ge_one {s : ℝ} (hs : s ≤ -T) : 1 ≤ g₁ s := by
    have hexp : 1 ≤ Real.exp (-(s + T)) := Real.one_le_exp (by linarith)
    dsimp only [g₁]
    linarith
  have hg₂_bounds {s : ℝ} (hs : -T ≤ s) : -1 ≤ g₂ s ∧ g₂ s ≤ 1 := by
    have hexp_pos : 0 < Real.exp (-(9 / 8 : ℝ) * s) := Real.exp_pos _
    have hexp_le : Real.exp (-(9 / 8 : ℝ) * s) ≤ 1 / ξ := by
      rw [← exp_nine_eighths_time hξ]
      exact Real.exp_le_exp.mpr (by nlinarith)
    dsimp only [g₂]
    constructor
    · have : 0 ≤ ξ * Real.exp (-(9 / 8 : ℝ) * s) := mul_nonneg hξ.1.le hexp_pos.le
      linarith
    · calc ξ * Real.exp (-(9 / 8 : ℝ) * s) ≤ ξ * (1 / ξ) :=
            mul_le_mul_of_nonneg_left hexp_le hξ.1.le
        _ = 1 := mul_one_div_cancel hξ.1.ne'
  rcases lt_trichotomy t (-T) with hlt | heq | hgt
  · have hev : counterexampleScalarTraj ξ =ᶠ[𝓝 t] g₁ := by
      filter_upwards [Iio_mem_nhds hlt] with s (hs : s < -T)
      simp only [counterexampleScalarTraj, counterexampleTraj_apply, T, not_le.mpr hs,
        ↓reduceIte, g₁]
    have hval : counterexampleScalarTraj ξ t = g₁ t := hev.self_of_nhds
    refine ((hg₁_deriv t).congr_of_eventuallyEq hev).congr_deriv ?_
    rw [hval, clampOne_eq_one (hg₁_ge_one hlt.le)]
    dsimp only [g₁]
    ring
  · subst heq
    have hleft_eq : EqOn (counterexampleScalarTraj ξ) g₁ (Iic (-T)) := by
      intro s (hs : s ≤ -T)
      rcases lt_or_eq_of_le hs with hlt | rfl
      · simp only [counterexampleScalarTraj, counterexampleTraj_apply, T, not_le.mpr hlt,
          ↓reduceIte, g₁]
      · simp only [counterexampleScalarTraj, counterexampleTraj_apply, T, le_refl, ↓reduceIte, g₁,
          neg_add_cancel]
        have hneg : -(9 / 8 : ℝ) * -T = (9 / 8 : ℝ) * T := by ring
        rw [hneg, exp_nine_eighths_time hξ, mul_one_div_cancel hξ.1.ne']
        norm_num
    have hright_eq : EqOn (counterexampleScalarTraj ξ) g₂ (Ici (-T)) := by
      intro s (hs : -T ≤ s)
      simp only [counterexampleScalarTraj, counterexampleTraj_apply, T, hs, ↓reduceIte, g₂]
    have hleft : HasDerivWithinAt (counterexampleScalarTraj ξ) (-(9 / 8 : ℝ)) (Iic (-T)) (-T) := by
      refine (hg₁_deriv (-T)).hasDerivWithinAt.congr hleft_eq (hleft_eq le_rfl) |>.congr_deriv ?_
      simp
    have hright :
        HasDerivWithinAt (counterexampleScalarTraj ξ) (-(9 / 8 : ℝ)) (Ici (-T)) (-T) := by
      refine (hg₂_deriv (-T)).hasDerivWithinAt.congr hright_eq (hright_eq le_rfl)
        |>.congr_deriv ?_
      dsimp only [g₂]
      have hneg : -(9 / 8 : ℝ) * -T = (9 / 8 : ℝ) * T := by ring
      rw [hneg, exp_nine_eighths_time hξ, mul_one_div_cancel hξ.1.ne']
      ring
    have hunion : HasDerivAt (counterexampleScalarTraj ξ) (-(9 / 8 : ℝ)) (-T) := by
      rw [← hasDerivWithinAt_univ, ← Set.Iic_union_Ici (a := -T)]
      exact hleft.union hright
    have hval : counterexampleScalarTraj ξ (-T) = 1 := by
      rw [hright_eq le_rfl]
      dsimp only [g₂]
      have hneg : -(9 / 8 : ℝ) * -T = (9 / 8 : ℝ) * T := by ring
      rw [hneg, exp_nine_eighths_time hξ, mul_one_div_cancel hξ.1.ne']
    refine hunion.congr_deriv ?_
    rw [hval, clampOne_eq_one le_rfl]
    ring
  · have hev : counterexampleScalarTraj ξ =ᶠ[𝓝 t] g₂ := by
      filter_upwards [Ioi_mem_nhds hgt] with s (hs : -T < s)
      simp only [counterexampleScalarTraj, counterexampleTraj_apply, T, hs.le, ↓reduceIte, g₂]
    have hval : counterexampleScalarTraj ξ t = g₂ t := hev.self_of_nhds
    refine ((hg₂_deriv t).congr_of_eventuallyEq hev).congr_deriv ?_
    have hb := hg₂_bounds hgt.le
    rw [hval, clampOne_eq_self hb.1 hb.2]
    ring

/-- **Global `C¹` trajectory of the counterexample system**: for every `ξ ∈ (0, 1)`,
`counterexampleTraj ξ` is differentiable everywhere on `ℝ`, satisfies
`counterexampleTraj ξ 0 = ξ`, and solves
`x'(t) = counterexampleA (x(t)) + counterexampleF (x(t))` for all `t ∈ ℝ`. -/
theorem counterexample_trajectory_sol {ξ : ℝ} (hξ : ξ ∈ Ioo (0 : ℝ) 1) :
    counterexampleTraj ξ 0 = (WithLp.toLp 2 fun _ ↦ ξ) ∧
    ∀ t : ℝ, HasDerivAt (counterexampleTraj ξ)
      (counterexampleA (counterexampleTraj ξ t) + counterexampleF (counterexampleTraj ξ t)) t := by
  refine ⟨?_, fun t ↦ ?_⟩
  · ext i
    fin_cases i
    have hT : -counterexampleTime ξ ≤ 0 := by linarith [counterexampleTime_pos hξ]
    simp [hT]
  · let e₁ : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
      { toLinearMap :=
          { toFun := fun c ↦ WithLp.toLp 2 fun _ ↦ c
            map_add' := fun a b ↦ by ext i; fin_cases i; rfl
            map_smul' := fun r a ↦ by ext i; fin_cases i; rfl }
        cont := by
          refine (LipschitzWith.of_dist_le_mul (K := 1) fun a b ↦ ?_).continuous
          rw [dist_eq_norm, norm_fin1_eq, NNReal.coe_one, one_mul, Real.dist_eq]
          exact le_rfl }
    have hcomp : counterexampleTraj ξ = fun s ↦ e₁ (counterexampleScalarTraj ξ s) := by
      ext s i
      fin_cases i
      rfl
    rw [hcomp]
    refine (e₁.hasFDerivAt.comp_hasDerivAt t (scalarTraj_hasDerivAt hξ t)).congr_deriv ?_
    ext i
    fin_cases i
    simp [e₁, counterexampleA, counterexampleScalarTraj, clampOne]
    ring

private lemma linear_sol_ofLp_zero {y : ℝ → EuclideanSpace ℝ (Fin 1)}
    (hy : ∀ t : ℝ, HasDerivAt y (counterexampleA (y t)) t) (t : ℝ) :
    (y t).ofLp 0 = (y 0).ofLp 0 * Real.exp (-t) := by
  let z : ℝ → EuclideanSpace ℝ (Fin 1) := fun s ↦ Real.exp s • y s
  have hz_deriv (s : ℝ) : HasDerivAt z 0 s := by
    refine ((Real.hasDerivAt_exp s).smul (hy s)).congr_deriv ?_
    simp [counterexampleA, smul_neg]
  have hz_const : z t = z 0 :=
    is_const_of_deriv_eq_zero (fun s ↦ (hz_deriv s).differentiableAt)
      (fun s ↦ (hz_deriv s).deriv) t 0
  have hcoord : Real.exp t * (y t).ofLp 0 = (y 0).ofLp 0 := by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) hz_const
    simpa [z] using h0
  calc (y t).ofLp 0 = (Real.exp t)⁻¹ * (Real.exp t * (y t).ofLp 0) := by
        rw [inv_mul_cancel_left₀ (Real.exp_ne_zero t)]
    _ = (Real.exp t)⁻¹ * (y 0).ofLp 0 := by rw [hcoord]
    _ = (y 0).ofLp 0 * Real.exp (-t) := by rw [Real.exp_neg, mul_comm]

/-- **Exact formula for every global topological conjugacy**: for any global nonautonomous
topological conjugacy `(H, G)` between `x' = counterexampleA x + counterexampleF x` and
`y' = counterexampleA y`, the time-`0` slice satisfies `H(0, 0) = 0` and
`H(0, ξ) = (9 / 8) ξ^{8 / 9}` for every `ξ ∈ (0, 1)`. -/
theorem counterexample_any_conjugacy_exact_formula
    {H G : ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)}
    (hConj : isTopConjugate (fun _ x ↦ counterexampleA x + counterexampleF x)
      (fun _ y ↦ counterexampleA y) H G) :
    (H 0 0).ofLp 0 = 0 ∧
    ∀ ξ ∈ Ioo (0 : ℝ) 1,
      (H 0 (WithLp.toLp 2 fun _ ↦ ξ)).ofLp 0 = (9 / 8 : ℝ) * ξ ^ (8 / 9 : ℝ) := by
  obtain ⟨_, ⟨C_H, _, hH_bdd, _⟩, _, _⟩ := isTopConjugate_iff.mp hConj
  have hH0_zero : (H 0 0).ofLp 0 = 0 := by
    have hx₀ : ∀ t : ℝ, HasDerivAt (fun _ : ℝ ↦ (0 : EuclideanSpace ℝ (Fin 1)))
        (counterexampleA 0 + counterexampleF 0) t := by
      intro t
      have hzero : counterexampleA 0 + counterexampleF 0 = 0 := by
        ext i
        fin_cases i
        simp [counterexampleA]
      rw [hzero]
      exact hasDerivAt_const t 0
    have hy₀ :=
      ODE.IsNonautonomousTopologicalConjugacy.map_global_sol_forward
        (isTopConjugate_iff.mp hConj) hx₀
    have hev (t : ℝ) : (H t 0).ofLp 0 = (H 0 0).ofLp 0 * Real.exp (-t) :=
      linear_sol_ofLp_zero hy₀ t
    have hbdd (t : ℝ) : |(H 0 0).ofLp 0| * Real.exp (-t) ≤ C_H := by
      calc |(H 0 0).ofLp 0| * Real.exp (-t)
          = |(H 0 0).ofLp 0 * Real.exp (-t)| := by
            rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        _ = |(H t 0).ofLp 0| := by rw [hev t]
        _ = ‖H t 0 - 0‖ := by rw [sub_zero, norm_fin1_eq]
        _ ≤ C_H := hH_bdd t 0
    by_contra hne
    have hpos : 0 < |(H 0 0).ofLp 0| := abs_pos.mpr hne
    have hCH_nn : 0 ≤ C_H := (norm_nonneg (H 0 0 - 0)).trans (hH_bdd 0 0)
    let r : ℝ := (C_H + 1) / |(H 0 0).ofLp 0|
    have hr_pos : 0 < r := div_pos (by linarith) hpos
    have hcontra := hbdd (-Real.log r)
    rw [neg_neg, Real.exp_log hr_pos] at hcontra
    dsimp only [r] at hcontra
    rw [mul_div_cancel₀ _ hpos.ne'] at hcontra
    linarith
  refine ⟨hH0_zero, fun ξ hξ ↦ ?_⟩
  obtain ⟨hx_init, hx_sol⟩ := counterexample_trajectory_sol hξ
  have hy :=
    ODE.IsNonautonomousTopologicalConjugacy.map_global_sol_forward
      (isTopConjugate_iff.mp hConj) hx_sol
  have hev (t : ℝ) :
      (H t (counterexampleTraj ξ t)).ofLp 0 =
        (H 0 (counterexampleTraj ξ 0)).ofLp 0 * Real.exp (-t) :=
    linear_sol_ofLp_zero hy t
  set c : ℝ := (H 0 (counterexampleTraj ξ 0)).ofLp 0
  set T : ℝ := counterexampleTime ξ
  have hdiff_bdd (τ : ℝ) (hτ : 0 ≤ τ) :
      |(c * Real.exp T - 9 / 8) * Real.exp τ + 1 / 8| ≤ C_H := by
    let t : ℝ := -T - τ
    have ht_le : t ≤ -T := by linarith
    have hx_val : (counterexampleTraj ξ t).ofLp 0 = (9 / 8 : ℝ) * Real.exp τ - 1 / 8 := by
      rcases lt_or_eq_of_le ht_le with hlt | heq
      · simp only [counterexampleTraj_apply, T, not_le.mpr hlt, ↓reduceIte]
        have harg : -(t + T) = τ := by dsimp only [t]; ring
        rw [harg]
      · have hτ0 : τ = 0 := by linarith
        rw [heq]
        simp only [counterexampleTraj_apply, T, le_refl, ↓reduceIte, hτ0, Real.exp_zero]
        have hneg : -(9 / 8 : ℝ) * -T = (9 / 8 : ℝ) * T := by ring
        rw [hneg, exp_nine_eighths_time hξ, mul_one_div_cancel hξ.1.ne']
        norm_num
    have hH_val : (H t (counterexampleTraj ξ t)).ofLp 0 = c * Real.exp T * Real.exp τ := by
      rw [hev t]
      have harg : -t = T + τ := by dsimp only [t]; ring
      rw [harg, Real.exp_add, mul_assoc]
    have hsub : (H t (counterexampleTraj ξ t)).ofLp 0 - (counterexampleTraj ξ t).ofLp 0 =
        (c * Real.exp T - 9 / 8) * Real.exp τ + 1 / 8 := by
      rw [hH_val, hx_val]
      ring
    calc |(c * Real.exp T - 9 / 8) * Real.exp τ + 1 / 8|
        = |(H t (counterexampleTraj ξ t) - counterexampleTraj ξ t).ofLp 0| := by
          rw [← hsub]; rfl
      _ = ‖H t (counterexampleTraj ξ t) - counterexampleTraj ξ t‖ := (norm_fin1_eq _).symm
      _ ≤ C_H := hH_bdd t (counterexampleTraj ξ t)
  have hcT : c * Real.exp T = 9 / 8 := by
    by_contra hne
    set δ : ℝ := c * Real.exp T - 9 / 8
    have hδ_pos : 0 < |δ| := abs_pos.mpr (sub_ne_zero.mpr hne)
    have hCH_nn : 0 ≤ C_H := (norm_nonneg (H 0 0 - 0)).trans (hH_bdd 0 0)
    let M : ℝ := (C_H + 1) / |δ|
    have hM_pos : 0 < M := div_pos (by linarith) hδ_pos
    let τ : ℝ := max 0 (Real.log M)
    have hτ_nn : 0 ≤ τ := le_max_left 0 _
    have hexp_ge : M ≤ Real.exp τ := by
      calc M = Real.exp (Real.log M) := (Real.exp_log hM_pos).symm
        _ ≤ Real.exp τ := Real.exp_le_exp.mpr (le_max_right 0 _)
    have htri : |δ| * Real.exp τ - 1 / 8 ≤ |δ * Real.exp τ + 1 / 8| := by
      have h1 : |δ * Real.exp τ| - |(1 / 8 : ℝ)| ≤ |δ * Real.exp τ + 1 / 8| :=
        abs_sub_abs_le_abs_sub (δ * Real.exp τ) (-(1 / 8 : ℝ)) |> fun h ↦ by
          simpa only [sub_neg_eq_add, abs_neg] using h
      rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)] at h1
      exact h1
    have hprod : C_H + 1 ≤ |δ| * Real.exp τ := by
      calc C_H + 1 = |δ| * M := by dsimp only [M]; rw [mul_div_cancel₀ _ hδ_pos.ne']
        _ ≤ |δ| * Real.exp τ := mul_le_mul_of_nonneg_left hexp_ge hδ_pos.le
    have hcontra := hdiff_bdd τ hτ_nn
    linarith
  have hc : c = (9 / 8 : ℝ) * ξ ^ (8 / 9 : ℝ) := by
    calc c = (c * Real.exp T) * Real.exp (-T) := by
          rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      _ = (9 / 8 : ℝ) * ξ ^ (8 / 9 : ℝ) := by rw [hcT, exp_neg_time hξ]
  rw [← hx_init]
  exact hc

/-- **Refutation of global Lipschitz regularity for `H`**: no global nonautonomous topological
conjugacy `(H, G)` between `x' = counterexampleA x + counterexampleF x` and
`y' = counterexampleA y` has a globally Lipschitz time-`0` map `H 0`. -/
theorem counterexample_not_lipschitz :
    ∀ H G, isTopConjugate (fun _ x ↦ counterexampleA x + counterexampleF x)
      (fun _ y ↦ counterexampleA y) H G →
      ∀ L : ℝ≥0, ¬ LipschitzWith L (H 0) := by
  intro H G hConj L hLip
  obtain ⟨hH0, hH_formula⟩ := counterexample_any_conjugacy_exact_formula hConj
  have hH0_vec : H 0 0 = 0 := by
    ext i
    fin_cases i
    exact hH0
  let M : ℝ := max 2 ((L : ℝ) + 1)
  have hM_ge2 : 2 ≤ M := le_max_left 2 _
  have hL_lt_M : (L : ℝ) < M := lt_of_lt_of_le (lt_add_one _) (le_max_right 2 _)
  have hM_pos : 0 < M := by linarith
  let ξ : ℝ := (1 / M) ^ (9 : ℕ)
  have hξ_pos : 0 < ξ := pow_pos (one_div_pos.mpr hM_pos) 9
  have hξ_lt1 : ξ < 1 := pow_lt_one₀ (one_div_nonneg.mpr hM_pos.le)
    ((div_lt_one hM_pos).mpr (by linarith)) (by norm_num)
  have hξ_mem : ξ ∈ Ioo (0 : ℝ) 1 := ⟨hξ_pos, hξ_lt1⟩
  let x_ξ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ ξ
  have hlip_ξ := hLip.norm_sub_le x_ξ 0
  rw [hH0_vec, sub_zero, sub_zero, norm_fin1_eq, norm_fin1_eq, hH_formula ξ hξ_mem] at hlip_ξ
  have hrpow_ξ : ξ ^ (8 / 9 : ℝ) = (1 / M) ^ (8 : ℕ) := by
    dsimp only [ξ]
    rw [← Real.rpow_natCast (1 / M) 9, ← Real.rpow_mul (one_div_nonneg.mpr hM_pos.le)]
    norm_num
  have h_lhs : |(9 / 8 : ℝ) * ξ ^ (8 / 9 : ℝ)| = (9 / 8 : ℝ) * (1 / M) ^ (8 : ℕ) := by
    rw [hrpow_ξ, abs_of_pos (mul_pos (by norm_num) (pow_pos (one_div_pos.mpr hM_pos) 8))]
  have h_rhs : (L : ℝ) * |x_ξ.ofLp 0| = ((L : ℝ) / M) * (1 / M) ^ (8 : ℕ) := by
    have hx0 : |x_ξ.ofLp 0| = (1 / M) ^ (9 : ℕ) := abs_of_pos hξ_pos
    rw [hx0, pow_succ']
    ring
  rw [h_lhs, h_rhs] at hlip_ξ
  have hpow8_pos : 0 < (1 / M) ^ (8 : ℕ) := pow_pos (one_div_pos.mpr hM_pos) 8
  have hLM_lt1 : (L : ℝ) / M < 1 := (div_lt_one hM_pos).mpr hL_lt_M
  nlinarith

/-- **Refutation of local Lipschitz regularity for `H` near `0`**: on every closed ball
`Metric.closedBall 0 δ` (`0 < δ`), no global topological conjugacy `(H, G)` between
`x' = counterexampleA x + counterexampleF x` and `y' = counterexampleA y` is Lipschitz on
`Metric.closedBall 0 δ` at time `0`. -/
theorem counterexample_not_local_lipschitz :
    ∀ H G, isTopConjugate (fun _ x ↦ counterexampleA x + counterexampleF x)
      (fun _ y ↦ counterexampleA y) H G →
      ∀ δ : ℝ, 0 < δ → ∀ L : ℝ≥0, ¬ LipschitzOnWith L (H 0) (Metric.closedBall 0 δ) := by
  intro H G hConj δ hδ L hLip
  obtain ⟨hH0, hH_formula⟩ := counterexample_any_conjugacy_exact_formula hConj
  have hH0_vec : H 0 0 = 0 := by
    ext i; fin_cases i; exact hH0
  let M : ℝ := max 2 (max (1 / δ + 1) ((L : ℝ) + 1))
  have hM_ge2 : 2 ≤ M := le_max_left 2 _
  have hM_gt_invδ : 1 / δ < M :=
    lt_of_lt_of_le (lt_add_one _) ((le_max_left _ _).trans (le_max_right 2 _))
  have hL_lt_M : (L : ℝ) < M :=
    lt_of_lt_of_le (lt_add_one _) ((le_max_right _ _).trans (le_max_right 2 _))
  have hM_pos : 0 < M := by linarith
  let ξ : ℝ := (1 / M) ^ (9 : ℕ)
  have hξ_pos : 0 < ξ := pow_pos (one_div_pos.mpr hM_pos) 9
  have h1M_lt1 : 1 / M < 1 := (div_lt_one hM_pos).mpr (by linarith)
  have hξ_lt1 : ξ < 1 := pow_lt_one₀ (one_div_nonneg.mpr hM_pos.le) h1M_lt1 (by norm_num)
  have hξ_le_δ : ξ ≤ δ := by
    have h1M_le_δ : 1 / M ≤ δ := (div_lt_iff₀ hM_pos).mpr
      ((div_lt_iff₀ hδ).mp hM_gt_invδ |>.trans_eq (mul_comm _ _)) |>.le
    exact (pow_le_of_le_one (one_div_nonneg.mpr hM_pos.le) h1M_lt1.le
      (by norm_num : (9 : ℕ) ≠ 0)).trans h1M_le_δ
  let x_ξ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ ξ
  have hx_mem : x_ξ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) δ := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_fin1_eq]
    simpa only [x_ξ, abs_of_pos hξ_pos] using hξ_le_δ
  have hlip_ξ := hLip.norm_sub_le hx_mem (Metric.mem_closedBall_self hδ.le)
  rw [hH0_vec, sub_zero, sub_zero, norm_fin1_eq, norm_fin1_eq,
    hH_formula ξ ⟨hξ_pos, hξ_lt1⟩] at hlip_ξ
  have hrpow_ξ : ξ ^ (8 / 9 : ℝ) = (1 / M) ^ (8 : ℕ) := by
    dsimp only [ξ]
    rw [← Real.rpow_natCast (1 / M) 9, ← Real.rpow_mul (one_div_nonneg.mpr hM_pos.le)]
    norm_num
  have h_lhs : |(9 / 8 : ℝ) * ξ ^ (8 / 9 : ℝ)| = (9 / 8 : ℝ) * (1 / M) ^ (8 : ℕ) := by
    rw [hrpow_ξ, abs_of_pos (mul_pos (by norm_num) (pow_pos (one_div_pos.mpr hM_pos) 8))]
  have h_rhs : (L : ℝ) * |x_ξ.ofLp 0| = ((L : ℝ) / M) * (1 / M) ^ (8 : ℕ) := by
    have hx0 : |x_ξ.ofLp 0| = (1 / M) ^ (9 : ℕ) := abs_of_pos hξ_pos
    rw [hx0, pow_succ']; ring
  rw [h_lhs, h_rhs] at hlip_ξ
  have hpow8_pos : 0 < (1 / M) ^ (8 : ℕ) := pow_pos (one_div_pos.mpr hM_pos) 8
  have hLM_lt1 : (L : ℝ) / M < 1 := (div_lt_one hM_pos).mpr hL_lt_M
  nlinarith

/-- **Refutation of global sublinear Hölder regularity for `G`**: no map
`G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)` (`0 < n`) with globally bounded
displacement `‖G y - y‖ ≤ C` satisfies a global Hölder bound
`‖G y - G y_bar‖ ≤ q * ‖y - y_bar‖ ^ β` with `0 < β < 1` (showing why `main.tex:379, 414`
must be weakened outside unit pairs `‖y - y_bar‖ ≤ 1`). -/
theorem not_global_holder_of_bdd_disp {n : ℕ} (hn : 0 < n)
    {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {C q β : ℝ}
    (hC : ∀ y : EuclideanSpace ℝ (Fin n), ‖G y - y‖ ≤ C)
    (hβ0 : 0 < β) (hβ1 : β < 1) :
    ¬ ∀ y y_bar : EuclideanSpace ℝ (Fin n), ‖G y - G y_bar‖ ≤ q * ‖y - y_bar‖ ^ β := by
  intro hHol
  let v₀ : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 (fun i : Fin n ↦ if i = ⟨0, hn⟩ then (1 : ℝ) else 0)
  have hv₀ : ‖v₀‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    have hsum : (∑ i : Fin n, ‖(if i = ⟨0, hn⟩ then (1 : ℝ) else 0)‖ ^ 2) = 1 := by
      simp [Finset.sum_ite_eq']
    change Real.sqrt (∑ i : Fin n, ‖(if i = ⟨0, hn⟩ then (1 : ℝ) else 0)‖ ^ 2) = 1
    rw [hsum, Real.sqrt_one]
  let A₀ : ℝ := max q 0 + 2 * max C 0 + 1
  have hA₀_pos : 0 < A₀ := by dsimp only [A₀]; positivity
  let R : ℝ := Real.exp (max (Real.log A₀ / (1 - β)) 0)
  have hR_ge1 : 1 ≤ R := Real.one_le_exp (le_max_right _ _)
  have hR_pos : 0 < R := Real.exp_pos _
  have h1mβ_pos : 0 < 1 - β := sub_pos.mpr hβ1
  have hR_pow : A₀ ≤ R ^ (1 - β) := by
    have hexp_ge : Real.log A₀ ≤ max (Real.log A₀ / (1 - β)) 0 * (1 - β) := by
      have := mul_le_mul_of_nonneg_right (le_max_left (Real.log A₀ / (1 - β)) 0) h1mβ_pos.le
      rwa [div_mul_cancel₀ _ h1mβ_pos.ne'] at this
    calc A₀ = Real.exp (Real.log A₀) := (Real.exp_log hA₀_pos).symm
      _ ≤ Real.exp (max (Real.log A₀ / (1 - β)) 0 * (1 - β)) := Real.exp_le_exp.mpr hexp_ge
      _ = R ^ (1 - β) := by rw [Real.rpow_def_of_pos hR_pos, Real.log_exp]
  let y : EuclideanSpace ℝ (Fin n) := R • v₀
  have hy_norm : ‖y‖ = R := by
    rw [norm_smul, hv₀, mul_one, Real.norm_of_nonneg hR_pos.le]
  have hhol_y : ‖G y - G 0‖ ≤ q * R ^ β := by
    simpa only [sub_zero, hy_norm] using hHol y 0
  have hdisp_y : ‖G y - y‖ ≤ C := hC y
  have hdisp_0 : ‖G 0 - 0‖ ≤ C := hC 0
  have htri : R - 2 * C ≤ ‖G y - G 0‖ := by
    have hnorm : ‖(y - G y) + (G y - G 0) + (G 0 - 0)‖ ≤
        ‖y - G y‖ + ‖G y - G 0‖ + ‖G 0 - 0‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    have hid : (y - G y) + (G y - G 0) + (G 0 - 0) = y := by abel
    rw [hid, hy_norm, norm_sub_rev y (G y)] at hnorm
    linarith
  have hR_beta_ge1 : 1 ≤ R ^ β := Real.one_le_rpow hR_ge1 hβ0.le
  have hR_split : R ^ β * R ^ (1 - β) = R := by
    rw [← Real.rpow_add hR_pos, add_sub_cancel, Real.rpow_one]
  have hpow_ge : max q 0 * R ^ β + (2 * max C 0 + 1) ≤ R := by
    have h1 := mul_le_mul_of_nonneg_left hR_pow (Real.rpow_nonneg hR_pos.le β)
    rw [hR_split] at h1
    have h2 : R ^ β * (2 * max C 0 + 1) ≥ 1 * (2 * max C 0 + 1) :=
      mul_le_mul_of_nonneg_right hR_beta_ge1 (by positivity)
    nlinarith
  have hq_le : q * R ^ β ≤ max q 0 * R ^ β :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hR_pos.le β)
  have hC_le : C ≤ max C 0 := le_max_left _ _
  linarith

end MainResults

end Papers.arxiv_2201_12945
