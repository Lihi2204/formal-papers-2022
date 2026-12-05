module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huan He, Shifan Zhao, Ziyuan Tang, Joyce C
   Ho, Yousef Saad, Yuanzhe Xi, "An Efficient Nonlinear Acceleration method that Exploits
   Symmetry of the Hessian", arXiv:2210.12573 (v1), https://arxiv.org/abs/2210.12573. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2210_12573.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Superlinear and Quadratic Convergence of Inexact-Newton `nlTGCR` (`arXiv:2210.12573v1`)

Formalization of the superlinear and quadratic convergence theory in Section 3.2.2 and Appendix B.3
of `arXiv:2210.12573v1` under standard Lean axioms, including the Goldstein–Armijo step-norm lower
bound, eventual acceptance of unit steps (`β_n = 1`) under both Goldstein–Armijo inequalities,
local superlinear and quadratic convergence rates (deriving `F xStar = 0` as a conclusion from
residual checks rather than assuming it a priori), the combined global-to-local superlinear and
quadratic convergence theorem on `EuclideanSpace ℝ I`, and the `Fin 2` radial-rotation
counterexample demonstrating that Lipschitz smoothness of `∇²φ` without local Lipschitzness of the
Jacobian `DF` permits order-`3 / 2` subquadratic convergence.

## Main declarations

- `Papers.«arxiv-2210.12573».goldstein_step_norm_lower_bound`
- `Papers.«arxiv-2210.12573».eventually_goldstein_armijo_unit_step`
- `Papers.«arxiv-2210.12573».inexact_newton_superlinear_convergence`
- `Papers.«arxiv-2210.12573».inexact_newton_quadratic_convergence`
- `Papers.«arxiv-2210.12573».inexact_newton_quadratic_convergence_of_sq`
- `Papers.«arxiv-2210.12573».inexact_newton_global_superlinear_and_quadratic`
- `Papers.«arxiv-2210.12573».exact_newton_non_lipschitz_jacobian_subquadratic_counterexample`

## Source correspondence

- `method.tex` §3.2.2 (`\label{thm:super}`):
  `inexact_newton_global_superlinear_and_quadratic`, `inexact_newton_superlinear_convergence`,
  `inexact_newton_quadratic_convergence`, `inexact_newton_quadratic_convergence_of_sq`,
  `exact_newton_non_lipschitz_jacobian_subquadratic_counterexample`.
- `supplement.tex` Appendix B.3 (`\label{back-track-line-search}`,
  `\label{back-track-line-search-1}`, lines 660–828):
  `goldstein_step_norm_lower_bound`, `eventually_goldstein_armijo_unit_step`,
  `inexact_newton_superlinear_convergence`, `inexact_newton_quadratic_convergence`,
  `inexact_newton_quadratic_convergence_of_sq`.

## Formalization notes

- `exact_newton_non_lipschitz_jacobian_subquadratic_counterexample` shows that in `method.tex`
  `\label{thm:super}` and `supplement.tex` lines 660–669 (`arXiv:2210.12573v1`), requiring
  Lipschitz `∇²φ` without local Lipschitzness of the Jacobian `DF` allows exact Newton iterates
  (`η_n = 0`) satisfying Goldstein–Armijo to converge only with order `3 / 2`, not quadratically.
-/

@[expose] public section

namespace Papers.arxiv_2210_12573

open Filter Metric Set Topology Asymptotics
open scoped InnerProductSpace Matrix NNReal RealInnerProductSpace

/-! ### 1. Goldstein–Armijo Step Bounds and Eventual Unit-Step Acceptance -/

section GoldsteinArmijo

variable {I : Type*} [Fintype I]

private lemma inner_fderiv_le_of_residualCheck_aux {E Fsp : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup Fsp] [InnerProductSpace ℝ Fsp]
    {F : E → Fsp} {J : E →ₗ[ℝ] Fsp} {η_n η : ℝ} {x p : E}
    (hres : SatisfiesResidualCheck F J η_n x p) (hη : η_n ≤ η) :
    ⟪F x, J p⟫_ℝ ≤ -2 * (1 - η) * meritPhi F x := by
  have hr := hres.trans (mul_le_mul_of_nonneg_right hη (norm_nonneg (F x)))
  have hsplit : J p = (J p + F x) - F x := by abel
  have hcs : ⟪F x, J p + F x⟫_ℝ ≤ η * ‖F x‖ ^ 2 :=
    ((real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hr (norm_nonneg (F x)))).trans_eq
      (by ring)
  rw [hsplit, inner_sub_right, real_inner_self_eq_norm_sq, meritPhi_def]; linarith

/-- Goldstein–Armijo step-norm lower bound: for an `L`-smooth function `φ` (`0 < L`) with gradient
`g`, if `p` is a strict descent direction (`⟪g x, p⟫_ℝ < 0`) satisfying
`φ x + β * ⟪g x, p⟫_ℝ ≤ φ (x + p)`, then `((1 - β) / L) * (-⟪g x, p⟫_ℝ / ‖p‖) ≤ ‖p‖`. -/
theorem goldstein_step_norm_lower_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L β : ℝ} {φ : E → ℝ} {g : E → E} {x p : E}
    (hφ : TauCeti.HasLipschitzGrad L φ g) (hL : 0 < L)
    (hdesc : IsDescentDirection (g x) p)
    (hgold : φ x + β * ⟪g x, p⟫_ℝ ≤ φ (x + p)) :
    ((1 - β) / L) * (-⟪g x, p⟫_ℝ / ‖p‖) ≤ ‖p‖ := by
  have hp_pos : 0 < ‖p‖ := norm_pos_iff.mpr (fun hp0 ↦ by simp [hp0] at hdesc)
  have hquad := hφ.apply_le_add_inner_add_div_norm_sq x (x + p)
  rw [add_sub_cancel_left] at hquad
  have h2 : (1 - β) * (-⟪g x, p⟫_ℝ) ≤ L * ‖p‖ ^ 2 := by nlinarith [sq_nonneg ‖p‖]
  rw [div_mul_div_comm, div_le_iff₀ (mul_pos hL hp_pos)]; linarith

private lemma eventually_isUnit_fderiv_of_tendsto {F : EuclideanSpace ℝ I → EuclideanSpace ℝ I}
    {x : ℕ → EuclideanSpace ℝ I} {xStar : EuclideanSpace ℝ I}
    (hF : ContDiff ℝ 1 F) (hx : Tendsto x atTop (𝓝 xStar))
    (e : EuclideanSpace ℝ I ≃L[ℝ] EuclideanSpace ℝ I)
    (he : (e : EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I) = fderiv ℝ F xStar) :
    ∀ᶠ n in atTop,
      ∃ en : EuclideanSpace ℝ I ≃L[ℝ] EuclideanSpace ℝ I,
        (en : EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I) = fderiv ℝ F (x n) ∧
        ‖(en.symm : EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I)‖ ≤
          2 * ‖(e.symm : EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I)‖ := by
  have hJ_lim : Tendsto (fun n ↦ fderiv ℝ F (x n)) atTop (𝓝 (fderiv ℝ F xStar)) :=
    ((contDiff_one_iff_fderiv.mp hF).2.tendsto xStar).comp hx
  have hdiff_lim :
      Tendsto (fun n ↦ ‖(e.symm : EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I).comp
        (fderiv ℝ F (x n) - fderiv ℝ F xStar)‖) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n ↦ fderiv ℝ F (x n) - fderiv ℝ F xStar) atTop (𝓝 0) := by
      simpa using hJ_lim.sub_const (fderiv ℝ F xStar)
    have h2 : Continuous (fun T : EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I ↦
        (e.symm : EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I).comp T) :=
      (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ I) (EuclideanSpace ℝ I)
        (EuclideanSpace ℝ I) (e.symm : EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I)).continuous
    simpa using ((h2.tendsto 0).comp h1).norm
  filter_upwards [hdiff_lim.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))] with n hn
  let Eop : EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I :=
    (e.symm : EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I).comp
      (fderiv ℝ F xStar - fderiv ℝ F (x n))
  have hEop_norm : ‖Eop‖ < 1 / 2 := by
    have hneg : Eop = -((e.symm : EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I).comp
        (fderiv ℝ F (x n) - fderiv ℝ F xStar)) := ContinuousLinearMap.ext fun v ↦ by simp [Eop]
    rw [hneg, norm_neg]; exact hn
  let u := Units.oneSub Eop (hEop_norm.trans (by norm_num))
  let ePert : EuclideanSpace ℝ I ≃L[ℝ] EuclideanSpace ℝ I :=
    ContinuousLinearEquiv.unitsEquiv ℝ (EuclideanSpace ℝ I) u
  let en : EuclideanSpace ℝ I ≃L[ℝ] EuclideanSpace ℝ I := ePert.trans e
  have hePert_apply : ∀ v, ePert v = v - Eop v := fun v ↦ by
    change (u : EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I) v = v - Eop v
    rw [Units.val_oneSub]; rfl
  have hen_coe : (en : EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I) = fderiv ℝ F (x n) :=
    ContinuousLinearMap.ext fun v ↦ by
      have h1 : (e : EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I) (Eop v) =
          (fderiv ℝ F xStar - fderiv ℝ F (x n)) v := by simp [Eop]
      change e (ePert v) = fderiv ℝ F (x n) v
      rw [hePert_apply, map_sub]
      change (e : EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I) v -
        (e : EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I) (Eop v) = fderiv ℝ F (x n) v
      rw [h1, he, sub_apply]; abel
  refine ⟨en, hen_coe, ?_⟩
  have hinv_bd : ‖(ePert.symm : EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I)‖ ≤ 2 :=
    ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v ↦ by
      set w : EuclideanSpace ℝ I := (ePert.symm : EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I) v
      have hv : v = w - Eop w := by simpa [w] using hePert_apply w
      have htri : ‖w‖ ≤ ‖v‖ + ‖Eop w‖ := by
        simpa only [hv, sub_add_cancel] using norm_add_le (w - Eop w) (Eop w)
      have hop : ‖Eop w‖ ≤ (1 / 2 : ℝ) * ‖w‖ :=
        (Eop.le_opNorm w).trans (mul_le_mul_of_nonneg_right hEop_norm.le (norm_nonneg w))
      linarith
  have hsymm_eq : (en.symm : EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I) =
      (ePert.symm : EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I).comp
        (e.symm : EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I) :=
    ContinuousLinearMap.ext fun v ↦ by simp [en]
  rw [hsymm_eq]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_right hinv_bd (norm_nonneg _))

private lemma norm_step_le_of_equiv_residualCheck {F : EuclideanSpace ℝ I → EuclideanSpace ℝ I}
    {en : EuclideanSpace ℝ I ≃L[ℝ] EuclideanSpace ℝ I} {y p : EuclideanSpace ℝ I} {η M : ℝ}
    (hen : (en : EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I) = fderiv ℝ F y)
    (hinv : ‖(en.symm : EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I)‖ ≤ M)
    (hres : ‖fderiv ℝ F y p + F y‖ ≤ η * ‖F y‖) :
    ‖p‖ ≤ M * ((1 + η) * ‖F y‖) := by
  have hp_eq : p = (en.symm : EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I)
      ((fderiv ℝ F y p + F y) - F y) := by
    rw [show (fderiv ℝ F y p + F y) - F y = (en : _ →L[ℝ] _) p by rw [hen]; abel]; simp
  have htri : ‖(fderiv ℝ F y p + F y) - F y‖ ≤ (1 + η) * ‖F y‖ := by
    linarith [norm_sub_le (fderiv ℝ F y p + F y) (F y)]
  exact ((congrArg norm hp_eq).le.trans
    ((en.symm : EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I).le_opNorm _)).trans
    (mul_le_mul hinv htri (norm_nonneg _) ((norm_nonneg _).trans hinv))

/-- Eventual Goldstein–Armijo unit-step acceptance: if `F` is `C^1`, `x n → xStar` with
`F xStar = 0` and invertible `fderiv ℝ F xStar`, `ηSeq n → 0`,
`SatisfiesResidualCheck F (fderiv ℝ F (x n)).toLinearMap (ηSeq n) (x n) (p n)`, `α < 1 / 2`, and
`1 / 2 < β`, then for all sufficiently large `n` the unit step `x n + p n` satisfies both
Goldstein–Armijo inequalities. -/
theorem eventually_goldstein_armijo_unit_step {α β : ℝ}
    {F : EuclideanSpace ℝ I → EuclideanSpace ℝ I} {x p : ℕ → EuclideanSpace ℝ I}
    {ηSeq : ℕ → ℝ} {xStar : EuclideanSpace ℝ I}
    (hF : ContDiff ℝ 1 F) (hx : Tendsto x atTop (𝓝 xStar)) (hFxStar : F xStar = 0)
    (hunit : ∃ e : EuclideanSpace ℝ I ≃L[ℝ] EuclideanSpace ℝ I,
      (e : EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I) = fderiv ℝ F xStar)
    (hη_lim : Tendsto ηSeq atTop (𝓝 0))
    (hres : ∀ n, SatisfiesResidualCheck F (fderiv ℝ F (x n)).toLinearMap (ηSeq n) (x n) (p n))
    (hα : α < 1 / 2) (hβ : 1 / 2 < β) :
    ∃ N : ℕ, ∀ n ≥ N,
      meritPhi F (x n) + β * ⟪(fderiv ℝ F (x n)).adjoint (F (x n)), p n⟫_ℝ ≤
        meritPhi F (x n + p n) ∧
      meritPhi F (x n + p n) ≤
        meritPhi F (x n) + α * ⟪(fderiv ℝ F (x n)).adjoint (F (x n)), p n⟫_ℝ := by
  rcases hunit with ⟨e, he⟩
  have hdiff : Differentiable ℝ F := hF.differentiable one_ne_zero
  have hcontJ : Continuous (fderiv ℝ F) := (contDiff_one_iff_fderiv.mp hF).2
  have hev_unit := eventually_isUnit_fderiv_of_tendsto hF hx e he
  set M0 : ℝ := ‖(e.symm : EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I)‖
  have hM0_nn : 0 ≤ M0 := norm_nonneg _
  have hF_lim : Tendsto (fun n ↦ F (x n)) atTop (𝓝 0) := by
    simpa [Function.comp_def, hFxStar] using (hdiff.continuous.tendsto xStar).comp hx
  have hp_lim : Tendsto p atTop (𝓝 0) := by
    have hbd : ∀ᶠ n in atTop, ‖p n‖ ≤ (2 * M0) * (2 * ‖F (x n)‖) := by
      filter_upwards [hev_unit, hη_lim.eventually (Iio_mem_nhds zero_lt_one)] with
        n ⟨en, hen, hinv⟩ hη1
      have hres1 : ‖fderiv ℝ F (x n) (p n) + F (x n)‖ ≤ 1 * ‖F (x n)‖ :=
        (hres n).trans (mul_le_mul_of_nonneg_right hη1.le (norm_nonneg _))
      simpa [one_add_one_eq_two] using norm_step_le_of_equiv_residualCheck hen hinv hres1
    exact tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _)
      hbd (by simpa using (hF_lim.norm.const_mul 2).const_mul (2 * M0)))
  let δ : ℝ := min (1 / 2 - α) (β - 1 / 2)
  have hδ_pos : 0 < δ := lt_min (sub_pos.mpr hα) (sub_pos.mpr hβ)
  let ε : ℝ := min (1 / 4) (δ / 8)
  have hε_pos : 0 < ε := lt_min (by norm_num) (by positivity)
  have hJ_ball : ∃ r > 0, ∀ y ∈ closedBall xStar r,
      ‖fderiv ℝ F y - fderiv ℝ F xStar‖ ≤ ε / (4 * (2 * M0 + 1)) := by
    have ht : Tendsto (fun y ↦ ‖fderiv ℝ F y - fderiv ℝ F xStar‖) (𝓝 xStar) (𝓝 0) := by
      simpa using ((hcontJ.tendsto xStar).sub_const (fderiv ℝ F xStar)).norm
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp
      (ht.eventually (Iio_mem_nhds (div_pos hε_pos (by linarith : 0 < 4 * (2 * M0 + 1)))))
    exact ⟨r / 2, half_pos hr, fun y hy ↦
      (hball (lt_of_le_of_lt (mem_closedBall.mp hy) (half_lt_self hr))).le⟩
  rcases hJ_ball with ⟨r, hr, hJr⟩
  have hev_all : ∀ᶠ n in atTop,
      ‖x n - xStar‖ ≤ r / 2 ∧ ‖p n‖ ≤ r / 2 ∧ ηSeq n ≤ ε ∧
        ∃ en : EuclideanSpace ℝ I ≃L[ℝ] EuclideanSpace ℝ I,
          (en : EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I) = fderiv ℝ F (x n) ∧
          ‖(en.symm : EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I)‖ ≤ 2 * M0 := by
    have hx_ev := ((show Tendsto (fun n ↦ ‖x n - xStar‖) atTop (𝓝 0) by
      simpa using (hx.sub_const xStar).norm).eventually (Iio_mem_nhds (half_pos hr))).mono
      fun _ h ↦ h.le
    have hp_ev := ((show Tendsto (fun n ↦ ‖p n‖) atTop (𝓝 0) by simpa using hp_lim.norm).eventually
      (Iio_mem_nhds (half_pos hr))).mono fun _ h ↦ h.le
    have hη_ev := (hη_lim.eventually (Iio_mem_nhds hε_pos)).mono fun _ h ↦ h.le
    filter_upwards [hx_ev, hp_ev, hη_ev, hev_unit] with n h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev_all
  refine ⟨N, fun n hn ↦ ?_⟩
  rcases hN n hn with ⟨hx_r, hp_r, hη_le, en, hen, hinv⟩
  have hinner_eq := ContinuousLinearMap.adjoint_inner_left (fderiv ℝ F (x n)) (p n) (F (x n))
  by_cases hFx0 : F (x n) = 0
  · have hres0 : ‖fderiv ℝ F (x n) (p n)‖ = 0 := by
      have h : ‖fderiv ℝ F (x n) (p n) + F (x n)‖ ≤ ηSeq n * ‖F (x n)‖ := hres n
      simp only [hFx0, add_zero, norm_zero, mul_zero] at h
      exact le_antisymm h (norm_nonneg _)
    have hp0 : p n = 0 := by
      have h1 : (en : EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I) (p n) = 0 := by
        rw [hen]; exact norm_eq_zero.mp hres0
      exact en.injective (by simpa using h1)
    simp [hFx0, hp0, meritPhi_def]
  · have hres_n : ‖fderiv ℝ F (x n) (p n) + F (x n)‖ ≤ ηSeq n * ‖F (x n)‖ := hres n
    have hp_le : ‖p n‖ ≤ (2 * M0 + 1) * (1 + ηSeq n) * ‖F (x n)‖ :=
      (norm_step_le_of_equiv_residualCheck hen
        (hinv.trans (show 2 * M0 ≤ 2 * M0 + 1 by linarith)) hres_n).trans_eq (by ring)
    have hrem : ‖F (x n + p n) - F (x n) - fderiv ℝ F (x n) (p n)‖ ≤
        (ε / (2 * (2 * M0 + 1))) * ‖p n‖ := by
      let G : EuclideanSpace ℝ I → EuclideanSpace ℝ I :=
        fun z ↦ F z - F (x n) - fderiv ℝ F (x n) (z - x n)
      have hGd : ∀ z ∈ closedBall xStar r,
          HasFDerivWithinAt G (fderiv ℝ F z - fderiv ℝ F (x n)) (closedBall xStar r) z :=
        fun z _ ↦ (((hdiff z).hasFDerivAt.sub_const (F (x n))).sub (by
          simpa [Function.comp_def] using
            (fderiv ℝ F (x n)).hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const (x n)))
          ).hasFDerivWithinAt
      have hxn_mem : x n ∈ closedBall xStar r := by rw [mem_closedBall, dist_eq_norm]; linarith
      have hGbd : ∀ z ∈ closedBall xStar r,
          ‖fderiv ℝ F z - fderiv ℝ F (x n)‖ ≤ ε / (2 * (2 * M0 + 1)) := fun z hz ↦ by
        have htri : ‖fderiv ℝ F z - fderiv ℝ F (x n)‖ ≤
            ‖fderiv ℝ F z - fderiv ℝ F xStar‖ + ‖fderiv ℝ F (x n) - fderiv ℝ F xStar‖ := by
          have h := norm_sub_le (fderiv ℝ F z - fderiv ℝ F xStar)
            (fderiv ℝ F (x n) - fderiv ℝ F xStar)
          rwa [show (fderiv ℝ F z - fderiv ℝ F xStar) - (fderiv ℝ F (x n) - fderiv ℝ F xStar) =
            fderiv ℝ F z - fderiv ℝ F (x n) by abel] at h
        have hadd : ε / (4 * (2 * M0 + 1)) + ε / (4 * (2 * M0 + 1)) = ε / (2 * (2 * M0 + 1)) := by
          field_simp [(show (0 : ℝ) < 2 * M0 + 1 by positivity).ne']; ring
        linarith [hJr z hz, hJr (x n) hxn_mem]
      have hxnp_mem : x n + p n ∈ closedBall xStar r := by
        rw [mem_closedBall, dist_eq_norm]
        have htri : ‖x n + p n - xStar‖ ≤ ‖x n - xStar‖ + ‖p n‖ := by
          simpa only [add_sub_right_comm] using norm_add_le (x n - xStar) (p n)
        linarith
      simpa [G] using (convex_closedBall xStar r).norm_image_sub_le_of_norm_hasFDerivWithin_le
        hGd hGbd hxn_mem hxnp_mem
    have hF_next_le : ‖F (x n + p n)‖ ≤ 2 * ε * ‖F (x n)‖ := by
      have hdecomp : F (x n + p n) =
          (F (x n + p n) - F (x n) - fderiv ℝ F (x n) (p n)) +
            (fderiv ℝ F (x n) (p n) + F (x n)) := by abel
      have htri := (congrArg norm hdecomp).le.trans (norm_add_le _ _)
      have hrem2 : (ε / (2 * (2 * M0 + 1))) * ‖p n‖ ≤ ε * ‖F (x n)‖ := by
        have h1 := mul_le_mul_of_nonneg_left hp_le
          (show 0 ≤ ε / (2 * (2 * M0 + 1)) by positivity)
        have hsimp : (ε / (2 * (2 * M0 + 1))) * ((2 * M0 + 1) * (1 + ηSeq n) * ‖F (x n)‖) =
            ε * ((1 + ηSeq n) / 2) * ‖F (x n)‖ := by
          field_simp [(show (0 : ℝ) < 2 * M0 + 1 by positivity).ne']
        have hε_q : ε ≤ 1 / 4 := min_le_left _ _
        have h2 : ε * ((1 + ηSeq n) / 2) * ‖F (x n)‖ ≤ ε * 1 * ‖F (x n)‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (by linarith) hε_pos.le) (norm_nonneg _)
        linarith
      have hres_ε : ‖fderiv ℝ F (x n) (p n) + F (x n)‖ ≤ ε * ‖F (x n)‖ :=
        hres_n.trans (mul_le_mul_of_nonneg_right hη_le (norm_nonneg _))
      linarith
    have hphi_next : meritPhi F (x n + p n) ≤ 4 * ε ^ 2 * meritPhi F (x n) := by
      rw [meritPhi_def, meritPhi_def]
      have hsq := sq_le_sq'
        (by nlinarith [norm_nonneg (F (x n + p n)), norm_nonneg (F (x n))]) hF_next_le
      nlinarith
    set φn : ℝ := meritPhi F (x n)
    set gpn : ℝ := ⟪F (x n), fderiv ℝ F (x n) (p n)⟫_ℝ
    have hinner_upper : gpn ≤ -(2 * (1 - ε)) * φn := by
      have h := inner_fderiv_le_of_residualCheck_aux (hres n) hη_le
      change gpn ≤ -2 * (1 - ε) * φn at h; linarith
    have hinner_lower : -(2 * (1 + ε)) * φn ≤ gpn := by
      have hsplit : fderiv ℝ F (x n) (p n) = (fderiv ℝ F (x n) (p n) + F (x n)) - F (x n) := by
        abel
      have habs : |⟪F (x n), fderiv ℝ F (x n) (p n) + F (x n)⟫_ℝ| ≤ ε * ‖F (x n)‖ ^ 2 :=
        ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
          (hres_n.trans (mul_le_mul_of_nonneg_right hη_le (norm_nonneg _)))
          (norm_nonneg _))).trans_eq (by ring)
      change -(2 * (1 + ε)) * meritPhi F (x n) ≤ ⟪F (x n), fderiv ℝ F (x n) (p n)⟫_ℝ
      rw [hsplit, inner_sub_right, real_inner_self_eq_norm_sq, meritPhi_def]
      linarith [(abs_le.mp habs).1]
    have hε_q : ε ≤ 1 / 4 := min_le_left _ _
    have hε_δ : ε ≤ δ / 8 := min_le_right _ _
    have hδ_α : δ ≤ 1 / 2 - α := min_le_left _ _
    have hδ_β : δ ≤ β - 1 / 2 := min_le_right _ _
    have hphi_nn : 0 ≤ φn := meritPhi_nonneg F (x n)
    rw [hinner_eq]
    change φn + β * gpn ≤ meritPhi F (x n + p n) ∧ meritPhi F (x n + p n) ≤ φn + α * gpn
    refine ⟨?_, ?_⟩
    · have hbound : 1 - 2 * β * (1 - ε) ≤ 0 := by
        have h2 := mul_le_mul_of_nonneg_right (show 1 / 2 + δ ≤ β by linarith)
          (show 0 ≤ 1 - ε by linarith)
        have h3 := mul_le_mul_of_nonneg_left hε_q hδ_pos.le; linarith
      have h1 : φn + β * gpn ≤ (1 - 2 * β * (1 - ε)) * φn := by
        have := mul_le_mul_of_nonneg_left hinner_upper (show 0 ≤ β by linarith); linarith
      exact (h1.trans (mul_nonpos_of_nonpos_of_nonneg hbound hphi_nn)).trans
        (meritPhi_nonneg F (x n + p n))
    · have h4ε2 : 4 * ε ^ 2 ≤ ε := by
        have := mul_le_mul_of_nonneg_left hε_q hε_pos.le; linarith
      by_cases hα0 : 0 ≤ α
      · have hbound : 4 * ε ^ 2 ≤ 1 - 2 * α * (1 + ε) := by
          have h1 := mul_le_mul_of_nonneg_right (show 2 * α ≤ 1 - 2 * δ by linarith)
            (show 0 ≤ 1 + ε by linarith)
          have h2 : 0 ≤ 2 * δ * ε := mul_nonneg (by linarith) hε_pos.le; linarith
        have h1 := mul_le_mul_of_nonneg_right hbound hphi_nn
        have h2 : (1 - 2 * α * (1 + ε)) * φn ≤ φn + α * gpn := by
          have := mul_le_mul_of_nonneg_left hinner_lower hα0; linarith
        exact hphi_next.trans (h1.trans h2)
      · have h1 : 4 * ε ^ 2 * φn ≤ φn := by
          have := mul_le_mul_of_nonneg_right (show 4 * ε ^ 2 ≤ 1 by linarith) hphi_nn; linarith
        have h2 : 0 ≤ α * gpn := mul_nonneg_of_nonpos_of_nonpos (by linarith)
          (hinner_upper.trans (mul_nonpos_of_nonpos_of_nonneg (by linarith) hphi_nn))
        linarith

end GoldsteinArmijo

/-! ### 2. Local Superlinear and Quadratic Convergence Rates -/

section LocalSuperlinearAndQuadratic

variable {I : Type*} [Fintype I]

private lemma norm_apply_le_of_tendsto_fderiv {F : EuclideanSpace ℝ I → EuclideanSpace ℝ I}
    {xStar y : EuclideanSpace ℝ I} (hFxStar : F xStar = 0)
    (hrem1 : ‖F y - F xStar - fderiv ℝ F xStar (y - xStar)‖ ≤ 1 * ‖y - xStar‖) :
    ‖F y‖ ≤ (‖fderiv ℝ F xStar‖ + 1) * ‖y - xStar‖ := by
  have hdecomp : F y = (F y - F xStar - fderiv ℝ F xStar (y - xStar)) +
      fderiv ℝ F xStar (y - xStar) := by rw [hFxStar]; abel
  have htri := (congrArg norm hdecomp).le.trans (norm_add_le _ _)
  linarith [(fderiv ℝ F xStar).le_opNorm (y - xStar)]

private lemma norm_sub_le_of_equiv_fderiv {F : EuclideanSpace ℝ I → EuclideanSpace ℝ I}
    {en : EuclideanSpace ℝ I ≃L[ℝ] EuclideanSpace ℝ I} {y z : EuclideanSpace ℝ I} {M0 : ℝ}
    (hen : (en : EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I) = fderiv ℝ F y)
    (hinv : ‖(en.symm : EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I)‖ ≤ 2 * M0) :
    ‖z‖ ≤ (2 * M0 + 1) * ‖fderiv ℝ F y z‖ := by
  have heq : z = (en.symm : EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I) (fderiv ℝ F y z) := by
    rw [← hen]; simp
  exact ((congrArg norm heq).le.trans
    ((en.symm : EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I).le_opNorm _)).trans
    (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))

private lemma fderiv_newton_error_ident {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → E} {x xNext p xStar : E} (hFxStar : F xStar = 0) (hupd : xNext = x + p) :
    fderiv ℝ F x (xNext - xStar) =
      (fderiv ℝ F x p + F x) + (fderiv ℝ F x - fderiv ℝ F xStar) (x - xStar) -
        (F x - F xStar - fderiv ℝ F xStar (x - xStar)) := by
  rw [hupd, hFxStar]; simp only [sub_apply, map_sub, map_add]; abel

private lemma root_eq_zero_of_unit_step_tendsto {Ns : ℕ} {η : ℝ}
    {F : EuclideanSpace ℝ I → EuclideanSpace ℝ I} {x p : ℕ → EuclideanSpace ℝ I}
    {ηSeq : ℕ → ℝ} {xStar : EuclideanSpace ℝ I}
    (hF : ContDiff ℝ 1 F) (hupd : ∀ n ≥ Ns, x (n + 1) = x n + p n)
    (hres : ∀ n, SatisfiesResidualCheck F (fderiv ℝ F (x n)).toLinearMap (ηSeq n) (x n) (p n))
    (hx : Tendsto x atTop (𝓝 xStar)) (hη1 : η < 1) (hη_ev : ∀ᶠ n in atTop, ηSeq n ≤ η) :
    F xStar = 0 := by
  have hdiff : Differentiable ℝ F := hF.differentiable one_ne_zero
  have hcontJ : Continuous (fderiv ℝ F) := (contDiff_one_iff_fderiv.mp hF).2
  have hstep_lim : Tendsto (fun n ↦ x (n + 1) - x n) atTop (𝓝 0) := by
    simpa using (hx.comp (tendsto_add_atTop_nat 1)).sub hx
  have hp_lim : Tendsto p atTop (𝓝 0) :=
    hstep_lim.congr' ((eventually_ge_atTop Ns).mono fun n hn ↦ by rw [hupd n hn]; abel)
  have hJp_lim : Tendsto (fun n ↦ fderiv ℝ F (x n) (p n)) atTop (𝓝 0) := by
    have hnorm_J : Tendsto (fun n ↦ ‖fderiv ℝ F (x n)‖) atTop (𝓝 ‖fderiv ℝ F xStar‖) :=
      ((hcontJ.tendsto xStar).comp hx).norm
    exact tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun n ↦ (fderiv ℝ F (x n)).le_opNorm (p n))
      (by simpa using hnorm_J.mul hp_lim.norm))
  have hF_lim : Tendsto (fun n ↦ F (x n)) atTop (𝓝 (F xStar)) :=
    (hdiff.continuous.tendsto xStar).comp hx
  have hlhs : Tendsto (fun n ↦ ‖fderiv ℝ F (x n) (p n) + F (x n)‖) atTop (𝓝 ‖F xStar‖) := by
    simpa using (hJp_lim.add hF_lim).norm
  have hrhs : Tendsto (fun n ↦ η * ‖F (x n)‖) atTop (𝓝 (η * ‖F xStar‖)) :=
    hF_lim.norm.const_mul η
  have hle_ev : ∀ᶠ n in atTop, ‖fderiv ℝ F (x n) (p n) + F (x n)‖ ≤ η * ‖F (x n)‖ :=
    hη_ev.mono fun n hηn ↦ (hres n).trans (mul_le_mul_of_nonneg_right hηn (norm_nonneg _))
  have hle := le_of_tendsto_of_tendsto hlhs hrhs hle_ev
  have h0 : ‖F xStar‖ ≤ 0 := by nlinarith [sub_pos.mpr hη1, norm_nonneg (F xStar)]
  exact norm_le_zero_iff.mp h0

/-- Local superlinear convergence of inexact-Newton: if `F` is `C^1`, `x (n + 1) = x n + p n` for
`n ≥ Ns`, `‖fderiv ℝ F (x n) (p n) + F (x n)‖ ≤ ηSeq n * ‖F (x n)‖`, `x n → xStar` with invertible
`fderiv ℝ F xStar`, and `ηSeq n → 0`, then `F xStar = 0` and
`(fun n ↦ x (n + 1) - xStar) =o[atTop] (fun n ↦ x n - xStar)`. -/
theorem inexact_newton_superlinear_convergence {Ns : ℕ}
    {F : EuclideanSpace ℝ I → EuclideanSpace ℝ I} {x p : ℕ → EuclideanSpace ℝ I}
    {ηSeq : ℕ → ℝ} {xStar : EuclideanSpace ℝ I}
    (hF : ContDiff ℝ 1 F) (hupd : ∀ n ≥ Ns, x (n + 1) = x n + p n)
    (hres : ∀ n, SatisfiesResidualCheck F (fderiv ℝ F (x n)).toLinearMap (ηSeq n) (x n) (p n))
    (hx : Tendsto x atTop (𝓝 xStar))
    (hunit : ∃ e : EuclideanSpace ℝ I ≃L[ℝ] EuclideanSpace ℝ I,
      (e : EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I) = fderiv ℝ F xStar)
    (hη_lim : Tendsto ηSeq atTop (𝓝 0)) :
    F xStar = 0 ∧ (fun n ↦ x (n + 1) - xStar) =o[atTop] (fun n ↦ x n - xStar) := by
  have hFxStar : F xStar = 0 := root_eq_zero_of_unit_step_tendsto hF hupd hres hx
    (show (1 / 2 : ℝ) < 1 by norm_num)
    ((hη_lim.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))).mono fun _ h ↦ h.le)
  refine ⟨hFxStar, ?_⟩
  rcases hunit with ⟨e, he⟩
  have hdiff : Differentiable ℝ F := hF.differentiable one_ne_zero
  have hev_unit := eventually_isUnit_fderiv_of_tendsto hF hx e he
  set M0 : ℝ := ‖(e.symm : EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I)‖
  set B0 : ℝ := ‖fderiv ℝ F xStar‖
  have hM0_nn : 0 ≤ M0 := norm_nonneg _
  have hB0_nn : 0 ≤ B0 := norm_nonneg _
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have hε_pos : 0 < c / (2 * (2 * M0 + 1) * (B0 + 3)) := by positivity
  have hF_rem : (fun y ↦ F y - F xStar - fderiv ℝ F xStar (y - xStar)) =o[𝓝 xStar]
      (fun y ↦ y - xStar) := (hdiff xStar).hasFDerivAt.isLittleO
  have hev_rem := hx.eventually (Asymptotics.isLittleO_iff.mp hF_rem hε_pos)
  have hev_rem1 := hx.eventually (Asymptotics.isLittleO_iff.mp hF_rem zero_lt_one)
  have hev_J : ∀ᶠ n in atTop,
      ‖fderiv ℝ F (x n) - fderiv ℝ F xStar‖ ≤ c / (2 * (2 * M0 + 1) * (B0 + 3)) := by
    have ht : Tendsto (fun n ↦ ‖fderiv ℝ F (x n) - fderiv ℝ F xStar‖) atTop (𝓝 0) := by
      simpa using ((((contDiff_one_iff_fderiv.mp hF).2.tendsto xStar).comp hx).sub_const
        (fderiv ℝ F xStar)).norm
    exact (ht.eventually (Iio_mem_nhds hε_pos)).mono fun _ h ↦ h.le
  have hev_η := (hη_lim.eventually (Iio_mem_nhds hε_pos)).mono fun _ h ↦ h.le
  filter_upwards [eventually_ge_atTop Ns, hev_unit, hev_rem, hev_rem1, hev_J, hev_η] with
    n hn ⟨en, hen, hinv⟩ hrem hrem1 hJn hηn
  have hFn_le := norm_apply_le_of_tendsto_fderiv hFxStar hrem1
  have hrhs_le : ‖fderiv ℝ F (x n) (x (n + 1) - xStar)‖ ≤
      (c / (2 * (2 * M0 + 1) * (B0 + 3))) * (B0 + 3) * ‖x n - xStar‖ := by
    rw [fderiv_newton_error_ident hFxStar (hupd n hn)]
    have htri1 := norm_sub_le
      ((fderiv ℝ F (x n) (p n) + F (x n)) + (fderiv ℝ F (x n) - fderiv ℝ F xStar) (x n - xStar))
      (F (x n) - F xStar - fderiv ℝ F xStar (x n - xStar))
    have htri2 := norm_add_le (fderiv ℝ F (x n) (p n) + F (x n))
      ((fderiv ℝ F (x n) - fderiv ℝ F xStar) (x n - xStar))
    have hres_n : ‖fderiv ℝ F (x n) (p n) + F (x n)‖ ≤
        (c / (2 * (2 * M0 + 1) * (B0 + 3))) * ((B0 + 1) * ‖x n - xStar‖) :=
      (hres n).trans (mul_le_mul hηn hFn_le (norm_nonneg _) hε_pos.le)
    have hJdiff := ((fderiv ℝ F (x n) - fderiv ℝ F xStar).le_opNorm (x n - xStar)).trans
      (mul_le_mul_of_nonneg_right hJn (norm_nonneg _))
    linarith
  have hstep := norm_sub_le_of_equiv_fderiv hen hinv (z := x (n + 1) - xStar)
  have hsimp : (2 * M0 + 1) * ((c / (2 * (2 * M0 + 1) * (B0 + 3))) * (B0 + 3) * ‖x n - xStar‖) =
      (c / 2) * ‖x n - xStar‖ := by
    field_simp [(show (0 : ℝ) < 2 * M0 + 1 by positivity).ne',
      (show (0 : ℝ) < B0 + 3 by positivity).ne']
  have hfinal := hstep.trans (mul_le_mul_of_nonneg_left hrhs_le (by positivity))
  rw [hsimp] at hfinal; nlinarith [norm_nonneg (x n - xStar)]

/-- Local quadratic convergence of inexact-Newton under a locally Lipschitz Jacobian: if `F` is
`C^1`, `fderiv ℝ F` is `L_J`-Lipschitz on `Metric.ball xStar r`, `x n → xStar` with invertible
`fderiv ℝ F xStar`, `x (n + 1) = x n + p n` for `n ≥ Ns`, `ηSeq n ≤ η < 1`, and
`ηSeq n = O(‖F (x n)‖)`, then `F xStar = 0` and
`(fun n ↦ ‖x (n + 1) - xStar‖) =O[atTop] (fun n ↦ ‖x n - xStar‖ ^ 2)`. -/
theorem inexact_newton_quadratic_convergence {Ns : ℕ} {L_J : ℝ≥0} {r η : ℝ}
    {F : EuclideanSpace ℝ I → EuclideanSpace ℝ I} {x p : ℕ → EuclideanSpace ℝ I}
    {ηSeq : ℕ → ℝ} {xStar : EuclideanSpace ℝ I}
    (hF : ContDiff ℝ 1 F) (hr : 0 < r)
    (hLip : LipschitzOnWith L_J (fderiv ℝ F) (Metric.ball xStar r))
    (hupd : ∀ n ≥ Ns, x (n + 1) = x n + p n)
    (hη_le : ∀ n, ηSeq n ≤ η) (hη1 : η < 1)
    (hres : ∀ n, SatisfiesResidualCheck F (fderiv ℝ F (x n)).toLinearMap (ηSeq n) (x n) (p n))
    (hx : Tendsto x atTop (𝓝 xStar))
    (hunit : ∃ e : EuclideanSpace ℝ I ≃L[ℝ] EuclideanSpace ℝ I,
      (e : EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I) = fderiv ℝ F xStar)
    (hη_bigO : (fun n ↦ ηSeq n) =O[atTop] (fun n ↦ ‖F (x n)‖)) :
    F xStar = 0 ∧ (fun n ↦ ‖x (n + 1) - xStar‖) =O[atTop] (fun n ↦ ‖x n - xStar‖ ^ 2) := by
  have hFxStar : F xStar = 0 :=
    root_eq_zero_of_unit_step_tendsto hF hupd hres hx hη1 (.of_forall hη_le)
  refine ⟨hFxStar, ?_⟩
  rcases hunit with ⟨e, he⟩
  have hdiff : Differentiable ℝ F := hF.differentiable one_ne_zero
  have hev_unit := eventually_isUnit_fderiv_of_tendsto hF hx e he
  set M0 : ℝ := ‖(e.symm : EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I)‖
  set B0 : ℝ := ‖fderiv ℝ F xStar‖
  obtain ⟨Cη, hCη_ev⟩ := hη_bigO.bound
  let Cη' : ℝ := max Cη 0
  have hCη'_nn : 0 ≤ Cη' := le_max_right _ _
  have hM0_nn : 0 ≤ M0 := norm_nonneg _
  have hB0_nn : 0 ≤ B0 := norm_nonneg _
  let K : ℝ := (2 * M0 + 1) * (Cη' * (B0 + 1) ^ 2 + 2 * (L_J : ℝ))
  rw [Asymptotics.isBigO_iff]; refine ⟨K, ?_⟩
  have hF_rem : (fun y ↦ F y - F xStar - fderiv ℝ F xStar (y - xStar)) =o[𝓝 xStar]
      (fun y ↦ y - xStar) := (hdiff xStar).hasFDerivAt.isLittleO
  have hev_ball := hx.eventually (Metric.ball_mem_nhds xStar hr)
  have hev_rem1 := hx.eventually (Asymptotics.isLittleO_iff.mp hF_rem zero_lt_one)
  filter_upwards [eventually_ge_atTop Ns, hev_unit, hev_ball, hev_rem1, hCη_ev] with
    n hn ⟨en, hen, hinv⟩ hball hrem1 hηbd
  have hFn_le := norm_apply_le_of_tendsto_fderiv hFxStar hrem1
  have hη_le_n : ηSeq n ≤ Cη' * ‖F (x n)‖ := by
    have h1 : ‖ηSeq n‖ ≤ Cη * ‖‖F (x n)‖‖ := hηbd
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (norm_nonneg (F (x n)))] at h1
    exact (le_abs_self (ηSeq n)).trans
      (h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))
  have hres_quad : ‖fderiv ℝ F (x n) (p n) + F (x n)‖ ≤
      Cη' * (B0 + 1) ^ 2 * ‖x n - xStar‖ ^ 2 := by
    have h1 : ‖fderiv ℝ F (x n) (p n) + F (x n)‖ ≤ Cη' * ‖F (x n)‖ ^ 2 :=
      ((hres n).trans (mul_le_mul_of_nonneg_right hη_le_n (norm_nonneg _))).trans_eq (by ring)
    have hsq := sq_le_sq' (by nlinarith [norm_nonneg (F (x n)), norm_nonneg (x n - xStar)]) hFn_le
    nlinarith [h1, hsq, hCη'_nn]
  have hJ_quad : ‖(fderiv ℝ F (x n) - fderiv ℝ F xStar) (x n - xStar)‖ ≤
      (L_J : ℝ) * ‖x n - xStar‖ ^ 2 :=
    (((fderiv ℝ F (x n) - fderiv ℝ F xStar).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hLip.norm_sub_le hball (Metric.mem_ball_self hr))
        (norm_nonneg _))).trans_eq (by ring)
  have hrem_quad : ‖F (x n) - F xStar - fderiv ℝ F xStar (x n - xStar)‖ ≤
      (L_J : ℝ) * ‖x n - xStar‖ ^ 2 := by
    let G : EuclideanSpace ℝ I → EuclideanSpace ℝ I :=
      fun z ↦ F z - F xStar - fderiv ℝ F xStar (z - xStar)
    let r_n : ℝ := ‖x n - xStar‖
    have hsub : closedBall xStar r_n ⊆ Metric.ball xStar r := fun z hz ↦ by
      rw [Metric.mem_ball]
      exact (mem_closedBall.mp hz).trans_lt (by simpa [r_n, dist_eq_norm] using hball)
    have hGd : ∀ z ∈ closedBall xStar r_n,
        HasFDerivWithinAt G (fderiv ℝ F z - fderiv ℝ F xStar) (closedBall xStar r_n) z :=
      fun z _ ↦ (((hdiff z).hasFDerivAt.sub_const (F xStar)).sub (by
        simpa [Function.comp_def] using
          (fderiv ℝ F xStar).hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const xStar))
        ).hasFDerivWithinAt
    have hGbd : ∀ z ∈ closedBall xStar r_n,
        ‖fderiv ℝ F z - fderiv ℝ F xStar‖ ≤ (L_J : ℝ) * r_n := fun z hz ↦
      (hLip.norm_sub_le (hsub hz) (Metric.mem_ball_self hr)).trans
        (mul_le_mul_of_nonneg_left (mem_closedBall_iff_norm.mp hz) L_J.coe_nonneg)
    have hmvt := (convex_closedBall xStar r_n).norm_image_sub_le_of_norm_hasFDerivWithin_le
      hGd hGbd (mem_closedBall_self (norm_nonneg _)) (mem_closedBall_iff_norm.mpr le_rfl)
    rw [show G xStar = 0 by simp [G], sub_zero] at hmvt
    simpa [G, r_n, sq, mul_assoc] using hmvt
  have hrhs_le : ‖fderiv ℝ F (x n) (x (n + 1) - xStar)‖ ≤
      (Cη' * (B0 + 1) ^ 2 + 2 * (L_J : ℝ)) * ‖x n - xStar‖ ^ 2 := by
    rw [fderiv_newton_error_ident hFxStar (hupd n hn)]
    have htri1 := norm_sub_le
      ((fderiv ℝ F (x n) (p n) + F (x n)) + (fderiv ℝ F (x n) - fderiv ℝ F xStar) (x n - xStar))
      (F (x n) - F xStar - fderiv ℝ F xStar (x n - xStar))
    have htri2 := norm_add_le (fderiv ℝ F (x n) (p n) + F (x n))
      ((fderiv ℝ F (x n) - fderiv ℝ F xStar) (x n - xStar))
    linarith
  have hstep := norm_sub_le_of_equiv_fderiv hen hinv (z := x (n + 1) - xStar)
  rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (sq_nonneg _)]
  exact (hstep.trans (mul_le_mul_of_nonneg_left hrhs_le (by positivity))).trans_eq (by ring)

private lemma isBigO_norm_of_tendsto_zero_isBigO_sq {F : EuclideanSpace ℝ I → EuclideanSpace ℝ I}
    {x : ℕ → EuclideanSpace ℝ I} {ηSeq : ℕ → ℝ}
    (hF0 : Tendsto (fun n ↦ F (x n)) atTop (𝓝 0))
    (hsq : ηSeq =O[atTop] (fun n ↦ ‖F (x n)‖ ^ 2)) :
    ηSeq =O[atTop] (fun n ↦ ‖F (x n)‖) := by
  refine hsq.trans (Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩)
  filter_upwards [((show Tendsto (fun n ↦ ‖F (x n)‖) atTop (𝓝 0) by
    simpa using hF0.norm).eventually (Iio_mem_nhds zero_lt_one))] with n hn
  rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (norm_nonneg _), one_mul]
  nlinarith [norm_nonneg (F (x n)), hn.le]

/-- Local quadratic convergence under the squared forcing-term rate
`ηSeq =O[atTop] (‖F (x n)‖ ^ 2)`: specialization of `inexact_newton_quadratic_convergence`. -/
theorem inexact_newton_quadratic_convergence_of_sq {Ns : ℕ} {L_J : ℝ≥0} {r η : ℝ}
    {F : EuclideanSpace ℝ I → EuclideanSpace ℝ I} {x p : ℕ → EuclideanSpace ℝ I}
    {ηSeq : ℕ → ℝ} {xStar : EuclideanSpace ℝ I}
    (hF : ContDiff ℝ 1 F) (hr : 0 < r)
    (hLip : LipschitzOnWith L_J (fderiv ℝ F) (Metric.ball xStar r))
    (hupd : ∀ n ≥ Ns, x (n + 1) = x n + p n)
    (hη_le : ∀ n, ηSeq n ≤ η) (hη1 : η < 1)
    (hres : ∀ n, SatisfiesResidualCheck F (fderiv ℝ F (x n)).toLinearMap (ηSeq n) (x n) (p n))
    (hx : Tendsto x atTop (𝓝 xStar))
    (hunit : ∃ e : EuclideanSpace ℝ I ≃L[ℝ] EuclideanSpace ℝ I,
      (e : EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I) = fderiv ℝ F xStar)
    (hη_bigO : (fun n ↦ ηSeq n) =O[atTop] (fun n ↦ ‖F (x n)‖ ^ 2)) :
    F xStar = 0 ∧ (fun n ↦ ‖x (n + 1) - xStar‖) =O[atTop] (fun n ↦ ‖x n - xStar‖ ^ 2) := by
  have hFxStar : F xStar = 0 :=
    root_eq_zero_of_unit_step_tendsto hF hupd hres hx hη1 (.of_forall hη_le)
  have hF0 : Tendsto (fun n ↦ F (x n)) atTop (𝓝 0) := by
    simpa [Function.comp_def, hFxStar] using ((hF.differentiable one_ne_zero).continuous.tendsto
      xStar).comp hx
  exact inexact_newton_quadratic_convergence hF hr hLip hupd hη_le hη1 hres hx hunit
    (isBigO_norm_of_tendsto_zero_isBigO_sq hF0 hη_bigO)

end LocalSuperlinearAndQuadratic

/-! ### 3. Combined Global-to-Local Superlinear and Quadratic Convergence -/

section CombinedGlobalSuperlinear

variable {I : Type*} [Fintype I] [DecidableEq I]

private lemma inner_transpose_toEuclideanLin_aux (A : Matrix I I ℝ) (u v : EuclideanSpace ℝ I) :
    ⟪Aᵀ.toEuclideanLin u, v⟫_ℝ = ⟪u, A.toEuclideanLin v⟫_ℝ := by
  have hadj : (Matrix.toEuclideanCLM (𝕜 := ℝ) A).adjoint = Matrix.toEuclideanCLM (𝕜 := ℝ) Aᵀ := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.adjoint_toEuclideanCLM (𝕜 := ℝ) A
  simpa [hadj, Matrix.toEuclideanCLM_apply] using
    ContinuousLinearMap.adjoint_inner_left (Matrix.toEuclideanCLM (𝕜 := ℝ) A) v u

omit [DecidableEq I] in
private lemma backtrackingStep_seq_pos_aux {φ : EuclideanSpace ℝ I → ℝ}
    {g x p : EuclideanSpace ℝ I} {α εStar θMin θMax : ℝ} {k : ℕ} {βSeq : ℕ → ℝ}
    (hθ0 : 0 < θMin) (h0 : βSeq 0 = lineSearchInitStep g p εStar)
    (hstep : ∀ t < k, φ (x + βSeq t • p) > φ x + α * βSeq t * ⟪g, p⟫_ℝ ∧
      θMin * βSeq t ≤ βSeq (t + 1) ∧ βSeq (t + 1) ≤ θMax * βSeq t) :
    ∀ t ≤ k, 0 < βSeq t := by
  intro t ht
  induction t with
  | zero => rw [h0]; exact lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  | succ t ih =>
    exact (mul_pos hθ0 (ih (Nat.le_of_succ_le ht))).trans_le (hstep t (Nat.lt_of_succ_le ht)).2.1

private lemma armijo_step_dist_le_aux
    {F : EuclideanSpace ℝ I → EuclideanSpace ℝ I} {A : Matrix I I ℝ}
    {α η M β_n : ℝ} {x p : EuclideanSpace ℝ I} {η_n : ℝ}
    (hα0 : 0 < α) (hη0 : 0 ≤ η) (hη1 : η < 1) (hM : 0 ≤ M) (hβ : 0 < β_n)
    (hres : SatisfiesResidualCheck F A.toEuclideanLin η_n x p) (hη : η_n ≤ η)
    (hunit : IsUnit A) (hinv : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹‖ ≤ M)
    (harm : meritPhi F (x + β_n • p) ≤ meritPhi F x + α * β_n * ⟪Aᵀ.toEuclideanLin (F x), p⟫_ℝ) :
    ‖(x + β_n • p) - x‖ ≤ (M * (1 + η) / (α * (1 - η))) * (‖F x‖ - ‖F (x + β_n • p)‖) := by
  have hinv_apply : A⁻¹.toEuclideanLin (A.toEuclideanLin p) = p := WithLp.ofLp_injective 2 <| by
    change A⁻¹ *ᵥ (A *ᵥ p.ofLp) = p.ofLp
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A (A.isUnit_iff_isUnit_det.mp hunit),
      Matrix.one_mulVec]
  have hp_le : ‖p‖ ≤ M * (1 + η) * ‖F x‖ := by
    have hr := hres.trans (mul_le_mul_of_nonneg_right hη (norm_nonneg (F x)))
    have hp_eq : p = (Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹) ((A.toEuclideanLin p + F x) - F x) := by
      rw [Matrix.toEuclideanCLM_apply, show (A.toEuclideanLin p + F x) - F x = A.toEuclideanLin p
        by abel, hinv_apply]
    have hdiff : ‖(A.toEuclideanLin p + F x) - F x‖ ≤ (1 + η) * ‖F x‖ := by
      linarith [norm_sub_le (A.toEuclideanLin p + F x) (F x)]
    exact ((congrArg norm hp_eq).le.trans
      ((Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹).le_opNorm _)).trans
      ((mul_le_mul hinv hdiff (norm_nonneg _) hM).trans_eq (by ring))
  by_cases hFx0 : F x = 0
  · have hp0 : p = 0 := norm_le_zero_iff.mp (by simpa [hFx0] using hp_le)
    simp [hp0, hFx0]
  · have hFx_pos : 0 < ‖F x‖ := norm_pos_iff.mpr hFx0
    have hle := inner_fderiv_le_of_residualCheck_aux hres hη
    rw [← inner_transpose_toEuclideanLin_aux A (F x) p] at hle
    have h1mη_pos : 0 < 1 - η := sub_pos.mpr hη1
    have hα1mη_pos : 0 < α * (1 - η) := mul_pos hα0 h1mη_pos
    have hphi_dec : meritPhi F (x + β_n • p) ≤
        meritPhi F x - α * β_n * (2 * (1 - η) * meritPhi F x) := by
      have := mul_le_mul_of_nonneg_left hle (mul_pos hα0 hβ).le
      linarith
    have hsq_dec : α * (1 - η) * β_n * ‖F x‖ ^ 2 ≤
        (1 / 2 : ℝ) * (‖F x‖ ^ 2 - ‖F (x + β_n • p)‖ ^ 2) := by
      rw [meritPhi_def, meritPhi_def] at hphi_dec; linarith
    have hnorm_le : ‖F (x + β_n • p)‖ ≤ ‖F x‖ := by
      have hsq : ‖F (x + β_n • p)‖ ^ 2 ≤ ‖F x‖ ^ 2 := by
        have : 0 ≤ α * (1 - η) * β_n * ‖F x‖ ^ 2 := by positivity
        linarith
      nlinarith [norm_nonneg (F (x + β_n • p)), hFx_pos]
    have hprod : α * (1 - η) * β_n * ‖F x‖ ^ 2 ≤ ‖F x‖ * (‖F x‖ - ‖F (x + β_n • p)‖) := by
      have h1 : (1 / 2 : ℝ) * (‖F x‖ ^ 2 - ‖F (x + β_n • p)‖ ^ 2) =
          (1 / 2 : ℝ) * (‖F x‖ + ‖F (x + β_n • p)‖) * (‖F x‖ - ‖F (x + β_n • p)‖) := by ring
      have h2 : (1 / 2 : ℝ) * (‖F x‖ + ‖F (x + β_n • p)‖) ≤ ‖F x‖ := by linarith
      exact hsq_dec.trans (h1 ▸ mul_le_mul_of_nonneg_right h2 (sub_nonneg.mpr hnorm_le))
    have hβF_le : α * (1 - η) * (β_n * ‖F x‖) ≤ ‖F x‖ - ‖F (x + β_n • p)‖ := by
      nlinarith [hFx_pos]
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hβ.le]
    have hstep1 : β_n * ‖p‖ ≤ M * (1 + η) * (β_n * ‖F x‖) := by
      have := mul_le_mul_of_nonneg_left hp_le hβ.le; linarith
    have hstep2 : β_n * ‖F x‖ ≤ (‖F x‖ - ‖F (x + β_n • p)‖) / (α * (1 - η)) :=
      (le_div_iff₀ hα1mη_pos).mpr (by linarith)
    exact (hstep1.trans (mul_le_mul_of_nonneg_left hstep2
      (mul_nonneg hM (by linarith)))).trans_eq (by ring)

/-- Combined global-to-local superlinear and quadratic convergence of inexact-Newton `nlTGCR` on
`EuclideanSpace ℝ I`: given `C^1` smoothness of `F`, uniformly bounded inverse Jacobians
`‖(J n)⁻¹‖ ≤ M`, residual checks `ηSeq n ≤ η < 1` (`0 ≤ η`), Armijo backtracking steps for `n < Ns`
(`0 < α < 1 / 2`, `1 / 2 < β`, `0 < θMin`), and Armijo-accepted unit steps `x (n + 1) = x n + p n`
for `n ≥ Ns`, the iterates converge globally to a root `xStar` (`F xStar = 0`) with automatically
nonsingular limit Jacobian `fderiv ℝ F xStar`, achieving eventual Goldstein–Armijo satisfaction and
superlinear convergence when `ηSeq → 0`, and quadratic convergence when `fderiv ℝ F` is locally
Lipschitz near `xStar` and `ηSeq =O[atTop] (‖F (x n)‖ ^ 2)` (or `O(‖F (x n)‖)`). -/
theorem inexact_newton_global_superlinear_and_quadratic {Ns : ℕ}
    {α β εStar θMin θMax η M : ℝ}
    {F : EuclideanSpace ℝ I → EuclideanSpace ℝ I} {J : ℕ → Matrix I I ℝ}
    {x p : ℕ → EuclideanSpace ℝ I} {ηSeq : ℕ → ℝ}
    (hF : ContDiff ℝ 1 F)
    (hDeriv : ∀ n, HasFDerivAt F (Matrix.toEuclideanCLM (𝕜 := ℝ) (J n)) (x n))
    (hα0 : 0 < α) (hα1 : α < 1 / 2) (hβ : 1 / 2 < β) (hθ0 : 0 < θMin)
    (hη0 : 0 ≤ η) (hη1 : η < 1) (hη : ∀ n, ηSeq n ≤ η)
    (hres : ∀ n, SatisfiesResidualCheck F (J n).toEuclideanLin (ηSeq n) (x n) (p n))
    (hunit : ∀ n, IsUnit (J n))
    (hinv : ∀ n, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (J n)⁻¹‖ ≤ M)
    (hupd_pre : ∀ n < Ns, (F (x n) = 0 ∧ x (n + 1) = x n) ∨
      (F (x n) ≠ 0 ∧ ∃ β_n,
        IsBacktrackingStep (meritPhi F) ((J n)ᵀ.toEuclideanLin (F (x n))) (x n) (p n)
          α εStar θMin θMax β_n ∧
        x (n + 1) = x n + β_n • p n))
    (hupd_unit : ∀ n ≥ Ns, x (n + 1) = x n + p n ∧
      meritPhi F (x n + p n) ≤ meritPhi F (x n) + α * ⟪(J n)ᵀ.toEuclideanLin (F (x n)), p n⟫_ℝ) :
    ∃ xStar : EuclideanSpace ℝ I,
      F xStar = 0 ∧ meritPhi F xStar = 0 ∧ Tendsto x atTop (𝓝 xStar) ∧
      (Tendsto ηSeq atTop (𝓝 0) →
        (∃ N : ℕ, ∀ n ≥ N,
          meritPhi F (x n) + β * ⟪(J n)ᵀ.toEuclideanLin (F (x n)), p n⟫_ℝ ≤
            meritPhi F (x n + p n) ∧
          meritPhi F (x n + p n) ≤
            meritPhi F (x n) + α * ⟪(J n)ᵀ.toEuclideanLin (F (x n)), p n⟫_ℝ) ∧
        (fun n ↦ x (n + 1) - xStar) =o[atTop] (fun n ↦ x n - xStar)) ∧
      ((∃ r > 0, ∃ L_J : ℝ≥0, LipschitzOnWith L_J (fderiv ℝ F) (Metric.ball xStar r)) →
        (ηSeq =O[atTop] (fun n ↦ ‖F (x n)‖ ^ 2) ∨ ηSeq =O[atTop] (fun n ↦ ‖F (x n)‖)) →
        (fun n ↦ ‖x (n + 1) - xStar‖) =O[atTop] (fun n ↦ ‖x n - xStar‖ ^ 2)) := by
  let M0 : ℝ := max M 0
  have hM0_nn : 0 ≤ M0 := le_max_right _ _
  have hinv0 : ∀ n, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (J n)⁻¹‖ ≤ M0 :=
    fun n ↦ (hinv n).trans (le_max_left _ _)
  let C : ℝ := M0 * (1 + η) / (α * (1 - η))
  have hC_nn : 0 ≤ C :=
    div_nonneg (mul_nonneg hM0_nn (by linarith)) (mul_pos hα0 (sub_pos.mpr hη1)).le
  have htele : ∀ n, ‖x (n + 1) - x n‖ ≤ C * (‖F (x n)‖ - ‖F (x (n + 1))‖) := fun n ↦ by
    by_cases hn : n < Ns
    · rcases hupd_pre n hn with ⟨_, hxEq⟩ | ⟨_, β_n, hbt, hxEq⟩
      · simp [hxEq]
      · rcases hbt with ⟨k, βTrial, h0, hk, hstep, harm⟩
        have hβ_pos : 0 < β_n := hk ▸ backtrackingStep_seq_pos_aux hθ0 h0 hstep k le_rfl
        rw [hxEq]
        exact armijo_step_dist_le_aux hα0 hη0 hη1 hM0_nn hβ_pos (hres n) (hη n) (hunit n)
          (hinv0 n) harm
    · obtain ⟨hxEq, harm⟩ := hupd_unit n (le_of_not_gt hn)
      have harm1 : meritPhi F (x n + (1 : ℝ) • p n) ≤
          meritPhi F (x n) + α * 1 * ⟪(J n)ᵀ.toEuclideanLin (F (x n)), p n⟫_ℝ := by
        simpa using harm
      have h1 := armijo_step_dist_le_aux hα0 hη0 hη1 hM0_nn zero_lt_one (hres n) (hη n) (hunit n)
        (hinv0 n) harm1
      simpa [hxEq] using h1
  have hsum : Summable (fun k ↦ dist (x k) (x (k + 1))) :=
    summable_of_sum_range_le (fun _ ↦ dist_nonneg) fun N ↦ by
      calc
        ∑ k ∈ Finset.range N, dist (x k) (x (k + 1))
            = ∑ k ∈ Finset.range N, ‖x (k + 1) - x k‖ :=
          Finset.sum_congr rfl fun k _ ↦ dist_comm (x k) (x (k + 1)) ▸ dist_eq_norm _ _
        _ ≤ ∑ k ∈ Finset.range N, C * (‖F (x k)‖ - ‖F (x (k + 1))‖) :=
          Finset.sum_le_sum fun k _ ↦ htele k
        _ = C * ∑ k ∈ Finset.range N, (‖F (x k)‖ - ‖F (x (k + 1))‖) := (Finset.mul_sum ..).symm
        _ = C * (‖F (x 0)‖ - ‖F (x N)‖) := by rw [Finset.sum_range_sub']
        _ ≤ C * ‖F (x 0)‖ := mul_le_mul_of_nonneg_left (sub_le_self _ (norm_nonneg _)) hC_nn
  obtain ⟨xStar, hxStar⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_summable_dist hsum)
  have hfderiv_eq : ∀ n, fderiv ℝ F (x n) = Matrix.toEuclideanCLM (𝕜 := ℝ) (J n) :=
    fun n ↦ (hDeriv n).fderiv
  have hres_fderiv : ∀ n,
      SatisfiesResidualCheck F (fderiv ℝ F (x n)).toLinearMap (ηSeq n) (x n) (p n) := fun n ↦ by
    have hlin : (fderiv ℝ F (x n)).toLinearMap = (J n).toEuclideanLin :=
      LinearMap.ext fun v ↦ by rw [hfderiv_eq n]; rfl
    rw [hlin]; exact hres n
  have hupd_ge : ∀ n ≥ Ns, x (n + 1) = x n + p n := fun n hn ↦ (hupd_unit n hn).1
  have hFxStar : F xStar = 0 :=
    root_eq_zero_of_unit_step_tendsto hF hupd_ge hres_fderiv hxStar hη1 (.of_forall hη)
  have hunit_star : ∃ e : EuclideanSpace ℝ I ≃L[ℝ] EuclideanSpace ℝ I,
      (e : EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I) = fderiv ℝ F xStar := by
    have hcontJ : Continuous (fderiv ℝ F) := (contDiff_one_iff_fderiv.mp hF).2
    have hlb : ∀ v : EuclideanSpace ℝ I, ‖v‖ ≤ M0 * ‖fderiv ℝ F xStar v‖ := fun v ↦ by
      have hvn : ∀ n, ‖v‖ ≤ M0 * ‖fderiv ℝ F (x n) v‖ := fun n ↦ by
        have hinv_v : (J n)⁻¹.toEuclideanLin ((J n).toEuclideanLin v) = v :=
          WithLp.ofLp_injective 2 <| by
            change (J n)⁻¹ *ᵥ ((J n) *ᵥ v.ofLp) = v.ofLp
            rw [Matrix.mulVec_mulVec,
              Matrix.nonsing_inv_mul (J n) ((J n).isUnit_iff_isUnit_det.mp (hunit n)),
              Matrix.one_mulVec]
        have heq : v = (Matrix.toEuclideanCLM (𝕜 := ℝ) (J n)⁻¹) (fderiv ℝ F (x n) v) := by
          rw [hfderiv_eq n, Matrix.toEuclideanCLM_apply, Matrix.toEuclideanCLM_apply, hinv_v]
        exact ((congrArg norm heq).le.trans
          ((Matrix.toEuclideanCLM (𝕜 := ℝ) (J n)⁻¹).le_opNorm _)).trans
          (mul_le_mul_of_nonneg_right (hinv0 n) (norm_nonneg _))
      have htend : Tendsto (fun n ↦ M0 * ‖fderiv ℝ F (x n) v‖) atTop
          (𝓝 (M0 * ‖fderiv ℝ F xStar v‖)) := by
        have hv_diff : Tendsto (fun n ↦ fderiv ℝ F (x n) v - fderiv ℝ F xStar v) atTop (𝓝 0) :=
          tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
            (fun n ↦ by simpa [sub_apply] using
              (fderiv ℝ F (x n) - fderiv ℝ F xStar).le_opNorm v)
            (by simpa using (((hcontJ.tendsto xStar).comp hxStar).sub_const
              (fderiv ℝ F xStar)).norm.mul_const ‖v‖))
        have hv_lim : Tendsto (fun n ↦ fderiv ℝ F (x n) v) atTop (𝓝 (fderiv ℝ F xStar v)) := by
          simpa using hv_diff.add_const (fderiv ℝ F xStar v)
        exact hv_lim.norm.const_mul M0
      exact ge_of_tendsto' htend hvn
    have hinj : Function.Injective (fderiv ℝ F xStar).toLinearMap := fun u w huw ↦ by
      have hsub : fderiv ℝ F xStar (u - w) = 0 := by
        simpa [map_sub, sub_eq_zero] using huw
      have h0 : ‖u - w‖ ≤ 0 := by simpa [hsub] using hlb (u - w)
      exact sub_eq_zero.mp (norm_le_zero_iff.mp h0)
    let eLin : EuclideanSpace ℝ I ≃ₗ[ℝ] EuclideanSpace ℝ I :=
      LinearEquiv.ofBijective (fderiv ℝ F xStar).toLinearMap
        ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
    exact ⟨eLin.toContinuousLinearEquiv, ContinuousLinearMap.ext fun _ ↦ rfl⟩
  refine ⟨xStar, hFxStar, (meritPhi_eq_zero_iff F xStar).mpr hFxStar, hxStar, ?_, ?_⟩
  · intro hη_lim
    obtain ⟨N, hN⟩ := eventually_goldstein_armijo_unit_step hF hxStar hFxStar hunit_star hη_lim
      hres_fderiv hα1 hβ
    have hadj_eq : ∀ n, (fderiv ℝ F (x n)).adjoint (F (x n)) =
        (J n)ᵀ.toEuclideanLin (F (x n)) := fun n ↦ by
      rw [hfderiv_eq n]
      have hadj : (Matrix.toEuclideanCLM (𝕜 := ℝ) (J n)).adjoint =
          Matrix.toEuclideanCLM (𝕜 := ℝ) (J n)ᵀ := by
        simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
          Matrix.adjoint_toEuclideanCLM (𝕜 := ℝ) (J n)
      rw [hadj, Matrix.toEuclideanCLM_apply]
    refine ⟨⟨N, fun n hn ↦ by simpa [hadj_eq n] using hN n hn⟩,
      (inexact_newton_superlinear_convergence hF hupd_ge hres_fderiv hxStar hunit_star hη_lim).2⟩
  · rintro ⟨r, hr, L_J, hLip⟩ hη_rate
    have hη_bigO : ηSeq =O[atTop] (fun n ↦ ‖F (x n)‖) := by
      rcases hη_rate with hsq | hlin
      · have hF0 : Tendsto (fun n ↦ F (x n)) atTop (𝓝 0) := by
          simpa [Function.comp_def, hFxStar] using
            ((hF.differentiable one_ne_zero).continuous.tendsto xStar).comp hxStar
        exact isBigO_norm_of_tendsto_zero_isBigO_sq hF0 hsq
      · exact hlin
    exact (inexact_newton_quadratic_convergence hF hr hLip hupd_ge hη hη1 hres_fderiv hxStar
      hunit_star hη_bigO).2

end CombinedGlobalSuperlinear

/-! ### 4. Subquadratic Convergence Counterexample for Non-Lipschitz Jacobians -/

section SubquadraticCounterexample

private noncomputable def cutoffQ₁ (s : ℝ) : ℝ :=
  if s ≤ 0 then 1 else (1 - s ^ 2) ^ 2

private noncomputable def cutoffQ₁' (s : ℝ) : ℝ :=
  if s ≤ 0 then 0 else -4 * s * (1 - s ^ 2)

private lemma continuous_cutoffQ₁ : Continuous cutoffQ₁ :=
  continuous_if_le continuous_id continuous_const continuousOn_const
    (by fun_prop : Continuous fun s : ℝ ↦ (1 - s ^ 2) ^ 2).continuousOn
    fun s hs ↦ by rw [hs]; norm_num

private lemma continuous_cutoffQ₁' : Continuous cutoffQ₁' :=
  continuous_if_le continuous_id continuous_const continuousOn_const
    (by fun_prop : Continuous fun s : ℝ ↦ -4 * s * (1 - s ^ 2)).continuousOn
    fun s hs ↦ by rw [hs]; ring

private lemma hasDerivAt_cutoffQ₁ (s : ℝ) : HasDerivAt cutoffQ₁ (cutoffQ₁' s) s := by
  refine hasDerivAt_of_hasDerivAt_of_ne' (x := 0) (fun y hy ↦ ?_)
    continuous_cutoffQ₁.continuousAt continuous_cutoffQ₁'.continuousAt s
  rcases lt_or_gt_of_ne hy with hy0 | hy0
  · rw [cutoffQ₁', ite_eq_left_iff.mpr fun nh ↦ absurd hy0.le nh]
    exact (hasDerivAt_const y (1 : ℝ)).congr_of_eventuallyEq <|
      eventuallyEq_iff_exists_mem.mpr ⟨Iio 0, isOpen_Iio.mem_nhds hy0, fun u hu ↦
        ite_eq_left_iff.mpr fun nh ↦ absurd (le_of_lt hu) nh⟩
  · rw [cutoffQ₁', ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hy0)]
    have h1 : HasDerivAt (fun u : ℝ ↦ 1 - u ^ 2) (-(2 * y)) y := by
      simpa using ((hasDerivAt_id y).pow 2).const_sub 1
    exact ((h1.pow 2).congr_deriv (by norm_num; ring)).congr_of_eventuallyEq <|
      eventuallyEq_iff_exists_mem.mpr ⟨Ioi 0, isOpen_Ioi.mem_nhds hy0, fun u hu ↦
        ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hu)⟩

private noncomputable def cutoffQ (s : ℝ) : ℝ :=
  if s ≤ 1 then cutoffQ₁ s else 0

private noncomputable def cutoffQ' (s : ℝ) : ℝ :=
  if s ≤ 1 then cutoffQ₁' s else 0

private lemma continuous_cutoffQ : Continuous cutoffQ :=
  continuous_if_le continuous_id continuous_const continuous_cutoffQ₁.continuousOn
    continuousOn_const fun s hs ↦ by rw [hs]; simp [cutoffQ₁]

private lemma continuous_cutoffQ' : Continuous cutoffQ' :=
  continuous_if_le continuous_id continuous_const continuous_cutoffQ₁'.continuousOn
    continuousOn_const fun s hs ↦ by rw [hs]; simp [cutoffQ₁']

private lemma hasDerivAt_cutoffQ (s : ℝ) : HasDerivAt cutoffQ (cutoffQ' s) s := by
  refine hasDerivAt_of_hasDerivAt_of_ne' (x := 1) (fun y hy ↦ ?_)
    continuous_cutoffQ.continuousAt continuous_cutoffQ'.continuousAt s
  rcases lt_or_gt_of_ne hy with hy1 | hy1
  · rw [cutoffQ', ite_eq_left_iff.mpr fun nh ↦ absurd hy1.le nh]
    exact (hasDerivAt_cutoffQ₁ y).congr_of_eventuallyEq <|
      eventuallyEq_iff_exists_mem.mpr ⟨Iio 1, isOpen_Iio.mem_nhds hy1, fun u hu ↦
        ite_eq_left_iff.mpr fun nh ↦ absurd (le_of_lt hu) nh⟩
  · rw [cutoffQ', ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hy1)]
    exact (hasDerivAt_const y (0 : ℝ)).congr_of_eventuallyEq <|
      eventuallyEq_iff_exists_mem.mpr ⟨Ioi 1, isOpen_Ioi.mem_nhds hy1, fun u hu ↦
        ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hu)⟩

private lemma cutoffQ_bounds (s : ℝ) : 0 ≤ cutoffQ s ∧ cutoffQ s ≤ 1 := by
  dsimp only [cutoffQ, cutoffQ₁]
  split_ifs with h1 h0
  · norm_num
  · have : 0 ≤ 1 - s ^ 2 := by nlinarith [lt_of_not_ge h0]
    exact ⟨by positivity, by nlinarith⟩
  · norm_num

private lemma abs_cutoffQ'_le (s : ℝ) : |cutoffQ' s| ≤ 4 := by
  dsimp only [cutoffQ', cutoffQ₁']
  split_ifs with h1 h0
  · norm_num
  · have h0' : 0 < s := lt_of_not_ge h0
    have h1m : 0 ≤ 1 - s ^ 2 := by nlinarith
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg s]
  · norm_num

private noncomputable def cutoffChi (t : ℝ) : ℝ :=
  cutoffQ ((t - 1 / 64) / (3 / 64))

private noncomputable def cutoffChi' (t : ℝ) : ℝ :=
  (64 / 3 : ℝ) * cutoffQ' ((t - 1 / 64) / (3 / 64))

private lemma continuous_cutoffChi : Continuous cutoffChi :=
  continuous_cutoffQ.comp ((continuous_id.sub continuous_const).div_const _)

private lemma continuous_cutoffChi' : Continuous cutoffChi' :=
  continuous_const.mul (continuous_cutoffQ'.comp ((continuous_id.sub continuous_const).div_const _))

private lemma hasDerivAt_cutoffChi (t : ℝ) : HasDerivAt cutoffChi (cutoffChi' t) t := by
  have hlin : HasDerivAt (fun u : ℝ ↦ (u - 1 / 64) / (3 / 64)) (64 / 3 : ℝ) t :=
    (((hasDerivAt_id t).sub_const (1 / 64 : ℝ)).div_const (3 / 64 : ℝ)).congr_deriv
      (by norm_num)
  exact ((hasDerivAt_cutoffQ _).comp t hlin).congr_deriv (by simp [cutoffChi', mul_comm])

private lemma cutoffChi_bounds (t : ℝ) : 0 ≤ cutoffChi t ∧ cutoffChi t ≤ 1 :=
  cutoffQ_bounds _

private lemma cutoffChi_of_le {t : ℝ} (ht : t ≤ 1 / 64) :
    cutoffChi t = 1 ∧ cutoffChi' t = 0 := by
  have hs : (t - 1 / 64) / (3 / 64) ≤ 0 := by linarith
  have hs1 : (t - 1 / 64) / (3 / 64) ≤ 1 := hs.trans zero_le_one
  dsimp only [cutoffChi, cutoffChi', cutoffQ, cutoffQ', cutoffQ₁, cutoffQ₁']
  rw [ite_eq_left_iff.mpr (fun nh ↦ absurd hs1 nh), ite_eq_left_iff.mpr (fun nh ↦ absurd hs nh),
    ite_eq_left_iff.mpr (fun nh ↦ absurd hs1 nh), ite_eq_left_iff.mpr (fun nh ↦ absurd hs nh)]
  norm_num

private lemma cutoffChi_of_ge {t : ℝ} (ht : 1 / 16 ≤ t) :
    cutoffChi t = 0 ∧ cutoffChi' t = 0 := by
  have hs : 1 ≤ (t - 1 / 64) / (3 / 64) := by linarith
  dsimp only [cutoffChi, cutoffChi', cutoffQ, cutoffQ', cutoffQ₁, cutoffQ₁']
  rcases eq_or_lt_of_le hs with h1 | h1
  · rw [← h1]; norm_num
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr h1)),
      ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr h1))]
    norm_num

private noncomputable def radialTheta (r : ℝ) : ℝ :=
  cutoffChi (r ^ 2) * Real.sqrt r

private noncomputable def radialTheta' (r : ℝ) : ℝ :=
  cutoffChi' (r ^ 2) * (2 * r) * Real.sqrt r + cutoffChi (r ^ 2) * (1 / (2 * Real.sqrt r))

private lemma continuous_radialTheta : Continuous radialTheta :=
  (continuous_cutoffChi.comp (continuous_id.pow 2)).mul Real.continuous_sqrt

private lemma continuousAt_radialTheta' {r : ℝ} (hr : 0 < r) : ContinuousAt radialTheta' r := by
  have hsqrt_ne : 2 * Real.sqrt r ≠ 0 := by positivity
  exact ((((continuous_cutoffChi'.comp (continuous_id.pow 2)).mul
      (continuous_const.mul continuous_id)).mul Real.continuous_sqrt).continuousAt).add
    ((continuous_cutoffChi.comp (continuous_id.pow 2)).continuousAt.mul
      (continuousAt_const.div (continuousAt_const.mul Real.continuous_sqrt.continuousAt) hsqrt_ne))

private lemma hasDerivAt_radialTheta {r : ℝ} (hr : 0 < r) :
    HasDerivAt radialTheta (radialTheta' r) r := by
  have hpow : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * r) r := by simpa using hasDerivAt_pow 2 r
  have h1 : HasDerivAt (fun u : ℝ ↦ cutoffChi (u ^ 2)) (cutoffChi' (r ^ 2) * (2 * r)) r := by
    simpa [Function.comp_def] using (hasDerivAt_cutoffChi (r ^ 2)).comp r hpow
  have h2 : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt r)) r := by
    simpa [one_div] using Real.hasDerivAt_sqrt hr.ne'
  exact (h1.mul h2).congr_deriv (by simp [radialTheta'])

private lemma mul_abs_radialTheta'_le {r : ℝ} (hr : 0 < r) : r * |radialTheta' r| ≤ 6 := by
  by_cases h14 : 1 / 4 ≤ r
  · have hge := cutoffChi_of_ge (show 1 / 16 ≤ r ^ 2 by nlinarith)
    simp [radialTheta', hge.1, hge.2]
  · have hr_lt : r < 1 / 4 := lt_of_not_ge h14
    have hsqrt_le : Real.sqrt r ≤ 1 / 2 := Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
    have hchi'_bd : |cutoffChi' (r ^ 2)| ≤ 256 / 3 := by
      rw [cutoffChi', abs_mul, abs_of_nonneg (by norm_num)]
      linarith [abs_cutoffQ'_le ((r ^ 2 - 1 / 64) / (3 / 64))]
    have h1 : |cutoffChi' (r ^ 2) * (2 * r) * Real.sqrt r| ≤
        (256 / 3) * (2 * r * Real.sqrt r) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * r),
        abs_of_nonneg (Real.sqrt_nonneg r), mul_assoc]
      exact mul_le_mul_of_nonneg_right hchi'_bd (by positivity)
    have h2 : |cutoffChi (r ^ 2) * (1 / (2 * Real.sqrt r))| ≤ 1 / (2 * Real.sqrt r) := by
      rw [abs_mul, abs_of_nonneg (cutoffChi_bounds _).1,
        abs_of_nonneg (by positivity : 0 ≤ 1 / (2 * Real.sqrt r))]
      exact mul_le_of_le_one_left (by positivity) (cutoffChi_bounds _).2
    have hdiv : r / (2 * Real.sqrt r) = Real.sqrt r / 2 := by
      have hsqrt_pos : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr
      field_simp [hsqrt_pos.ne']; nlinarith [Real.sq_sqrt hr.le]
    have hmul : r * |radialTheta' r| ≤ (512 / 3 : ℝ) * r ^ 2 * Real.sqrt r + Real.sqrt r / 2 := by
      have htri := mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add h1 h2)) hr.le
      rwa [show r * ((256 / 3) * (2 * r * Real.sqrt r) + 1 / (2 * Real.sqrt r)) =
        (512 / 3 : ℝ) * r ^ 2 * Real.sqrt r + r / (2 * Real.sqrt r) by ring, hdiv] at htri
    have hr2 : r ^ 2 ≤ 1 / 16 := by nlinarith
    have hterm1 : (512 / 3 : ℝ) * r ^ 2 * Real.sqrt r ≤ (512 / 3 : ℝ) * (1 / 16) * (1 / 2) :=
      mul_le_mul (by linarith) hsqrt_le (Real.sqrt_nonneg r) (by positivity)
    linarith

private noncomputable def perpVec (y : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-y.ofLp 1, y.ofLp 0]

private lemma norm2_sq_eq (v : EuclideanSpace ℝ (Fin 2)) :
    ‖v‖ ^ 2 = (v.ofLp 0) ^ 2 + (v.ofLp 1) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

private lemma norm_perpVec (y : EuclideanSpace ℝ (Fin 2)) : ‖perpVec y‖ = ‖y‖ := by
  have hsq : ‖perpVec y‖ ^ 2 = ‖y‖ ^ 2 := by
    rw [norm2_sq_eq, norm2_sq_eq]
    change (-y.ofLp 1) ^ 2 + (y.ofLp 0) ^ 2 = (y.ofLp 0) ^ 2 + (y.ofLp 1) ^ 2; ring
  nlinarith [norm_nonneg (perpVec y), norm_nonneg y]

private lemma inner_perpVec (y : EuclideanSpace ℝ (Fin 2)) : ⟪y, perpVec y⟫_ℝ = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  change (-y.ofLp 1) * y.ofLp 0 + y.ofLp 0 * y.ofLp 1 = 0; ring

private lemma perpVec_perpVec (y : EuclideanSpace ℝ (Fin 2)) : perpVec (perpVec y) = -y :=
  WithLp.ofLp_injective 2 (by ext i; fin_cases i <;> simp [perpVec])

private noncomputable def perpCLM : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  let lm : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := perpVec
      map_add' := fun u v ↦ WithLp.ofLp_injective 2 (by ext i; fin_cases i <;> simp [perpVec]; ring)
      map_smul' := fun c u ↦ WithLp.ofLp_injective 2 (by ext i; fin_cases i <;> simp [perpVec]) }
  lm.mkContinuous 1 fun y ↦ by rw [one_mul]; exact (norm_perpVec y).le

private noncomputable def rotCLM (φ : ℝ) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  Real.cos φ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) + Real.sin φ • perpCLM

private lemma continuous_rotCLM : Continuous rotCLM :=
  (Real.continuous_cos.smul continuous_const).add (Real.continuous_sin.smul continuous_const)

private lemma norm_rotCLM_apply (φ : ℝ) (y : EuclideanSpace ℝ (Fin 2)) : ‖rotCLM φ y‖ = ‖y‖ := by
  have hsq : ‖rotCLM φ y‖ ^ 2 = ‖y‖ ^ 2 := by
    rw [norm2_sq_eq, norm2_sq_eq]
    change (Real.cos φ * y.ofLp 0 + Real.sin φ * (-y.ofLp 1)) ^ 2 +
      (Real.cos φ * y.ofLp 1 + Real.sin φ * y.ofLp 0) ^ 2 = (y.ofLp 0) ^ 2 + (y.ofLp 1) ^ 2
    nlinarith [Real.sin_sq_add_cos_sq φ]
  nlinarith [norm_nonneg (rotCLM φ y), norm_nonneg y]

private lemma norm_rotCLM_le (φ : ℝ) : ‖rotCLM φ‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
    rw [one_mul]; exact (norm_rotCLM_apply φ v).le

private lemma rotCLM_neg_apply (φ : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    rotCLM (-φ) (rotCLM φ y) = y := by
  apply WithLp.ofLp_injective 2; ext i; fin_cases i
  · change Real.cos (-φ) * (Real.cos φ * y.ofLp 0 + Real.sin φ * (-y.ofLp 1)) +
      Real.sin (-φ) * (-(Real.cos φ * y.ofLp 1 + Real.sin φ * y.ofLp 0)) = y.ofLp 0
    rw [Real.cos_neg, Real.sin_neg]; linear_combination (y.ofLp 0) * Real.cos_sq_add_sin_sq φ
  · change Real.cos (-φ) * (Real.cos φ * y.ofLp 1 + Real.sin φ * y.ofLp 0) +
      Real.sin (-φ) * (Real.cos φ * y.ofLp 0 + Real.sin φ * (-y.ofLp 1)) = y.ofLp 1
    rw [Real.cos_neg, Real.sin_neg]; linear_combination (y.ofLp 1) * Real.cos_sq_add_sin_sq φ

private noncomputable def rotEquiv (φ : ℝ) :
    EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  ContinuousLinearEquiv.equivOfInverse (rotCLM φ) (rotCLM (-φ))
    (rotCLM_neg_apply φ) (fun v ↦ by simpa using rotCLM_neg_apply (-φ) v)

private noncomputable def shearCLM (y : EuclideanSpace ℝ (Fin 2)) (c : ℝ) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) + (c • innerSL ℝ y).smulRight (perpVec y)

private lemma shearCLM_apply (y : EuclideanSpace ℝ (Fin 2)) (c : ℝ)
    (h : EuclideanSpace ℝ (Fin 2)) : shearCLM y c h = h + (c * ⟪y, h⟫_ℝ) • perpVec y := by
  simp [shearCLM]

private lemma shearCLM_neg_left (y : EuclideanSpace ℝ (Fin 2)) (c : ℝ)
    (w : EuclideanSpace ℝ (Fin 2)) : shearCLM y (-c) (shearCLM y c w) = w := by
  have hinn : ⟪y, shearCLM y c w⟫_ℝ = ⟪y, w⟫_ℝ := by
    rw [shearCLM_apply, inner_add_right, real_inner_smul_right, inner_perpVec, mul_zero, add_zero]
  rw [shearCLM_apply, hinn, shearCLM_apply]; module

private noncomputable def shearEquiv (y : EuclideanSpace ℝ (Fin 2)) (c : ℝ) :
    EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  ContinuousLinearEquiv.equivOfInverse (shearCLM y c) (shearCLM y (-c))
    (shearCLM_neg_left y c) (fun w ↦ by simpa using shearCLM_neg_left y (-c) w)

private lemma norm_shearTerm_le (y h : EuclideanSpace ℝ (Fin 2)) (c : ℝ) :
    ‖(c * ⟪y, h⟫_ℝ) • perpVec y‖ ≤ ‖y‖ ^ 2 * |c| * ‖h‖ := by
  rw [norm_smul, Real.norm_eq_abs, abs_mul, norm_perpVec]
  have hcs := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm y h) (abs_nonneg c)) (norm_nonneg y)
  linarith [show |c| * (‖y‖ * ‖h‖) * ‖y‖ = ‖y‖ ^ 2 * |c| * ‖h‖ by ring]

private lemma norm_shearCLM_le (y : EuclideanSpace ℝ (Fin 2)) (c : ℝ) :
    ‖shearCLM y c‖ ≤ 1 + ‖y‖ ^ 2 * |c| :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h ↦ by
    rw [shearCLM_apply]; exact (norm_add_le h _).trans (by linarith [norm_shearTerm_le y h c])

private lemma norm_shearCLM_sub_id_le (y : EuclideanSpace ℝ (Fin 2)) (c : ℝ) :
    ‖shearCLM y c - ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))‖ ≤ ‖y‖ ^ 2 * |c| :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h ↦ by
    rw [sub_apply, shearCLM_apply, ContinuousLinearMap.id_apply, add_sub_cancel_left]
    exact norm_shearTerm_le y h c

private noncomputable def counterexampleF (y : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  rotCLM (radialTheta ‖y‖) y

private lemma hasFDerivAt_counterexampleF_zero :
    HasFDerivAt counterexampleF (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) 0 := by
  rw [hasFDerivAt_iff_tendsto]
  have hbd : ∀ y : EuclideanSpace ℝ (Fin 2),
      ‖y‖⁻¹ * ‖counterexampleF y - counterexampleF 0 - y‖ ≤ Real.sqrt ‖y‖ := fun y ↦ by
    by_cases hy : y = 0
    · simp [hy, counterexampleF]
    · have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
      let φ : ℝ := radialTheta ‖y‖
      have hsq : ‖counterexampleF y - y‖ ^ 2 = (2 - 2 * Real.cos φ) * ‖y‖ ^ 2 := by
        rw [norm2_sq_eq, norm2_sq_eq]
        change ((Real.cos φ * y.ofLp 0 + Real.sin φ * (-y.ofLp 1)) - y.ofLp 0) ^ 2 +
          ((Real.cos φ * y.ofLp 1 + Real.sin φ * y.ofLp 0) - y.ofLp 1) ^ 2 =
          (2 - 2 * Real.cos φ) * ((y.ofLp 0) ^ 2 + (y.ofLp 1) ^ 2)
        nlinarith [Real.sin_sq_add_cos_sq φ]
      have hφ_abs : |φ| ≤ Real.sqrt ‖y‖ := by
        rw [show φ = cutoffChi (‖y‖ ^ 2) * Real.sqrt ‖y‖ by rfl, abs_mul,
          abs_of_nonneg (cutoffChi_bounds _).1, abs_of_nonneg (Real.sqrt_nonneg _)]
        simpa using mul_le_mul_of_nonneg_right (cutoffChi_bounds (‖y‖ ^ 2)).2 (Real.sqrt_nonneg ‖y‖)
      have hφ_sq : φ ^ 2 ≤ ‖y‖ :=
        (sq_abs φ ▸ sq_le_sq' (by linarith [Real.sqrt_nonneg ‖y‖, abs_nonneg φ]) hφ_abs).trans_eq
          (Real.sq_sqrt hy_pos.le)
      have hle_sq : ‖counterexampleF y - y‖ ^ 2 ≤ (Real.sqrt ‖y‖ * ‖y‖) ^ 2 := by
        have hcos : 2 - 2 * Real.cos φ ≤ φ ^ 2 := by
          linarith [Real.one_sub_sq_div_two_le_cos (x := φ)]
        rw [hsq, show (Real.sqrt ‖y‖ * ‖y‖) ^ 2 = ‖y‖ * ‖y‖ ^ 2 by
          rw [mul_pow, Real.sq_sqrt hy_pos.le]]
        exact mul_le_mul_of_nonneg_right (hcos.trans hφ_sq) (sq_nonneg ‖y‖)
      have hle : ‖counterexampleF y - y‖ ≤ Real.sqrt ‖y‖ * ‖y‖ :=
        le_of_sq_le_sq hle_sq (by positivity)
      rw [show counterexampleF 0 = 0 by simp [counterexampleF], sub_zero]
      exact (mul_le_mul_of_nonneg_left hle (by positivity)).trans_eq (by field_simp [hy_pos.ne'])
  exact squeeze_zero (fun _ ↦ by positivity) (fun y ↦ by simpa [sub_zero] using hbd y) (by
    simpa [Function.comp_def] using
      (Real.continuous_sqrt.comp continuous_norm).tendsto (0 : EuclideanSpace ℝ (Fin 2)))

private lemma hasFDerivAt_counterexampleF_ne {y : EuclideanSpace ℝ (Fin 2)} (hy : y ≠ 0) :
    HasFDerivAt counterexampleF
      ((rotCLM (radialTheta ‖y‖)).comp (shearCLM y (radialTheta' ‖y‖ / ‖y‖))) y := by
  have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hnorm_d : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z‖)
      ((‖y‖⁻¹ : ℝ) • innerSL ℝ y) y := by
    have h1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ Real.sqrt (‖z‖ ^ 2))
        ((1 / (2 * Real.sqrt (‖y‖ ^ 2))) • (2 • innerSL ℝ y)) y := by
      simpa [Function.comp_def] using
        (Real.hasDerivAt_sqrt (sq_pos_of_pos hy_pos).ne').comp_hasFDerivAt y
          (hasStrictFDerivAt_norm_sq y).hasFDerivAt
    refine (h1.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun z ↦ (Real.sqrt_sq (norm_nonneg z)).symm)).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, innerSL_apply_apply,
      Real.sqrt_sq hy_pos.le]
    field_simp [hy_pos.ne']
  let c : ℝ := radialTheta' ‖y‖ / ‖y‖
  let dθ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := c • innerSL ℝ y
  have hθ_d : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ radialTheta ‖z‖) dθ y := by
    refine ((hasDerivAt_radialTheta hy_pos).comp_hasFDerivAt y hnorm_d).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ ?_)
    simp [dθ, c, div_eq_mul_inv, mul_assoc]
  let φ : ℝ := radialTheta ‖y‖
  have hcos_d : HasFDerivAt (fun z ↦ Real.cos (radialTheta ‖z‖)) ((-Real.sin φ) • dθ) y := by
    simpa [Function.comp_def] using (Real.hasDerivAt_cos φ).comp_hasFDerivAt y hθ_d
  have hsin_d : HasFDerivAt (fun z ↦ Real.sin (radialTheta ‖z‖)) ((Real.cos φ) • dθ) y := by
    simpa [Function.comp_def] using (Real.hasDerivAt_sin φ).comp_hasFDerivAt y hθ_d
  have hsum := (hcos_d.smul (hasFDerivAt_id y)).add (hsin_d.smul perpCLM.hasFDerivAt)
  refine (hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦ by
    ext i; simp [counterexampleF, rotCLM])).congr_fderiv (ContinuousLinearMap.ext fun h ↦ ?_)
  have hrot_perp : rotCLM φ (perpVec y) = (-Real.sin φ) • y + Real.cos φ • perpVec y := by
    rw [rotCLM, add_apply, smul_apply, smul_apply, ContinuousLinearMap.id_apply]
    change Real.cos φ • perpVec y + Real.sin φ • perpVec (perpVec y) = _
    rw [perpVec_perpVec]; module
  rw [ContinuousLinearMap.comp_apply, shearCLM_apply, map_add, map_smul, hrot_perp]
  simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply, id_eq,
    ContinuousLinearMap.smulRight_apply, rotCLM, smul_eq_mul]
  change (Real.cos φ • h + (-Real.sin φ * (c * ⟪y, h⟫_ℝ)) • y) +
      (Real.sin φ • perpVec h + (Real.cos φ * (c * ⟪y, h⟫_ℝ)) • perpVec y) =
    (Real.cos φ • h + Real.sin φ • perpVec h) +
      (c * ⟪y, h⟫_ℝ) • ((-Real.sin φ) • y + Real.cos φ • perpVec y)
  module

private lemma continuous_fderiv_counterexampleF : Continuous (fderiv ℝ counterexampleF) := by
  rw [continuous_iff_continuousAt]
  intro y
  by_cases hy : y = 0
  · subst hy
    rw [ContinuousAt, hasFDerivAt_counterexampleF_zero.fderiv, tendsto_iff_norm_sub_tendsto_zero]
    have hbd : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 8),
        ‖fderiv ℝ counterexampleF z - ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))‖ ≤
          ‖rotCLM (radialTheta ‖z‖) - ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))‖ +
            (1 / 2 : ℝ) * Real.sqrt ‖z‖ := fun z hz ↦ by
      by_cases hz0 : z = 0
      · subst hz0; rw [hasFDerivAt_counterexampleF_zero.fderiv, sub_self, norm_zero]; positivity
      · have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
        have hz_lt : ‖z‖ < 1 / 8 := by simpa [Metric.mem_ball, dist_zero_right] using hz
        rw [(hasFDerivAt_counterexampleF_ne hz0).fderiv]
        let Rz := rotCLM (radialTheta ‖z‖)
        let Sz := shearCLM z (radialTheta' ‖z‖ / ‖z‖)
        have hchi := cutoffChi_of_le (show ‖z‖ ^ 2 ≤ 1 / 64 by nlinarith)
        have hSz : ‖Sz - ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))‖ ≤
            (1 / 2 : ℝ) * Real.sqrt ‖z‖ := by
          refine (norm_shearCLM_sub_id_le z _).trans_eq ?_
          have hrth : radialTheta' ‖z‖ = 1 / (2 * Real.sqrt ‖z‖) := by
            simp [radialTheta', hchi.1, hchi.2]
          rw [hrth, abs_div, abs_of_pos hz_pos, abs_of_nonneg (by positivity)]
          field_simp [hz_pos.ne', (Real.sqrt_pos.mpr hz_pos).ne']
          nlinarith [Real.sq_sqrt hz_pos.le]
        have hcomp : ‖Rz.comp (Sz - ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))‖ ≤
            (1 / 2 : ℝ) * Real.sqrt ‖z‖ :=
          (ContinuousLinearMap.opNorm_comp_le Rz _).trans
            ((mul_le_mul (norm_rotCLM_le _) hSz (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
        have hsplit : Rz.comp Sz - ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) =
            (Rz - ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) +
              Rz.comp (Sz - ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) := by ext v; simp
        exact (hsplit ▸ norm_add_le _ _).trans (add_le_add le_rfl hcomp)
    have hrot0 : rotCLM 0 = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := by
      ext v; simp [rotCLM]
    have hg1 : Tendsto (fun z : EuclideanSpace ℝ (Fin 2) ↦
        ‖rotCLM (radialTheta ‖z‖) - ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))‖)
        (𝓝 0) (𝓝 0) := by
      have hcont : Continuous fun z : EuclideanSpace ℝ (Fin 2) ↦
          ‖rotCLM (radialTheta ‖z‖) - ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))‖ :=
        ((continuous_rotCLM.comp (continuous_radialTheta.comp continuous_norm)).sub
          continuous_const).norm
      simpa [radialTheta, hrot0] using hcont.tendsto (0 : EuclideanSpace ℝ (Fin 2))
    have hg2 : Tendsto (fun z : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * Real.sqrt ‖z‖)
        (𝓝 0) (𝓝 0) := by
      simpa using ((Real.continuous_sqrt.comp continuous_norm).tendsto
        (0 : EuclideanSpace ℝ (Fin 2))).const_mul (1 / 2 : ℝ)
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
      (Filter.eventually_of_mem (Metric.ball_mem_nhds 0 (by norm_num)) hbd) ?_
    simpa using hg1.add hg2
  · have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
    have heq : fderiv ℝ counterexampleF =ᶠ[𝓝 y] fun z ↦
        (rotCLM (radialTheta ‖z‖)).comp (shearCLM z (radialTheta' ‖z‖ / ‖z‖)) :=
      Filter.eventually_of_mem (isOpen_ne.mem_nhds hy) fun z hz ↦
        (hasFDerivAt_counterexampleF_ne hz).fderiv
    refine ContinuousAt.congr ?_ heq.symm
    have hc_at : ContinuousAt (fun z ↦ radialTheta' ‖z‖ / ‖z‖) y :=
      ((continuousAt_radialTheta' hy_pos).comp continuous_norm.continuousAt).div
        continuous_norm.continuousAt hy_pos.ne'
    have hsmul_at : ContinuousAt (fun z ↦ (radialTheta' ‖z‖ / ‖z‖) • innerSL ℝ z) y :=
      hc_at.smul (innerSL ℝ : EuclideanSpace ℝ (Fin 2) →L[ℝ] _).continuous.continuousAt
    exact
      ((continuous_rotCLM.comp (continuous_radialTheta.comp continuous_norm)).continuousAt).clm_comp
        (continuousAt_const.add (isBoundedBilinearMap_smulRight.continuous.continuousAt.comp
          (hsmul_at.prodMk perpCLM.continuous.continuousAt)))

/-- Counterexample showing that global `C^1` and Lipschitzness of `F`, uniform global
invertibility and boundedness of `fderiv ℝ F` and `(fderiv ℝ F)⁻¹`, and global smoothness of
`meritPhi F` with `0`-Lipschitz Hessian (`fderiv ℝ (fderiv ℝ (meritPhi F))`), without local
Lipschitzness of `fderiv ℝ F`, allow subquadratic convergence of exact Newton steps: on
`EuclideanSpace ℝ (Fin 2)`, the radial rotation angle `θ(y) = χ(‖y‖ ^ 2) * √‖y‖` (with `C^1`
cutoff `χ = 1` for `‖y‖ ≤ 1 / 8` and `χ = 0` for `‖y‖ ≥ 1 / 4`) gives a `C^1`, globally Lipschitz
map `F` (`F y = rot (√‖y‖) y` for `‖y‖ ≤ 1 / 8` and `F y = y` for `‖y‖ ≥ 1 / 4`) satisfying
`meritPhi F y = (1 / 2) * ‖y‖ ^ 2` identically (constant Hessian `∇²φ = I`), `F 0 = 0`,
`DF(0) = I`, and uniform bounds on `‖DF(y)‖` and `‖DF(y)⁻¹‖`, yet exact Newton steps (`η_n = 0`,
satisfying Goldstein–Armijo with `α = 1 / 4 < 1 / 2 < 3 / 4 = β`) from `‖x₀‖ = 1 / 16` give
`‖x_{n+1}‖ = (1 / 2) * ‖x_n‖ * √‖x_n‖ > 0` with `x_n → 0`, refuting quadratic convergence. -/
theorem exact_newton_non_lipschitz_jacobian_subquadratic_counterexample :
    ∃ (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (x p : ℕ → EuclideanSpace ℝ (Fin 2)),
      F 0 = 0 ∧ (∀ y, meritPhi F y = (1 / 2 : ℝ) * ‖y‖ ^ 2) ∧
      TauCeti.HasLipschitzGrad 1 (meritPhi F) id ∧ ContDiff ℝ 2 (meritPhi F) ∧
      LipschitzWith 0 (fderiv ℝ (fderiv ℝ (meritPhi F))) ∧
      ContDiff ℝ 1 F ∧ (∃ L_F : NNReal, LipschitzWith L_F F) ∧
      (∃ C₁ C₂ : ℝ, ∀ y, ∃ e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2),
        (e : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) = fderiv ℝ F y ∧
        ‖(e : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))‖ ≤ C₁ ∧
        ‖(e.symm : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))‖ ≤ C₂) ∧
      HasFDerivAt F (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) 0 ∧
      (∀ n, x n ≠ 0) ∧ (∀ n, DifferentiableAt ℝ F (x n)) ∧
      (∀ n, SatisfiesResidualCheck F (fderiv ℝ F (x n)).toLinearMap 0 (x n) (p n)) ∧
      (∀ n, x (n + 1) = x n + p n) ∧
      (∀ n, meritPhi F (x n) + (3 / 4 : ℝ) * ⟪x n, p n⟫_ℝ ≤ meritPhi F (x n + p n) ∧
        meritPhi F (x n + p n) ≤ meritPhi F (x n) + (1 / 4 : ℝ) * ⟪x n, p n⟫_ℝ) ∧
      Tendsto x atTop (𝓝 0) ∧
      ¬ ((fun n ↦ ‖x (n + 1)‖) =O[atTop] (fun n ↦ ‖x n‖ ^ 2)) := by
  have hF0 : counterexampleF 0 = 0 := by simp [counterexampleF]
  have hphi_eq : ∀ y, meritPhi counterexampleF y = (1 / 2 : ℝ) * ‖y‖ ^ 2 := fun y ↦ by
    rw [meritPhi_def, counterexampleF, norm_rotCLM_apply]
  have hphi_smooth : TauCeti.HasLipschitzGrad 1 (meritPhi counterexampleF) id := by
    rw [show meritPhi counterexampleF = fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2 / 2 by
      ext y; rw [hphi_eq]; ring]
    exact TauCeti.hasLipschitzGrad_half_norm_sq
  have hphi_c2 : ContDiff ℝ 2 (meritPhi counterexampleF) := by
    rw [show meritPhi counterexampleF = fun y : EuclideanSpace ℝ (Fin 2) ↦
        (1 / 2 : ℝ) * ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) y) ^ 2 +
          (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) y) ^ 2) by
      ext y; rw [hphi_eq, norm2_sq_eq]; rfl]
    exact contDiff_const.mul (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.pow 2).add
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.pow 2))
  have hphi_hess_lip : LipschitzWith 0 (fderiv ℝ (fderiv ℝ (meritPhi counterexampleF))) := by
    have hf1 : fderiv ℝ (meritPhi counterexampleF) = fun y ↦ innerSL ℝ y :=
      funext fun y ↦ (hphi_smooth.hasFDerivAt y).fderiv
    rw [hf1, show fderiv ℝ (fun y ↦ innerSL ℝ y) = fun _ ↦
      (innerSL ℝ : EuclideanSpace ℝ (Fin 2) →L[ℝ] _) from funext fun y ↦
        (ContinuousLinearMap.hasFDerivAt (innerSL ℝ (E := EuclideanSpace ℝ (Fin 2)))).fderiv]
    exact LipschitzWith.const _
  have hF_diff : Differentiable ℝ counterexampleF := fun y ↦ by
    by_cases hy : y = 0
    · subst hy; exact hasFDerivAt_counterexampleF_zero.differentiableAt
    · exact (hasFDerivAt_counterexampleF_ne hy).differentiableAt
  have hF_c1 : ContDiff ℝ 1 counterexampleF :=
    contDiff_one_iff_fderiv.mpr ⟨hF_diff, continuous_fderiv_counterexampleF⟩
  have hF_unif_equiv : ∃ C₁ C₂ : ℝ, ∀ y,
      ∃ e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2),
        (e : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) =
          fderiv ℝ counterexampleF y ∧
        ‖(e : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))‖ ≤ C₁ ∧
        ‖(e.symm : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))‖ ≤ C₂ := by
    refine ⟨7, 7, fun y ↦ ?_⟩
    by_cases hy : y = 0
    · subst hy
      have hid : ‖ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))‖ ≤ 7 :=
        ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v ↦ by
          rw [ContinuousLinearMap.id_apply]; linarith [norm_nonneg v]
      refine ⟨ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 2)), ?_, ?_, ?_⟩
      · rw [ContinuousLinearEquiv.coe_refl, hasFDerivAt_counterexampleF_zero.fderiv]
      · simpa only [ContinuousLinearEquiv.coe_refl] using hid
      · simpa only [ContinuousLinearEquiv.refl_symm, ContinuousLinearEquiv.coe_refl] using hid
    · have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
      let c : ℝ := radialTheta' ‖y‖ / ‖y‖
      let e := (shearEquiv y c).trans (rotEquiv (radialTheta ‖y‖))
      have hc_bd : ‖y‖ ^ 2 * |c| ≤ 6 := by
        have h1 : ‖y‖ ^ 2 * |c| = ‖y‖ * |radialTheta' ‖y‖| := by
          simp only [c, abs_div, abs_of_pos hy_pos]; field_simp [hy_pos.ne']
        exact h1 ▸ mul_abs_radialTheta'_le hy_pos
      have he_coe : (e : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) =
          (rotCLM (radialTheta ‖y‖)).comp (shearCLM y c) := rfl
      have he_symm : (e.symm : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) =
          (shearCLM y (-c)).comp (rotCLM (-(radialTheta ‖y‖))) := rfl
      refine ⟨e, by rw [he_coe, (hasFDerivAt_counterexampleF_ne hy).fderiv], ?_, ?_⟩
      · rw [he_coe]
        have hS : ‖shearCLM y c‖ ≤ 7 := (norm_shearCLM_le y c).trans (by linarith [hc_bd])
        exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
          ((mul_le_mul (norm_rotCLM_le _) hS (norm_nonneg _) zero_le_one).trans (by norm_num))
      · rw [he_symm]
        have hS : ‖shearCLM y (-c)‖ ≤ 7 := by
          have h1 := norm_shearCLM_le y (-c); rw [abs_neg] at h1; linarith [hc_bd]
        exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
          ((mul_le_mul hS (norm_rotCLM_le _) (norm_nonneg _) (by positivity)).trans (by norm_num))
  have hF_lip : ∃ L_F : NNReal, LipschitzWith L_F counterexampleF := by
    rcases hF_unif_equiv with ⟨C₁, _, hbd⟩
    refine ⟨Real.toNNReal (max C₁ 0), lipschitzWith_of_nnNorm_fderiv_le hF_diff fun y ↦ ?_⟩
    rcases hbd y with ⟨e, he, hle, _⟩
    change ‖fderiv ℝ counterexampleF y‖ ≤ (Real.toNNReal (max C₁ 0) : ℝ)
    rw [← he, Real.coe_toNNReal _ (le_max_right _ _)]
    exact hle.trans (le_max_left _ _)
  let x : ℕ → EuclideanSpace ℝ (Fin 2) :=
    Nat.rec (WithLp.toLp 2 ![(1 / 16 : ℝ), 0])
      (fun _ prev ↦ ((1 / 2 : ℝ) * Real.sqrt ‖prev‖) • perpVec prev)
  let p : ℕ → EuclideanSpace ℝ (Fin 2) :=
    fun n ↦ -x n + ((1 / 2 : ℝ) * Real.sqrt ‖x n‖) • perpVec (x n)
  have hupd : ∀ n, x (n + 1) = x n + p n := fun n ↦ by
    change ((1 / 2 : ℝ) * Real.sqrt ‖x n‖) • perpVec (x n) =
      x n + (-x n + ((1 / 2 : ℝ) * Real.sqrt ‖x n‖) • perpVec (x n)); abel
  have hnorm_next : ∀ n, ‖x (n + 1)‖ = (1 / 2 : ℝ) * ‖x n‖ * Real.sqrt ‖x n‖ := fun n ↦ by
    change ‖((1 / 2 : ℝ) * Real.sqrt ‖x n‖) • perpVec (x n)‖ =
      (1 / 2 : ℝ) * ‖x n‖ * Real.sqrt ‖x n‖
    rw [norm_smul, Real.norm_of_nonneg (by positivity), norm_perpVec]; ring
  have hx0_norm : ‖x 0‖ = 1 / 16 := by
    have hsq : ‖x 0‖ ^ 2 = (1 / 16 : ℝ) ^ 2 := by
      rw [norm2_sq_eq]; change (1 / 16 : ℝ) ^ 2 + 0 ^ 2 = (1 / 16 : ℝ) ^ 2; ring
    nlinarith [norm_nonneg (x 0)]
  have hx_bounds : ∀ n, 0 < ‖x n‖ ∧ ‖x n‖ ≤ (1 / 2 : ℝ) ^ (n + 4) := fun n ↦ by
    induction n with
    | zero => rw [hx0_norm]; norm_num
    | succ n ih =>
      rcases ih with ⟨hpos, hle⟩
      rw [hnorm_next n]; refine ⟨by positivity, ?_⟩
      have hsqrt_le : Real.sqrt ‖x n‖ ≤ 1 :=
        Real.sqrt_le_one.mpr (hle.trans (pow_le_one₀ (by norm_num) (by norm_num)))
      have h1 : (1 / 2 : ℝ) * ‖x n‖ * Real.sqrt ‖x n‖ ≤ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (n + 4) := by
        nlinarith [hpos, hsqrt_le]
      exact h1.trans_eq <|
        (show n + 1 + 4 = (n + 4) + 1 by omega) ▸ (pow_succ' (1 / 2 : ℝ) (n + 4)).symm
  have hx_ne : ∀ n, x n ≠ 0 := fun n ↦ norm_ne_zero_iff.mp (hx_bounds n).1.ne'
  have hx_le_16 : ∀ n, ‖x n‖ ≤ 1 / 16 := fun n ↦
    (hx_bounds n).2.trans ((pow_le_pow_of_le_one (a := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
      (by omega : 4 ≤ n + 4)).trans_eq (by norm_num))
  have hx_lim : Tendsto x atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun n ↦ norm_nonneg (x n))
      (fun n ↦ (hx_bounds n).2)
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).comp
        (tendsto_add_atTop_nat 4)))
  have hinner_xp : ∀ n, ⟪x n, p n⟫_ℝ = -(‖x n‖ ^ 2) := fun n ↦ by
    simp only [p]
    rw [inner_add_right, inner_neg_right, real_inner_self_eq_norm_sq, real_inner_smul_right,
      inner_perpVec, mul_zero, add_zero]
  have hres_n : ∀ n,
      SatisfiesResidualCheck counterexampleF (fderiv ℝ counterexampleF (x n)).toLinearMap 0
        (x n) (p n) := fun n ↦ by
    rw [satisfiesResidualCheck_iff, zero_mul, ContinuousLinearMap.coe_coe,
      (hasFDerivAt_counterexampleF_ne (hx_ne n)).fderiv]
    have hxn_pos : 0 < ‖x n‖ := (hx_bounds n).1
    have hchi := cutoffChi_of_le (show ‖x n‖ ^ 2 ≤ 1 / 64 by nlinarith [hx_le_16 n])
    have hcoeff : (radialTheta' ‖x n‖ / ‖x n‖) * ⟪x n, p n⟫_ℝ =
        -((1 / 2 : ℝ) * Real.sqrt ‖x n‖) := by
      rw [show radialTheta' ‖x n‖ = 1 / (2 * Real.sqrt ‖x n‖) by
        simp [radialTheta', hchi.1, hchi.2], hinner_xp n]
      field_simp [hxn_pos.ne', (Real.sqrt_pos.mpr hxn_pos).ne']
      nlinarith [Real.sq_sqrt hxn_pos.le]
    have hshear : shearCLM (x n) (radialTheta' ‖x n‖ / ‖x n‖) (p n) = -(x n) := by
      rw [shearCLM_apply, hcoeff]; simp only [p]; module
    rw [ContinuousLinearMap.comp_apply, hshear, map_neg, counterexampleF, neg_add_cancel,
      norm_zero]
  have hgold_n : ∀ n,
      meritPhi counterexampleF (x n) + (3 / 4 : ℝ) * ⟪x n, p n⟫_ℝ ≤
          meritPhi counterexampleF (x n + p n) ∧
        meritPhi counterexampleF (x n + p n) ≤
          meritPhi counterexampleF (x n) + (1 / 4 : ℝ) * ⟪x n, p n⟫_ℝ := fun n ↦ by
    rw [← hupd n, hphi_eq, hphi_eq, hinner_xp n, hnorm_next n]
    have hsq : ((1 / 2 : ℝ) * ‖x n‖ * Real.sqrt ‖x n‖) ^ 2 = (1 / 4 : ℝ) * ‖x n‖ ^ 3 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (hx_bounds n).1.le]; ring
    have hxn_le : ‖x n‖ ≤ 1 / 16 := hx_le_16 n
    rw [hsq]; constructor <;> nlinarith [sq_nonneg ‖x n‖]
  have hnot_quad : ¬ ((fun n ↦ ‖x (n + 1)‖) =O[atTop] (fun n ↦ ‖x n‖ ^ 2)) := by
    intro hbigO
    obtain ⟨C, hC⟩ := hbigO.bound
    have hC_pos : 0 < max C 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hbound_pos : 0 < 1 / (4 * max C 1) := div_pos zero_lt_one (by positivity)
    have hev_small : ∀ᶠ n in atTop, ‖x n‖ < (1 / (4 * max C 1)) ^ 2 :=
      (show Tendsto (fun n ↦ ‖x n‖) atTop (𝓝 0) by simpa using hx_lim.norm).eventually
        (Iio_mem_nhds (sq_pos_of_pos hbound_pos))
    obtain ⟨n, hC_n, hsmall⟩ := (hC.and hev_small).exists
    rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (sq_nonneg _),
      hnorm_next n] at hC_n
    have hxn_pos : 0 < ‖x n‖ := (hx_bounds n).1
    have hsqrt_pos : 0 < Real.sqrt ‖x n‖ := Real.sqrt_pos.mpr hxn_pos
    have hsqrt_lt : Real.sqrt ‖x n‖ < 1 / (4 * max C 1) := (Real.sqrt_lt' hbound_pos).mpr hsmall
    have h1 := hC_n.trans (mul_le_mul_of_nonneg_right (le_max_left C 1) (sq_nonneg _))
    have h2 : (1 / 2 : ℝ) * Real.sqrt ‖x n‖ ≤ max C 1 * ‖x n‖ := by nlinarith [hxn_pos]
    have h3 : (1 / 2 : ℝ) ≤ max C 1 * Real.sqrt ‖x n‖ := by
      nlinarith [hsqrt_pos, h2, Real.mul_self_sqrt hxn_pos.le]
    have h4 : max C 1 * Real.sqrt ‖x n‖ < 1 / 4 :=
      (mul_lt_mul_of_pos_left hsqrt_lt hC_pos).trans_eq (by field_simp [hC_pos.ne'])
    linarith
  exact ⟨counterexampleF, x, p, hF0, hphi_eq, hphi_smooth, hphi_c2, hphi_hess_lip, hF_c1, hF_lip,
    hF_unif_equiv, hasFDerivAt_counterexampleF_zero, hx_ne, (fun n ↦ hF_diff (x n)), hres_n, hupd,
    hgold_n, hx_lim, hnot_quad⟩

end SubquadraticCounterexample

end Papers.arxiv_2210_12573
