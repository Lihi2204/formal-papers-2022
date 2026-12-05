module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Longfei Gao, "Strongly Imposing the Free
   Surface Boundary Condition for Wave Equations with Finite Difference Operators",
   arXiv:2209.00713, https://arxiv.org/abs/2209.00713, DOI: https://doi.org/10.1137/22m1519572.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# One-Dimensional Wave Equations with Staggered SBP-SAT and Strong Free-Surface Operators

This module formalizes in Lean under standard Lean axioms the one-dimensional continuous and
semi-discretized wave equations on staggered grids, comparing weak simultaneous-approximation-term
(SAT) imposition and strong operator-level imposition of the free-surface boundary condition.
Concrete fourth-order extrapolating staggered SBP matrices live in
`Papers.arxiv_2209_00713.ExtrapolatingSBP`.

## Main declarations

* `Papers.arxiv_2209_00713.IsOneDimWaveSolution`, `Papers.arxiv_2209_00713.continuousEnergy1D`,
  `Papers.arxiv_2209_00713.hasDerivAt_continuousEnergy1D`,
  `Papers.arxiv_2209_00713.continuousEnergy1D_conserved_of_freeSurface`: continuous 1D wave
  system, physical energy, boundary-flux derivative, and free-surface energy conservation.
* `Papers.arxiv_2209_00713.manufacturedSigma1D`, `Papers.arxiv_2209_00713.manufacturedVel1D`,
  `Papers.arxiv_2209_00713.isOneDimWaveSolution_manufactured`,
  `Papers.arxiv_2209_00713.continuousEnergy1D_manufactured`: smooth standing-wave manufactured
  solution on `[0, 1]` with constant energy `1 / 4`.
* `Papers.arxiv_2209_00713.sbpQ`, `Papers.arxiv_2209_00713.weakDiffN`,
  `Papers.arxiv_2209_00713.zeroBoundaryRows`, `Papers.arxiv_2209_00713.zeroBoundaryCols`,
  `Papers.arxiv_2209_00713.zeroBoundaryDiag`, `Papers.arxiv_2209_00713.discreteEnergy1D`,
  `Papers.arxiv_2209_00713.hasDerivAt_discreteEnergy1D_inhomogeneous_sat`,
  `Papers.arxiv_2209_00713.discreteEnergy1D_conserved_weak_sat`,
  `Papers.arxiv_2209_00713.discreteEnergy1D_conserved_strong`,
  `Papers.arxiv_2209_00713.strong_preserves_boundary_sigma`: staggered SBP energy theory, modular
  SAT boundary-data coupling, weak SAT conservation, strong boundary conservation, and exact
  boundary-stress preservation.

## Source correspondence

* Section 2.1: `\label{1D_wave_equation}` ->
  `IsOneDimWaveSolution`; `\label{1D_continuous_energy}` -> `continuousEnergy1D`;
  `\label{1D_continuous_energy_derivative}` -> `hasDerivAt_continuousEnergy1D`,
  `hasDerivAt_continuousEnergy1D_freeSurface`, `continuousEnergy1D_conserved_of_freeSurface`;
  `\label{1D_semi_discretized_extrapolating_wo_SATs}` and `\label{1D_discrete_energy}` ->
  `discreteEnergy1D`, `hasDerivAt_discreteEnergy1D_wo_sat`; `\label{1D_Q_definition}` and
  `\label{1D_Q_property}` -> `sbpQ`; `\label{1D_discrete_energy_derivative_boundary}` ->
  `hasDerivAt_discreteEnergy1D_boundary`; `\label{1D_semi_discretized_extrapolating_with_SATs}` ->
  `weakDiffN`, `sbpQ_weakDiffN_eq_zero`, `hasDerivAt_discreteEnergy1D_weak_sat`,
  `discreteEnergy1D_conserved_weak_sat`; Remark 1 ->
  `hasDerivAt_discreteEnergy1D_inhomogeneous_sat`.
* Section 2.3: `\label{Q_1D_property_strong}` ->
  `zeroBoundaryRows`, `zeroBoundaryCols`, `zeroBoundaryDiag`, `sbpQ_strong_eq_zero`,
  `sbpQ_strong_eq_zero_of_boundary_form`, `hasDerivAt_discreteEnergy1D_strong`,
  `discreteEnergy1D_conserved_strong`, `strong_preserves_boundary_sigma`.
* Supplementary Section S7:
  `\label{smooth_manufactured_solution}` -> `manufacturedSigma1D`, `manufacturedVel1D`,
  `isOneDimWaveSolution_manufactured`, `continuousEnergy1D_manufactured`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology Interval Matrix

namespace Papers.arxiv_2209_00713

/-! ### Part 1: Continuous 1D Wave System, Energy Balance, and Manufactured Solution -/

/-- A pair `(v, σ)` solves the 1D first-order wave system on `[xL, xR]` with density `ρ`, wave speed
`c`, and sources `(sv, sσ)` when `ρ > 0`, `c > 0`, `ρ ∂_t v = ∂_x σ + sv`, and
`(1 / (ρ c^2)) ∂_t σ = ∂_x v + sσ` pointwise for all `t : ℝ` and `x ∈ [xL, xR]`. -/
def IsOneDimWaveSolution (ρ c : ℝ → ℝ) (sv sσ v σ : ℝ → ℝ → ℝ) (xL xR : ℝ) : Prop :=
  ∀ t : ℝ, ∀ x ∈ Set.Icc xL xR, 0 < ρ x ∧ 0 < c x ∧
    ∃ vt vx σt σx : ℝ,
      HasDerivAt (fun τ ↦ v τ x) vt t ∧ HasDerivAt (v t) vx x ∧
      HasDerivAt (fun τ ↦ σ τ x) σt t ∧ HasDerivAt (σ t) σx x ∧
      ρ x * vt = σx + sv t x ∧ (1 / (ρ x * (c x) ^ 2)) * σt = vx + sσ t x

theorem isOneDimWaveSolution_def (ρ c : ℝ → ℝ) (sv sσ v σ : ℝ → ℝ → ℝ) (xL xR : ℝ) :
    IsOneDimWaveSolution ρ c sv sσ v σ xL xR ↔
      ∀ t : ℝ, ∀ x ∈ Set.Icc xL xR, 0 < ρ x ∧ 0 < c x ∧
        ∃ vt vx σt σx : ℝ,
          HasDerivAt (fun τ ↦ v τ x) vt t ∧ HasDerivAt (v t) vx x ∧
          HasDerivAt (fun τ ↦ σ τ x) σt t ∧ HasDerivAt (σ t) σx x ∧
          ρ x * vt = σx + sv t x ∧ (1 / (ρ x * (c x) ^ 2)) * σt = vx + sσ t x := Iff.rfl

/-- Continuous physical energy `(1/2) ∫ ρ v^2 dx + (1/2) ∫ (1 / (ρ c^2)) σ^2 dx` on `[xL, xR]`. -/
noncomputable def continuousEnergy1D (ρ c : ℝ → ℝ) (xL xR : ℝ) (v σ : ℝ → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (∫ x in xL..xR, ρ x * (v x) ^ 2) +
    (1 / 2 : ℝ) * (∫ x in xL..xR, (1 / (ρ x * (c x) ^ 2)) * (σ x) ^ 2)

theorem continuousEnergy1D_def (ρ c : ℝ → ℝ) (xL xR : ℝ) (v σ : ℝ → ℝ) :
    continuousEnergy1D ρ c xL xR v σ = (1 / 2 : ℝ) * (∫ x in xL..xR, ρ x * (v x) ^ 2) +
      (1 / 2 : ℝ) * (∫ x in xL..xR, (1 / (ρ x * (c x) ^ 2)) * (σ x) ^ 2) := rfl

@[simp, grind =]
theorem continuousEnergy1D_zero (ρ c : ℝ → ℝ) (xL xR : ℝ) :
    continuousEnergy1D ρ c xL xR 0 0 = 0 := by simp [continuousEnergy1D]

@[simp, grind =]
theorem continuousEnergy1D_same (ρ c : ℝ → ℝ) (x : ℝ) (v σ : ℝ → ℝ) :
    continuousEnergy1D ρ c x x v σ = 0 := by simp [continuousEnergy1D]

/-- Nonnegativity of `continuousEnergy1D` when `xL ≤ xR` and `0 ≤ ρ` on `[xL, xR]`. -/
theorem continuousEnergy1D_nonneg {ρ c : ℝ → ℝ} {xL xR : ℝ} (hx : xL ≤ xR)
    (hρ : ∀ x ∈ Set.Icc xL xR, 0 ≤ ρ x) (v σ : ℝ → ℝ) :
    0 ≤ continuousEnergy1D ρ c xL xR v σ := by
  rw [continuousEnergy1D_def]
  have h1 : 0 ≤ ∫ x in xL..xR, ρ x * (v x) ^ 2 :=
    intervalIntegral.integral_nonneg hx fun x hxI ↦ mul_nonneg (hρ x hxI) (sq_nonneg (v x))
  have h2 : 0 ≤ ∫ x in xL..xR, (1 / (ρ x * (c x) ^ 2)) * (σ x) ^ 2 :=
    intervalIntegral.integral_nonneg hx fun x hxI ↦
      mul_nonneg (div_nonneg zero_le_one (mul_nonneg (hρ x hxI) (sq_nonneg (c x))))
        (sq_nonneg (σ x))
  positivity

private lemma contDiff_one_uncurry_partials {u : ℝ → ℝ → ℝ}
    (hu : ContDiff ℝ 1 (Function.uncurry u)) :
    (∀ τ x, HasDerivAt (fun s ↦ u s x) ((fderiv ℝ (Function.uncurry u) (τ, x)) (1, 0)) τ) ∧
    Continuous (fun p : ℝ × ℝ ↦ (fderiv ℝ (Function.uncurry u) p) (1, 0)) ∧
    (∀ τ x, HasDerivAt (u τ) (deriv (u τ) x) x) ∧
    (∀ τ, Continuous (deriv (u τ))) := by
  have hdiff : Differentiable ℝ (Function.uncurry u) :=
    differentiableOn_univ.mp (hu.contDiffOn.differentiableOn one_ne_zero)
  have hfderiv : Continuous (fderiv ℝ (Function.uncurry u)) := by
    have h1 : ContDiffOn ℝ 1 (Function.uncurry u) univ := hu.contDiffOn
    rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl,
      contDiffOn_succ_iff_fderiv_of_isOpen isOpen_univ] at h1
    exact continuousOn_univ.mp h1.2.2.continuousOn
  refine ⟨fun τ x ↦ ?_, hfderiv.clm_apply continuous_const, fun τ x ↦ ?_,
    fun τ ↦ (hu.comp (contDiff_const.prodMk contDiff_id)).continuous_deriv_one⟩
  · have hpair : HasDerivAt (fun s : ℝ ↦ (s, x)) (1, 0) τ :=
      HasDerivAt.prodMk (hasDerivAt_id τ) (hasDerivAt_const τ x)
    exact HasFDerivAt.comp_hasDerivAt τ (hdiff (τ, x)).hasFDerivAt hpair
  · have hpair : HasDerivAt (fun y : ℝ ↦ (τ, y)) (0, 1) x :=
      HasDerivAt.prodMk (hasDerivAt_const x τ) (hasDerivAt_id x)
    exact
      (HasFDerivAt.comp_hasDerivAt x (hdiff (τ, x)).hasFDerivAt hpair).differentiableAt.hasDerivAt

private lemma hasDerivAt_half_weighted_sq_integral {w : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {xL xR : ℝ}
    (hx : xL ≤ xR) (hw : ContinuousOn w (Set.Icc xL xR))
    (hu : ContDiff ℝ 1 (Function.uncurry u)) (t : ℝ) :
    HasDerivAt (fun τ ↦ (1 / 2 : ℝ) * ∫ x in xL..xR, w x * (u τ x) ^ 2)
      (∫ x in xL..xR, u t x * (w x * deriv (fun s ↦ u s x) t)) t := by
  obtain ⟨hu_deriv, hut_cont, _, _⟩ := contDiff_one_uncurry_partials hu
  let ut : ℝ → ℝ → ℝ := fun τ x ↦ (fderiv ℝ (Function.uncurry u) (τ, x)) (1, 0)
  let F : ℝ → ℝ → ℝ := fun τ x ↦ w x * (u τ x) ^ 2
  let F' : ℝ → ℝ → ℝ := fun τ x ↦ w x * (2 * u τ x * ut τ x)
  let s : Set ℝ := Set.Icc (t - 1) (t + 1)
  have hs : s ∈ 𝓝 t := Icc_mem_nhds (by linarith) (by linarith)
  have hF_cont : ∀ τ : ℝ, ContinuousOn (F τ) (Set.Icc xL xR) := fun τ ↦
    hw.mul (((hu.continuous.comp (continuous_const.prodMk continuous_id)).pow 2).continuousOn)
  have hmaps : Set.MapsTo Prod.snd (s ×ˢ Set.Icc xL xR) (Set.Icc xL xR) := fun _ hp ↦ hp.2
  have hF'_prod_cont : ContinuousOn (Function.uncurry F') (s ×ˢ Set.Icc xL xR) :=
    (hw.comp continuousOn_snd hmaps).mul
      (((continuous_const.mul hu.continuous).mul hut_cont).continuousOn)
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hF'_prod_cont
  have hF'_cont_t : ContinuousOn (F' t) (Set.Icc xL xR) :=
    hF'_prod_cont.comp (continuousOn_const.prodMk continuousOn_id)
      fun _ hxI ↦ ⟨⟨by linarith, by linarith⟩, hxI⟩
  have huIoc_sub : Ι xL xR ⊆ Set.Icc xL xR := by
    rw [Set.uIoc_of_le hx]; exact Set.Ioc_subset_Icc_self
  have hmain :=
    (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℝ) (μ := volume)
      (a := xL) (b := xR) (F := F) (F' := F') (x₀ := t) (s := s) (bound := fun _ ↦ B) hs
      (Eventually.of_forall fun τ ↦
        ((hF_cont τ).mono huIoc_sub).aestronglyMeasurable measurableSet_uIoc)
      ((hF_cont t).intervalIntegrable_of_Icc hx)
      ((hF'_cont_t.mono huIoc_sub).aestronglyMeasurable measurableSet_uIoc)
      (Eventually.of_forall fun x hxI τ hτ ↦ hB (τ, x) ⟨hτ, huIoc_sub hxI⟩)
      intervalIntegrable_const
      (Eventually.of_forall fun x _ τ _ ↦ by
        have hd := ((hu_deriv τ x).mul (hu_deriv τ x)).const_mul (w x)
        refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)).congr_deriv ?_
        · simp only [F, Pi.mul_apply]; ring
        · dsimp only [F', ut]; ring)).2
  refine (hmain.const_mul (1 / 2 : ℝ)).congr_deriv ?_
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  rw [(hu_deriv t x).deriv]; dsimp only [F', ut]; ring

private lemma eq_of_hasDerivAt_zero {g : ℝ → ℝ} (hg : ∀ τ : ℝ, HasDerivAt g 0 τ) (t₁ t₂ : ℝ) :
    g t₁ = g t₂ :=
  is_const_of_deriv_eq_zero (fun τ ↦ (hg τ).differentiableAt) (fun τ ↦ (hg τ).deriv) t₁ t₂

/-- Boundary-flux identity for the continuous 1D wave energy: for any `C^1` source-free solution on
`[xL, xR]` (`xL ≤ xR`) with continuous parameters `(ρ, c)`, the time derivative of
`continuousEnergy1D` equals `- σ(t, xL) v(t, xL) + σ(t, xR) v(t, xR)`. -/
theorem hasDerivAt_continuousEnergy1D {ρ c : ℝ → ℝ} {v σ : ℝ → ℝ → ℝ} {xL xR : ℝ}
    (hx : xL ≤ xR) (hρ : ContinuousOn ρ (Set.Icc xL xR)) (hc : ContinuousOn c (Set.Icc xL xR))
    (hv : ContDiff ℝ 1 (Function.uncurry v)) (hσ : ContDiff ℝ 1 (Function.uncurry σ))
    (hsol : IsOneDimWaveSolution ρ c 0 0 v σ xL xR) (t : ℝ) :
    HasDerivAt (fun τ ↦ continuousEnergy1D ρ c xL xR (v τ) (σ τ))
      (- σ t xL * v t xL + σ t xR * v t xR) t := by
  let β : ℝ → ℝ := fun x ↦ 1 / (ρ x * (c x) ^ 2)
  have hβ : ContinuousOn β (Set.Icc xL xR) :=
    continuousOn_const.div (hρ.mul (hc.pow 2)) fun x hxI ↦
      ne_of_gt (mul_pos (hsol t x hxI).1 (sq_pos_of_pos (hsol t x hxI).2.1))
  obtain ⟨hv_dt, hvt_cont_p, hv_dx, hvx_cont⟩ := contDiff_one_uncurry_partials hv
  obtain ⟨hσ_dt, hσt_cont_p, hσ_dx, hσx_cont⟩ := contDiff_one_uncurry_partials hσ
  have hv_t_cont : Continuous (v t) := hv.continuous.comp (continuous_const.prodMk continuous_id)
  have hσ_t_cont : Continuous (σ t) := hσ.continuous.comp (continuous_const.prodMk continuous_id)
  have hvt_cont : Continuous (fun x ↦ deriv (fun s ↦ v s x) t) := by
    have heq : (fun x ↦ deriv (fun s ↦ v s x) t) =
        fun x ↦ (fderiv ℝ (Function.uncurry v) (t, x)) (1, 0) :=
      funext fun x ↦ (hv_dt t x).deriv
    rw [heq]; exact hvt_cont_p.comp (continuous_const.prodMk continuous_id)
  have hσt_cont : Continuous (fun x ↦ deriv (fun s ↦ σ s x) t) := by
    have heq : (fun x ↦ deriv (fun s ↦ σ s x) t) =
        fun x ↦ (fderiv ℝ (Function.uncurry σ) (t, x)) (1, 0) :=
      funext fun x ↦ (hσ_dt t x).deriv
    rw [heq]; exact hσt_cont_p.comp (continuous_const.prodMk continuous_id)
  have hint1 : IntervalIntegrable (fun x ↦ v t x * (ρ x * deriv (fun s ↦ v s x) t)) volume xL xR :=
    (hv_t_cont.continuousOn.mul (hρ.mul hvt_cont.continuousOn)).intervalIntegrable_of_Icc hx
  have hint2 : IntervalIntegrable (fun x ↦ σ t x * (β x * deriv (fun s ↦ σ s x) t)) volume xL xR :=
    (hσ_t_cont.continuousOn.mul (hβ.mul hσt_cont.continuousOn)).intervalIntegrable_of_Icc hx
  have hprod_cont : Continuous (fun x ↦ deriv (σ t) x * v t x + σ t x * deriv (v t) x) :=
    ((hσx_cont t).mul hv_t_cont).add (hσ_t_cont.mul (hvx_cont t))
  have hftc : (∫ x in xL..xR, (deriv (σ t) x * v t x + σ t x * deriv (v t) x)) =
      σ t xR * v t xR - σ t xL * v t xL :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ (hσ_dx t x).mul (hv_dx t x))
      (hprod_cont.intervalIntegrable xL xR)
  refine ((hasDerivAt_half_weighted_sq_integral hx hρ hv t).add
    (hasDerivAt_half_weighted_sq_integral hx hβ hσ t)).congr_deriv ?_
  rw [← intervalIntegral.integral_add hint1 hint2]
  have hcongr : (∫ x in xL..xR, (v t x * (ρ x * deriv (fun s ↦ v s x) t) +
        σ t x * (β x * deriv (fun s ↦ σ s x) t))) =
      ∫ x in xL..xR, (deriv (σ t) x * v t x + σ t x * deriv (v t) x) := by
    refine intervalIntegral.integral_congr fun x hxI ↦ ?_
    rw [Set.uIcc_of_le hx] at hxI
    obtain ⟨_, _, vt, vx, σt, σx, hvt, hvx, hσt, hσx, heq1, heq2⟩ := hsol t x hxI
    rw [hvt.deriv, hσt.deriv, hvx.deriv, hσx.deriv]
    simp only [Pi.zero_apply, add_zero] at heq1 heq2
    change v t x * (ρ x * vt) + σ t x * ((1 / (ρ x * (c x) ^ 2)) * σt) = σx * v t x + σ t x * vx
    rw [heq1, heq2]; ring
  rw [hcongr, hftc]; ring

/-- Under homogeneous free-surface conditions `σ(t, xL) = 0` and `σ(t, xR) = 0`, the time
derivative of `continuousEnergy1D` vanishes. -/
theorem hasDerivAt_continuousEnergy1D_freeSurface {ρ c : ℝ → ℝ} {v σ : ℝ → ℝ → ℝ} {xL xR : ℝ}
    (hx : xL ≤ xR) (hρ : ContinuousOn ρ (Set.Icc xL xR)) (hc : ContinuousOn c (Set.Icc xL xR))
    (hv : ContDiff ℝ 1 (Function.uncurry v)) (hσ : ContDiff ℝ 1 (Function.uncurry σ))
    (hsol : IsOneDimWaveSolution ρ c 0 0 v σ xL xR) {t : ℝ}
    (hbcL : σ t xL = 0) (hbcR : σ t xR = 0) :
    HasDerivAt (fun τ ↦ continuousEnergy1D ρ c xL xR (v τ) (σ τ)) 0 t := by
  simpa [hbcL, hbcR] using hasDerivAt_continuousEnergy1D hx hρ hc hv hσ hsol t

/-- Conservation of `continuousEnergy1D` across all times `t₁, t₂ : ℝ` for any `C^1` source-free
solution satisfying `σ(τ, xL) = σ(τ, xR) = 0` for all `τ`. -/
theorem continuousEnergy1D_conserved_of_freeSurface {ρ c : ℝ → ℝ} {v σ : ℝ → ℝ → ℝ} {xL xR : ℝ}
    (hx : xL ≤ xR) (hρ : ContinuousOn ρ (Set.Icc xL xR)) (hc : ContinuousOn c (Set.Icc xL xR))
    (hv : ContDiff ℝ 1 (Function.uncurry v)) (hσ : ContDiff ℝ 1 (Function.uncurry σ))
    (hsol : IsOneDimWaveSolution ρ c 0 0 v σ xL xR)
    (hbc : ∀ τ : ℝ, σ τ xL = 0 ∧ σ τ xR = 0) (t₁ t₂ : ℝ) :
    continuousEnergy1D ρ c xL xR (v t₁) (σ t₁) = continuousEnergy1D ρ c xL xR (v t₂) (σ t₂) :=
  eq_of_hasDerivAt_zero
    (fun τ ↦ hasDerivAt_continuousEnergy1D_freeSurface hx hρ hc hv hσ hsol (hbc τ).1 (hbc τ).2)
    t₁ t₂

/-- Exact smooth standing-wave stress manufactured solution `sin(8 π x) sin(8 π t)` on `[0, 1]`. -/
noncomputable def manufacturedSigma1D (t x : ℝ) : ℝ :=
  Real.sin (8 * Real.pi * x) * Real.sin (8 * Real.pi * t)

theorem manufacturedSigma1D_def (t x : ℝ) :
    manufacturedSigma1D t x = Real.sin (8 * Real.pi * x) * Real.sin (8 * Real.pi * t) := rfl

/-- Exact smooth standing-wave velocity manufactured solution `- cos(8 π x) cos(8 π t)` on
`[0, 1]`. -/
noncomputable def manufacturedVel1D (t x : ℝ) : ℝ :=
  - Real.cos (8 * Real.pi * x) * Real.cos (8 * Real.pi * t)

theorem manufacturedVel1D_def (t x : ℝ) :
    manufacturedVel1D t x = - Real.cos (8 * Real.pi * x) * Real.cos (8 * Real.pi * t) := rfl

@[simp, grind =]
theorem manufacturedSigma1D_zero_time (x : ℝ) : manufacturedSigma1D 0 x = 0 := by
  simp [manufacturedSigma1D]

@[simp, grind =]
theorem manufacturedSigma1D_zero_left (t : ℝ) : manufacturedSigma1D t 0 = 0 := by
  simp [manufacturedSigma1D]

@[simp, grind =]
theorem manufacturedSigma1D_one_right (t : ℝ) : manufacturedSigma1D t 1 = 0 := by
  have hsin : Real.sin (8 * Real.pi) = 0 := by simpa using Real.sin_int_mul_pi 8
  rw [manufacturedSigma1D_def, mul_one, hsin, zero_mul]

/-- Homogeneous free-surface satisfaction `σ(t, 0) = 0` and `σ(t, 1) = 0` for the manufactured
solution at all times `t`. -/
theorem manufacturedSigma1D_freeSurface (t : ℝ) :
    manufacturedSigma1D t 0 = 0 ∧ manufacturedSigma1D t 1 = 0 :=
  ⟨manufacturedSigma1D_zero_left t, manufacturedSigma1D_one_right t⟩

/-- Joint `C^1` regularity of `manufacturedVel1D`. -/
theorem contDiff_uncurry_manufacturedVel1D :
    ContDiff ℝ 1 (Function.uncurry manufacturedVel1D) := by
  change ContDiff ℝ 1
    (fun p : ℝ × ℝ ↦ - Real.cos (8 * Real.pi * p.2) * Real.cos (8 * Real.pi * p.1))
  fun_prop

/-- Joint `C^1` regularity of `manufacturedSigma1D`. -/
theorem contDiff_uncurry_manufacturedSigma1D :
    ContDiff ℝ 1 (Function.uncurry manufacturedSigma1D) := by
  change ContDiff ℝ 1
    (fun p : ℝ × ℝ ↦ Real.sin (8 * Real.pi * p.2) * Real.sin (8 * Real.pi * p.1))
  fun_prop

private lemma hasDerivAt_eight_pi_mul (z : ℝ) :
    HasDerivAt (fun s ↦ 8 * Real.pi * s) (8 * Real.pi) z := by
  simpa using (hasDerivAt_id z).const_mul (8 * Real.pi)

/-- The smooth manufactured pair `(manufacturedVel1D, manufacturedSigma1D)` solves the source-free
unit-parameter 1D wave system on `[0, 1]`. -/
theorem isOneDimWaveSolution_manufactured :
    IsOneDimWaveSolution (fun _ ↦ 1) (fun _ ↦ 1) 0 0 manufacturedVel1D manufacturedSigma1D 0 1 := by
  intro t x _
  refine ⟨zero_lt_one, zero_lt_one,
    8 * Real.pi * Real.cos (8 * Real.pi * x) * Real.sin (8 * Real.pi * t),
    8 * Real.pi * Real.sin (8 * Real.pi * x) * Real.cos (8 * Real.pi * t),
    8 * Real.pi * Real.sin (8 * Real.pi * x) * Real.cos (8 * Real.pi * t),
    8 * Real.pi * Real.cos (8 * Real.pi * x) * Real.sin (8 * Real.pi * t), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (((hasDerivAt_eight_pi_mul t).cos).const_mul (- Real.cos (8 * Real.pi * x))).congr_deriv
      (by ring)
  · exact ((((hasDerivAt_eight_pi_mul x).cos).neg).mul_const
      (Real.cos (8 * Real.pi * t))).congr_deriv (by ring)
  · exact (((hasDerivAt_eight_pi_mul t).sin).const_mul (Real.sin (8 * Real.pi * x))).congr_deriv
      (by ring)
  · exact (((hasDerivAt_eight_pi_mul x).sin).mul_const (Real.sin (8 * Real.pi * t))).congr_deriv
      (by ring)
  · simp
  · simp

/-- Exact constant physical energy `1 / 4` of the smooth 1D manufactured solution on `[0, 1]` for
all `t : ℝ`, witnessing non-trivial intended-domain inhabitation of
`continuousEnergy1D_conserved_of_freeSurface`. -/
theorem continuousEnergy1D_manufactured (t : ℝ) :
    continuousEnergy1D (fun _ ↦ 1) (fun _ ↦ 1) 0 1
      (manufacturedVel1D t) (manufacturedSigma1D t) = 1 / 4 := by
  rw [continuousEnergy1D_conserved_of_freeSurface (zero_le_one' ℝ) continuousOn_const
    continuousOn_const contDiff_uncurry_manufacturedVel1D contDiff_uncurry_manufacturedSigma1D
    isOneDimWaveSolution_manufactured manufacturedSigma1D_freeSurface t 0, continuousEnergy1D_def]
  let G : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * x +
    (1 / (16 * Real.pi)) * (Real.sin (8 * Real.pi * x) * Real.cos (8 * Real.pi * x))
  have hG_deriv : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt G (1 * (manufacturedVel1D 0 x) ^ 2) x := by
    intro x _
    have hsin := (hasDerivAt_eight_pi_mul x).sin
    have hcos := (hasDerivAt_eight_pi_mul x).cos
    refine (((hasDerivAt_id x).const_mul (1 / 2 : ℝ)).add
      ((hsin.mul hcos).const_mul (1 / (16 * Real.pi)))).congr_deriv ?_
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hsq := Real.sin_sq (8 * Real.pi * x)
    rw [manufacturedVel1D_def]
    simp only [mul_zero, Real.cos_zero, mul_one]
    rw [show (-Real.cos (8 * Real.pi * x)) ^ 2 = Real.cos (8 * Real.pi * x) ^ 2 by ring]
    have htrig : (1 / 2 : ℝ) + (1 / (16 * Real.pi)) *
        (Real.cos (8 * Real.pi * x) * (8 * Real.pi) * Real.cos (8 * Real.pi * x) +
          Real.sin (8 * Real.pi * x) * (-Real.sin (8 * Real.pi * x) * (8 * Real.pi))) =
        (1 / 2 : ℝ) + (1 / 2 : ℝ) * (Real.cos (8 * Real.pi * x) ^ 2 -
          Real.sin (8 * Real.pi * x) ^ 2) := by
      field_simp [hpi]; ring
    rw [htrig, hsq]; ring
  have hint_vel : IntervalIntegrable (fun x ↦ 1 * (manufacturedVel1D 0 x) ^ 2) volume 0 1 := by
    have hc : Continuous (fun x ↦ 1 * (manufacturedVel1D 0 x) ^ 2) := by
      simp only [manufacturedVel1D, mul_zero, Real.cos_zero, mul_one]; fun_prop
    exact hc.intervalIntegrable 0 1
  have hsin1 : Real.sin (8 * Real.pi) = 0 := by simpa using Real.sin_int_mul_pi 8
  have hG1 : G 1 = 1 / 2 := by dsimp only [G]; rw [mul_one, mul_one, hsin1]; ring
  have hG0 : G 0 = 0 := by simp [G]
  have hsig0 :
      (∫ x in (0 : ℝ)..1, (1 / ((1 : ℝ) * 1 ^ 2)) * (manufacturedSigma1D 0 x) ^ 2) = 0 := by
    simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv hint_vel, hG1, hG0, hsig0]
  ring

/-! ### Part 2: General 1D Staggered SBP Operators, Weak SAT, and Strong Imposition -/

/-- Canonical left boundary basis vector `e^L` on `Fin N`, equal to `1` at `0` and `0` elsewhere. -/
def leftBasisVec (N : ℕ) : Fin N → ℝ := fun j ↦ if j.1 = 0 then 1 else 0

theorem leftBasisVec_def (N : ℕ) : leftBasisVec N = fun j ↦ if j.1 = 0 then 1 else 0 := rfl

@[simp, grind =]
theorem leftBasisVec_apply (N : ℕ) (j : Fin N) :
    leftBasisVec N j = if j.1 = 0 then 1 else 0 := rfl

/-- Canonical right boundary basis vector `e^R` on `Fin N`, equal to `1` at `N - 1` and `0`
elsewhere. -/
def rightBasisVec (N : ℕ) : Fin N → ℝ := fun j ↦ if j.1 = N - 1 then 1 else 0

theorem rightBasisVec_def (N : ℕ) : rightBasisVec N = fun j ↦ if j.1 = N - 1 then 1 else 0 := rfl

@[simp, grind =]
theorem rightBasisVec_apply (N : ℕ) (j : Fin N) :
    rightBasisVec N j = if j.1 = N - 1 then 1 else 0 := rfl

/-- Rank-one outer product matrix `u w^T` with `(i, j)`-entry `u i * w j`. -/
def vecOuter {m n : Type*} (u : m → ℝ) (w : n → ℝ) : Matrix m n ℝ :=
  Matrix.of fun i j ↦ u i * w j

theorem vecOuter_def {m n : Type*} (u : m → ℝ) (w : n → ℝ) :
    vecOuter u w = Matrix.of fun i j ↦ u i * w j := rfl

@[simp, grind =]
theorem vecOuter_apply {m n : Type*} (u : m → ℝ) (w : n → ℝ) (i : m) (j : n) :
    vecOuter u w i j = u i * w j := rfl

@[simp, grind =]
theorem vecOuter_transpose {m n : Type*} (u : m → ℝ) (w : n → ℝ) :
    (vecOuter u w)ᵀ = vecOuter w u := by ext i j; simp [vecOuter, mul_comm]

@[simp, grind =]
theorem vecOuter_mulVec {m n : Type*} [Fintype n] (u : m → ℝ) (w v : n → ℝ) :
    (vecOuter u w).mulVec v = dotProduct w v • u := by
  ext i
  simp only [Matrix.mulVec, dotProduct, vecOuter_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

theorem dotProduct_vecOuter_mulVec {m n : Type*} [Fintype m] [Fintype n]
    (s u : m → ℝ) (w v : n → ℝ) :
    dotProduct s ((vecOuter u w).mulVec v) = dotProduct u s * dotProduct w v := by
  rw [vecOuter_mulVec, dotProduct_smul, smul_eq_mul, dotProduct_comm s u, mul_comm]

/-- Staggered summation-by-parts residual matrix `Q = AN * DM + (AM * DN)ᵀ`. -/
def sbpQ {M N : Type*} [Fintype M] [Fintype N] (AM : Matrix M M ℝ)
    (AN : Matrix N N ℝ) (DN : Matrix M N ℝ) (DM : Matrix N M ℝ) : Matrix N M ℝ :=
  AN * DM + (AM * DN)ᵀ

theorem sbpQ_def {M N : Type*} [Fintype M] [Fintype N] (AM : Matrix M M ℝ)
    (AN : Matrix N N ℝ) (DN : Matrix M N ℝ) (DM : Matrix N M ℝ) :
    sbpQ AM AN DN DM = AN * DM + (AM * DN)ᵀ := rfl

@[simp, grind =]
theorem sbpQ_diagonal_apply {M N : Type*} [Fintype M] [Fintype N] [DecidableEq M] [DecidableEq N]
    (aM : M → ℝ) (aN : N → ℝ) (DN : Matrix M N ℝ) (DM : Matrix N M ℝ) (i : N) (j : M) :
    sbpQ (Matrix.diagonal aM) (Matrix.diagonal aN) DN DM i j =
      aN i * DM i j + aM j * DN j i := by
  simp only [sbpQ, Matrix.add_apply, Matrix.transpose_apply, Matrix.diagonal_mul]

/-- Strong boundary operator modification setting rows `0` and `N - 1` of `D` to zero. -/
def zeroBoundaryRows {N M : ℕ} (D : Matrix (Fin N) (Fin M) ℝ) : Matrix (Fin N) (Fin M) ℝ :=
  Matrix.of fun i j ↦ if i.1 = 0 ∨ i.1 = N - 1 then 0 else D i j

theorem zeroBoundaryRows_def {N M : ℕ} (D : Matrix (Fin N) (Fin M) ℝ) :
    zeroBoundaryRows D = Matrix.of fun i j ↦ if i.1 = 0 ∨ i.1 = N - 1 then 0 else D i j := rfl

@[simp, grind =]
theorem zeroBoundaryRows_apply {N M : ℕ} (D : Matrix (Fin N) (Fin M) ℝ) (i : Fin N) (j : Fin M) :
    zeroBoundaryRows D i j = if i.1 = 0 ∨ i.1 = N - 1 then 0 else D i j := rfl

/-- Strong boundary operator modification setting columns `0` and `N - 1` of `D` to zero. -/
def zeroBoundaryCols {M N : ℕ} (D : Matrix (Fin M) (Fin N) ℝ) : Matrix (Fin M) (Fin N) ℝ :=
  Matrix.of fun i j ↦ if j.1 = 0 ∨ j.1 = N - 1 then 0 else D i j

theorem zeroBoundaryCols_def {M N : ℕ} (D : Matrix (Fin M) (Fin N) ℝ) :
    zeroBoundaryCols D = Matrix.of fun i j ↦ if j.1 = 0 ∨ j.1 = N - 1 then 0 else D i j := rfl

@[simp, grind =]
theorem zeroBoundaryCols_apply {M N : ℕ} (D : Matrix (Fin M) (Fin N) ℝ) (i : Fin M) (j : Fin N) :
    zeroBoundaryCols D i j = if j.1 = 0 ∨ j.1 = N - 1 then 0 else D i j := rfl

/-- Diagonal matrix on `Fin N` with `0` at boundary indices `0` and `N - 1` and `1` in the
interior. -/
def zeroBoundaryDiag (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.diagonal fun i : Fin N ↦ if i.1 = 0 ∨ i.1 = N - 1 then 0 else 1

theorem zeroBoundaryDiag_def (N : ℕ) :
    zeroBoundaryDiag N = Matrix.diagonal fun i : Fin N ↦ if i.1 = 0 ∨ i.1 = N - 1 then 0 else 1 :=
  rfl

@[simp, grind =]
theorem zeroBoundaryDiag_transpose (N : ℕ) :
    (zeroBoundaryDiag N)ᵀ = zeroBoundaryDiag N := by simp [zeroBoundaryDiag]

theorem zeroBoundaryDiag_isSymm (N : ℕ) : (zeroBoundaryDiag N).IsSymm :=
  zeroBoundaryDiag_transpose N

@[simp, grind =]
theorem zeroBoundaryDiag_mul_eq_zeroBoundaryRows {N M : ℕ} (D : Matrix (Fin N) (Fin M) ℝ) :
    zeroBoundaryDiag N * D = zeroBoundaryRows D := by
  ext i j; simp [zeroBoundaryDiag, zeroBoundaryRows, Matrix.diagonal_mul]

@[simp, grind =]
theorem mul_zeroBoundaryDiag_eq_zeroBoundaryCols {M N : ℕ} (D : Matrix (Fin M) (Fin N) ℝ) :
    D * zeroBoundaryDiag N = zeroBoundaryCols D := by
  ext i j; simp [zeroBoundaryDiag, zeroBoundaryCols, Matrix.mul_diagonal]

/-- When `σ` vanishes at `0` and `N - 1`, `(zeroBoundaryCols DN).mulVec σ = DN.mulVec σ`. -/
theorem zeroBoundaryCols_mulVec_of_boundary_zero {M N : ℕ} (DN : Matrix (Fin M) (Fin N) ℝ)
    {σ : Fin N → ℝ} (h0 : ∀ i : Fin N, i.1 = 0 → σ i = 0)
    (hlast : ∀ i : Fin N, i.1 = N - 1 → σ i = 0) :
    (zeroBoundaryCols DN).mulVec σ = DN.mulVec σ := by
  ext k; simp only [Matrix.mulVec, dotProduct, zeroBoundaryCols_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rcases eq_or_ne j.1 0 with hj0 | hj0
  · simp [hj0, h0 j hj0]
  · rcases eq_or_ne j.1 (N - 1) with hjN | hjN
    · simp [hjN, hlast j hjN]
    · simp [hj0, hjN]

/-- Modified `N`-to-`M` difference operator incorporating the weak SAT free-surface penalties. -/
noncomputable def weakDiffN {M N : ℕ} (aM : Fin M → ℝ) (DN : Matrix (Fin M) (Fin N) ℝ)
    (PL PR : Fin M → ℝ) : Matrix (Fin M) (Fin N) ℝ :=
  DN + Matrix.diagonal (fun k ↦ (aM k)⁻¹) *
    (vecOuter PL (leftBasisVec N) - vecOuter PR (rightBasisVec N))

theorem weakDiffN_def {M N : ℕ} (aM : Fin M → ℝ) (DN : Matrix (Fin M) (Fin N) ℝ)
    (PL PR : Fin M → ℝ) : weakDiffN aM DN PL PR = DN + Matrix.diagonal (fun k ↦ (aM k)⁻¹) *
      (vecOuter PL (leftBasisVec N) - vecOuter PR (rightBasisVec N)) := rfl

@[simp, grind =]
theorem weakDiffN_apply {M N : ℕ} (aM : Fin M → ℝ) (DN : Matrix (Fin M) (Fin N) ℝ)
    (PL PR : Fin M → ℝ) (k : Fin M) (j : Fin N) :
    weakDiffN aM DN PL PR k j =
      DN k j + (aM k)⁻¹ * (PL k * leftBasisVec N j - PR k * rightBasisVec N j) := by
  simp [weakDiffN, Matrix.diagonal_mul]

/-- Multiplying `weakDiffN` on the left by `Matrix.diagonal aM` recovers the explicit SAT penalty
terms. -/
theorem diagonal_mul_weakDiffN {M N : ℕ} {aM : Fin M → ℝ} (haM : ∀ k, aM k ≠ 0)
    (DN : Matrix (Fin M) (Fin N) ℝ) (PL PR : Fin M → ℝ) :
    Matrix.diagonal aM * weakDiffN aM DN PL PR = Matrix.diagonal aM * DN +
      (vecOuter PL (leftBasisVec N) - vecOuter PR (rightBasisVec N)) := by
  rw [weakDiffN_def, Matrix.mul_add, ← Matrix.mul_assoc, Matrix.diagonal_mul_diagonal]
  have hdiag : Matrix.diagonal (fun k ↦ aM k * (aM k)⁻¹) = (1 : Matrix (Fin M) (Fin M) ℝ) := by
    ext k l; by_cases hkl : k = l
    · subst hkl; simp [haM k]
    · simp [hkl]
  rw [hdiag, Matrix.one_mul]

theorem mulVec_diagonal_mul_weakDiffN {M N : ℕ} {aM : Fin M → ℝ} (haM : ∀ k, aM k ≠ 0)
    (DN : Matrix (Fin M) (Fin N) ℝ) (PL PR : Fin M → ℝ) (sv : Fin N → ℝ) :
    (Matrix.diagonal aM * weakDiffN aM DN PL PR).mulVec sv =
      (Matrix.diagonal aM * DN).mulVec sv +
        dotProduct (leftBasisVec N) sv • PL - dotProduct (rightBasisVec N) sv • PR := by
  rw [diagonal_mul_weakDiffN haM, Matrix.add_mulVec, Matrix.sub_mulVec,
    vecOuter_mulVec, vecOuter_mulVec, add_sub_assoc]

/-- Discrete 1D energy `(1/2) Vᵀ (AM diag(ρM)) V + (1/2) svᵀ (AN diag(βN)) sv`. -/
noncomputable def discreteEnergy1D {M N : Type*} [Fintype M] [Fintype N]
    [DecidableEq M] [DecidableEq N] (AM : Matrix M M ℝ) (AN : Matrix N N ℝ)
    (ρM : M → ℝ) (βN : N → ℝ) (V : M → ℝ) (sv : N → ℝ) : ℝ :=
  (1 / 2 : ℝ) * dotProduct V ((AM * Matrix.diagonal ρM).mulVec V) +
    (1 / 2 : ℝ) * dotProduct sv ((AN * Matrix.diagonal βN).mulVec sv)

theorem discreteEnergy1D_def {M N : Type*} [Fintype M] [Fintype N]
    [DecidableEq M] [DecidableEq N] (AM : Matrix M M ℝ) (AN : Matrix N N ℝ)
    (ρM : M → ℝ) (βN : N → ℝ) (V : M → ℝ) (sv : N → ℝ) :
    discreteEnergy1D AM AN ρM βN V sv =
      (1 / 2 : ℝ) * dotProduct V ((AM * Matrix.diagonal ρM).mulVec V) +
        (1 / 2 : ℝ) * dotProduct sv ((AN * Matrix.diagonal βN).mulVec sv) := rfl

@[simp, grind =]
theorem discreteEnergy1D_zero {M N : Type*} [Fintype M] [Fintype N]
    [DecidableEq M] [DecidableEq N] (AM : Matrix M M ℝ) (AN : Matrix N N ℝ)
    (ρM : M → ℝ) (βN : N → ℝ) : discreteEnergy1D AM AN ρM βN 0 0 = 0 := by
  simp [discreteEnergy1D]

/-- Nonnegativity of `discreteEnergy1D` for diagonal nonnegative norm weights and material
parameters. -/
theorem discreteEnergy1D_diagonal_nonneg {M N : Type*} [Fintype M] [Fintype N]
    [DecidableEq M] [DecidableEq N] {aM ρM : M → ℝ} {aN βN : N → ℝ}
    (haM : ∀ k, 0 ≤ aM k) (hρM : ∀ k, 0 ≤ ρM k) (haN : ∀ i, 0 ≤ aN i) (hβN : ∀ i, 0 ≤ βN i)
    (V : M → ℝ) (sv : N → ℝ) :
    0 ≤ discreteEnergy1D (Matrix.diagonal aM) (Matrix.diagonal aN) ρM βN V sv := by
  rw [discreteEnergy1D_def, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  have h1 : 0 ≤ dotProduct V ((Matrix.diagonal fun k ↦ aM k * ρM k).mulVec V) := by
    simp only [dotProduct, Matrix.mulVec_diagonal]
    exact Finset.sum_nonneg fun k _ ↦
      by linarith [mul_nonneg (mul_nonneg (haM k) (hρM k)) (mul_self_nonneg (V k))]
  have h2 : 0 ≤ dotProduct sv ((Matrix.diagonal fun i ↦ aN i * βN i).mulVec sv) := by
    simp only [dotProduct, Matrix.mulVec_diagonal]
    exact Finset.sum_nonneg fun i _ ↦
      by linarith [mul_nonneg (mul_nonneg (haN i) (hβN i)) (mul_self_nonneg (sv i))]
  positivity

private lemma hasDerivAt_half_diag_quadForm {K : Type*} [Fintype K] [DecidableEq K]
    (a w : K → ℝ) {u : ℝ → K → ℝ} {du : K → ℝ} {t : ℝ}
    (hu : ∀ k, HasDerivAt (fun τ ↦ u τ k) (du k) t) :
    HasDerivAt
      (fun τ ↦ (1 / 2 : ℝ) *
        dotProduct (u τ) ((Matrix.diagonal a * Matrix.diagonal w).mulVec (u τ)))
      (dotProduct (u t) ((Matrix.diagonal a * Matrix.diagonal w).mulVec du)) t := by
  have hfun : (fun τ ↦ (1 / 2 : ℝ) *
        dotProduct (u τ) ((Matrix.diagonal a * Matrix.diagonal w).mulVec (u τ))) =
      fun τ ↦ ∑ k ∈ (Finset.univ : Finset K), (1 / 2 : ℝ) * (a k * w k * (u τ k * u τ k)) := by
    ext τ; simp only [Matrix.diagonal_mul_diagonal, dotProduct, Matrix.mulVec_diagonal,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hfun]
  have hsum : HasDerivAt
      (fun τ ↦ ∑ k ∈ (Finset.univ : Finset K), (1 / 2 : ℝ) * (a k * w k * (u τ k * u τ k)))
      (∑ k ∈ (Finset.univ : Finset K), u t k * (a k * w k * du k)) t :=
    HasDerivAt.fun_sum fun k _ ↦
      ((((hu k).mul (hu k)).const_mul (a k * w k)).const_mul (1 / 2 : ℝ)).congr_deriv (by ring)
  refine hsum.congr_deriv ?_
  simp only [Matrix.diagonal_mul_diagonal, dotProduct, Matrix.mulVec_diagonal]

/-- Time derivative of the discrete 1D wave energy for the semi-discretized staggered system
without SATs: `dE/dt = svᵀ Q V`. -/
theorem hasDerivAt_discreteEnergy1D_wo_sat {M N : ℕ} (aM ρM : Fin M → ℝ) (aN βN : Fin N → ℝ)
    (DN : Matrix (Fin M) (Fin N) ℝ) (DM : Matrix (Fin N) (Fin M) ℝ)
    {V : ℝ → Fin M → ℝ} {sv : ℝ → Fin N → ℝ} {dV : Fin M → ℝ} {dsv : Fin N → ℝ} {t : ℝ}
    (hV : ∀ k, HasDerivAt (fun τ ↦ V τ k) (dV k) t)
    (hsv : ∀ i, HasDerivAt (fun τ ↦ sv τ i) (dsv i) t)
    (heqV : (Matrix.diagonal aM * Matrix.diagonal ρM).mulVec dV =
      (Matrix.diagonal aM * DN).mulVec (sv t))
    (heqsv : (Matrix.diagonal aN * Matrix.diagonal βN).mulVec dsv =
      (Matrix.diagonal aN * DM).mulVec (V t)) :
    HasDerivAt
      (fun τ ↦ discreteEnergy1D (Matrix.diagonal aM) (Matrix.diagonal aN) ρM βN (V τ) (sv τ))
      (dotProduct (sv t)
        ((sbpQ (Matrix.diagonal aM) (Matrix.diagonal aN) DN DM).mulVec (V t))) t := by
  refine ((hasDerivAt_half_diag_quadForm aM ρM hV).add
    (hasDerivAt_half_diag_quadForm aN βN hsv)).congr_deriv ?_
  rw [heqV, heqsv]
  have htr : dotProduct (V t) ((Matrix.diagonal aM * DN).mulVec (sv t)) =
      dotProduct (sv t) (((Matrix.diagonal aM * DN)ᵀ).mulVec (V t)) := by
    rw [Matrix.dotProduct_mulVec, dotProduct_comm, ← Matrix.mulVec_transpose]
  rw [htr, ← dotProduct_add, ← Matrix.add_mulVec, add_comm]; rfl

/-- Discrete boundary-flux form of the energy derivative under `Q = -e^L (P^L)ᵀ + e^R (P^R)ᵀ`. -/
theorem hasDerivAt_discreteEnergy1D_boundary {M N : ℕ} (aM ρM : Fin M → ℝ) (aN βN : Fin N → ℝ)
    (DN : Matrix (Fin M) (Fin N) ℝ) (DM : Matrix (Fin N) (Fin M) ℝ) {PL PR : Fin M → ℝ}
    (hQ : sbpQ (Matrix.diagonal aM) (Matrix.diagonal aN) DN DM =
      -vecOuter (leftBasisVec N) PL + vecOuter (rightBasisVec N) PR)
    {V : ℝ → Fin M → ℝ} {sv : ℝ → Fin N → ℝ} {dV : Fin M → ℝ} {dsv : Fin N → ℝ} {t : ℝ}
    (hV : ∀ k, HasDerivAt (fun τ ↦ V τ k) (dV k) t)
    (hsv : ∀ i, HasDerivAt (fun τ ↦ sv τ i) (dsv i) t)
    (heqV : (Matrix.diagonal aM * Matrix.diagonal ρM).mulVec dV =
      (Matrix.diagonal aM * DN).mulVec (sv t))
    (heqsv : (Matrix.diagonal aN * Matrix.diagonal βN).mulVec dsv =
      (Matrix.diagonal aN * DM).mulVec (V t)) :
    HasDerivAt
      (fun τ ↦ discreteEnergy1D (Matrix.diagonal aM) (Matrix.diagonal aN) ρM βN (V τ) (sv τ))
      (-dotProduct (leftBasisVec N) (sv t) * dotProduct PL (V t) +
        dotProduct (rightBasisVec N) (sv t) * dotProduct PR (V t)) t := by
  refine (hasDerivAt_discreteEnergy1D_wo_sat aM ρM aN βN DN DM hV hsv heqV heqsv).congr_deriv ?_
  rw [hQ, Matrix.add_mulVec, Matrix.neg_mulVec, dotProduct_add, dotProduct_neg,
    dotProduct_vecOuter_mulVec, dotProduct_vecOuter_mulVec, neg_mul]

/-- The weak SAT modification `weakDiffN` annihilates `sbpQ` whenever
`Q = -e^L (P^L)ᵀ + e^R (P^R)ᵀ` and `aM` is entrywise nonzero. -/
theorem sbpQ_weakDiffN_eq_zero {M N : ℕ} {aM : Fin M → ℝ} (haM : ∀ k, aM k ≠ 0)
    (aN : Fin N → ℝ) (DN : Matrix (Fin M) (Fin N) ℝ) (DM : Matrix (Fin N) (Fin M) ℝ)
    {PL PR : Fin M → ℝ}
    (hQ : sbpQ (Matrix.diagonal aM) (Matrix.diagonal aN) DN DM =
      -vecOuter (leftBasisVec N) PL + vecOuter (rightBasisVec N) PR) :
    sbpQ (Matrix.diagonal aM) (Matrix.diagonal aN) (weakDiffN aM DN PL PR) DM = 0 := by
  rw [sbpQ_def, diagonal_mul_weakDiffN haM, Matrix.transpose_add, Matrix.transpose_sub,
    vecOuter_transpose, vecOuter_transpose, ← add_assoc]
  change sbpQ (Matrix.diagonal aM) (Matrix.diagonal aN) DN DM +
      (vecOuter (leftBasisVec N) PL - vecOuter (rightBasisVec N) PR) = 0
  rw [hQ]; ext i k; simp [sub_eq_add_neg]; ring

/-- Zero time derivative of `discreteEnergy1D` for the weak SAT semi-discretized system. -/
theorem hasDerivAt_discreteEnergy1D_weak_sat {M N : ℕ} {aM : Fin M → ℝ} (haM : ∀ k, aM k ≠ 0)
    (ρM : Fin M → ℝ) (aN βN : Fin N → ℝ) (DN : Matrix (Fin M) (Fin N) ℝ)
    (DM : Matrix (Fin N) (Fin M) ℝ) {PL PR : Fin M → ℝ}
    (hQ : sbpQ (Matrix.diagonal aM) (Matrix.diagonal aN) DN DM =
      -vecOuter (leftBasisVec N) PL + vecOuter (rightBasisVec N) PR)
    {V : ℝ → Fin M → ℝ} {sv : ℝ → Fin N → ℝ} {dV : Fin M → ℝ} {dsv : Fin N → ℝ} {t : ℝ}
    (hV : ∀ k, HasDerivAt (fun τ ↦ V τ k) (dV k) t)
    (hsv : ∀ i, HasDerivAt (fun τ ↦ sv τ i) (dsv i) t)
    (heqV : (Matrix.diagonal aM * Matrix.diagonal ρM).mulVec dV =
      (Matrix.diagonal aM * weakDiffN aM DN PL PR).mulVec (sv t))
    (heqsv : (Matrix.diagonal aN * Matrix.diagonal βN).mulVec dsv =
      (Matrix.diagonal aN * DM).mulVec (V t)) :
    HasDerivAt
      (fun τ ↦ discreteEnergy1D (Matrix.diagonal aM) (Matrix.diagonal aN) ρM βN (V τ) (sv τ))
      0 t := by
  have hd := hasDerivAt_discreteEnergy1D_wo_sat aM ρM aN βN (weakDiffN aM DN PL PR) DM
    hV hsv heqV heqsv
  rwa [sbpQ_weakDiffN_eq_zero haM aN DN DM hQ, Matrix.zero_mulVec, dotProduct_zero] at hd

/-- Exact conservation of `discreteEnergy1D` across all times `t₁, t₂ : ℝ` for the weak SAT
semi-discretized 1D wave system. -/
theorem discreteEnergy1D_conserved_weak_sat {M N : ℕ} {aM : Fin M → ℝ} (haM : ∀ k, aM k ≠ 0)
    (ρM : Fin M → ℝ) (aN βN : Fin N → ℝ) (DN : Matrix (Fin M) (Fin N) ℝ)
    (DM : Matrix (Fin N) (Fin M) ℝ) {PL PR : Fin M → ℝ}
    (hQ : sbpQ (Matrix.diagonal aM) (Matrix.diagonal aN) DN DM =
      -vecOuter (leftBasisVec N) PL + vecOuter (rightBasisVec N) PR)
    {V : ℝ → Fin M → ℝ} {sv : ℝ → Fin N → ℝ} {dV : ℝ → Fin M → ℝ} {dsv : ℝ → Fin N → ℝ}
    (hV : ∀ τ k, HasDerivAt (fun s ↦ V s k) (dV τ k) τ)
    (hsv : ∀ τ i, HasDerivAt (fun s ↦ sv s i) (dsv τ i) τ)
    (heqV : ∀ τ, (Matrix.diagonal aM * Matrix.diagonal ρM).mulVec (dV τ) =
      (Matrix.diagonal aM * weakDiffN aM DN PL PR).mulVec (sv τ))
    (heqsv : ∀ τ, (Matrix.diagonal aN * Matrix.diagonal βN).mulVec (dsv τ) =
      (Matrix.diagonal aN * DM).mulVec (V τ)) (t₁ t₂ : ℝ) :
    discreteEnergy1D (Matrix.diagonal aM) (Matrix.diagonal aN) ρM βN (V t₁) (sv t₁) =
      discreteEnergy1D (Matrix.diagonal aM) (Matrix.diagonal aN) ρM βN (V t₂) (sv t₂) :=
  eq_of_hasDerivAt_zero (fun τ ↦ hasDerivAt_discreteEnergy1D_weak_sat haM ρM aN βN DN DM hQ
    (hV τ) (hsv τ) (heqV τ) (heqsv τ)) t₁ t₂

/-- Strong imposition of the 1D free-surface boundary condition: zeroing the boundary columns of
`DN` and boundary rows of `DM` yields `Q = 0` whenever all interior rows of `Q` vanish. -/
theorem sbpQ_strong_eq_zero {M N : ℕ} (aM : Fin M → ℝ) (aN : Fin N → ℝ)
    (DN : Matrix (Fin M) (Fin N) ℝ) (DM : Matrix (Fin N) (Fin M) ℝ)
    (hQ_int : ∀ i : Fin N, i.1 ≠ 0 → i.1 ≠ N - 1 → ∀ j : Fin M,
      sbpQ (Matrix.diagonal aM) (Matrix.diagonal aN) DN DM i j = 0) :
    sbpQ (Matrix.diagonal aM) (Matrix.diagonal aN)
      (zeroBoundaryCols DN) (zeroBoundaryRows DM) = 0 := by
  ext i j
  rw [sbpQ_diagonal_apply, Matrix.zero_apply, zeroBoundaryRows_apply, zeroBoundaryCols_apply]
  by_cases hi : i.1 = 0 ∨ i.1 = N - 1
  · simp [hi]
  · push Not at hi; simpa [hi.1, hi.2, sbpQ_diagonal_apply] using hQ_int i hi.1 hi.2 j

/-- Specializing `sbpQ_strong_eq_zero` to SBP operators with `Q = -e^L (P^L)ᵀ + e^R (P^R)ᵀ`. -/
theorem sbpQ_strong_eq_zero_of_boundary_form {M N : ℕ} (aM : Fin M → ℝ) (aN : Fin N → ℝ)
    (DN : Matrix (Fin M) (Fin N) ℝ) (DM : Matrix (Fin N) (Fin M) ℝ) {PL PR : Fin M → ℝ}
    (hQ : sbpQ (Matrix.diagonal aM) (Matrix.diagonal aN) DN DM =
      -vecOuter (leftBasisVec N) PL + vecOuter (rightBasisVec N) PR) :
    sbpQ (Matrix.diagonal aM) (Matrix.diagonal aN)
      (zeroBoundaryCols DN) (zeroBoundaryRows DM) = 0 := by
  refine sbpQ_strong_eq_zero aM aN DN DM fun i hi0 hiN j ↦ ?_
  rw [hQ]; simp [leftBasisVec, rightBasisVec, vecOuter, hi0, hiN]

/-- Zero time derivative of `discreteEnergy1D` for the strong semi-discretized system without SATs.
-/
theorem hasDerivAt_discreteEnergy1D_strong {M N : ℕ} (aM ρM : Fin M → ℝ) (aN βN : Fin N → ℝ)
    (DN : Matrix (Fin M) (Fin N) ℝ) (DM : Matrix (Fin N) (Fin M) ℝ)
    (hQ_int : ∀ i : Fin N, i.1 ≠ 0 → i.1 ≠ N - 1 → ∀ j : Fin M,
      sbpQ (Matrix.diagonal aM) (Matrix.diagonal aN) DN DM i j = 0)
    {V : ℝ → Fin M → ℝ} {sv : ℝ → Fin N → ℝ} {dV : Fin M → ℝ} {dsv : Fin N → ℝ} {t : ℝ}
    (hV : ∀ k, HasDerivAt (fun τ ↦ V τ k) (dV k) t)
    (hsv : ∀ i, HasDerivAt (fun τ ↦ sv τ i) (dsv i) t)
    (heqV : (Matrix.diagonal aM * Matrix.diagonal ρM).mulVec dV =
      (Matrix.diagonal aM * zeroBoundaryCols DN).mulVec (sv t))
    (heqsv : (Matrix.diagonal aN * Matrix.diagonal βN).mulVec dsv =
      (Matrix.diagonal aN * zeroBoundaryRows DM).mulVec (V t)) :
    HasDerivAt
      (fun τ ↦ discreteEnergy1D (Matrix.diagonal aM) (Matrix.diagonal aN) ρM βN (V τ) (sv τ))
      0 t := by
  have hd := hasDerivAt_discreteEnergy1D_wo_sat aM ρM aN βN
    (zeroBoundaryCols DN) (zeroBoundaryRows DM) hV hsv heqV heqsv
  rwa [sbpQ_strong_eq_zero aM aN DN DM hQ_int, Matrix.zero_mulVec, dotProduct_zero] at hd

/-- Exact conservation of `discreteEnergy1D` across all times `t₁, t₂ : ℝ` for the strong
semi-discretized 1D wave system without SATs. -/
theorem discreteEnergy1D_conserved_strong {M N : ℕ} (aM ρM : Fin M → ℝ) (aN βN : Fin N → ℝ)
    (DN : Matrix (Fin M) (Fin N) ℝ) (DM : Matrix (Fin N) (Fin M) ℝ)
    (hQ_int : ∀ i : Fin N, i.1 ≠ 0 → i.1 ≠ N - 1 → ∀ j : Fin M,
      sbpQ (Matrix.diagonal aM) (Matrix.diagonal aN) DN DM i j = 0)
    {V : ℝ → Fin M → ℝ} {sv : ℝ → Fin N → ℝ} {dV : ℝ → Fin M → ℝ} {dsv : ℝ → Fin N → ℝ}
    (hV : ∀ τ k, HasDerivAt (fun s ↦ V s k) (dV τ k) τ)
    (hsv : ∀ τ i, HasDerivAt (fun s ↦ sv s i) (dsv τ i) τ)
    (heqV : ∀ τ, (Matrix.diagonal aM * Matrix.diagonal ρM).mulVec (dV τ) =
      (Matrix.diagonal aM * zeroBoundaryCols DN).mulVec (sv τ))
    (heqsv : ∀ τ, (Matrix.diagonal aN * Matrix.diagonal βN).mulVec (dsv τ) =
      (Matrix.diagonal aN * zeroBoundaryRows DM).mulVec (V τ)) (t₁ t₂ : ℝ) :
    discreteEnergy1D (Matrix.diagonal aM) (Matrix.diagonal aN) ρM βN (V t₁) (sv t₁) =
      discreteEnergy1D (Matrix.diagonal aM) (Matrix.diagonal aN) ρM βN (V t₂) (sv t₂) :=
  eq_of_hasDerivAt_zero (fun τ ↦ hasDerivAt_discreteEnergy1D_strong aM ρM aN βN DN DM hQ_int
    (hV τ) (hsv τ) (heqV τ) (heqsv τ)) t₁ t₂

/-- Under strong imposition (`zeroBoundaryRows DM`), the time derivative of boundary stress `sv`
vanishes whenever the stress source vanishes on that boundary node, for arbitrary interior sources.
-/
theorem hasDerivAt_strong_boundary_sigma_zero {M N : ℕ} {aN βN : Fin N → ℝ}
    (DM : Matrix (Fin N) (Fin M) ℝ) {V : ℝ → Fin M → ℝ} {sv sσ dsv : ℝ → Fin N → ℝ} {t : ℝ}
    {i : Fin N} (hi : i.1 = 0 ∨ i.1 = N - 1) (haN : aN i ≠ 0) (hβN : βN i ≠ 0) (hsσ : sσ t i = 0)
    (hsv : HasDerivAt (fun τ ↦ sv τ i) (dsv t i) t)
    (heqsv : (Matrix.diagonal aN * Matrix.diagonal βN).mulVec (dsv t) =
      (Matrix.diagonal aN * zeroBoundaryRows DM).mulVec (V t) +
        (Matrix.diagonal aN).mulVec (sσ t)) :
    HasDerivAt (fun τ ↦ sv τ i) 0 t := by
  have hrow := congr_fun heqsv i
  rw [Matrix.diagonal_mul_diagonal, Matrix.mulVec_diagonal, Pi.add_apply,
    Matrix.mulVec_diagonal, hsσ, mul_zero, add_zero, Matrix.mulVec, dotProduct] at hrow
  simp only [Matrix.diagonal_mul, zeroBoundaryRows_apply, hi, ite_true, mul_zero, zero_mul,
    Finset.sum_const_zero] at hrow
  have hd0 : dsv t i = 0 := (mul_eq_zero.mp hrow).resolve_left (mul_ne_zero haN hβN)
  rwa [hd0] at hsv

/-- Strong imposition preserves `sv t i = 0` for all `t : ℝ` at boundary indices `i.1 = 0` and
`i.1 = N - 1`, regardless of arbitrary interior sources. -/
theorem strong_preserves_boundary_sigma {M N : ℕ} {aN βN : Fin N → ℝ}
    (DM : Matrix (Fin N) (Fin M) ℝ) {V : ℝ → Fin M → ℝ} {sv sσ dsv : ℝ → Fin N → ℝ} {i : Fin N}
    (hi : i.1 = 0 ∨ i.1 = N - 1) (haN : aN i ≠ 0) (hβN : βN i ≠ 0) (hsσ : ∀ τ, sσ τ i = 0)
    (hsv : ∀ τ, HasDerivAt (fun s ↦ sv s i) (dsv τ i) τ)
    (heqsv : ∀ τ, (Matrix.diagonal aN * Matrix.diagonal βN).mulVec (dsv τ) =
      (Matrix.diagonal aN * zeroBoundaryRows DM).mulVec (V τ) +
        (Matrix.diagonal aN).mulVec (sσ τ))
    (hinit : sv 0 i = 0) (t : ℝ) : sv t i = 0 := by
  have hconst := eq_of_hasDerivAt_zero
    (fun τ ↦ hasDerivAt_strong_boundary_sigma_zero DM hi haN hβN (hsσ τ) (hsv τ) (heqsv τ)) t 0
  rwa [hinit] at hconst

/-- Entrywise formula for `zeroBoundaryDiag`. -/
@[simp, grind =]
theorem zeroBoundaryDiag_apply (N : ℕ) (i j : Fin N) :
    zeroBoundaryDiag N i j =
      if i = j then (if i.1 = 0 ∨ i.1 = N - 1 then 0 else 1) else 0 := by
  simp [zeroBoundaryDiag, Matrix.diagonal_apply]

/-- Modular SBP-SAT boundary-data identity: reusing any SBP operator pair satisfying
`Q = -e^L (P^L)ᵀ + e^R (P^R)ᵀ` with inhomogeneous penalty targets `(gL, gR)` leaves only the
target boundary power `-gL * (P^L)ᵀ V + gR * (P^R)ᵀ V` in `dE/dt`. -/
theorem hasDerivAt_discreteEnergy1D_inhomogeneous_sat {M N : ℕ} (aM ρM : Fin M → ℝ)
    (aN βN : Fin N → ℝ) (DN : Matrix (Fin M) (Fin N) ℝ) (DM : Matrix (Fin N) (Fin M) ℝ)
    {PL PR : Fin M → ℝ}
    (hQ : sbpQ (Matrix.diagonal aM) (Matrix.diagonal aN) DN DM =
      -vecOuter (leftBasisVec N) PL + vecOuter (rightBasisVec N) PR)
    {V : ℝ → Fin M → ℝ} {sv : ℝ → Fin N → ℝ} {dV : Fin M → ℝ} {dsv : Fin N → ℝ}
    {gL gR t : ℝ}
    (hV : ∀ k, HasDerivAt (fun τ ↦ V τ k) (dV k) t)
    (hsv : ∀ i, HasDerivAt (fun τ ↦ sv τ i) (dsv i) t)
    (heqV : (Matrix.diagonal aM * Matrix.diagonal ρM).mulVec dV =
      (Matrix.diagonal aM * DN).mulVec (sv t) +
        (dotProduct (leftBasisVec N) (sv t) - gL) • PL -
        (dotProduct (rightBasisVec N) (sv t) - gR) • PR)
    (heqsv : (Matrix.diagonal aN * Matrix.diagonal βN).mulVec dsv =
      (Matrix.diagonal aN * DM).mulVec (V t)) :
    HasDerivAt
      (fun τ ↦ discreteEnergy1D (Matrix.diagonal aM) (Matrix.diagonal aN) ρM βN (V τ) (sv τ))
      (-gL * dotProduct PL (V t) + gR * dotProduct PR (V t)) t := by
  refine ((hasDerivAt_half_diag_quadForm aM ρM hV).add
    (hasDerivAt_half_diag_quadForm aN βN hsv)).congr_deriv ?_
  rw [heqV, heqsv, dotProduct_sub, dotProduct_add, dotProduct_smul, dotProduct_smul,
    smul_eq_mul, smul_eq_mul]
  have htr : dotProduct (V t) ((Matrix.diagonal aM * DN).mulVec (sv t)) =
      dotProduct (sv t) (((Matrix.diagonal aM * DN)ᵀ).mulVec (V t)) := by
    rw [Matrix.dotProduct_mulVec, dotProduct_comm, ← Matrix.mulVec_transpose]
  have hQ_eval : dotProduct (sv t) ((Matrix.diagonal aN * DM).mulVec (V t)) +
      dotProduct (sv t) (((Matrix.diagonal aM * DN)ᵀ).mulVec (V t)) =
      -dotProduct (leftBasisVec N) (sv t) * dotProduct PL (V t) +
        dotProduct (rightBasisVec N) (sv t) * dotProduct PR (V t) := by
    rw [← dotProduct_add, ← Matrix.add_mulVec, ← sbpQ_def, hQ,
      Matrix.add_mulVec, Matrix.neg_mulVec, dotProduct_add, dotProduct_neg,
      dotProduct_vecOuter_mulVec, dotProduct_vecOuter_mulVec, neg_mul]
  rw [htr, dotProduct_comm (V t) PL, dotProduct_comm (V t) PR]
  linarith

end Papers.arxiv_2209_00713
