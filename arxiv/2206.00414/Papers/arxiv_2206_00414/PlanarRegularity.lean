module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John. D. Gibbon, Kolluru Venkata Kiran,
   Nadia Bihari Padhan, Rahul Pandit, "An analytical and computational study of the
   incompressible Toner-Tu Equations", arXiv:2206.00414v2, https://arxiv.org/abs/2206.00414,
   DOI: https://doi.org/10.1016/j.physd.2022.133594. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_00414.PlanarVorticity

import PaperLib.Analysis.Sobolev.PeriodicLadyzhenskaya
import PaperLib.Analysis.Sobolev.PeriodicLogConvexity
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.CompMul
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Planar Enstrophy Balance, Interpolation, and Uniform Regularity

This module formalizes the two-dimensional (`d = 2`) enstrophy balance, `L^6`–`H^1`–`L^4`
interpolation, exponential enstrophy bound, and uniform-in-time absorbing ball of
`arXiv:2206.00414v2`:

1. Exact 2D enstrophy identity `\frac{1}{2} \dot{H}_1 = \alpha_0 H_1 - \mathrm{Re}_\nu^{-1} H_2 -
   \mathrm{Re}_\beta \int_{V_2} \omega \, \mathrm{curl}(|u|^2 u)`, sharp inequality
   `\frac{1}{2} \dot{H}_1 + \mathrm{Re}_\nu^{-1} H_2 \le \alpha_0 H_1`, and weakened `L^6`
   form.
2. Zero-mean and arbitrary-mean 2D `L^6`–`H^1`–`L^4` interpolation inequalities on
   `unitPeriodicBox 2`, together with the non-zero-mean uniform flocking counterexample.
3. Exponential bound `H_1(u(t)) \le H_1(u(0)) e^{2\alpha_0 t}`, uniform-in-time absorbing ball
   bound, and global attractor bound `\limsup_{t \to \infty} H_1(u(t)) \le
   \alpha_0 \mathcal{A}_0 \mathrm{Re}_\nu`.

## Main declarations

* `Papers.arxiv_2206_00414.IsPeriodicITTSolutionOn.hasDerivAt_sobolevH_one_two`,
  `Papers.arxiv_2206_00414.IsPeriodicITTSolutionOn.sobolevH_one_energy_identity_two`,
  `Papers.arxiv_2206_00414.IsPeriodicITTSolutionOn.sobolevH_one_sharp_inequality_two`,
  `Papers.arxiv_2206_00414.IsPeriodicITTSolutionOn.sobolevH_one_inequality_two`.
* `Papers.arxiv_2206_00414.exists_setIntegral_norm_pow_six_le_two_of_zeroMean`,
  `Papers.arxiv_2206_00414.exists_setIntegral_norm_pow_six_le_two`,
  `Papers.arxiv_2206_00414.uniformFrozenVelocity_l6_witness`.
* `Papers.arxiv_2206_00414.IsPeriodicITTSolutionOn.sobolevH_one_le_exp_two`,
  `Papers.arxiv_2206_00414.IsPeriodicITTSolutionOn.sobolevH_one_le_uniform_two`,
  `Papers.arxiv_2206_00414.IsPeriodicITTSolutionOn.limsup_sobolevH_one_le_two`.

## Source correspondence

* `arxiv-2.tex` (`arXiv:2206.00414v2`):
  * `\label{subsec:reg1}`, and `\label{ee3c}`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2206_00414

open Filter InnerProductSpace MeasureTheory PeriodicBox Set Topology
open scoped ContDiff ENNReal Gradient InnerProductSpace Laplacian Pointwise Real

/-! ### 1. Enstrophy Balance and Sharp Inequality -/

/-- Exact time derivative of 2D enstrophy `H_1(u(t))` along a smooth periodic ITT solution on
open `U`. -/
theorem IsPeriodicITTSolutionOn.hasDerivAt_sobolevH_one_two {P : DimensionlessITT}
    {U : Set ℝ} (hU : IsOpen U)
    {u : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {p : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hsol : IsPeriodicITTSolutionOn 2 P U u p) {t : ℝ} (ht : t ∈ U) :
    HasDerivAt (fun τ ↦ sobolevH 1 (u τ))
      (2 * (P.α₀ * sobolevH 1 (u t) - P.Re_ν⁻¹ * sobolevH 2 (u t) -
        P.Re_β * ∫ x in unitPeriodicBox 2,
          planarVorticity (u t) x *
            planarVorticity (fun y ↦ ‖u t y‖ ^ 2 • u t y) x)) t := by
  have hd1 := hsol.hasDerivAt_unitSobolevEnergy hU ht 1
  simp only [sobolevH_def]
  refine hd1.congr_deriv ?_
  congr 1
  have hu_per := hsol.u_periodic t ht
  have hp_per := hsol.p_periodic t ht
  have hu_cd := hsol.u_spatial_smooth t ht
  have hp_cd := hsol.p_spatial_smooth t ht
  have hdiv := hsol.div_free t ht
  have hrhs_eq := isPeriodicITTSolutionOn_timeDerivVec_eq_rhs hsol ht
  have hw_cd : ContDiff ℝ ∞ (timeDerivVec u t) := by
    rw [hrhs_eq]
    exact contDiff_itt_rhs P hu_cd hp_cd
  have hc_per : IsSpatiallyPeriodic 1 (TauCeti.PDE.directionalConvection (u t) (u t)) := by
    intro y k
    rw [TauCeti.PDE.directionalConvection_apply, TauCeti.PDE.directionalConvection_apply]
    have hfun : (fun z ↦ u t (z + (1 : ℝ) • EuclideanSpace.single k 1)) = u t :=
      funext fun z ↦ hu_per z k
    have hfd := congrArg (fun g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) ↦
      fderiv ℝ g y) hfun
    rw [fderiv_comp_add_right] at hfd
    rw [hfd, hu_per y k]
  have hp_grad_per : IsSpatiallyPeriodic 1 (∇ (p t)) := fun y k ↦ by
    have hfun : (fun z ↦ p t (z + (1 : ℝ) • EuclideanSpace.single k 1)) = p t :=
      funext fun z ↦ hp_per z k
    have hfd := congrArg (fun g : EuclideanSpace ℝ (Fin 2) → ℝ ↦ fderiv ℝ g y) hfun
    rw [fderiv_comp_add_right] at hfd
    rw [gradient, gradient, hfd]
  have hw_per : IsSpatiallyPeriodic 1 (timeDerivVec u t) := by
    rw [hrhs_eq]
    exact (((((hu_per.const_smul P.α₀).add
      (hu_per.laplacian.const_smul P.Re_ν⁻¹)).sub
      ((hu_per.norm.comp (· ^ 2) |>.smul hu_per).const_smul P.Re_β))).sub hc_per).sub
      hp_grad_per
  have hibp_w : ∑ α : Fin 1 → Fin 2,
      ∫ x in unitPeriodicBox 2,
        ⟪multiPartialDeriv α (u t) x, multiPartialDeriv α (timeDerivVec u t) x⟫_ℝ =
      -∫ x in unitPeriodicBox 2, ⟪Δ (u t) x, timeDerivVec u t x⟫_ℝ := by
    let e : Fin 2 ≃ (Fin 1 → Fin 2) := (Equiv.funUnique (Fin 1) (Fin 2)).symm
    rw [← Equiv.sum_comp e]
    have hterm : ∀ j : Fin 2,
        ∫ x in unitPeriodicBox 2,
          ⟪multiPartialDeriv (e j) (u t) x, multiPartialDeriv (e j) (timeDerivVec u t) x⟫_ℝ =
          -∫ x in unitPeriodicBox 2, ⟪coordPartial j (coordPartial j (u t)) x,
            timeDerivVec u t x⟫_ℝ := fun j ↦ by
      have he1 : ∀ (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) x,
          multiPartialDeriv (e j) f x = coordPartial j f x := fun f x ↦
        multiPartialDeriv_one j f x
      simp_rw [he1]
      have h := setIntegral_inner_coordPartial_periodicBox zero_lt_one
        (hu_per.coordPartial j) hw_per
        (hu_cd.coordPartial (m := 1) (by simp) j) (hw_cd.of_le (by simp)) j
      rw [periodicBox_one] at h
      linarith
    simp_rw [hterm, Finset.sum_neg_distrib]
    have hint_j : ∀ j : Fin 2,
        IntegrableOn (fun x ↦ ⟪coordPartial j (coordPartial j (u t)) x, timeDerivVec u t x⟫_ℝ)
          (unitPeriodicBox 2) volume := fun j ↦
      (((hu_cd.coordPartial (m := 1) (by simp) j).coordPartial (m := 0) (by simp) j).continuous
        |>.inner hw_cd.continuous).continuousOn.integrableOn_compact (isCompact_unitPeriodicBox 2)
    rw [← integral_finsetSum Finset.univ fun j _ ↦ hint_j j]
    congr 1
    refine setIntegral_congr_fun (measurableSet_unitPeriodicBox 2) fun x _ ↦ ?_
    rw [laplacian_eq_sum_coordPartial (hu_cd.of_le (by simp)) x, sum_inner]
  have hΔ_lin : -∫ x in unitPeriodicBox 2, ⟪Δ (u t) x, P.α₀ • u t x⟫_ℝ =
      P.α₀ * unitSobolevEnergy 1 (u t) := by
    have hpt : (fun x ↦ ⟪Δ (u t) x, P.α₀ • u t x⟫_ℝ) = fun x ↦ P.α₀ * ⟪u t x, Δ (u t) x⟫_ℝ :=
      funext fun x ↦ by rw [inner_smul_right, real_inner_comm]
    have hlap := setIntegral_inner_laplacian_periodicBox zero_lt_one hu_per
      (hu_cd.of_le (by norm_num))
    rw [periodicBox_one, periodicSobolevEnergy_one] at hlap
    rw [hpt, integral_const_mul, ← mul_neg, hlap]
  have hΔ_visc : -∫ x in unitPeriodicBox 2, ⟪Δ (u t) x, P.Re_ν⁻¹ • Δ (u t) x⟫_ℝ =
      -P.Re_ν⁻¹ * unitSobolevEnergy 2 (u t) := by
    have hpt : (fun x ↦ ⟪Δ (u t) x, P.Re_ν⁻¹ • Δ (u t) x⟫_ℝ) =
        fun x ↦ P.Re_ν⁻¹ * ‖Δ (u t) x‖ ^ 2 := funext fun x ↦ by
      rw [inner_smul_right, real_inner_self_eq_norm_sq]
    have hlap2 := setIntegral_norm_laplacian_sq_periodicBox zero_lt_one hu_per
      (hu_cd.of_le (by norm_num))
    rw [periodicBox_one, periodicSobolevEnergy_one] at hlap2
    rw [hpt, integral_const_mul, hlap2]; ring
  have hΔ_cub : -∫ x in unitPeriodicBox 2,
      ⟪Δ (u t) x, -(P.Re_β • (‖u t x‖ ^ 2 • u t x))⟫_ℝ =
      -P.Re_β * ∫ x in unitPeriodicBox 2,
        planarVorticity (u t) x * planarVorticity (fun y ↦ ‖u t y‖ ^ 2 • u t y) x := by
    have hF_per : IsSpatiallyPeriodic 1 (fun y ↦ ‖u t y‖ ^ 2 • u t y) := fun y j ↦ by
      dsimp only; rw [hu_per y j]
    have hF_cd : ContDiff ℝ 1 (fun y ↦ ‖u t y‖ ^ 2 • u t y) := by
      have heq : (fun y ↦ ‖u t y‖ ^ 2 • u t y) = fun y ↦ ⟪u t y, u t y⟫_ℝ • u t y :=
        funext fun y ↦ by rw [real_inner_self_eq_norm_sq]
      rw [heq]
      exact (((hu_cd.inner ℝ hu_cd).smul hu_cd).of_le (by simp))
    have hcub := neg_setIntegral_planarVorticity_mul_eq_inner_laplacian hu_per hF_per
      (hu_cd.of_le (by norm_num)) hF_cd hdiv
    have hpt : (fun x ↦ ⟪Δ (u t) x, -(P.Re_β • (‖u t x‖ ^ 2 • u t x))⟫_ℝ) =
        fun x ↦ (-P.Re_β) * ⟪Δ (u t) x, ‖u t x‖ ^ 2 • u t x⟫_ℝ := funext fun x ↦ by
      rw [inner_neg_right, inner_smul_right]; ring
    rw [hpt, integral_const_mul, ← hcub]; ring
  have hΔ_conv : ∫ x in unitPeriodicBox 2,
      ⟪Δ (u t) x, TauCeti.PDE.directionalConvection (u t) (u t) x⟫_ℝ = 0 := by
    have hc_cd : ContDiff ℝ 1 (TauCeti.PDE.directionalConvection (u t) (u t)) := by
      have heq : TauCeti.PDE.directionalConvection (u t) (u t) =
          fun y ↦ fderiv ℝ (u t) y (u t y) :=
        funext fun y ↦ TauCeti.PDE.directionalConvection_apply (u t) (u t) y
      rw [heq]
      exact ((hu_cd.fderiv_right (m := ∞) (by simp)).clm_apply hu_cd).of_le (by simp)
    rw [← neg_setIntegral_planarVorticity_mul_eq_inner_laplacian hu_per hc_per
      (hu_cd.of_le (by norm_num)) hc_cd hdiv]
    have hω_sq : (fun x ↦ planarVorticity (u t) x *
          planarVorticity (TauCeti.PDE.directionalConvection (u t) (u t)) x) =
        fun x ↦ (1 / 2 : ℝ) * ⟪∇ (fun y ↦ planarVorticity (u t) y ^ 2) x, u t x⟫_ℝ :=
      funext fun x ↦ by
        rw [planarVorticity_directionalConvection_eq (hu_cd.of_le (by norm_num)) hdiv x]
        have hω_d : DifferentiableAt ℝ (planarVorticity (u t)) x :=
          (hu_cd.planarVorticity (m := 1) (by simp)).differentiable one_ne_zero x
        have hgrad_sq : ∇ (fun y ↦ planarVorticity (u t) y ^ 2) x =
            (2 * planarVorticity (u t) x) • ∇ (planarVorticity (u t)) x := by
          have hcomp : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * planarVorticity (u t) x)
              (planarVorticity (u t) x) := by
            simpa using hasDerivAt_pow 2 (planarVorticity (u t) x)
          exact (hcomp.comp_hasGradientAt hω_d.hasGradientAt).gradient
        rw [hgrad_sq, inner_smul_left, conj_trivial, real_inner_comm (∇ (planarVorticity (u t)) x)]
        ring
    have hsq_cd : ContDiff ℝ 1 (fun y ↦ planarVorticity (u t) y ^ 2) :=
      (hu_cd.planarVorticity (m := 1) (by simp)).pow 2
    have h0 := setIntegral_inner_gradient_periodicBox_eq_zero zero_lt_one
      ((hu_per.planarVorticity).comp (· ^ 2)) hu_per hsq_cd (hu_cd.of_le (by simp)) hdiv
    rw [periodicBox_one] at h0
    simp only [Function.comp_def] at h0
    rw [hω_sq, integral_const_mul, h0, mul_zero, neg_zero]
  have hΔ_grad : ∫ x in unitPeriodicBox 2, ⟪Δ (u t) x, ∇ (p t) x⟫_ℝ = 0 := by
    rw [← neg_setIntegral_planarVorticity_mul_eq_inner_laplacian hu_per hp_grad_per
      (hu_cd.of_le (by norm_num)) (hp_cd.gradient_right (m := 1) (by simp)) hdiv]
    simp_rw [planarVorticity_gradient_eq_zero (hp_cd.of_le (by norm_num)), mul_zero, integral_zero,
      neg_zero]
  have hΔ_cont : Continuous (Δ (u t)) := (hu_cd.of_le (by norm_num)).continuous_laplacian
  have h1_int : IntegrableOn (fun x ↦ ⟪Δ (u t) x, P.α₀ • u t x⟫_ℝ) (unitPeriodicBox 2) volume :=
    (hΔ_cont.inner (hu_cd.continuous.const_smul P.α₀)).continuousOn.integrableOn_compact
      (isCompact_unitPeriodicBox 2)
  have h2_int : IntegrableOn (fun x ↦ ⟪Δ (u t) x, P.Re_ν⁻¹ • Δ (u t) x⟫_ℝ)
      (unitPeriodicBox 2) volume :=
    (hΔ_cont.inner (hΔ_cont.const_smul P.Re_ν⁻¹)).continuousOn.integrableOn_compact
      (isCompact_unitPeriodicBox 2)
  have h3_int : IntegrableOn (fun x ↦ ⟪Δ (u t) x, P.Re_β • (‖u t x‖ ^ 2 • u t x)⟫_ℝ)
      (unitPeriodicBox 2) volume :=
    (hΔ_cont.inner (((hu_cd.continuous.norm.pow 2).smul hu_cd.continuous).const_smul P.Re_β))
      |>.continuousOn.integrableOn_compact (isCompact_unitPeriodicBox 2)
  have h4_int : IntegrableOn
      (fun x ↦ ⟪Δ (u t) x, TauCeti.PDE.directionalConvection (u t) (u t) x⟫_ℝ)
      (unitPeriodicBox 2) volume := by
    have hc : Continuous (TauCeti.PDE.directionalConvection (u t) (u t)) := by
      have heq : TauCeti.PDE.directionalConvection (u t) (u t) =
          fun y ↦ fderiv ℝ (u t) y (u t y) :=
        funext fun y ↦ TauCeti.PDE.directionalConvection_apply (u t) (u t) y
      rw [heq]
      exact (hu_cd.continuous_fderiv (by simp)).clm_apply hu_cd.continuous
    exact (hΔ_cont.inner hc).continuousOn.integrableOn_compact (isCompact_unitPeriodicBox 2)
  have h5_int : IntegrableOn (fun x ↦ ⟪Δ (u t) x, ∇ (p t) x⟫_ℝ) (unitPeriodicBox 2) volume :=
    (hΔ_cont.inner (hp_cd.continuous_gradient (by simp))).continuousOn.integrableOn_compact
      (isCompact_unitPeriodicBox 2)
  rw [hibp_w, hrhs_eq]
  have hpt : (fun x ↦ ⟪Δ (u t) x,
        P.α₀ • u t x + P.Re_ν⁻¹ • Δ (u t) x - P.Re_β • (‖u t x‖ ^ 2 • u t x) -
          TauCeti.PDE.directionalConvection (u t) (u t) x - ∇ (p t) x⟫_ℝ) =
      fun x ↦ ⟪Δ (u t) x, P.α₀ • u t x⟫_ℝ + ⟪Δ (u t) x, P.Re_ν⁻¹ • Δ (u t) x⟫_ℝ -
        ⟪Δ (u t) x, P.Re_β • (‖u t x‖ ^ 2 • u t x)⟫_ℝ -
        ⟪Δ (u t) x, TauCeti.PDE.directionalConvection (u t) (u t) x⟫_ℝ -
        ⟪Δ (u t) x, ∇ (p t) x⟫_ℝ := funext fun x ↦ by
    rw [inner_sub_right, inner_sub_right, inner_sub_right, inner_add_right]
  have hs5 := integral_sub (((h1_int.add h2_int).sub h3_int).sub h4_int) h5_int
  have hs4 := integral_sub ((h1_int.add h2_int).sub h3_int) h4_int
  have hs3 := integral_sub (h1_int.add h2_int) h3_int
  have ha12 := integral_add h1_int h2_int
  dsimp only [Pi.sub_apply, Pi.add_apply] at hs5 hs4 hs3 ha12
  rw [hpt, hs5, hs4, hs3, ha12]
  have h3_neg : -∫ x in unitPeriodicBox 2, ⟪Δ (u t) x, P.Re_β • (‖u t x‖ ^ 2 • u t x)⟫_ℝ =
      ∫ x in unitPeriodicBox 2, ⟪Δ (u t) x, -(P.Re_β • (‖u t x‖ ^ 2 • u t x))⟫_ℝ := by
    simp_rw [inner_neg_right, integral_neg]
  linarith [hΔ_lin, hΔ_visc, hΔ_cub, h3_neg, hΔ_conv, hΔ_grad]

/-- Exact 2D enstrophy balance identity along a smooth periodic ITT solution on open `U`. -/
theorem IsPeriodicITTSolutionOn.sobolevH_one_energy_identity_two {P : DimensionlessITT}
    {U : Set ℝ} (hU : IsOpen U)
    {u : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {p : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hsol : IsPeriodicITTSolutionOn 2 P U u p) {t : ℝ} (ht : t ∈ U) :
    (1 / 2 : ℝ) * deriv (fun τ ↦ sobolevH 1 (u τ)) t =
      P.α₀ * sobolevH 1 (u t) - P.Re_ν⁻¹ * sobolevH 2 (u t) -
        P.Re_β * ∫ x in unitPeriodicBox 2,
          planarVorticity (u t) x *
            planarVorticity (fun y ↦ ‖u t y‖ ^ 2 • u t y) x := by
  rw [(hsol.hasDerivAt_sobolevH_one_two hU ht).deriv]
  ring

/-- Sharp 2D enstrophy differential inequality using the non-positive sign of the cubic
vorticity pairing: `\frac{1}{2} \dot{H}_1 + \mathrm{Re}_\nu^{-1} H_2 \le \alpha_0 H_1`. -/
theorem IsPeriodicITTSolutionOn.sobolevH_one_sharp_inequality_two {P : DimensionlessITT}
    {U : Set ℝ} (hU : IsOpen U)
    {u : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {p : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hsol : IsPeriodicITTSolutionOn 2 P U u p) {t : ℝ} (ht : t ∈ U) :
    (1 / 2 : ℝ) * deriv (fun τ ↦ sobolevH 1 (u τ)) t + P.Re_ν⁻¹ * sobolevH 2 (u t) ≤
      P.α₀ * sobolevH 1 (u t) := by
  have hid := hsol.sobolevH_one_energy_identity_two hU ht
  have hcub := neg_setIntegral_planarVorticity_mul_cubic_nonpos (hsol.u_periodic t ht)
    ((hsol.u_spatial_smooth t ht).of_le (by norm_num)) (hsol.div_free t ht)
  have hmul : -P.Re_β * ∫ x in unitPeriodicBox 2,
      planarVorticity (u t) x * planarVorticity (fun y ↦ ‖u t y‖ ^ 2 • u t y) x ≤ 0 := by
    have := mul_nonpos_of_nonneg_of_nonpos P.Re_β_pos.le hcub
    linarith
  linarith

/-- Weakened 2D enstrophy differential inequality with an `L^6` remainder term. -/
theorem IsPeriodicITTSolutionOn.sobolevH_one_inequality_two {P : DimensionlessITT}
    {U : Set ℝ} (hU : IsOpen U)
    {u : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {p : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hsol : IsPeriodicITTSolutionOn 2 P U u p) {t : ℝ} (ht : t ∈ U) :
    (1 / 2 : ℝ) * deriv (fun τ ↦ sobolevH 1 (u τ)) t ≤
      P.α₀ * sobolevH 1 (u t) - (1 / 2 : ℝ) * P.Re_ν⁻¹ * sobolevH 2 (u t) +
        (1 / 2 : ℝ) * P.Re_β ^ 2 * P.Re_ν *
          ∫ x in unitPeriodicBox 2, ‖u t x‖ ^ 6 := by
  have hsharp := hsol.sobolevH_one_sharp_inequality_two hU ht
  have h2_nn : 0 ≤ P.Re_ν⁻¹ * sobolevH 2 (u t) :=
    mul_nonneg (inv_nonneg.mpr P.Re_ν_pos.le) (sobolevH_nonneg 2 (u t))
  have hl6_nn : 0 ≤ (1 / 2 : ℝ) * P.Re_β ^ 2 * P.Re_ν *
      ∫ x in unitPeriodicBox 2, ‖u t x‖ ^ 6 :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg P.Re_β)) P.Re_ν_pos.le)
      (setIntegral_nonneg (measurableSet_unitPeriodicBox 2) fun _ _ ↦ pow_nonneg (norm_nonneg _) 6)
  linarith

/-! ### 2. Planar `L^6` Interpolation, Exponential Growth, and Uniform Absorbing Ball -/

/-- Zero-mean 2D Gagliardo–Nirenberg / Ladyzhenskaya `L^6`–`H^1`–`L^4` interpolation on
`unitPeriodicBox 2`: `\int_{V_2} |u|^6 \le C H_1(u) \int_{V_2} |u|^4`. -/
theorem exists_setIntegral_norm_pow_six_le_two_of_zeroMean :
    ∃ C > 0, ∀ (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)),
      IsPeriodicZeroMean 1 u → ContDiff ℝ 1 u →
        ∫ x in unitPeriodicBox 2, ‖u x‖ ^ 6 ≤
          C * sobolevH 1 u * ∫ x in unitPeriodicBox 2, ‖u x‖ ^ 4 := by
  obtain ⟨C, hC_pos, hC⟩ := PeriodicBox.exists_setIntegral_norm_pow_six_le_of_zeroMean (k := 2)
  refine ⟨C, hC_pos, fun u hu_zm hu_cd ↦ ?_⟩
  rw [sobolevH_apply]
  exact hC u hu_zm hu_cd

/-- Arbitrary-mean 2D `L^6`–`H^1`–`L^4` interpolation on `unitPeriodicBox 2`:
`\int_{V_2} |u|^6 \le C (H_1(u) \int_{V_2} |u|^4 + (\int_{V_2} |u|^4)^{3/2})`. -/
theorem exists_setIntegral_norm_pow_six_le_two :
    ∃ C > 0, ∀ (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)),
      IsSpatiallyPeriodic 1 u → ContDiff ℝ 1 u →
        ∫ x in unitPeriodicBox 2, ‖u x‖ ^ 6 ≤
          C * (sobolevH 1 u * (∫ x in unitPeriodicBox 2, ‖u x‖ ^ 4) +
            (∫ x in unitPeriodicBox 2, ‖u x‖ ^ 4) ^ (3 / 2 : ℝ)) := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := exists_unitLpNorm_six_le (k := 2)
  refine ⟨64 * C₁ ^ 6, by positivity, fun u hu_per hu_cd ↦ ?_⟩
  let A : ℝ := ∫ x in unitPeriodicBox 2, ‖u x‖ ^ 4
  have hA_nn : 0 ≤ A := setIntegral_nonneg (measurableSet_unitPeriodicBox 2)
    fun _ _ ↦ pow_nonneg (norm_nonneg _) 4
  have hl4_eq : unitLpNorm 4 u ^ (4 : ℝ) = A := by
    rw [unitLpNorm_rpow (by norm_num)]
    exact setIntegral_congr_fun (measurableSet_unitPeriodicBox 2) fun x _ ↦ by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hl6_eq : unitLpNorm 6 u ^ 6 = ∫ x in unitPeriodicBox 2, ‖u x‖ ^ 6 := by
    rw [← Real.rpow_natCast (unitLpNorm 6 u) 6,
      show ((6 : ℕ) : ℝ) = (6 : ℝ) by norm_num, unitLpNorm_rpow (by norm_num)]
    exact setIntegral_congr_fun (measurableSet_unitPeriodicBox 2) fun x _ ↦ by
      rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hpow6 := pow_le_pow_left₀ (unitLpNorm_nonneg 6 u) (hC₁ u hu_per hu_cd) 6
  rw [hl6_eq, mul_pow] at hpow6
  let a : ℝ := unitSobolevEnergy 1 u ^ (1 / 6 : ℝ) * unitLpNorm 4 u ^ (2 / 3 : ℝ)
  let b : ℝ := unitLpNorm 4 u
  have ha_nn : 0 ≤ a := mul_nonneg (Real.rpow_nonneg (unitSobolevEnergy_nonneg 1 u) _)
    (Real.rpow_nonneg (unitLpNorm_nonneg 4 u) _)
  have hb_nn : 0 ≤ b := unitLpNorm_nonneg 4 u
  have hab6 : (a + b) ^ 6 ≤ 64 * (a ^ 6 + b ^ 6) := by
    have hm : a + b ≤ 2 * max a b := by linarith [le_max_left a b, le_max_right a b]
    have hm6 := pow_le_pow_left₀ (add_nonneg ha_nn hb_nn) hm 6
    have hmax6 : (max a b) ^ 6 ≤ a ^ 6 + b ^ 6 := by
      rcases le_total a b with hab | hba
      · rw [max_eq_right hab]; linarith [pow_nonneg ha_nn 6]
      · rw [max_eq_left hba]; linarith [pow_nonneg hb_nn 6]
    calc (a + b) ^ 6 ≤ (2 * max a b) ^ 6 := hm6
      _ = 64 * (max a b) ^ 6 := by ring
      _ ≤ 64 * (a ^ 6 + b ^ 6) := by linarith
  have ha6 : a ^ 6 = sobolevH 1 u * A := by
    dsimp only [a]
    rw [mul_pow, ← Real.rpow_natCast (unitSobolevEnergy 1 u ^ (1 / 6 : ℝ)) 6,
      ← Real.rpow_mul (unitSobolevEnergy_nonneg 1 u),
      ← Real.rpow_natCast (unitLpNorm 4 u ^ (2 / 3 : ℝ)) 6,
      ← Real.rpow_mul (unitLpNorm_nonneg 4 u)]
    have h16 : (1 / 6 : ℝ) * ((6 : ℕ) : ℝ) = 1 := by norm_num
    have h23 : (2 / 3 : ℝ) * ((6 : ℕ) : ℝ) = 4 := by norm_num
    rw [h16, h23, Real.rpow_one, hl4_eq, sobolevH_apply]
  have hb6 : b ^ 6 = A ^ (3 / 2 : ℝ) := by
    dsimp only [b]
    rw [← Real.rpow_natCast (unitLpNorm 4 u) 6, ← hl4_eq,
      ← Real.rpow_mul (unitLpNorm_nonneg 4 u)]
    have h432 : (4 : ℝ) * (3 / 2 : ℝ) = ((6 : ℕ) : ℝ) := by norm_num
    rw [h432]
  simpa only [A] using calc ∫ x in unitPeriodicBox 2, ‖u x‖ ^ 6
      ≤ C₁ ^ 6 * (a + b) ^ 6 := hpow6
    _ ≤ C₁ ^ 6 * (64 * (a ^ 6 + b ^ 6)) :=
        mul_le_mul_of_nonneg_left hab6 (pow_nonneg hC₁_pos.le 6)
    _ = 64 * C₁ ^ 6 * (sobolevH 1 u * A + A ^ (3 / 2 : ℝ)) := by rw [ha6, hb6]; ring

/-- Non-zero-mean witness: spatially uniform equilibrated flocking flow `u(t, x) =
\sqrt{\mathcal{A}_0} e_0` solves the 2D ITT equations with `H_1 = 0` while `\int_{V_2} |u|^6 =
\mathcal{A}_0^3 > 0`, refuting any pure `C H_1 \int |u|^4` bound without zero spatial mean. -/
theorem uniformFrozenVelocity_l6_witness (P : DimensionlessITT)
    {e₀ : EuclideanSpace ℝ (Fin 2)} (he₀ : ‖e₀‖ = 1) (t : ℝ) :
    IsPeriodicITTSolutionOn 2 P Set.univ (uniformFrozenVelocity 2 P e₀) (fun _ _ ↦ 0) ∧
      sobolevH 1 (uniformFrozenVelocity 2 P e₀ t) = 0 ∧
      ∫ x in unitPeriodicBox 2, ‖uniformFrozenVelocity 2 P e₀ t x‖ ^ 6 =
        P.activityParam ^ 3 ∧
      ∀ C : ℝ, C * sobolevH 1 (uniformFrozenVelocity 2 P e₀ t) *
          ∫ x in unitPeriodicBox 2, ‖uniformFrozenVelocity 2 P e₀ t x‖ ^ 4 <
        ∫ x in unitPeriodicBox 2, ‖uniformFrozenVelocity 2 P e₀ t x‖ ^ 6 := by
  have hsol := isPeriodicITTSolutionOn_uniformFrozenVelocity (d := 2) P he₀
  have hH1 : sobolevH 1 (uniformFrozenVelocity 2 P e₀ t) = 0 := by
    rw [sobolevH_apply, unitSobolevEnergy_def, periodicSobolevEnergy_def]
    have hpt : ∀ x, iteratedGradHSNormSq 1 (uniformFrozenVelocity 2 P e₀ t) x = 0 := fun x ↦ by
      rw [iteratedGradHSNormSq_one]
      exact Finset.sum_eq_zero fun j _ ↦ by simp [uniformFrozenVelocity_def]
    simp_rw [hpt, integral_zero]
  have hl6 : ∫ x in unitPeriodicBox 2, ‖uniformFrozenVelocity 2 P e₀ t x‖ ^ 6 =
      P.activityParam ^ 3 := by
    have hpt : ∀ x, ‖uniformFrozenVelocity 2 P e₀ t x‖ ^ 6 = P.activityParam ^ 3 := fun x ↦ by
      have h2 : ‖uniformFrozenVelocity 2 P e₀ t x‖ ^ 2 = P.activityParam := by
        rw [uniformFrozenVelocity_apply, norm_smul, he₀, mul_one,
          Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt P.activityParam_pos.le]
      calc ‖uniformFrozenVelocity 2 P e₀ t x‖ ^ 6
          = (‖uniformFrozenVelocity 2 P e₀ t x‖ ^ 2) ^ 3 := by ring
        _ = P.activityParam ^ 3 := by rw [h2]
    simp only [hpt, setIntegral_const, Measure.real, volume_unitPeriodicBox_eq 2,
      ENNReal.toReal_one, one_smul]
  refine ⟨hsol, hH1, hl6, fun C ↦ ?_⟩
  rw [hH1, hl6, mul_zero, zero_mul]
  exact pow_pos P.activityParam_pos 3

/-- Exponential enstrophy bound in 2D: `H_1(u(t)) \le H_1(u(0)) e^{2\alpha_0 t}` for all
`t \ge 0` with `[0, t] \subseteq U`. -/
theorem IsPeriodicITTSolutionOn.sobolevH_one_le_exp_two {P : DimensionlessITT}
    {U : Set ℝ} (hU : IsOpen U)
    {u : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {p : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hsol : IsPeriodicITTSolutionOn 2 P U u p) {t : ℝ} (ht : 0 ≤ t)
    (hsub : Set.Icc 0 t ⊆ U) :
    sobolevH 1 (u t) ≤ sobolevH 1 (u 0) * Real.exp (2 * P.α₀ * t) := by
  let Ψ : ℝ → ℝ := fun τ ↦ Real.exp (-2 * P.α₀ * τ) * sobolevH 1 (u τ)
  have hΨ_deriv : ∀ τ ∈ Set.Icc 0 t,
      HasDerivWithinAt Ψ
        (Real.exp (-2 * P.α₀ * τ) *
          (deriv (fun s ↦ sobolevH 1 (u s)) τ - 2 * P.α₀ * sobolevH 1 (u τ)))
        (Set.Icc 0 t) τ := fun τ hτ ↦ by
    have hH1 := hsol.hasDerivAt_sobolevH_one_two hU (hsub hτ)
    have hH1' : HasDerivAt (fun s ↦ sobolevH 1 (u s))
        (deriv (fun s ↦ sobolevH 1 (u s)) τ) τ := by
      rw [hH1.deriv]
      exact hH1
    have hlin : HasDerivAt (fun s : ℝ ↦ -2 * P.α₀ * s) (-2 * P.α₀) τ := by
      refine ((hasDerivAt_id' τ).const_mul (-2 * P.α₀)).congr_deriv ?_
      ring
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-2 * P.α₀ * s))
        (-2 * P.α₀ * Real.exp (-2 * P.α₀ * τ)) τ := by
      refine hlin.exp.congr_deriv ?_
      ring
    have hprod : HasDerivAt Ψ
        (Real.exp (-2 * P.α₀ * τ) *
          (deriv (fun s ↦ sobolevH 1 (u s)) τ - 2 * P.α₀ * sobolevH 1 (u τ))) τ := by
      refine (hexp.mul hH1').congr_deriv ?_
      ring
    exact hprod.hasDerivWithinAt
  have hΨ_nonpos : ∀ τ ∈ Set.Icc 0 t,
      Real.exp (-2 * P.α₀ * τ) *
        (deriv (fun s ↦ sobolevH 1 (u s)) τ - 2 * P.α₀ * sobolevH 1 (u τ)) ≤ 0 := fun τ hτ ↦ by
    have hsharp := hsol.sobolevH_one_sharp_inequality_two hU (hsub hτ)
    have h2_nn : 0 ≤ P.Re_ν⁻¹ * sobolevH 2 (u τ) :=
      mul_nonneg (inv_nonneg.mpr P.Re_ν_pos.le) (sobolevH_nonneg 2 (u τ))
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith)
  have hanti : AntitoneOn Ψ (Set.Icc 0 t) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 t)
      (fun τ hτ ↦ (hΨ_deriv τ hτ).continuousWithinAt)
      (fun τ hτ ↦ (hΨ_deriv τ (interior_subset hτ)).mono interior_subset)
      (fun τ hτ ↦ hΨ_nonpos τ (interior_subset hτ))
  have hΨt := hanti ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  dsimp only [Ψ] at hΨt
  rw [mul_zero, Real.exp_zero, one_mul] at hΨt
  have hmul := mul_le_mul_of_nonneg_left hΨt (Real.exp_pos (2 * P.α₀ * t)).le
  rw [← mul_assoc, ← Real.exp_add] at hmul
  have hexp0 : 2 * P.α₀ * t + -2 * P.α₀ * t = 0 := by ring
  rw [hexp0, Real.exp_zero, one_mul] at hmul
  linarith [hmul]

private lemma le_max_of_logistic_deriv {a b α β : ℝ} (hab : a ≤ b) (hβ : 0 < β)
    {f f' : ℝ → ℝ} (hf_nn : ∀ τ ∈ Set.Icc a b, 0 ≤ f τ)
    (hf_deriv : ∀ τ ∈ Set.Icc a b, HasDerivAt f (f' τ) τ)
    (hineq : ∀ τ ∈ Set.Icc a b, (1 / 2 : ℝ) * f' τ ≤ α * f τ - β * f τ ^ 2) :
    f b ≤ max (f a) (α / β) := by
  let M : ℝ := max (f a) (α / β)
  have hcont : ContinuousOn f (Set.Icc a b) := fun τ hτ ↦
    (hf_deriv τ hτ).continuousAt.continuousWithinAt
  by_contra hlt
  push Not at hlt
  let S : Set ℝ := {τ ∈ Set.Icc a b | f τ ≤ M}
  have hS_ne : S.Nonempty := ⟨a, ⟨le_rfl, hab⟩, le_max_left _ _⟩
  have hS_closed : IsClosed S := by
    have hS_eq : S = Set.Icc a b ∩ f ⁻¹' Set.Iic M := by ext τ; simp [S]
    rw [hS_eq]
    exact hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  let s : ℝ := sSup S
  have hs_mem : s ∈ S := hS_closed.csSup_mem hS_ne
    (bddAbove_Icc.mono (fun _ hx ↦ hx.1 : S ⊆ Set.Icc a b))
  have hs_le : s ≤ b := hs_mem.1.2
  have hs_lt : s < b := lt_of_le_of_ne hs_le fun hsb ↦ by
    have := hs_mem.2
    rw [hsb] at this
    linarith
  have hf_gt : ∀ τ ∈ Set.Ioo s b, M < f τ := fun τ ⟨h1, h2⟩ ↦ by
    by_contra hle
    push Not at hle
    exact (le_csSup (bddAbove_Icc.mono (fun _ hx ↦ hx.1 : S ⊆ Set.Icc a b))
      ⟨⟨hs_mem.1.1.trans h1.le, h2.le⟩, hle⟩).not_gt h1
  have hanti : AntitoneOn f (Set.Icc s b) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc s b)
      (hcont.mono (Set.Icc_subset_Icc_left hs_mem.1.1))
      (fun τ hτ ↦ (hf_deriv τ ⟨hs_mem.1.1.trans (interior_subset hτ).1,
        (interior_subset hτ).2⟩).hasDerivWithinAt)
      (fun τ hτ ↦ ?_)
    rw [interior_Icc] at hτ
    have hτ_mem : τ ∈ Set.Icc a b := ⟨hs_mem.1.1.trans hτ.1.le, hτ.2.le⟩
    have hM_gt : α / β < f τ := (le_max_right (f a) (α / β)).trans_lt (hf_gt τ hτ)
    have hfac : α * f τ - β * f τ ^ 2 = -β * f τ * (f τ - α / β) := by
      have hβ0 := hβ.ne'
      field_simp
      ring
    have hneg : α * f τ - β * f τ ^ 2 ≤ 0 := by
      rw [hfac]
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hβ.le) (hf_nn τ hτ_mem))
        (sub_pos.mpr hM_gt).le
    linarith [hineq τ hτ_mem]
  have hfb_le := hanti ⟨le_rfl, hs_lt.le⟩ ⟨hs_lt.le, le_rfl⟩ hs_lt.le
  linarith [hs_mem.2]

private lemma limsup_le_of_logistic_deriv {t₀ α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {f f' : ℝ → ℝ} (hf_nn : ∀ τ ≥ t₀, 0 ≤ f τ)
    (hf_deriv : ∀ τ ≥ t₀, HasDerivAt f (f' τ) τ)
    (hineq : ∀ τ ≥ t₀, (1 / 2 : ℝ) * f' τ ≤ α * f τ - β * f τ ^ 2) :
    Filter.limsup f Filter.atTop ≤ α / β := by
  let A : ℝ := α / β
  have hA_pos : 0 < A := div_pos hα hβ
  have hcob : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop f :=
    Filter.isCoboundedUnder_le_of_eventually_le Filter.atTop
      ((eventually_ge_atTop t₀).mono fun _ hτ ↦ hf_nn _ hτ)
  rcases le_or_gt (f t₀) A with hle | hgt
  · refine Filter.limsup_le_of_le hcob ?_
    filter_upwards [eventually_ge_atTop t₀] with t ht
    have hmax := le_max_of_logistic_deriv ht hβ (fun τ hτ ↦ hf_nn τ hτ.1)
      (fun τ hτ ↦ hf_deriv τ hτ.1) (fun τ hτ ↦ hineq τ hτ.1)
    rwa [max_eq_right hle] at hmax
  · let E₀ : ℝ := f t₀
    have hE₀_pos : 0 < E₀ := hA_pos.trans hgt
    let d : ℝ → ℝ := fun τ ↦ 1 + (A / E₀ - 1) * Real.exp (-2 * α * (τ - t₀))
    let B : ℝ → ℝ := fun τ ↦ A / d τ
    have hd_pos : ∀ τ ≥ t₀, 0 < d τ ∧ d τ < 1 := fun τ hτ ↦ by
      have hexp_pos : 0 < Real.exp (-2 * α * (τ - t₀)) := Real.exp_pos _
      have hexp_le : Real.exp (-2 * α * (τ - t₀)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith)
      have hq_pos : 0 < A / E₀ := div_pos hA_pos hE₀_pos
      have hq_lt : A / E₀ < 1 := (div_lt_one hE₀_pos).mpr hgt
      dsimp only [d]
      exact ⟨by nlinarith, by nlinarith⟩
    have hB_gt : ∀ τ ≥ t₀, A < B τ := fun τ hτ ↦ by
      dsimp only [B]
      rw [lt_div_iff₀ (hd_pos τ hτ).1]
      nlinarith [(hd_pos τ hτ).2]
    have hB_deriv : ∀ τ ≥ t₀, HasDerivAt B (2 * (α * B τ - β * B τ ^ 2)) τ := fun τ hτ ↦ by
      have hlin : HasDerivAt (fun s : ℝ ↦ -2 * α * (s - t₀)) (-2 * α) τ := by
        refine (((hasDerivAt_id' τ).sub_const t₀).const_mul (-2 * α)).congr_deriv ?_
        ring
      have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-2 * α * (s - t₀)))
          (-2 * α * Real.exp (-2 * α * (τ - t₀))) τ := by
        refine hlin.exp.congr_deriv ?_
        ring
      have hd_d : HasDerivAt d
          ((A / E₀ - 1) * (-2 * α * Real.exp (-2 * α * (τ - t₀)))) τ := by
        refine ((hexp.const_mul (A / E₀ - 1)).const_add (1 : ℝ)).congr_deriv ?_
        ring
      have hq := (hasDerivAt_const τ A).div hd_d (hd_pos τ hτ).1.ne'
      refine hq.congr_deriv ?_
      have hd0 := (hd_pos τ hτ).1.ne'
      have hβ0 := hβ.ne'
      have hnum : -(A * ((A / E₀ - 1) * (-2 * α * Real.exp (-2 * α * (τ - t₀))))) =
          2 * α * A * (d τ - 1) := by
        dsimp only [d]
        ring
      change (0 * d τ - A * ((A / E₀ - 1) * (-2 * α * Real.exp (-2 * α * (τ - t₀))))) /
          d τ ^ 2 = _
      rw [zero_mul, zero_sub, hnum]
      dsimp only [B, A]
      field_simp
    have hf_le_B : ∀ t ≥ t₀, f t ≤ B t := fun t ht ↦ by
      by_contra hlt
      push Not at hlt
      let S : Set ℝ := {τ ∈ Set.Icc t₀ t | f τ ≤ B τ}
      have hB0 : B t₀ = E₀ := by
        dsimp only [B, d]
        simp [div_div_cancel₀ hA_pos.ne']
      have hS_ne : S.Nonempty := ⟨t₀, ⟨le_rfl, ht⟩, hB0.symm.le⟩
      have hc1 : ContinuousOn f (Set.Icc t₀ t) := fun τ hτ ↦
        (hf_deriv τ hτ.1).continuousAt.continuousWithinAt
      have hc2 : ContinuousOn B (Set.Icc t₀ t) := fun τ hτ ↦
        (hB_deriv τ hτ.1).continuousAt.continuousWithinAt
      have hcont_diff : ContinuousOn (fun τ ↦ f τ - B τ) (Set.Icc t₀ t) := hc1.sub hc2
      have hS_closed : IsClosed S := by
        have heq : S = Set.Icc t₀ t ∩ (fun τ ↦ f τ - B τ) ⁻¹' Set.Iic 0 := by ext τ; simp [S]
        rw [heq]
        exact hcont_diff.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
      let s : ℝ := sSup S
      have hs_mem : s ∈ S := hS_closed.csSup_mem hS_ne
        (bddAbove_Icc.mono (fun _ hx ↦ hx.1 : S ⊆ Set.Icc t₀ t))
      have hs_lt : s < t := lt_of_le_of_ne hs_mem.1.2 fun hst ↦ by
        have := hs_mem.2
        rw [hst] at this
        linarith
      have hf_gt : ∀ τ ∈ Set.Ioo s t, B τ < f τ := fun τ ⟨h1, h2⟩ ↦ by
        by_contra hle
        push Not at hle
        exact (le_csSup
          (bddAbove_Icc.mono (fun _ hx ↦ hx.1 : S ⊆ Set.Icc t₀ t))
          ⟨⟨hs_mem.1.1.trans h1.le, h2.le⟩, hle⟩).not_gt h1
      have hanti : AntitoneOn (fun τ ↦ f τ - B τ) (Set.Icc s t) := by
        refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc s t)
          (hcont_diff.mono (Set.Icc_subset_Icc_left hs_mem.1.1))
          (fun τ hτ ↦ ((hf_deriv τ (hs_mem.1.1.trans (interior_subset hτ).1)).sub
            (hB_deriv τ (hs_mem.1.1.trans (interior_subset hτ).1))).hasDerivWithinAt)
          (fun τ hτ ↦ ?_)
        rw [interior_Icc] at hτ
        have hτ0 : t₀ ≤ τ := hs_mem.1.1.trans hτ.1.le
        have h1 := hineq τ hτ0
        have hB_tau := hB_gt τ hτ0
        have hfb_tau := hf_gt τ hτ
        have hfac : (α * f τ - β * f τ ^ 2) - (α * B τ - β * B τ ^ 2) =
            -β * (f τ - B τ) * (f τ + B τ - A) := by
          have hβ0 := hβ.ne'
          dsimp only [A]
          field_simp
          ring
        have hneg : (α * f τ - β * f τ ^ 2) - (α * B τ - β * B τ ^ 2) ≤ 0 := by
          rw [hfac]
          exact mul_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hβ.le) (sub_pos.mpr hfb_tau).le)
            (by linarith)
        linarith
      have hfb_le := hanti ⟨le_rfl, hs_lt.le⟩ ⟨hs_lt.le, le_rfl⟩ hs_lt.le
      linarith [hs_mem.2]
    have hlim_B : Tendsto B Filter.atTop (𝓝 A) := by
      have hexp : Tendsto (fun τ : ℝ ↦ Real.exp (-2 * α * (τ - t₀))) Filter.atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp
          ((tendsto_atTop_add_const_right Filter.atTop (-t₀) tendsto_id).const_mul_atTop_of_neg
            (by linarith))
      have hd_lim : Tendsto d Filter.atTop (𝓝 1) := by
        simpa only [mul_zero, add_zero] using
          tendsto_const_nhds.add (hexp.const_mul (A / E₀ - 1))
      have hdiv : Tendsto (fun τ ↦ A / d τ) Filter.atTop (𝓝 (A / 1)) :=
        (tendsto_const_nhds (x := A)).div hd_lim one_ne_zero
      rwa [div_one] at hdiv
    calc Filter.limsup f Filter.atTop
        ≤ Filter.limsup B Filter.atTop :=
          Filter.limsup_le_limsup ((eventually_ge_atTop t₀).mono hf_le_B)
            hcob hlim_B.isBoundedUnder_le
      _ = A := hlim_B.limsup_eq

/-- Uniform-in-time absorbing ball bound for 2D enstrophy:
`H_1(u(t)) \le \max(H_1(u(0)), \alpha_0 \mathrm{Re}_\nu \max(H_0(u(0)), \mathcal{A}_0))`
for all `t \ge 0` with `[0, t] \subseteq U`. -/
theorem IsPeriodicITTSolutionOn.sobolevH_one_le_uniform_two {P : DimensionlessITT}
    {U : Set ℝ} (hU : IsOpen U)
    {u : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {p : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hsol : IsPeriodicITTSolutionOn 2 P U u p) {t : ℝ} (ht : 0 ≤ t)
    (hsub : Set.Icc 0 t ⊆ U) :
    sobolevH 1 (u t) ≤
      max (sobolevH 1 (u 0))
        (P.α₀ * P.Re_ν * max (sobolevH 0 (u 0)) P.activityParam) := by
  let M₀ : ℝ := max (sobolevH 0 (u 0)) P.activityParam
  have hM₀_pos : 0 < M₀ := lt_of_lt_of_le P.activityParam_pos (le_max_right _ _)
  have hH0_le : ∀ τ ∈ Set.Icc 0 t, sobolevH 0 (u τ) ≤ M₀ := fun τ hτ ↦ by
    have hmax := le_max_of_logistic_deriv hτ.1 P.Re_β_pos
      (f' := fun s ↦ deriv (fun r ↦ sobolevH 0 (u r)) s)
      (fun s _ ↦ sobolevH_nonneg 0 (u s))
      (fun s hs ↦ by
        have hd := hsol.hasDerivAt_sobolevH_zero hU (hsub ⟨hs.1, hs.2.trans hτ.2⟩)
        rw [hd.deriv]
        exact hd)
      (fun s hs ↦ hsol.logistic_energy_deriv_inequality hU (hsub ⟨hs.1, hs.2.trans hτ.2⟩))
    dsimp only [M₀]
    simpa only [DimensionlessITT.activityParam_def] using hmax
  have hβ_pos : 0 < P.Re_ν⁻¹ / M₀ := div_pos (inv_pos.mpr P.Re_ν_pos) hM₀_pos
  have hres := le_max_of_logistic_deriv (α := P.α₀) ht hβ_pos
    (f' := fun τ ↦ deriv (fun s ↦ sobolevH 1 (u s)) τ)
    (fun τ _ ↦ sobolevH_nonneg 1 (u τ))
    (fun τ hτ ↦ by
      have hd := hsol.hasDerivAt_sobolevH_one_two hU (hsub hτ)
      rw [hd.deriv]
      exact hd)
    (fun τ hτ ↦ by
      have hsharp := hsol.sobolevH_one_sharp_inequality_two hU (hsub hτ)
      have hlc := periodicSobolevEnergy_sq_le_mul (d := 2) (m := 2) zero_lt_one (r := 1) le_rfl
        (hsol.u_periodic τ (hsub hτ)) ((hsol.u_spatial_smooth τ (hsub hτ)).of_le (by simp))
      rw [periodicSobolevEnergy_one, periodicSobolevEnergy_one, periodicSobolevEnergy_one,
        ← sobolevH_apply, ← sobolevH_apply, ← sobolevH_apply] at hlc
      simp only [Nat.sub_self, Nat.reduceAdd] at hlc
      have hH2_lb : sobolevH 1 (u τ) ^ 2 / M₀ ≤ sobolevH 2 (u τ) := by
        rw [div_le_iff₀' hM₀_pos]
        exact hlc.trans (mul_le_mul_of_nonneg_right (hH0_le τ hτ) (sobolevH_nonneg 2 (u τ)))
      have hmul := mul_le_mul_of_nonneg_left hH2_lb (inv_nonneg.mpr P.Re_ν_pos.le)
      have hdiv_eq : P.Re_ν⁻¹ * (sobolevH 1 (u τ) ^ 2 / M₀) =
          (P.Re_ν⁻¹ / M₀) * sobolevH 1 (u τ) ^ 2 := by ring
      rw [hdiv_eq] at hmul
      linarith)
  have heq : P.α₀ / (P.Re_ν⁻¹ / M₀) = P.α₀ * P.Re_ν * M₀ := by
    have hν0 := P.Re_ν_pos.ne'
    field_simp
  rwa [heq] at hres

/-- Global attractor absorbing-ball bound for 2D enstrophy:
`\limsup_{t \to \infty} H_1(u(t)) \le \alpha_0 \mathcal{A}_0 \mathrm{Re}_\nu`
for every smooth periodic 2D ITT solution on `U \supseteq [0, \infty)`. -/
theorem IsPeriodicITTSolutionOn.limsup_sobolevH_one_le_two {P : DimensionlessITT}
    {U : Set ℝ} (hU : IsOpen U)
    {u : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {p : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hsol : IsPeriodicITTSolutionOn 2 P U u p) (hsub : Set.Ici (0 : ℝ) ⊆ U) :
    Filter.limsup (fun t ↦ sobolevH 1 (u t)) Filter.atTop ≤
      P.α₀ * P.activityParam * P.Re_ν := by
  have hcob : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop (fun t ↦ sobolevH 1 (u t)) :=
    Filter.isCoboundedUnder_le_of_eventually_le Filter.atTop
      (Eventually.of_forall fun t ↦ sobolevH_nonneg 1 (u t))
  have hbdd : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun t ↦ sobolevH 1 (u t)) :=
    ⟨max (sobolevH 1 (u 0)) (P.α₀ * P.Re_ν * max (sobolevH 0 (u 0)) P.activityParam),
      (eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦
        hsol.sobolevH_one_le_uniform_two hU ht (fun _ hτ ↦ hsub hτ.1)⟩
  have hbdd0 : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun t ↦ sobolevH 0 (u t)) :=
    ⟨max (sobolevH 0 (u 0)) P.activityParam,
      (eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ by
        have hmax := le_max_of_logistic_deriv ht P.Re_β_pos
          (f' := fun s ↦ deriv (fun r ↦ sobolevH 0 (u r)) s)
          (fun s _ ↦ sobolevH_nonneg 0 (u s))
          (fun s hs ↦ by
            have hd := hsol.hasDerivAt_sobolevH_zero hU (hsub hs.1)
            rw [hd.deriv]
            exact hd)
          (fun s hs ↦ hsol.logistic_energy_deriv_inequality hU (hsub hs.1))
        rwa [← DimensionlessITT.activityParam_def] at hmax⟩
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let δ : ℝ := ε / (P.α₀ * P.Re_ν)
  have hδ : 0 < δ := div_pos hε (mul_pos P.α₀_pos P.Re_ν_pos)
  have hlim0 := hsol.limsup_sobolevH_zero_le hU hsub
  have hev0 : ∀ᶠ t in Filter.atTop, sobolevH 0 (u t) < P.activityParam + δ :=
    eventually_lt_of_limsup_lt (lt_of_le_of_lt hlim0 (lt_add_of_pos_right _ hδ)) hbdd0
  rw [Filter.eventually_atTop] at hev0
  obtain ⟨t₁, ht₁⟩ := hev0
  let t₀ : ℝ := max t₁ 0
  let M : ℝ := P.activityParam + δ
  have hM_pos : 0 < M := add_pos P.activityParam_pos hδ
  have hβ_pos : 0 < P.Re_ν⁻¹ / M := div_pos (inv_pos.mpr P.Re_ν_pos) hM_pos
  have hlim1 := limsup_le_of_logistic_deriv P.α₀_pos hβ_pos
    (f' := fun τ ↦ deriv (fun s ↦ sobolevH 1 (u s)) τ)
    (fun τ _ ↦ sobolevH_nonneg 1 (u τ))
    (fun τ hτ ↦ by
      have hd := hsol.hasDerivAt_sobolevH_one_two hU (hsub ((le_max_right t₁ 0).trans hτ))
      rw [hd.deriv]
      exact hd)
    (fun τ hτ ↦ by
      have hτ_nn : 0 ≤ τ := (le_max_right t₁ 0).trans hτ
      have hsharp := hsol.sobolevH_one_sharp_inequality_two hU (hsub hτ_nn)
      have hlc := periodicSobolevEnergy_sq_le_mul (d := 2) (m := 2) zero_lt_one (r := 1) le_rfl
        (hsol.u_periodic τ (hsub hτ_nn)) ((hsol.u_spatial_smooth τ (hsub hτ_nn)).of_le (by simp))
      rw [periodicSobolevEnergy_one, periodicSobolevEnergy_one, periodicSobolevEnergy_one,
        ← sobolevH_apply, ← sobolevH_apply, ← sobolevH_apply] at hlc
      simp only [Nat.sub_self, Nat.reduceAdd] at hlc
      have h0τ : sobolevH 0 (u τ) ≤ M := (ht₁ τ ((le_max_left t₁ 0).trans hτ)).le
      have hH2_lb : sobolevH 1 (u τ) ^ 2 / M ≤ sobolevH 2 (u τ) := by
        rw [div_le_iff₀' hM_pos]
        exact hlc.trans (mul_le_mul_of_nonneg_right h0τ (sobolevH_nonneg 2 (u τ)))
      have hmul := mul_le_mul_of_nonneg_left hH2_lb (inv_nonneg.mpr P.Re_ν_pos.le)
      have hdiv_eq : P.Re_ν⁻¹ * (sobolevH 1 (u τ) ^ 2 / M) =
          (P.Re_ν⁻¹ / M) * sobolevH 1 (u τ) ^ 2 := by ring
      rw [hdiv_eq] at hmul
      linarith)
  have heq : P.α₀ / (P.Re_ν⁻¹ / M) = P.α₀ * P.activityParam * P.Re_ν + ε := by
    have hν0 := P.Re_ν_pos.ne'
    have hα0 := P.α₀_pos.ne'
    dsimp only [M, δ]
    field_simp
  rwa [heq] at hlim1

end Papers.arxiv_2206_00414

end
