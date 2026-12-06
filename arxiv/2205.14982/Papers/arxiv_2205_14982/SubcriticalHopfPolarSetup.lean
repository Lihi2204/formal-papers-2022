module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Debasmita Mukherjee, Sishu Shankar Muni,
   Hammed Olawale Fatoyinbo, "Dynamical Model of Mild Atherosclerosis: Applied Mathematical
   Aspects", arXiv:2205.14982, https://arxiv.org/abs/2205.14982. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_14982.HopfLyapunovBridge
public import PaperLib.Analysis.Bifurcation.PolarHopf
public import TauCeti.Analysis.Calculus.ContinuousMap.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Polar Blow-Up Shooting Setup and Second-Order Radial Taylor Derivatives

Technical polar blow-up shooting prerequisites supporting `SubcriticalHopfReturn.lean`:

* `polarSlope_mu_deriv_integral`: parameter derivative of the `[0, 2π]` polar-slope integral at
  the Hopf threshold.
* `polar_tube_of_open`: positive angular velocity and domain tube around `(μ₀, 0, 0)`.
* `polarShooting_contDiffOn`: `C^k` regularity and unit-identity Fréchet derivative at `s = 0` of
  the polar integral fixed-point operator `Ψ`.
* `polarSlope_radial_derivs`: zeroth, first, and second radial derivatives of `polarSlope` at
  `r = 0` in terms of the second- and third-order jets of `G(μ₀, ·)`.
-/

public section

namespace Papers.arxiv_2205_14982

open Asymptotics Filter Matrix Metric ODE Set Topology
open scoped ContDiff NNReal

/-! ### 1. Polar Blow-Up Shooting Setup -/

private lemma two_pi_mem_Icc : (2 * Real.pi : ℝ) ∈ Icc (0 : ℝ) (2 * Real.pi) :=
  ⟨Real.two_pi_pos.le, le_rfl⟩

private lemma zero_mem_Icc_two_pi : (0 : ℝ) ∈ Icc (0 : ℝ) (2 * Real.pi) :=
  ⟨le_rfl, Real.two_pi_pos.le⟩

private lemma polarField_periodic_zsmul {g : ℝ → ℝ} (hg : Function.Periodic g (2 * Real.pi))
    (k : ℤ) (θ : ℝ) : g (θ - k * (2 * Real.pi)) = g θ := by
  simpa [zsmul_eq_mul] using (hg.zsmul k (θ - k * (2 * Real.pi))).symm

private lemma integral_cos_sq_0_2pi :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ ^ 2 = Real.pi := by
  have hF : ∀ θ : ℝ, HasDerivAt (fun t ↦ t / 2 + Real.cos t * Real.sin t / 2)
      (Real.cos θ ^ 2) θ := fun θ ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ t / 2 + Real.cos t * Real.sin t / 2)
        ((1 : ℝ) / 2 + (-Real.sin θ * Real.sin θ + Real.cos θ * Real.cos θ) / 2) θ :=
      ((hasDerivAt_id θ).div_const 2).add
        (((Real.hasDerivAt_cos θ).mul (Real.hasDerivAt_sin θ)).div_const 2)
    exact h1.congr_deriv (by nlinarith [Real.sin_sq_add_cos_sq θ])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ ↦ hF θ)
    ((by fun_prop : Continuous fun θ ↦ Real.cos θ ^ 2).intervalIntegrable 0 (2 * Real.pi))]
  simp
private lemma integral_sin_sq_0_2pi :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.sin θ ^ 2 = Real.pi := by
  have h_eq : (fun θ : ℝ ↦ Real.sin θ ^ 2) = fun θ ↦ 1 - Real.cos θ ^ 2 := by
    ext θ; linarith [Real.sin_sq_add_cos_sq θ]
  rw [h_eq, intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
    ((by fun_prop : Continuous fun θ ↦ Real.cos θ ^ 2).intervalIntegrable _ _)]
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
  rw [integral_cos_sq_0_2pi]; ring

private lemma integral_sin_mul_cos_0_2pi :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.sin θ * Real.cos θ = 0 := by
  have hF : ∀ θ : ℝ, HasDerivAt (fun t ↦ Real.sin t ^ 2 / 2)
      (Real.sin θ * Real.cos θ) θ := fun θ ↦ by
    convert ((Real.hasDerivAt_sin θ).pow 2).div_const 2 using 1; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ ↦ hF θ)
    ((by fun_prop : Continuous fun θ ↦ Real.sin θ * Real.cos θ).intervalIntegrable
      0 (2 * Real.pi))]
  simp

/-- Parameter derivative of the `[0, 2π]` polar-slope integral at `r = 0, μ = μ₀`. -/
theorem polarSlope_mu_deriv_integral {G : ℝ × (ℝ × ℝ) → ℝ × ℝ}
    {Ω : Set (ℝ × (ℝ × ℝ))} (hΩ : IsOpen Ω) {μ₀ ω₀ : ℝ} (hω₀ : ω₀ ≠ 0)
    (hmem : (μ₀, (0, 0)) ∈ Ω) (hG : ContDiffAt ℝ 2 G (μ₀, (0, 0)))
    (hLin : PaperLib.Dynamics.planarDerivMatrix (fun y ↦ G (μ₀, y)) (0, 0) =
      Matrix.of fun i j : Fin 2 ↦ match i, j with
        | 0, 0 => 0 | 0, 1 => -ω₀ | 1, 0 => ω₀ | 1, 1 => 0) :
    HasDerivAt (fun μ ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi), Bifurcation.polarSlope G μ 0 θ)
      ((Real.pi / ω₀) *
        deriv (fun μ ↦
          (PaperLib.Dynamics.planarDerivMatrix (fun y ↦ G (μ, y)) (0, 0)).trace) μ₀) μ₀ := by
  obtain ⟨sG, hsG, hG_on⟩ := hG.contDiffOn (m := 2) le_rfl (by simp)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp (Filter.inter_mem hsG (hΩ.mem_nhds hmem))
  let I₀ : Set ℝ := Metric.ball μ₀ r
  have hI₀ : IsOpen I₀ := Metric.isOpen_ball
  have hμ₀_I₀ : μ₀ ∈ I₀ := Metric.mem_ball_self hr
  have hG_I₀ : ContDiffOn ℝ 2 G (I₀ ×ˢ Metric.ball ((0 : ℝ), (0 : ℝ)) r) :=
    hG_on.mono fun p hp ↦ (hball (show dist p (μ₀, ((0 : ℝ), (0 : ℝ))) < r by
      rw [Prod.dist_eq]; exact max_lt hp.1 hp.2)).1
  let J : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun μ ↦
    PaperLib.Dynamics.planarDerivMatrix (fun y ↦ G (μ, y)) (0, 0)
  have hDF_smooth := hG_I₀.fderiv_of_isOpen (hI₀.prod Metric.isOpen_ball) (m := 1) (by norm_num)
  let DG₀ : ℝ → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := fun μ ↦
    (fderiv ℝ G (μ, (0, 0))).comp (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ))
  have hDG₀_smooth : ContDiffOn ℝ 1 DG₀ I₀ :=
    (((ContinuousLinearMap.compL ℝ (ℝ × ℝ) (ℝ × (ℝ × ℝ)) (ℝ × ℝ)).flip
      (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ))).contDiff.comp_contDiffOn
      (hDF_smooth.comp (contDiffOn_id.prodMk contDiffOn_const)
        fun μ hμ ↦ ⟨hμ, Metric.mem_ball_self hr⟩))
  have hDG₀_eq : ∀ μ ∈ I₀, fderiv ℝ (fun y ↦ G (μ, y)) (0, 0) = DG₀ μ := fun μ hμ ↦ by
    have hd : DifferentiableAt ℝ G (μ, (0, 0)) :=
      (hG_I₀.contDiffAt ((hI₀.prod Metric.isOpen_ball).mem_nhds
        ⟨hμ, Metric.mem_ball_self hr⟩)).differentiableAt (by simp)
    exact (hd.hasFDerivAt.comp (0, 0) (hasFDerivAt_prodMk_right (𝕜 := ℝ) μ (0, 0))).fderiv
  have hJ_ent : ∀ i j : Fin 2, ContDiffOn ℝ 1 (fun μ ↦ J μ i j) I₀ := fun i j ↦ by
    let v : ℝ × ℝ := if j = 0 then (1, 0) else (0, 1)
    let p : (ℝ × ℝ) →L[ℝ] ℝ :=
      if i = 0 then ContinuousLinearMap.fst ℝ ℝ ℝ else ContinuousLinearMap.snd ℝ ℝ ℝ
    have h1 := p.contDiff.comp_contDiffOn
      ((ContinuousLinearMap.apply ℝ (ℝ × ℝ) v).contDiff.comp_contDiffOn hDG₀_smooth)
    refine h1.congr fun μ hμ ↦ ?_
    simp only [J, PaperLib.Dynamics.planarDerivMatrix_def, hDG₀_eq μ hμ]
    fin_cases i <;> fin_cases j <;> rfl
  have hJ_diff : ∀ i j : Fin 2, DifferentiableAt ℝ (fun μ ↦ J μ i j) μ₀ := fun i j ↦
    ((hJ_ent i j).contDiffAt (hI₀.mem_nhds hμ₀_I₀)).differentiableAt (by simp)
  have htr_eq : deriv (fun μ ↦ (J μ).trace) μ₀ =
      deriv (fun μ ↦ J μ 0 0) μ₀ + deriv (fun μ ↦ J μ 1 1) μ₀ :=
    (by simpa [Matrix.trace_fin_two] using
      ((hJ_diff 0 0).hasDerivAt).fun_add ((hJ_diff 1 1).hasDerivAt) :
      HasDerivAt (fun μ ↦ (J μ).trace) _ μ₀).deriv
  let g_ang : ℝ → ℝ → ℝ := fun μ θ ↦
    -Real.sin θ * (J μ 0 0 * Real.cos θ + J μ 0 1 * Real.sin θ) +
      Real.cos θ * (J μ 1 0 * Real.cos θ + J μ 1 1 * Real.sin θ)
  let g_rad : ℝ → ℝ → ℝ := fun μ θ ↦
    Real.cos θ * (J μ 0 0 * Real.cos θ + J μ 0 1 * Real.sin θ) +
      Real.sin θ * (J μ 1 0 * Real.cos θ + J μ 1 1 * Real.sin θ)
  have h_eval : ∀ μ ∈ I₀, ∀ θ, Bifurcation.polarSlope G μ 0 θ = g_rad μ θ / g_ang μ θ :=
    fun μ hμ θ ↦ by
      have hd : DifferentiableAt ℝ G (μ, (0, 0)) :=
        (hG_I₀.contDiffAt ((hI₀.prod Metric.isOpen_ball).mem_nhds
          ⟨hμ, Metric.mem_ball_self hr⟩)).differentiableAt (by simp)
      rw [Bifurcation.polarSlope_apply, Bifurcation.polarRadialVel_apply,
        Bifurcation.polarAngularVel_apply, Bifurcation.polarDividedField_zero_right hd θ]
  have hJ_prod (i j : Fin 2) : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ J p.1 i j) (I₀ ×ˢ univ) :=
    (hJ_ent i j).comp contDiffOn_fst fun _ hp ↦ hp.1
  have hang_smooth : ContDiffOn ℝ 1 (Function.uncurry g_ang) (I₀ ×ˢ univ) :=
    (contDiffOn_snd.sin.neg.mul ((hJ_prod 0 0).mul contDiffOn_snd.cos |>.add
      ((hJ_prod 0 1).mul contDiffOn_snd.sin))).add
      (contDiffOn_snd.cos.mul ((hJ_prod 1 0).mul contDiffOn_snd.cos |>.add
        ((hJ_prod 1 1).mul contDiffOn_snd.sin)))
  have hrad_smooth : ContDiffOn ℝ 1 (Function.uncurry g_rad) (I₀ ×ˢ univ) :=
    (contDiffOn_snd.cos.mul ((hJ_prod 0 0).mul contDiffOn_snd.cos |>.add
      ((hJ_prod 0 1).mul contDiffOn_snd.sin))).add
      (contDiffOn_snd.sin.mul ((hJ_prod 1 0).mul contDiffOn_snd.cos |>.add
        ((hJ_prod 1 1).mul contDiffOn_snd.sin)))
  have hang_at_mu0 : ∀ θ, g_ang μ₀ θ = ω₀ := fun θ ↦ by
    have h0 := Bifurcation.polarSlope_zero_center (hG.differentiableAt (by simp)) hLin θ
    rw [Bifurcation.polarAngularVel_apply,
      Bifurcation.polarDividedField_zero_right (hG.differentiableAt (by simp)) θ] at h0
    exact h0.1
  have hrad_at_mu0 : ∀ θ, g_rad μ₀ θ = 0 := fun θ ↦ by
    have h0 := Bifurcation.polarSlope_zero_center (hG.differentiableAt (by simp)) hLin θ
    rw [Bifurcation.polarRadialVel_apply,
      Bifurcation.polarDividedField_zero_right (hG.differentiableAt (by simp)) θ] at h0
    exact h0.2.1
  have hn_open : IsOpen ((I₀ ×ˢ univ) ∩ (Function.uncurry g_ang) ⁻¹' {x | x ≠ 0}) :=
    hang_smooth.continuousOn.isOpen_inter_preimage (hI₀.prod isOpen_univ) isOpen_ne
  obtain ⟨u, v, hu_open, -, hμ₀_u, hIcc_v, huv⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc hn_open
      (show ({μ₀} : Set ℝ) ×ˢ Icc (0 : ℝ) (2 * Real.pi) ⊆ _ by
        rintro ⟨μ, θ⟩ ⟨hμeq, _⟩; rw [mem_singleton_iff] at hμeq; subst hμeq
        exact ⟨⟨hμ₀_I₀, mem_univ θ⟩, by simp [hang_at_mu0 θ, hω₀]⟩)
  let f_sl : ℝ → ℝ → ℝ := fun μ θ ↦ g_rad μ θ / g_ang μ θ
  have hf_sl_smooth : ContDiffOn ℝ 1 (Function.uncurry f_sl) (u ×ˢ Icc (0 : ℝ) (2 * Real.pi)) :=
    let hs := fun _ hp ↦ (huv ⟨hp.1, hIcc_v hp.2⟩).1
    (hrad_smooth.mono hs).div (hang_smooth.mono hs) fun _ hp ↦ (huv ⟨hp.1, hIcc_v hp.2⟩).2
  have hF_int := hasFDerivAt_integral_of_contDiffOn (hu_open.mem_nhds (hμ₀_u rfl)) isCompact_Icc
    (by rw [Real.volume_Ioc, sub_zero, ENNReal.ofReal_mul (by norm_num)]
        exact ENNReal.mul_ne_top (by simp) (by simp))
    Ioc_subset_Icc_self hf_sl_smooth
  let d00 := deriv (fun μ ↦ J μ 0 0) μ₀
  let d01 := deriv (fun μ ↦ J μ 0 1) μ₀
  let d10 := deriv (fun μ ↦ J μ 1 0) μ₀
  let d11 := deriv (fun μ ↦ J μ 1 1) μ₀
  let dg : ℝ → ℝ := fun θ ↦
    (Real.cos θ * (d00 * Real.cos θ + d01 * Real.sin θ) +
      Real.sin θ * (d10 * Real.cos θ + d11 * Real.sin θ)) / ω₀
  have h_pt_deriv : ∀ θ, HasDerivAt (fun μ ↦ f_sl μ θ) (dg θ) μ₀ := fun θ ↦ by
    have hgrad : HasDerivAt (fun μ ↦ g_rad μ θ)
        (Real.cos θ * (d00 * Real.cos θ + d01 * Real.sin θ) +
          Real.sin θ * (d10 * Real.cos θ + d11 * Real.sin θ)) μ₀ :=
      ((((hJ_diff 0 0).hasDerivAt.mul_const (Real.cos θ)).fun_add
        ((hJ_diff 0 1).hasDerivAt.mul_const (Real.sin θ))).const_mul (Real.cos θ)).fun_add
        ((((hJ_diff 1 0).hasDerivAt.mul_const (Real.cos θ)).fun_add
          ((hJ_diff 1 1).hasDerivAt.mul_const (Real.sin θ))).const_mul (Real.sin θ))
    have hgang : HasDerivAt (fun μ ↦ g_ang μ θ)
        (-Real.sin θ * (d00 * Real.cos θ + d01 * Real.sin θ) +
          Real.cos θ * (d10 * Real.cos θ + d11 * Real.sin θ)) μ₀ :=
      ((((hJ_diff 0 0).hasDerivAt.mul_const (Real.cos θ)).fun_add
        ((hJ_diff 0 1).hasDerivAt.mul_const (Real.sin θ))).const_mul (-Real.sin θ)).fun_add
        ((((hJ_diff 1 0).hasDerivAt.mul_const (Real.cos θ)).fun_add
          ((hJ_diff 1 1).hasDerivAt.mul_const (Real.sin θ))).const_mul (Real.cos θ))
    refine (hgrad.div hgang (by simpa [hang_at_mu0 θ] using hω₀)).congr_deriv ?_
    rw [hrad_at_mu0 θ, hang_at_mu0 θ, zero_mul, sub_zero, sq, mul_div_mul_right _ _ hω₀]
  have hf_fderiv_eq : (fun θ ↦ fderiv ℝ (fun μ ↦ f_sl μ θ) μ₀) =
      fun θ ↦ ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (dg θ) :=
    funext fun θ ↦ (h_pt_deriv θ).hasFDerivAt.fderiv
  have hf_fderiv_int : MeasureTheory.Integrable (fun θ ↦ fderiv ℝ (fun μ ↦ f_sl μ θ) μ₀)
      (MeasureTheory.volume.restrict (Ioc 0 (2 * Real.pi))) := by
    rw [hf_fderiv_eq]
    exact ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ (ContinuousLinearMap.id ℝ ℝ)).continuous.comp
      (by dsimp [dg]; fun_prop : Continuous dg)).integrableOn_Ioc
  have h_deriv_int : HasDerivAt (fun μ ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi), f_sl μ θ)
      (∫ θ in (0 : ℝ)..(2 * Real.pi), dg θ) μ₀ := by
    have h1 := hF_int.hasDerivAt
    rw [ContinuousLinearMap.integral_apply hf_fderiv_int (1 : ℝ),
      show (∫ θ in Ioc (0 : ℝ) (2 * Real.pi), (fderiv ℝ (fun μ ↦ f_sl μ θ) μ₀) 1) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), dg θ from by
          rw [intervalIntegral.integral_of_le Real.two_pi_pos.le]
          refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun θ ↦ ?_)
          change (fderiv ℝ (fun μ ↦ f_sl μ θ) μ₀) 1 = dg θ
          rw [congrFun hf_fderiv_eq θ]; simp] at h1
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [hu_open.mem_nhds (hμ₀_u rfl)] with μ _
    rw [intervalIntegral.integral_of_le Real.two_pi_pos.le]
  have hfinal := h_deriv_int.congr_of_eventuallyEq (by
    filter_upwards [(hu_open.inter hI₀).mem_nhds ⟨hμ₀_u rfl, hμ₀_I₀⟩] with μ ⟨_, hμ_I₀⟩
    exact intervalIntegral.integral_congr fun θ _ ↦ h_eval μ hμ_I₀ θ)
  refine hfinal.congr_deriv ?_
  have hc2 : IntervalIntegrable (fun θ ↦ (d00 / ω₀) * Real.cos θ ^ 2)
      MeasureTheory.volume 0 (2 * Real.pi) :=
    (continuous_const.mul (Real.continuous_cos.pow 2)).intervalIntegrable 0 (2 * Real.pi)
  have hsc : IntervalIntegrable (fun θ ↦ ((d01 + d10) / ω₀) * (Real.sin θ * Real.cos θ))
      MeasureTheory.volume 0 (2 * Real.pi) :=
    (continuous_const.mul (Real.continuous_sin.mul Real.continuous_cos)).intervalIntegrable 0
      (2 * Real.pi)
  have hs2 : IntervalIntegrable (fun θ ↦ (d11 / ω₀) * Real.sin θ ^ 2)
      MeasureTheory.volume 0 (2 * Real.pi) :=
    (continuous_const.mul (Real.continuous_sin.pow 2)).intervalIntegrable 0 (2 * Real.pi)
  rw [show dg = fun θ ↦ (d00 / ω₀) * Real.cos θ ^ 2 +
      ((d01 + d10) / ω₀) * (Real.sin θ * Real.cos θ) + (d11 / ω₀) * Real.sin θ ^ 2 from
      funext fun θ ↦ by dsimp [dg]; ring,
    intervalIntegral.integral_add (hc2.add hsc) hs2, intervalIntegral.integral_add hc2 hsc,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,
    integral_cos_sq_0_2pi, integral_sin_mul_cos_0_2pi, integral_sin_sq_0_2pi, htr_eq]
  ring

/-- Tube neighborhood around `(μ₀, 0, 0)` on which `polarAngularVel > ω₀ / 2`. -/
theorem polar_tube_of_open {G : ℝ × (ℝ × ℝ) → ℝ × ℝ} {Ω : Set (ℝ × (ℝ × ℝ))}
    (hΩ : IsOpen Ω) {μ₀ ω₀ : ℝ} (hω₀ : 0 < ω₀) (hmem : (μ₀, (0, 0)) ∈ Ω)
    (hG : ContDiffOn ℝ 2 G Ω)
    (hLin : PaperLib.Dynamics.planarDerivMatrix (fun y ↦ G (μ₀, y)) (0, 0) =
      Matrix.of fun i j : Fin 2 ↦ match i, j with
        | 0, 0 => 0 | 0, 1 => -ω₀ | 1, 0 => ω₀ | 1, 1 => 0) :
    ∃ (η δ : ℝ), 0 < η ∧ 0 < δ ∧
      (Ioo (μ₀ - η) (μ₀ + η) ×ˢ Metric.ball (0 : ℝ × ℝ) δ ⊆ Ω) ∧
      (∀ μ ∈ Ioo (μ₀ - η) (μ₀ + η), ∀ r ∈ Ioo (-δ) δ, ∀ θ : ℝ,
        (μ, (r * Real.cos θ, r * Real.sin θ)) ∈ Ω ∧
          ω₀ / 2 < Bifurcation.polarAngularVel G μ r θ) := by
  obtain ⟨r₀, hr₀, hball⟩ := Metric.isOpen_iff.mp hΩ (μ₀, (0, 0)) hmem
  have hmaps0 : ∀ μ ∈ Metric.ball μ₀ r₀, ∀ r ∈ Ioo (-r₀) r₀, ∀ θ : ℝ,
      (μ, (r * Real.cos θ, r * Real.sin θ)) ∈
        Metric.ball μ₀ r₀ ×ˢ Metric.ball ((0 : ℝ), (0 : ℝ)) r₀ := fun μ hμ r hr θ ↦ ⟨hμ, by
    rw [Metric.mem_ball, dist_eq_norm, show ((0 : ℝ), (0 : ℝ)) = 0 from rfl, sub_zero,
      Prod.norm_def]
    refine max_lt ?_ ?_ <;> rw [Real.norm_eq_abs, abs_mul]
    · exact (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one θ) (abs_nonneg r)).trans_lt
        (by rw [mul_one, abs_lt]; exact hr)
    · exact (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one θ) (abs_nonneg r)).trans_lt
        (by rw [mul_one, abs_lt]; exact hr)⟩
  have hG_ball : ContDiffOn ℝ ((1 : ℕ∞) + 1 : ℕ∞) G
      (Metric.ball μ₀ r₀ ×ˢ Metric.ball ((0 : ℝ), (0 : ℝ)) r₀) := by
    rw [one_add_one_eq_two]
    exact hG.mono fun p hp ↦ hball (by rw [Metric.mem_ball, Prod.dist_eq]; exact max_lt hp.1 hp.2)
  have hdiv_cont : ContinuousOn
      (fun q : (ℝ × ℝ) × ℝ ↦ Bifurcation.polarDividedField G q.1.1 q.2 q.1.2)
      ((Metric.ball μ₀ r₀ ×ˢ univ) ×ˢ Ioo (-r₀) r₀) :=
    (Bifurcation.contDiffOn_polarDividedField (n := 1)
      Metric.isOpen_ball hmaps0 hG_ball).continuousOn
  have hang_cont : ContinuousOn
      (fun p : (ℝ × ℝ) × ℝ ↦ Bifurcation.polarAngularVel G p.1.1 p.1.2 p.2)
      ((Metric.ball μ₀ r₀ ×ˢ Ioo (-r₀) r₀) ×ˢ univ) := by
    have hperm : ContinuousOn
        (fun p : (ℝ × ℝ) × ℝ ↦ Bifurcation.polarDividedField G p.1.1 p.1.2 p.2)
        ((Metric.ball μ₀ r₀ ×ˢ Ioo (-r₀) r₀) ×ˢ univ) :=
      hdiv_cont.comp
        ((continuous_fst.fst.prodMk continuous_snd).prodMk continuous_fst.snd).continuousOn
        fun _ hp ↦ ⟨⟨hp.1.1, mem_univ _⟩, hp.1.2⟩
    have h1 := ((Real.continuous_sin.comp continuous_snd).neg.continuousOn.mul hperm.fst).add
      ((Real.continuous_cos.comp continuous_snd).continuousOn.mul hperm.snd)
    exact h1.congr fun p _ ↦ Bifurcation.polarAngularVel_apply G p.1.1 p.1.2 p.2
  have hA_open : IsOpen (((Metric.ball μ₀ r₀ ×ˢ Ioo (-r₀) r₀) ×ˢ univ) ∩
      (fun p : (ℝ × ℝ) × ℝ ↦ Bifurcation.polarAngularVel G p.1.1 p.1.2 p.2) ⁻¹' Ioi (ω₀ / 2)) :=
    hang_cont.isOpen_inter_preimage ((Metric.isOpen_ball.prod isOpen_Ioo).prod isOpen_univ)
      isOpen_Ioi
  have hsub : ({(μ₀, (0 : ℝ))} : Set (ℝ × ℝ)) ×ˢ Icc (0 : ℝ) (2 * Real.pi) ⊆
      ((Metric.ball μ₀ r₀ ×ˢ Ioo (-r₀) r₀) ×ˢ univ) ∩
      (fun p : (ℝ × ℝ) × ℝ ↦ Bifurcation.polarAngularVel G p.1.1 p.1.2 p.2) ⁻¹' Ioi (ω₀ / 2) := by
    rintro ⟨p, θ⟩ ⟨hp, _⟩
    rw [mem_singleton_iff] at hp; dsimp at hp; rw [hp]
    refine ⟨⟨⟨Metric.mem_ball_self hr₀, mem_Ioo.mpr ⟨neg_lt_zero.mpr hr₀, hr₀⟩⟩, mem_univ θ⟩, ?_⟩
    have h0 := Bifurcation.polarSlope_zero_center
      ((hG.contDiffAt (hΩ.mem_nhds hmem)).differentiableAt (by simp)) hLin θ
    change ω₀ / 2 < Bifurcation.polarAngularVel G μ₀ 0 θ
    rw [h0.1]; linarith
  obtain ⟨u, v, hu_open, -, hμ0_u, hIcc_v, huv⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc hA_open hsub
  obtain ⟨η, hη, hη_ball⟩ := Metric.isOpen_iff.mp hu_open (μ₀, 0) (hμ0_u rfl)
  let m := min η r₀
  refine ⟨m, m, lt_min hη hr₀, lt_min hη hr₀, ?_, fun μ hμ r hr θ ↦ ?_⟩
  · rintro ⟨μ, y⟩ ⟨hμ, hy⟩
    refine hball (Metric.mem_ball.mpr (Prod.dist_eq.trans_lt (max_lt ?_ ?_)))
    · change dist μ μ₀ < r₀
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [hμ.1, min_le_right η r₀], by linarith [hμ.2, min_le_right η r₀]⟩
    · change dist y (0, 0) < r₀
      have hy' : dist y (0, 0) < min η r₀ := Metric.mem_ball.mp hy
      exact lt_of_lt_of_le hy' (min_le_right η r₀)
  · have hμ_ball : μ ∈ Metric.ball μ₀ r₀ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [hμ.1, min_le_right η r₀], by linarith [hμ.2, min_le_right η r₀]⟩
    have hr_Ioo : r ∈ Ioo (-r₀) r₀ :=
      ⟨by linarith [hr.1, min_le_right η r₀], by linarith [hr.2, min_le_right η r₀]⟩
    refine ⟨hball (by
      have hmp := hmaps0 μ hμ_ball r hr_Ioo θ
      rw [Metric.mem_ball, Prod.dist_eq]; exact max_lt hmp.1 hmp.2), ?_⟩
    let k : ℤ := ⌊θ / (2 * Real.pi)⌋
    have hθ'_mem : θ - k * (2 * Real.pi) ∈ Icc (0 : ℝ) (2 * Real.pi) :=
      ⟨Int.sub_floor_div_mul_nonneg θ Real.two_pi_pos,
        (Int.sub_floor_div_mul_lt θ Real.two_pi_pos).le⟩
    have hur : (μ, r) ∈ u := hη_ball (by
      rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero]
      dsimp only
      exact max_lt
        (abs_lt.mpr ⟨by linarith [hμ.1, min_le_left η r₀], by linarith [hμ.2, min_le_left η r₀]⟩)
        (abs_lt.mpr ⟨by linarith [hr.1, min_le_left η r₀], by linarith [hr.2, min_le_left η r₀]⟩))
    have hmem_uv : ((μ, r), θ - k * (2 * Real.pi)) ∈ u ×ˢ v :=
      Set.mk_mem_prod hur (hIcc_v hθ'_mem)
    have hang_θ' : ω₀ / 2 < Bifurcation.polarAngularVel G μ r (θ - k * (2 * Real.pi)) :=
      (huv hmem_uv).2
    rw [← polarField_periodic_zsmul
      (Bifurcation.polarAngularVel_periodic (G := G) μ r) k θ]
    exact hang_θ'

/-- `C^k` regularity and vertical identity derivative of the polar shooting fixed-point operator. -/
theorem polarShooting_contDiffOn {G : ℝ × (ℝ × ℝ) → ℝ × ℝ}
    {I₀ : Set ℝ} {δ : ℝ} {k : ℕ∞} (hI₀ : IsOpen I₀)
    (hslope : ContDiffOn ℝ (k + 1 : ℕ∞)
      (fun p : (ℝ × ℝ) × ℝ ↦ Bifurcation.polarSlope G p.1.1 p.2 p.1.2)
      ((I₀ ×ˢ univ) ×ˢ Ioo (-δ) δ)) :
    let K := Icc (0 : ℝ) (2 * Real.pi)
    let Ψ : (ℝ × ℝ) × C(K, ℝ) → C(K, ℝ) := fun ((s, μ), ρ) ↦
      ρ - ContinuousMap.intervalIntegralOperator 0 (2 * Real.pi) Real.two_pi_pos.le
        (ContinuousMap.mkD
          (fun θ : K ↦ Bifurcation.polarSlope G μ (s * Real.exp (ρ θ)) (θ : ℝ)) 0)
    (∀ η' > 0, η' * Real.exp 1 < δ →
      ContDiffOn ℝ (k : ℕ∞ω) Ψ
        ((Ioo (-η') η' ×ˢ I₀) ×ˢ Metric.ball (0 : C(K, ℝ)) 1)) ∧
      (∀ μ₀ ∈ I₀, HasFDerivAt (fun ρ : C(K, ℝ) ↦ Ψ ((0, μ₀), ρ))
        (ContinuousLinearMap.id ℝ C(K, ℝ)) 0) := by
  intro K Ψ
  refine ⟨fun η' hη' hη'_bd ↦ ?_, fun μ₀ _ ↦ ?_⟩
  · let E := (ℝ × ℝ) × C(K, ℝ)
    let f : ((ℝ × ℝ) × ℝ) → ℝ := fun q ↦ Bifurcation.polarSlope G q.1.1 q.2 q.1.2
    let liftArg : E → C(K, (ℝ × ℝ) × ℝ) := fun p ↦
      ⟨fun θ : K ↦ ((p.1.2, (θ : ℝ)), p.1.1 * Real.exp (p.2 θ)),
        (continuous_const.prodMk continuous_subtype_val).prodMk
          (continuous_const.mul (Real.continuous_exp.comp p.2.continuous))⟩
    have hl_smooth : ContDiff ℝ (k : ℕ∞ω) liftArg := by
      rw [contDiff_iff_contDiffAt]; intro p
      have h_inner : ContDiffAt ℝ (k : ℕ∞ω)
          (fun q : E ↦ ContinuousMap.mkD (fun θ : K ↦ q.1.1 * Real.exp (q.2 θ)) 0) p := by
        have hexp := ContinuousMap.contDiffAt_mkD_comp (𝕜 := ℝ) (E := ℝ) (F := ℝ) k isOpen_univ
          Real.contDiff_exp.contDiffOn (fun _ ↦ trivial) (0 : C(K, ℝ)) (g := p.2)
        have hsm : ContDiffAt ℝ (k : ℕ∞ω) (fun q : ℝ × C(K, ℝ) ↦ q.1 • q.2)
            (p.1.1, ContinuousMap.mkD (fun θ : K ↦ Real.exp (p.2 θ)) 0) :=
          contDiffAt_fst.smul contDiffAt_snd
        refine (hsm.comp p
          (contDiffAt_fst.fst.prodMk (hexp.comp p contDiffAt_snd))).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun q ↦ ?_)
        ext θ
        have hc1 : Continuous (fun θ : K ↦ q.1.1 * Real.exp (q.2 θ)) :=
          continuous_const.mul (Real.continuous_exp.comp q.2.continuous)
        have hc2 : Continuous (fun θ : K ↦ Real.exp (q.2 θ)) :=
          Real.continuous_exp.comp q.2.continuous
        change (ContinuousMap.mkD (fun θ : K ↦ q.1.1 * Real.exp (q.2 θ)) 0) θ =
          q.1.1 * (ContinuousMap.mkD (fun θ : K ↦ Real.exp (q.2 θ)) 0) θ
        rw [ContinuousMap.mkD_apply_of_continuous hc1, ContinuousMap.mkD_apply_of_continuous hc2]
      let c₀ : C(K, (ℝ × ℝ) × ℝ) := ⟨fun θ : K ↦ ((0, (θ : ℝ)), 0),
        (continuous_const.prodMk continuous_subtype_val).prodMk continuous_const⟩
      let Lmu : ℝ →L[ℝ] C(K, (ℝ × ℝ) × ℝ) :=
        { toFun := fun μ ↦ ⟨fun _ ↦ ((μ, 0), 0), continuous_const⟩
          map_add' := fun _ _ ↦ by ext <;> simp
          map_smul' := fun _ _ ↦ by ext <;> simp
          cont := continuous_iff_continuousAt.mpr fun _ ↦ Metric.continuousAt_iff.mpr fun ε hε ↦
            ⟨ε, hε, fun _ hy ↦ (ContinuousMap.dist_lt_iff hε).mpr fun _ ↦ by
              simpa [Prod.dist_eq, Real.dist_eq] using hy⟩ }
      let Lr : C(K, ℝ) →L[ℝ] C(K, (ℝ × ℝ) × ℝ) :=
        { toFun := fun g ↦ ⟨fun θ ↦ ((0, 0), g θ), continuous_const.prodMk g.continuous⟩
          map_add' := fun _ _ ↦ by ext <;> simp
          map_smul' := fun _ _ ↦ by ext <;> simp
          cont := continuous_iff_continuousAt.mpr fun _ ↦ Metric.continuousAt_iff.mpr fun ε hε ↦
            ⟨ε, hε, fun _ hh ↦ (ContinuousMap.dist_lt_iff hε).mpr fun θ ↦ by
              simpa [Prod.dist_eq, dist_self] using (ContinuousMap.dist_lt_iff hε).mp hh θ⟩ }
      have hdecomp : liftArg = fun q : E ↦
          c₀ + Lmu q.1.2 + Lr (ContinuousMap.mkD (fun θ : K ↦ q.1.1 * Real.exp (q.2 θ)) 0) := by
        ext q θ
        · simp [liftArg, c₀, Lmu, Lr]
        · simp [liftArg, c₀, Lmu, Lr]
        · simp only [liftArg, ContinuousMap.coe_mk, ContinuousMap.add_apply, Prod.snd_add, c₀,
            Lmu, Lr, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk, zero_add]
          exact (ContinuousMap.mkD_apply_of_continuous
            (continuous_const.mul (Real.continuous_exp.comp q.2.continuous))).symm
      rw [hdecomp]
      exact (contDiffAt_const.add (Lmu.contDiff.comp_contDiffAt p contDiffAt_fst.snd)).add
        (Lr.contDiff.comp_contDiffAt p h_inner)
    have hcomp_smooth : ContDiffOn ℝ (k : ℕ∞ω)
        (fun p : E ↦ ContinuousMap.mkD (fun θ : K ↦ f (liftArg p θ)) 0)
        ((Ioo (-η') η' ×ˢ I₀) ×ˢ Metric.ball (0 : C(K, ℝ)) 1) := by
      intro p hp
      have hp_in : ∀ θ : K, liftArg p θ ∈ ((I₀ ×ˢ univ) ×ˢ Ioo (-δ) δ) := fun θ ↦ by
        refine ⟨⟨hp.1.2, mem_univ _⟩, ?_⟩
        have hρ_bd : |p.2 θ| < 1 := by
          have := Metric.mem_ball.mp hp.2; rw [dist_zero_right] at this
          exact lt_of_le_of_lt (ContinuousMap.norm_coe_le_norm p.2 θ) this
        have hprod : |p.1.1 * Real.exp (p.2 θ)| < δ := by
          rw [abs_mul, abs_of_pos (Real.exp_pos _)]
          calc |p.1.1| * Real.exp (p.2 θ) ≤ η' * Real.exp 1 :=
                mul_le_mul (abs_lt.mpr hp.1.1).le (Real.exp_lt_exp.mpr (abs_lt.mp hρ_bd).2).le
                  (Real.exp_pos _).le hη'.le
            _ < δ := hη'_bd
        exact abs_lt.mp hprod
      have hpost : ContDiffAt ℝ (k : ℕ∞ω)
          (fun h : C(K, (ℝ × ℝ) × ℝ) ↦ ContinuousMap.mkD (fun θ : K ↦ f (h θ)) 0) (liftArg p) :=
        ContinuousMap.contDiffAt_mkD_comp (𝕜 := ℝ) (E := (ℝ × ℝ) × ℝ) (F := ℝ) k
          ((hI₀.prod isOpen_univ).prod isOpen_Ioo)
          (hslope.of_le (by exact_mod_cast le_self_add)) hp_in 0
      exact (hpost.comp p (hl_smooth.contDiffAt)).contDiffWithinAt
    let L_int := ContinuousMap.intervalIntegralOperator (E := ℝ) 0 (2 * Real.pi) Real.two_pi_pos.le
    have hΨ_eq : Ψ = fun p : E ↦
        p.2 - L_int (ContinuousMap.mkD (fun θ : K ↦ f (liftArg p θ)) 0) := rfl
    rw [hΨ_eq]
    exact contDiffOn_snd.sub (L_int.contDiff.comp_contDiffOn hcomp_smooth)
  · let L_int := ContinuousMap.intervalIntegralOperator (E := ℝ) 0 (2 * Real.pi) Real.two_pi_pos.le
    let c₀ : C(K, ℝ) :=
      L_int (ContinuousMap.mkD (fun θ : K ↦ Bifurcation.polarSlope G μ₀ 0 (θ : ℝ)) 0)
    have hconst : (fun ρ : C(K, ℝ) ↦ Ψ ((0, μ₀), ρ)) = fun ρ ↦ ρ - c₀ :=
      funext fun ρ ↦ by simp [Ψ, L_int, c₀]
    rw [hconst]
    simpa using (hasFDerivAt_id (0 : C(K, ℝ))).sub_const c₀

/-! ### 2. Polar Slope Second-Order Radial Taylor Expansion and Return-Map Derivatives -/

/-- Zeroth, first, and second radial derivatives of `polarSlope G μ₀ · θ` at `r = 0`. -/
theorem polarSlope_radial_derivs {G : ℝ × (ℝ × ℝ) → ℝ × ℝ} {Ω : Set (ℝ × (ℝ × ℝ))}
    (hΩ : IsOpen Ω) {μ₀ ω₀ : ℝ} (hω₀ : 0 < ω₀) (hmem : (μ₀, (0, 0)) ∈ Ω)
    (hG : ContDiffOn ℝ 4 G Ω) (hzero : G (μ₀, (0, 0)) = (0, 0))
    (hLin : PaperLib.Dynamics.planarDerivMatrix (fun y ↦ G (μ₀, y)) (0, 0) =
      Matrix.of fun i j : Fin 2 ↦ match i, j with
        | 0, 0 => 0 | 0, 1 => -ω₀ | 1, 0 => ω₀ | 1, 1 => 0) :
    let V : (ℝ × ℝ) → (ℝ × ℝ) := fun y ↦ G (μ₀, y)
    let d2 := iteratedFDeriv ℝ 2 V (0, 0)
    let d3 := iteratedFDeriv ℝ 3 V (0, 0)
    let e₁ : ℝ × ℝ := (1, 0)
    let e₂ : ℝ × ℝ := (0, 1)
    let a20 := (d2 ![e₁, e₁]).1; let a11 := (d2 ![e₁, e₂]).1; let a02 := (d2 ![e₂, e₂]).1
    let b20 := (d2 ![e₁, e₁]).2; let b11 := (d2 ![e₁, e₂]).2; let b02 := (d2 ![e₂, e₂]).2
    let a30 := (d3 ![e₁, e₁, e₁]).1; let a21 := (d3 ![e₁, e₁, e₂]).1
    let a12 := (d3 ![e₁, e₂, e₂]).1; let a03 := (d3 ![e₂, e₂, e₂]).1
    let b30 := (d3 ![e₁, e₁, e₁]).2; let b21 := (d3 ![e₁, e₁, e₂]).2
    let b12 := (d3 ![e₁, e₂, e₂]).2; let b03 := (d3 ![e₂, e₂, e₂]).2
    let R₁ : ℝ → ℝ := fun θ ↦
      Real.cos θ * (2⁻¹ * (a20 * Real.cos θ ^ 2 + 2 * a11 * Real.cos θ * Real.sin θ +
        a02 * Real.sin θ ^ 2)) +
      Real.sin θ * (2⁻¹ * (b20 * Real.cos θ ^ 2 + 2 * b11 * Real.cos θ * Real.sin θ +
        b02 * Real.sin θ ^ 2))
    let Θ₁ : ℝ → ℝ := fun θ ↦
      -Real.sin θ * (2⁻¹ * (a20 * Real.cos θ ^ 2 + 2 * a11 * Real.cos θ * Real.sin θ +
        a02 * Real.sin θ ^ 2)) +
      Real.cos θ * (2⁻¹ * (b20 * Real.cos θ ^ 2 + 2 * b11 * Real.cos θ * Real.sin θ +
        b02 * Real.sin θ ^ 2))
    let R₂ : ℝ → ℝ := fun θ ↦
      Real.cos θ * (6⁻¹ * (a30 * Real.cos θ ^ 3 + 3 * a21 * Real.cos θ ^ 2 * Real.sin θ +
        3 * a12 * Real.cos θ * Real.sin θ ^ 2 + a03 * Real.sin θ ^ 3)) +
      Real.sin θ * (6⁻¹ * (b30 * Real.cos θ ^ 3 + 3 * b21 * Real.cos θ ^ 2 * Real.sin θ +
        3 * b12 * Real.cos θ * Real.sin θ ^ 2 + b03 * Real.sin θ ^ 3))
    ∀ θ : ℝ,
      Bifurcation.polarSlope G μ₀ 0 θ = 0 ∧
      deriv (fun r ↦ Bifurcation.polarSlope G μ₀ r θ) 0 = R₁ θ / ω₀ ∧
      deriv (deriv (fun r ↦ Bifurcation.polarSlope G μ₀ r θ)) 0 =
        2 * R₂ θ / ω₀ - 2 * R₁ θ * Θ₁ θ / ω₀ ^ 2 := by
  intro V d2 d3 e₁ e₂ a20 a11 a02 b20 b11 b02 a30 a21 a12 a03 b30 b21 b12 b03 R₁ Θ₁ R₂ θ
  obtain ⟨r_b, hr_b, hball_sub⟩ := Metric.isOpen_iff.mp hΩ (μ₀, (0, 0)) hmem
  have hmaps0 : ∀ μ ∈ Metric.ball μ₀ r_b, ∀ r ∈ Ioo (-r_b) r_b, ∀ ϑ : ℝ,
      (μ, (r * Real.cos ϑ, r * Real.sin ϑ)) ∈ Metric.ball μ₀ r_b ×ˢ Metric.ball (0 : ℝ × ℝ) r_b :=
    fun μ hμ r hr ϑ ↦ ⟨hμ, Metric.mem_ball.mpr (by
      rw [dist_zero_right, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
      exact max_lt
        (by rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _)
          (Real.abs_cos_le_one ϑ)).trans_lt (abs_lt.mpr hr))
        (by rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _)
          (Real.abs_sin_le_one ϑ)).trans_lt (abs_lt.mpr hr)))⟩
  have hsub_ball : Metric.ball μ₀ r_b ×ˢ Metric.ball (0 : ℝ × ℝ) r_b ⊆ Ω := fun p hp ↦
    hball_sub (by rw [Metric.mem_ball, Prod.dist_eq]; exact max_lt hp.1 hp.2)
  have hG4 : ContDiffOn ℝ ((3 + 1 : ℕ∞) : ℕ∞ω) G
      (Metric.ball μ₀ r_b ×ˢ Metric.ball (0 : ℝ × ℝ) r_b) :=
    hG.mono hsub_ball
  have hdiv_c3 : ContDiffOn ℝ (3 : ℕ∞)
      (fun q : (ℝ × ℝ) × ℝ ↦ Bifurcation.polarDividedField G q.1.1 q.2 q.1.2)
      ((Metric.ball μ₀ r_b ×ˢ univ) ×ˢ Ioo (-r_b) r_b) :=
    Bifurcation.contDiffOn_polarDividedField Metric.isOpen_ball hmaps0 hG4
  have hrad_c3 : ContDiffOn ℝ (3 : ℕ∞)
      (fun q : (ℝ × ℝ) × ℝ ↦ Bifurcation.polarRadialVel G q.1.1 q.2 q.1.2)
      ((Metric.ball μ₀ r_b ×ˢ univ) ×ˢ Ioo (-r_b) r_b) :=
    Bifurcation.contDiffOn_polarRadialVel Metric.isOpen_ball hmaps0 hG4
  have hang_c3 : ContDiffOn ℝ (3 : ℕ∞)
      (fun q : (ℝ × ℝ) × ℝ ↦ Bifurcation.polarAngularVel G q.1.1 q.2 q.1.2)
      ((Metric.ball μ₀ r_b ×ˢ univ) ×ˢ Ioo (-r_b) r_b) :=
    Bifurcation.contDiffOn_polarAngularVel Metric.isOpen_ball hmaps0 hG4
  have hslice_lift : ContDiffAt ℝ 3 (fun r : ℝ ↦ ((μ₀, θ), r)) 0 :=
    contDiffAt_const.prodMk contDiffAt_id
  have h_in_dom : ((μ₀, θ), (0 : ℝ)) ∈ ((Metric.ball μ₀ r_b ×ˢ univ) ×ˢ Ioo (-r_b) r_b) :=
    ⟨⟨Metric.mem_ball_self hr_b, mem_univ _⟩, ⟨neg_lt_zero.mpr hr_b, hr_b⟩⟩
  have h_open_dom : IsOpen ((Metric.ball μ₀ r_b ×ˢ (univ : Set ℝ)) ×ˢ Ioo (-r_b) r_b) :=
    (Metric.isOpen_ball.prod isOpen_univ).prod isOpen_Ioo
  have hf_c3 : ContDiffAt ℝ 3 (fun r : ℝ ↦ Bifurcation.polarDividedField G μ₀ r θ) 0 :=
    (hdiv_c3.contDiffAt (h_open_dom.mem_nhds h_in_dom)).comp 0 hslice_lift
  have hR_c3 : ContDiffAt ℝ 3 (fun r : ℝ ↦ Bifurcation.polarRadialVel G μ₀ r θ) 0 :=
    (hrad_c3.contDiffAt (h_open_dom.mem_nhds h_in_dom)).comp 0 hslice_lift
  have hA_c3 : ContDiffAt ℝ 3 (fun r : ℝ ↦ Bifurcation.polarAngularVel G μ₀ r θ) 0 :=
    (hang_c3.contDiffAt (h_open_dom.mem_nhds h_in_dom)).comp 0 hslice_lift
  have hV_c3 : ContDiffAt ℝ 3 V (0, 0) :=
    (hG.contDiffAt (hΩ.mem_nhds hmem)).of_le (by exact_mod_cast (by norm_num : (3 : ℕ) ≤ 4))
      |>.comp (0, 0) (contDiffAt_const.prodMk contDiffAt_id)
  have hV_id : PaperLib.PeanoTaylor.IteratedDifferentiableAt 3 V (0, 0) :=
    PaperLib.PeanoTaylor.ContDiffAt.iteratedDifferentiableAt hV_c3 (by simp)
  have hV_d1 : HasFDerivAt V (PaperLib.Dynamics.matToPlanarCLM !![0, -ω₀; ω₀, 0]) (0, 0) := by
    have hd := (hV_c3.differentiableAt (by simp)).hasFDerivAt
    rw [PaperLib.Dynamics.fderiv_eq_matToPlanarCLM, hLin] at hd
    convert hd using 2; ext i j; fin_cases i <;> fin_cases j <;> simp
  have hpeano_V := Bifurcation.peanoTaylor_three_expand hV_id hzero hV_d1
  have hlo_V : (fun y : ℝ × ℝ ↦ V y - PaperLib.PeanoTaylor.peanoTaylorPoly V 3 (0, 0) y)
      =o[𝓝 (0 : ℝ × ℝ)] fun y ↦ ‖y‖ ^ 3 := by
    simpa only [← Prod.zero_eq_mk, sub_zero] using hV_id.taylor_isLittleO (by decide)
  let c := Real.cos θ
  let s := Real.sin θ
  let L0 : ℝ × ℝ := (-ω₀ * s, ω₀ * c)
  let Q2 : ℝ × ℝ :=
    (2⁻¹ * (a20 * c ^ 2 + 2 * a11 * c * s + a02 * s ^ 2),
     2⁻¹ * (b20 * c ^ 2 + 2 * b11 * c * s + b02 * s ^ 2))
  let Q3 : ℝ × ℝ :=
    (6⁻¹ * (a30 * c ^ 3 + 3 * a21 * c ^ 2 * s + 3 * a12 * c * s ^ 2 + a03 * s ^ 3),
     6⁻¹ * (b30 * c ^ 3 + 3 * b21 * c ^ 2 * s + 3 * b12 * c * s ^ 2 + b03 * s ^ 3))
  let f : ℝ → ℝ × ℝ := fun r ↦ Bifurcation.polarDividedField G μ₀ r θ
  have hf_id : PaperLib.PeanoTaylor.IteratedDifferentiableAt 2 f 0 :=
    PaperLib.PeanoTaylor.ContDiffAt.iteratedDifferentiableAt hf_c3
      (by exact_mod_cast (by norm_num : (2 : ℕ) ≤ 3))
  have hdiv_r : ∀ᶠ r in 𝓝 (0 : ℝ), r ∈ Ioo (-r_b) r_b :=
    Ioo_mem_nhds (neg_lt_zero.mpr hr_b) hr_b
  have hf_eq_div : ∀ r ∈ Ioo (-r_b) r_b, r ≠ 0 → f r = r⁻¹ • V (r * c, r * s) := fun r hr hr0 ↦ by
    have hV_c1 : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦
        G (μ₀, (q.2 * Real.cos θ, q.2 * Real.sin θ)))
        ((univ : Set ℝ) ×ˢ Ioo (-r_b) r_b) :=
      (hG4.of_le (by exact_mod_cast (by norm_num : (1 : ℕ) ≤ 4))).comp
        (contDiff_const.prodMk ((contDiff_snd.mul contDiff_const).prodMk
          (contDiff_snd.mul contDiff_const))).contDiffOn
        fun q hq ↦ hmaps0 μ₀ (Metric.mem_ball_self hr_b) q.2 hq.2 θ
    have hR0 : ∀ p ∈ (univ : Set ℝ),
        G (μ₀, ((0 : ℝ) * Real.cos θ, (0 : ℝ) * Real.sin θ)) = (0, 0) := fun _ _ ↦ by
      simpa using hzero
    have hsm := PaperLib.Dynamics.smul_hadamardDividedSlope_eq
      (P := ℝ) isOpen_univ hr_b hV_c1 hR0 (p := (0 : ℝ)) (mem_univ _) hr
    have hdiv_eq : PaperLib.Dynamics.hadamardDividedSlope
        (fun q : ℝ × ℝ ↦ G (μ₀, (q.2 * Real.cos θ, q.2 * Real.sin θ))) (0, r) = f r := by
      simp only [f, Bifurcation.polarDividedField_apply, PaperLib.Dynamics.hadamardDividedSlope_def]
    rw [hdiv_eq] at hsm
    change r • f r = V (r * c, r * s) at hsm
    rw [← hsm, smul_smul, inv_mul_cancel₀ hr0, one_smul]
  have h_isLO_f : (fun r : ℝ ↦ f r - (L0 + r • Q2 + r ^ 2 • Q3)) =o[𝓝 (0 : ℝ)] fun r ↦ r ^ 2 := by
    have h1 : (fun r : ℝ ↦ r⁻¹ • (V (r * c, r * s) -
        PaperLib.PeanoTaylor.peanoTaylorPoly V 3 (0, 0) (r * c, r * s)))
        =o[𝓝 (0 : ℝ)] fun r ↦ |r| ^ 2 := by
      have hnorm : ∀ r : ℝ, ‖(r * c, r * s)‖ ≤ |r| := fun r ↦ by
        rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
        exact max_le
          (by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one θ))
          (by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one θ))
      have hbo : (fun r : ℝ ↦ ‖(r * c, r * s)‖ ^ 3) =O[𝓝 (0 : ℝ)] fun r ↦ |r| ^ 3 :=
        Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun r ↦ by
          rw [one_mul, Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.norm_eq_abs,
            abs_of_nonneg (by positivity)]
          exact pow_le_pow_left₀ (norm_nonneg _) (hnorm r) 3)
      have hlo3 := hlo_V.comp_tendsto
        (show Tendsto (fun r : ℝ ↦ (r * c, r * s)) (𝓝 (0 : ℝ)) (𝓝 (0, 0)) from
          by simpa using (((continuous_id.mul continuous_const).prodMk
            (continuous_id.mul continuous_const)).continuousAt (x := (0 : ℝ))).tendsto)
      have hlo3' := hlo3.trans_isBigO hbo
      rw [Asymptotics.isLittleO_iff] at hlo3' ⊢
      intro ε hε
      filter_upwards [hlo3' hε] with r hr
      rcases eq_or_ne r 0 with rfl | hr0
      · simp
      rw [norm_smul, Real.norm_eq_abs, abs_inv, Real.norm_eq_abs, abs_pow, abs_abs]
      have : |r|⁻¹ * (ε * |r| ^ 3) = ε * |r| ^ 2 := by field_simp [abs_ne_zero.mpr hr0]
      rw [← this]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (abs_nonneg _))
      rwa [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg _) 3)] at hr
    have h1' : (fun r : ℝ ↦ r⁻¹ • (V (r * c, r * s) -
        PaperLib.PeanoTaylor.peanoTaylorPoly V 3 (0, 0) (r * c, r * s)))
        =o[𝓝 (0 : ℝ)] fun r ↦ r ^ 2 := by
      refine h1.trans_isBigO (Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun r ↦ by
        simp [sq_abs]))
    refine h1'.congr' ?_ (Filter.Eventually.of_forall fun _ ↦ rfl)
    filter_upwards [hdiv_r] with r hr
    rcases eq_or_ne r 0 with rfl | hr0
    · have hf0 : f 0 = L0 := by
        have hGdiff : DifferentiableAt ℝ G (μ₀, (0, 0)) :=
          (hG4.contDiffAt (Metric.isOpen_ball.prod Metric.isOpen_ball |>.mem_nhds
            ⟨Metric.mem_ball_self hr_b, Metric.mem_ball_self hr_b⟩)).differentiableAt (by simp)
        have hd := Bifurcation.polarDividedField_zero_right (G := G) (μ := μ₀) hGdiff θ
        change f 0 = _ at hd
        rw [hd, hLin]
        ext <;> simp [L0, c, s]
      simp [hf0]
    rw [hf_eq_div r hr hr0, hpeano_V (r * c, r * s), smul_sub]
    congr 1
    ext <;> simp [L0, Q2, Q3, c, s, d2, d3, e₁, e₂, a20, a11, a02, b20, b11, b02,
      a30, a21, a12, a03, b30, b21, b12, b03, Prod.smul_mk, smul_eq_mul] <;>
      field_simp [hr0]
  have hpeano_f : f 0 = L0 ∧ deriv f 0 = Q2 ∧ deriv (deriv f) 0 = (2 : ℝ) • Q3 := by
    have hpt := hf_id.taylor_isLittleO (by decide : 1 ≤ 2)
    have hlo_p : (fun r : ℝ ↦ f r - (f 0 + r • deriv f 0 + (r ^ 2 / 2) • deriv (deriv f) 0))
        =o[𝓝 (0 : ℝ)] fun r ↦ r ^ 2 := by
      refine (hpt.trans_isBigO (Asymptotics.IsBigO.of_bound 1
        (Filter.Eventually.of_forall fun r ↦ by simp [sq_abs]))).congr_left fun r ↦ ?_
      have hsub2 : PaperLib.PeanoTaylor.peanoTaylorPoly f 2 0 r =
          f 0 + r • deriv f 0 + (r ^ 2 / 2) • deriv (deriv f) 0 := by
        rw [PaperLib.PeanoTaylor.peanoTaylorPoly_two, sub_zero]
        have hd1 : fderiv ℝ f 0 r = r • deriv f 0 := by
          have := (hf_id.differentiableAt (by decide)).hasFDerivAt.fderiv
          rw [← this]; simp
        have hd2 : fderiv ℝ (fderiv ℝ f) 0 r r = r ^ 2 • deriv (deriv f) 0 := by
          have h1 : fderiv ℝ f =ᶠ[𝓝 (0 : ℝ)] fun t ↦
              ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (deriv f t) := by
            filter_upwards [hf_id.eventually_differentiableAt (by decide)] with t _
            exact ContinuousLinearMap.ext_ring (by
              simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply,
                one_smul]; rfl)
          have hd_df : DifferentiableAt ℝ (deriv f) 0 :=
            (ContinuousLinearMap.apply ℝ (ℝ × ℝ) (1 : ℝ)).differentiableAt.comp 0
              (hf_id.differentiableAt_fderiv (by decide))
          have h_at : fderiv ℝ (fun t ↦
              ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (deriv f t)) 0 =
              (ContinuousLinearMap.smulRightL ℝ ℝ (ℝ × ℝ) (ContinuousLinearMap.id ℝ ℝ)).comp
                (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ)
                  (deriv (deriv f) 0)) := by
            have h3 : HasFDerivAt (fun t ↦
                ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (deriv f t))
                ((ContinuousLinearMap.smulRightL ℝ ℝ (ℝ × ℝ)
                  (ContinuousLinearMap.id ℝ ℝ)).comp (fderiv ℝ (deriv f) 0)) 0 :=
              (ContinuousLinearMap.smulRightL ℝ ℝ (ℝ × ℝ)
                (ContinuousLinearMap.id ℝ ℝ)).hasFDerivAt.comp 0 hd_df.hasFDerivAt
            rw [h3.fderiv]
            congr 1; exact ContinuousLinearMap.ext_ring (by
              simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply,
                one_smul]; rfl)
          rw [h1.fderiv_eq, h_at]
          simp [smul_smul]; ring_nf
        rw [hd1, hd2, smul_smul]; ring_nf
      rw [hsub2]
    let d0 := f 0 - L0
    let d1 := deriv f 0 - Q2
    let d2v := (2 : ℝ)⁻¹ • deriv (deriv f) 0 - Q3
    have hdiff_lo : (fun r : ℝ ↦ d0 + r • d1 + r ^ 2 • d2v) =o[𝓝 (0 : ℝ)] fun r ↦ r ^ 2 := by
      have hsub := h_isLO_f.sub hlo_p
      refine hsub.congr_left fun r ↦ ?_
      ext <;> simp [d0, d1, d2v, smul_eq_mul] <;> ring
    have hd0_tend : Tendsto (fun r : ℝ ↦ d0 + r • d1 + r ^ 2 • d2v) (𝓝 0) (𝓝 d0) := by
      have h : Continuous fun r : ℝ ↦ d0 + r • d1 + r ^ 2 • d2v :=
        continuous_const.add (continuous_id.smul continuous_const) |>.add
          ((continuous_pow 2).smul continuous_const)
      simpa using (h.continuousAt (x := (0 : ℝ))).tendsto
    have hlo_zero : Tendsto (fun r : ℝ ↦ d0 + r • d1 + r ^ 2 • d2v) (𝓝 0) (𝓝 0) :=
      hdiff_lo.tendsto_zero_of_tendsto
        (by simpa using ((continuous_pow 2).continuousAt (x := (0 : ℝ))).tendsto)
    have hd0 : d0 = 0 := tendsto_nhds_unique hd0_tend hlo_zero
    have hdiff_lo1 : (fun r : ℝ ↦ d1 + r • d2v) =o[𝓝[>] (0 : ℝ)] fun r ↦ r := by
      have h1 := hdiff_lo.mono (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      rw [Asymptotics.isLittleO_iff] at h1 ⊢
      intro ε hε
      filter_upwards [h1 hε, self_mem_nhdsWithin] with r hr (hr_pos : 0 < r)
      have hrm : ‖r • (d1 + r • d2v)‖ ≤ ε * ‖r ^ 2‖ := by
        simpa [hd0, add_smul, smul_add, smul_smul, pow_two, mul_comm, mul_assoc] using hr
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos, Real.norm_eq_abs, sq,
        abs_of_pos (mul_pos hr_pos hr_pos)] at hrm
      rw [Real.norm_eq_abs, abs_of_pos hr_pos]
      have hmul : r * ‖d1 + r • d2v‖ ≤ r * (ε * r) := by linarith
      exact le_of_mul_le_mul_left hmul hr_pos
    have hd1_tend : Tendsto (fun r : ℝ ↦ d1 + r • d2v) (𝓝[>] 0) (𝓝 d1) := by
      have h : Continuous fun r : ℝ ↦ d1 + r • d2v :=
        continuous_const.add (continuous_id.smul continuous_const)
      simpa using (h.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    have hlo1_zero : Tendsto (fun r : ℝ ↦ d1 + r • d2v) (𝓝[>] 0) (𝓝 0) :=
      hdiff_lo1.tendsto_zero_of_tendsto
        ((continuous_id.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds)
    have hd1 : d1 = 0 := tendsto_nhds_unique hd1_tend hlo1_zero
    have hdiff_lo2 : (fun _ : ℝ ↦ d2v) =o[𝓝[>] (0 : ℝ)] fun _ ↦ (1 : ℝ) := by
      have h1 := hdiff_lo.mono (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      rw [Asymptotics.isLittleO_iff] at h1 ⊢
      intro ε hε
      filter_upwards [h1 hε, self_mem_nhdsWithin] with r hr (hr_pos : 0 < r)
      have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr_pos
      have hrm : r ^ 2 * ‖d2v‖ ≤ r ^ 2 * ε := by
        have := hr
        rw [hd0, hd1, smul_zero, add_zero, zero_add, norm_smul, Real.norm_eq_abs,
          abs_of_pos hr2] at this
        linarith
      simpa using le_of_mul_le_mul_left hrm hr2
    have hd2v : d2v = 0 :=
      tendsto_nhds_unique tendsto_const_nhds
        (hdiff_lo2.tendsto_zero_of_tendsto tendsto_const_nhds)
    refine ⟨sub_eq_zero.mp hd0, sub_eq_zero.mp hd1, ?_⟩
    have hsm := sub_eq_zero.mp hd2v
    calc deriv (deriv f) 0 = (2 : ℝ) • ((2 : ℝ)⁻¹ • deriv (deriv f) 0) := by
          rw [smul_smul]; norm_num
      _ = (2 : ℝ) • Q3 := by rw [hsm]
  let R : ℝ → ℝ := fun r ↦ Bifurcation.polarRadialVel G μ₀ r θ
  let A : ℝ → ℝ := fun r ↦ Bifurcation.polarAngularVel G μ₀ r θ
  have hR_eq : R = fun r ↦ c * (f r).1 + s * (f r).2 :=
    funext fun r ↦ Bifurcation.polarRadialVel_apply G μ₀ r θ
  have hA_eq : A = fun r ↦ -s * (f r).1 + c * (f r).2 :=
    funext fun r ↦ Bifurcation.polarAngularVel_apply G μ₀ r θ
  have hf_diff1 : DifferentiableAt ℝ (deriv f) 0 :=
    (ContinuousLinearMap.apply ℝ (ℝ × ℝ) (1 : ℝ)).differentiableAt.comp 0
      (hf_id.differentiableAt_fderiv (by decide))
  have hf_ev_diff : ∀ᶠ r in 𝓝 (0 : ℝ), DifferentiableAt ℝ f r :=
    hf_id.eventually_differentiableAt (by decide)
  have hfst_d : ∀ {g : ℝ → ℝ × ℝ} {r : ℝ}, DifferentiableAt ℝ g r →
      HasDerivAt (fun t ↦ (g t).1) (deriv g r).1 r := fun {g r} hg ↦
    (((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp r hg.hasDerivAt).hasDerivAt).congr_deriv
      (by simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
        ContinuousLinearMap.toSpanSingleton_apply, one_smul]; rfl)
  have hsnd_d : ∀ {g : ℝ → ℝ × ℝ} {r : ℝ}, DifferentiableAt ℝ g r →
      HasDerivAt (fun t ↦ (g t).2) (deriv g r).2 r := fun {g r} hg ↦
    (((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp r hg.hasDerivAt).hasDerivAt).congr_deriv
      (by simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
        ContinuousLinearMap.toSpanSingleton_apply, one_smul]; rfl)
  have hR_d : deriv R =ᶠ[𝓝 (0 : ℝ)] fun r ↦ c * (deriv f r).1 + s * (deriv f r).2 := by
    filter_upwards [hf_ev_diff] with r hr
    have h1 : HasDerivAt (fun t ↦ c * (f t).1 + s * (f t).2)
        (c * (deriv f r).1 + s * (deriv f r).2) r :=
      ((hfst_d hr).const_mul c).add ((hsnd_d hr).const_mul s)
    rw [hR_eq]; exact h1.deriv
  have hA_d : deriv A =ᶠ[𝓝 (0 : ℝ)] fun r ↦ -s * (deriv f r).1 + c * (deriv f r).2 := by
    filter_upwards [hf_ev_diff] with r hr
    have h1 : HasDerivAt (fun t ↦ -s * (f t).1 + c * (f t).2)
        (-s * (deriv f r).1 + c * (deriv f r).2) r :=
      ((hfst_d hr).const_mul (-s)).add ((hsnd_d hr).const_mul c)
    rw [hA_eq]; exact h1.deriv
  have hR_vals : R 0 = 0 ∧ deriv R 0 = R₁ θ ∧ deriv (deriv R) 0 = 2 * R₂ θ := by
    have hR0 : R 0 = 0 := by
      rw [hR_eq]; simp [hpeano_f.1, L0, c, s]; ring
    have hR1 : deriv R 0 = R₁ θ := by
      rw [hR_d.self_of_nhds]; dsimp only; rw [hpeano_f.2.1]
    have hR2 : deriv (deriv R) 0 = 2 * R₂ θ := by
      rw [hR_d.deriv_eq]
      have h1 : HasDerivAt (fun t ↦ c * (deriv f t).1 + s * (deriv f t).2)
          (c * (deriv (deriv f) 0).1 + s * (deriv (deriv f) 0).2) 0 :=
        ((hfst_d hf_diff1).const_mul c).add ((hsnd_d hf_diff1).const_mul s)
      rw [h1.deriv, hpeano_f.2.2]; simp [Q3, R₂, c, s]; ring
    exact ⟨hR0, hR1, hR2⟩
  have hA_vals : A 0 = ω₀ ∧ deriv A 0 = Θ₁ θ := by
    have hA0 : A 0 = ω₀ := by
      rw [hA_eq]; simp only [hpeano_f.1, L0, c, s]; nlinarith [Real.sin_sq_add_cos_sq θ]
    have hA1 : deriv A 0 = Θ₁ θ := by
      rw [hA_d.self_of_nhds]; dsimp only; rw [hpeano_f.2.1]
    exact ⟨hA0, hA1⟩
  have hS0 : Bifurcation.polarSlope G μ₀ 0 θ = 0 := by
    rw [Bifurcation.polarSlope_apply]; change R 0 / A 0 = 0
    rw [hR_vals.1, zero_div]
  have hR_ev_diff : ∀ᶠ r in 𝓝 (0 : ℝ), DifferentiableAt ℝ R r := by
    filter_upwards [hf_ev_diff] with r hr
    rw [hR_eq]
    exact (((hfst_d hr).const_mul c).add ((hsnd_d hr).const_mul s)).differentiableAt
  have hA_ev_diff : ∀ᶠ r in 𝓝 (0 : ℝ), DifferentiableAt ℝ A r := by
    filter_upwards [hf_ev_diff] with r hr
    rw [hA_eq]
    exact (((hfst_d hr).const_mul (-s)).add ((hsnd_d hr).const_mul c)).differentiableAt
  have hR'_diff : DifferentiableAt ℝ (deriv R) 0 := by
    have h1 : DifferentiableAt ℝ (fun r ↦ c * (deriv f r).1 + s * (deriv f r).2) 0 :=
      (((hfst_d hf_diff1).const_mul c).add ((hsnd_d hf_diff1).const_mul s)).differentiableAt
    exact h1.congr_of_eventuallyEq hR_d
  have hA'_diff : DifferentiableAt ℝ (deriv A) 0 := by
    have h1 : DifferentiableAt ℝ (fun r ↦ -s * (deriv f r).1 + c * (deriv f r).2) 0 :=
      (((hfst_d hf_diff1).const_mul (-s)).add ((hsnd_d hf_diff1).const_mul c)).differentiableAt
    exact h1.congr_of_eventuallyEq hA_d
  have hA_ne : ∀ᶠ r in 𝓝 (0 : ℝ), A r ≠ 0 :=
    (hA_c3.continuousAt).eventually_ne (by change A 0 ≠ 0; rw [hA_vals.1]; exact hω₀.ne')
  have hS_eq : (fun r ↦ Bifurcation.polarSlope G μ₀ r θ) = fun r ↦ R r / A r :=
    funext fun r ↦ Bifurcation.polarSlope_apply G μ₀ r θ
  have hS_d : deriv (fun r ↦ Bifurcation.polarSlope G μ₀ r θ) =ᶠ[𝓝 (0 : ℝ)]
      fun r ↦ (deriv R r * A r - R r * deriv A r) / A r ^ 2 := by
    filter_upwards [hR_ev_diff, hA_ev_diff, hA_ne] with r hRr hAr hAne
    rw [hS_eq]
    exact ((hRr.hasDerivAt).div (hAr.hasDerivAt) hAne).deriv
  have hS1 : deriv (fun r ↦ Bifurcation.polarSlope G μ₀ r θ) 0 = R₁ θ / ω₀ := by
    rw [hS_d.self_of_nhds]; dsimp only
    rw [hR_vals.1, hR_vals.2.1, hA_vals.1, zero_mul, sub_zero, sq,
      mul_div_mul_right _ _ hω₀.ne']
  have hS2 : deriv (deriv (fun r ↦ Bifurcation.polarSlope G μ₀ r θ)) 0 =
      2 * R₂ θ / ω₀ - 2 * R₁ θ * Θ₁ θ / ω₀ ^ 2 := by
    rw [hS_d.deriv_eq]
    have hN : HasDerivAt (fun r ↦ deriv R r * A r - R r * deriv A r)
        (deriv (deriv R) 0 * A 0 + deriv R 0 * deriv A 0 -
          (deriv R 0 * deriv A 0 + R 0 * deriv (deriv A) 0)) 0 :=
      ((hR'_diff.hasDerivAt.mul (hA_ev_diff.self_of_nhds.hasDerivAt)).sub
        ((hR_ev_diff.self_of_nhds.hasDerivAt).mul hA'_diff.hasDerivAt))
    have hD : HasDerivAt (fun r ↦ A r ^ 2) (2 * A 0 ^ (2 - 1) * deriv A 0) 0 :=
      (hA_ev_diff.self_of_nhds.hasDerivAt).pow 2
    have hQ : HasDerivAt (fun r ↦ (deriv R r * A r - R r * deriv A r) / A r ^ 2)
        (((deriv (deriv R) 0 * A 0 + deriv R 0 * deriv A 0 -
          (deriv R 0 * deriv A 0 + R 0 * deriv (deriv A) 0)) * A 0 ^ 2 -
          (deriv R 0 * A 0 - R 0 * deriv A 0) * (2 * A 0 ^ (2 - 1) * deriv A 0)) /
          (A 0 ^ 2) ^ 2) 0 :=
      hN.div hD (by rw [hA_vals.1]; positivity)
    rw [hQ.deriv, hR_vals.1, hR_vals.2.1, hR_vals.2.2, hA_vals.1, hA_vals.2]
    field_simp [hω₀.ne']; ring
  exact ⟨hS0, hS1, hS2⟩


end Papers.arxiv_2205_14982

end
