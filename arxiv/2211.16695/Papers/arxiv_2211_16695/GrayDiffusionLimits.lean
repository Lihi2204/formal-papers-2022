module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaojiang Zhang, Peng Song, Yi Shi, Min
   Tang, "A fully asymptotic preserving decomposed multi-group method for the
   frequency-dependent radiative transfer equations", arXiv:2211.16695 (v1),
   https://arxiv.org/abs/2211.16695, DOI: https://doi.org/10.1016/j.jcp.2023.112368. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_16695.ContinuousLimits

import PaperLib.Analysis.ParabolicCauchyRegularity.DivergenceSystem
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.Gradient

/-!
# Gray Radiation Diffusion Limits of the Continuous FRTE (`arXiv:2211.16695v1`)

Formalization of the Hilbert-expansion derivations of the gray radiation diffusion equation
(eq. 2.6) in Section 2.2 and Appendix A of Zhang, Song, Shi, and Tang (`arXiv:2211.16695v1`):
- Spectral diffusion flux density `grayDiffusionFluxDensity`;
- Master asymptotic-balance derivation `grayDiffusion_of_asymptotic_balance`;
- Gray radiation diffusion limits under scalings (2.5a) (Rosseland mean opacity `1/σ_R`),
  (2.5b) (scattering mean opacity `1/σ_S`), and (2.5c) (total mean opacity `1/σ_T`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2211_16695

open MeasureTheory Set Filter Topology KineticTransport TauCeti.PDE
open scoped InnerProductSpace

/-! ### 1. Spectral diffusion flux density and master gray diffusion derivation -/

/-- Spectral diffusion flux density integrand `(4π ∂_T B(ν, T) / (3 (L_a σ_a + L_s σ_s) · 4T³))
∇(T⁴)` used in the gray radiation diffusion limit (eqs. 2.6--2.7). -/
noncomputable def grayDiffusionFluxDensity (La Ls : ℝ) (σ_a σ_s : Space3 → ℝ → ℝ → ℝ)
    (T : Space3 → ℝ) (y : Space3) (ν : ℝ) : Space3 :=
  (((4 * Real.pi / (La * σ_a y ν (T y) + Ls * σ_s y ν (T y))) *
    dimensionlessPlanckDerivT ν (T y)) / (3 * (4 * (T y) ^ 3))) •
    gradient (fun z ↦ (T z) ^ 4) y

/-- Unfolding lemma for `grayDiffusionFluxDensity`. -/
theorem grayDiffusionFluxDensity_def (La Ls : ℝ) (σ_a σ_s : Space3 → ℝ → ℝ → ℝ)
    (T : Space3 → ℝ) (y : Space3) (ν : ℝ) :
    grayDiffusionFluxDensity La Ls σ_a σ_s T y ν =
      (((4 * Real.pi / (La * σ_a y ν (T y) + Ls * σ_s y ν (T y))) *
        dimensionlessPlanckDerivT ν (T y)) / (3 * (4 * (T y) ^ 3))) •
        gradient (fun z ↦ (T z) ^ 4) y := by
  rw [grayDiffusionFluxDensity]

/-- Master derivation of `SolvesGrayDiffusion` from the energy conservation law
(`scaledFRTE_energy_conservation`) and asymptotic leading orders `I^(0) = B^(0)` and
`I^(1) = B1_eff - (1 / σ_eff) (Ω · ∇ B^(0))`. -/
theorem grayDiffusion_of_asymptotic_balance {C_v La_lim Ls_lim : ℝ}
    {σ_a σ_s : Space3 → ℝ → ℝ → ℝ}
    {I_ε : ℝ → ℝ → Space3 → Sphere3 → ℝ → ℝ} {T_ε : ℝ → ℝ → Space3 → ℝ}
    {I0 I1 : ℝ → Space3 → Sphere3 → ℝ → ℝ} {T0 : ℝ → Space3 → ℝ}
    (B1_eff : ℝ → Space3 → ℝ → ℝ) {t : ℝ} {x : Space3} {δ r : ℝ} (hδ : 0 < δ) (hr : 0 < r)
    (hT0_reg : (∀ s ∈ Metric.ball t δ, 0 < T0 s x) ∧
      ∀ y ∈ Metric.ball x r, 0 < T0 t y ∧ DifferentiableAt ℝ (T0 t) y)
    (hI_asymp : (∀ s ∈ Metric.ball t δ, ∀ Ω ν, 0 < ν →
        I0 s x Ω ν = dimensionlessPlanck ν (T0 s x)) ∧
      ∀ y ∈ Metric.ball x r, ∀ Ω ν, 0 < ν →
        I0 t y Ω ν = dimensionlessPlanck ν (T0 t y) ∧
        I1 t y Ω ν = B1_eff t y ν -
          (1 / (La_lim * σ_a y ν (T0 t y) + Ls_lim * σ_s y ν (T0 t y))) *
            ⟪Ω.1, gradient (fun z ↦ dimensionlessPlanck ν (T0 t z)) y⟫_ℝ)
    (hflux_diff : (∀ ν, 0 < ν → DifferentiableAt ℝ (fun y ↦ B1_eff t y ν) x) ∧
      ∀ ν, 0 < ν → DifferentiableAt ℝ (fun y ↦
        (1 / (La_lim * σ_a y ν (T0 t y) + Ls_lim * σ_s y ν (T0 t y))) •
          gradient (fun z ↦ dimensionlessPlanck ν (T0 t z)) y) x)
    (hbal : (∀ᶠ ε in 𝓝[>] 0,
        4 * Real.pi * deriv (fun s ↦ ∫ ν in Ioi (0 : ℝ), angAvg (fun Ω ↦ I_ε ε s x Ω ν)) t +
          (1 / ε) * ∫ Ω, (∫ ν in Ioi (0 : ℝ), ⟪Ω.1, gradient (fun y ↦ I_ε ε t y Ω ν) x⟫_ℝ)
            ∂sphereMeasure 3 + C_v * deriv (fun s ↦ T_ε ε s x) t = 0) ∧
      Tendsto (fun ε ↦ deriv (fun s ↦ ∫ ν in Ioi (0 : ℝ), angAvg (fun Ω ↦ I_ε ε s x Ω ν)) t)
        (𝓝[>] 0) (𝓝 (deriv (fun s ↦ ∫ ν in Ioi (0 : ℝ), angAvg (fun Ω ↦ I0 s x Ω ν)) t)) ∧
      Tendsto (fun ε ↦ deriv (fun s ↦ T_ε ε s x) t) (𝓝[>] 0)
        (𝓝 (deriv (fun s ↦ T0 s x) t)))
    (hgrad_dc : ∃ bd : Sphere3 × ℝ → ℝ,
      Integrable (fun p : Sphere3 × ℝ ↦ ⟪p.1.1, gradient (fun y ↦ I1 t y p.1 p.2) x⟫_ℝ)
        ((sphereMeasure 3).prod (volume.restrict (Ioi 0))) ∧
      Integrable bd ((sphereMeasure 3).prod (volume.restrict (Ioi 0))) ∧
      (∀ᶠ ε in 𝓝[>] 0,
        Integrable (fun p : Sphere3 × ℝ ↦ ⟪p.1.1, gradient (fun y ↦ I_ε ε t y p.1 p.2) x⟫_ℝ)
          ((sphereMeasure 3).prod (volume.restrict (Ioi 0))) ∧
        (∀ Ω ν, 0 < ν → DifferentiableAt ℝ (fun y ↦ I_ε ε t y Ω ν) x) ∧
        AEStronglyMeasurable (fun p : Sphere3 × ℝ ↦
          ⟪p.1.1, gradient (fun y ↦ (I_ε ε t y p.1 p.2 - I0 t y p.1 p.2) / ε) x⟫_ℝ)
          ((sphereMeasure 3).prod (volume.restrict (Ioi 0))) ∧
        ∀ᵐ p ∂((sphereMeasure 3).prod (volume.restrict (Ioi 0))),
          ‖⟪p.1.1, gradient (fun y ↦ (I_ε ε t y p.1 p.2 - I0 t y p.1 p.2) / ε) x⟫_ℝ‖ ≤ bd p) ∧
      ∀ᵐ p ∂((sphereMeasure 3).prod (volume.restrict (Ioi 0))), Tendsto
        (fun ε ↦ ⟪p.1.1, gradient (fun y ↦ (I_ε ε t y p.1 p.2 - I0 t y p.1 p.2) / ε) x⟫_ℝ)
        (𝓝[>] 0) (𝓝 ⟪p.1.1, gradient (fun y ↦ I1 t y p.1 p.2) x⟫_ℝ))
    (hF_leibniz : ∃ bdF : ℝ → ℝ,
      (∀ᶠ y in 𝓝 x, AEStronglyMeasurable
        (grayDiffusionFluxDensity La_lim Ls_lim σ_a σ_s (T0 t) y) (volume.restrict (Ioi 0))) ∧
      Integrable (grayDiffusionFluxDensity La_lim Ls_lim σ_a σ_s (T0 t) x)
        (volume.restrict (Ioi 0)) ∧
      AEStronglyMeasurable (fun ν : ℝ ↦
        fderiv ℝ (fun y ↦ grayDiffusionFluxDensity La_lim Ls_lim σ_a σ_s (T0 t) y ν) x)
        (volume.restrict (Ioi 0)) ∧
      Integrable bdF (volume.restrict (Ioi 0)) ∧
      ∀ᵐ ν ∂volume.restrict (Ioi 0), ∀ y ∈ Metric.ball x r,
        DifferentiableAt ℝ (fun z ↦ grayDiffusionFluxDensity La_lim Ls_lim σ_a σ_s (T0 t) z ν) y ∧
        ‖fderiv ℝ (fun z ↦ grayDiffusionFluxDensity La_lim Ls_lim σ_a σ_s (T0 t) z ν) y‖ ≤ bdF ν) :
    SolvesGrayDiffusion C_v
      (fun y T_val ↦ contMeanOpacityInv La_lim Ls_lim 1
        (fun ν ↦ σ_a y ν T_val) (fun ν ↦ σ_s y ν T_val) T_val) T0 t x := by
  rw [solvesGrayDiffusion_iff]
  set μ := (sphereMeasure 3).prod (volume.restrict (Ioi (0 : ℝ)))
  obtain ⟨hT0_pos_t, hT0_x⟩ := hT0_reg
  obtain ⟨hI0_t, hI_x⟩ := hI_asymp
  obtain ⟨hB1_diff, hR_diff⟩ := hflux_diff
  obtain ⟨hcons, hrho_dt_lim, hT_dt_lim⟩ := hbal
  obtain ⟨bd, hgrad_I1_int, hbd_int, hgrad_ev, hgrad_diff_lim⟩ := hgrad_dc
  obtain ⟨bdF, hF_meas, hF_int, hdF_meas, hbdF_int, hF_reg⟩ := hF_leibniz
  have hx_mem : x ∈ Metric.ball x r := Metric.mem_ball_self hr
  obtain ⟨hTx_pos, hTx_diff⟩ := hT0_x x hx_mem
  have hdt_pow4 :
      4 * Real.pi * deriv (fun s ↦ ∫ ν in Ioi (0 : ℝ), angAvg (fun Ω ↦ I0 s x Ω ν)) t =
        deriv (fun s ↦ (T0 s x) ^ 4) t := by
    have hev : (fun s ↦ 4 * Real.pi * ∫ ν in Ioi (0 : ℝ), angAvg (fun Ω ↦ I0 s x Ω ν)) =ᶠ[𝓝 t]
        fun s ↦ (T0 s x) ^ 4 := by
      filter_upwards [Metric.ball_mem_nhds t hδ] with s hs
      have hcong : ∫ ν in Ioi (0 : ℝ), angAvg (fun Ω ↦ I0 s x Ω ν) =
          ∫ ν in Ioi (0 : ℝ), dimensionlessPlanck ν (T0 s x) :=
        setIntegral_congr_fun measurableSet_Ioi fun ν hν ↦ by
          rw [show (fun Ω ↦ I0 s x Ω ν) = fun _ ↦ dimensionlessPlanck ν (T0 s x) from
            funext fun Ω ↦ hI0_t s hs Ω ν hν, angAvg_const]
      rw [hcong, ← integral_const_mul, integral_four_pi_mul_dimensionlessPlanck (hT0_pos_t s hs)]
    rw [← deriv_const_mul_field (4 * Real.pi), hev.deriv_eq]
  have hI0_grad_eq : ∀ Ω : Sphere3, ∀ ν : ℝ, 0 < ν → gradient (fun y ↦ I0 t y Ω ν) x =
      dimensionlessPlanckDerivT ν (T0 t x) • gradient (T0 t) x := fun Ω ν hν ↦ by
    rw [Filter.EventuallyEq.gradient_eq (Filter.Eventually.mono (Metric.ball_mem_nhds x hr)
      fun y hy ↦ (hI_x y hy Ω ν hν).1), gradient_planck_comp hν hTx_pos hTx_diff]
  have hgrad_I0_int : Integrable (fun p : Sphere3 × ℝ ↦
      ⟪p.1.1, gradient (fun y ↦ I0 t y p.1 p.2) x⟫_ℝ) μ := by
    refine ((integrable_sphere_inner (gradient (T0 t) x)).mul_prod
      (integrableOn_dimensionlessPlanckDerivT hTx_pos)).congr ?_
    filter_upwards [ae_snd_mem_Ioi] with p hp
    rw [hI0_grad_eq p.1 p.2 hp, inner_smul_right, mul_comm]
  have hI0_grad_zero : ∫ Ω, (∫ ν in Ioi (0 : ℝ), ⟪Ω.1, gradient (fun y ↦ I0 t y Ω ν) x⟫_ℝ)
      ∂sphereMeasure 3 = 0 := by
    rw [← integral_prod _ hgrad_I0_int, integral_prod_symm _ hgrad_I0_int]
    refine setIntegral_eq_zero_of_forall_eq_zero fun ν hν ↦ ?_
    rw [← four_pi_mul_angAvg, angAvg_grad_indep_eq_zero hr fun y hy Ω ↦ (hI_x y hy Ω ν hν).1,
      mul_zero]
  have hgrad_eq : (fun ε ↦ (1 / ε) *
      ∫ Ω, (∫ ν in Ioi (0 : ℝ), ⟪Ω.1, gradient (fun y ↦ I_ε ε t y Ω ν) x⟫_ℝ)
        ∂sphereMeasure 3) =ᶠ[𝓝[>] 0]
      fun ε ↦ ∫ p : Sphere3 × ℝ,
        ⟪p.1.1, gradient (fun y ↦ (I_ε ε t y p.1 p.2 - I0 t y p.1 p.2) / ε) x⟫_ℝ ∂μ := by
    filter_upwards [self_mem_nhdsWithin, hgrad_ev] with ε _ ⟨hIε_int, hdiff_all, _, _⟩
    have hpt : ∀ᵐ p ∂μ,
        ⟪p.1.1, gradient (fun y ↦ (I_ε ε t y p.1 p.2 - I0 t y p.1 p.2) / ε) x⟫_ℝ =
        ε⁻¹ * ⟪p.1.1, gradient (fun y ↦ I_ε ε t y p.1 p.2) x⟫_ℝ -
          ε⁻¹ * ⟪p.1.1, gradient (fun y ↦ I0 t y p.1 p.2) x⟫_ℝ := by
      filter_upwards [ae_snd_mem_Ioi] with p hp
      have hd0 : DifferentiableAt ℝ (fun y ↦ I0 t y p.1 p.2) x :=
        (differentiableAt_planck_comp hp hTx_pos hTx_diff).congr_of_eventuallyEq
          (Filter.Eventually.mono (Metric.ball_mem_nhds x hr) fun y hy ↦ (hI_x y hy p.1 p.2 hp).1)
      exact gradient_sub_div_const ε (hdiff_all p.1 p.2 hp) hd0 p.1
    rw [integral_congr_ae hpt, integral_sub (hIε_int.const_mul ε⁻¹) (hgrad_I0_int.const_mul ε⁻¹),
      integral_const_mul, integral_const_mul, integral_prod _ hIε_int, integral_prod _ hgrad_I0_int,
      hI0_grad_zero, mul_zero, sub_zero, one_div]
  have hgrad_lim : Tendsto (fun ε ↦ (1 / ε) *
      ∫ Ω, (∫ ν in Ioi (0 : ℝ), ⟪Ω.1, gradient (fun y ↦ I_ε ε t y Ω ν) x⟫_ℝ)
        ∂sphereMeasure 3) (𝓝[>] 0)
      (𝓝 (∫ p : Sphere3 × ℝ, ⟪p.1.1, gradient (fun y ↦ I1 t y p.1 p.2) x⟫_ℝ ∂μ)) :=
    (tendsto_integral_filter_of_dominated_convergence bd (hgrad_ev.mono fun _ h ↦ h.2.2.1)
      (hgrad_ev.mono fun _ h ↦ h.2.2.2) hbd_int hgrad_diff_lim).congr' hgrad_eq.symm
  have hlim_zero :
      4 * Real.pi * deriv (fun s ↦ ∫ ν in Ioi (0 : ℝ), angAvg (fun Ω ↦ I0 s x Ω ν)) t +
        (∫ p : Sphere3 × ℝ, ⟪p.1.1, gradient (fun y ↦ I1 t y p.1 p.2) x⟫_ℝ ∂μ) +
        C_v * deriv (fun s ↦ T0 s x) t = 0 :=
    tendsto_nhds_unique ((((tendsto_const_nhds (x := 4 * Real.pi)).mul hrho_dt_lim).add
      hgrad_lim).add ((tendsto_const_nhds (x := C_v)).mul hT_dt_lim))
      (tendsto_const_nhds.congr' (hcons.mono fun ε h ↦ by simpa using h.symm))
  rw [hdt_pow4] at hlim_zero
  let F : Space3 → ℝ → Space3 := grayDiffusionFluxDensity La_lim Ls_lim σ_a σ_s (T0 t)
  have hI1_div : ∫ p : Sphere3 × ℝ, ⟪p.1.1, gradient (fun y ↦ I1 t y p.1 p.2) x⟫_ℝ ∂μ =
      -(∫ ν in Ioi (0 : ℝ), pointwiseDiv (fun y ↦ F y ν) x) := by
    rw [integral_prod_symm _ hgrad_I1_int, ← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioi fun ν hνp ↦ ?_
    let R_ν : Space3 → Space3 := fun y ↦
      (1 / (La_lim * σ_a y ν (T0 t y) + Ls_lim * σ_s y ν (T0 t y))) •
        gradient (fun z ↦ dimensionlessPlanck ν (T0 t z)) y
    rw [← four_pi_mul_angAvg, angAvg_grad_sub_inner_eq_neg_third_div hr (hB1_diff ν hνp)
      (hR_diff ν hνp) fun y hy Ω ↦ by rw [(hI_x y hy Ω ν hνp).2, inner_smul_right]]
    have hF_ev : (fun y ↦ F y ν) =ᶠ[𝓝 x] (4 * Real.pi * (1 / 3 : ℝ)) • R_ν := by
      filter_upwards [Metric.ball_mem_nhds x hr] with y hy
      have hTy0 : T0 t y ≠ 0 := (hT0_x y hy).1.ne'
      have hTy_ne : (4 * (T0 t y) ^ 3) ≠ 0 := by positivity
      have hd_y := (hT0_x y hy).2
      simp only [Pi.smul_apply, F, grayDiffusionFluxDensity_def, R_ν]
      rw [gradient_planck_comp hνp (hT0_x y hy).1 hd_y, gradient_pow4_comp hd_y,
        smul_smul, smul_smul, smul_smul]
      refine congrArg (· • gradient (T0 t) y) ?_; field_simp [hTy_ne, hTy0]
    rw [pointwiseDiv_congr_of_eventuallyEq hF_ev]
    change _ = -(pointwiseDiv (fun y ↦ (4 * Real.pi * (1 / 3 : ℝ)) • R_ν y) x)
    rw [pointwiseDiv_const_smul (4 * Real.pi * (1 / 3 : ℝ)) (hR_diff ν hνp)]; ring
  have hleibniz := pointwiseDiv_setIntegral hr hF_meas hF_int hdF_meas hbdF_int hF_reg
  have hF_sum : (fun y ↦ ∫ ν in Ioi (0 : ℝ), F y ν) =ᶠ[𝓝 x]
      fun y ↦ ((1 / 3 : ℝ) * contMeanOpacityInv La_lim Ls_lim 1
        (fun ν ↦ σ_a y ν (T0 t y)) (fun ν ↦ σ_s y ν (T0 t y)) (T0 t y)) •
        gradient (fun z ↦ (T0 t z) ^ 4) y := by
    filter_upwards [Metric.ball_mem_nhds x hr] with y _
    simp only [F, grayDiffusionFluxDensity_def, contMeanOpacityInv_def, integral_smul_const]
    congr 1; simp only [mul_one]; rw [MeasureTheory.integral_div]; ring
  rw [hI1_div, hleibniz, pointwiseDiv_congr_of_eventuallyEq hF_sum] at hlim_zero
  linarith

/-! ### 2. Gray radiation diffusion limits under scalings (2.5a), (2.5b), and (2.5c) -/

/-- Gray radiation diffusion limit for scaling (2.5a): `L_a = 1/ε, L_s = ε` yields
`SolvesGrayDiffusion C_v (contMeanOpacityInv 1 0 1)` (Rosseland mean opacity `1/σ_R`, eq. A.5). -/
theorem scaling25a_grayDiffusion {C_v : ℝ} {σ_a σ_s : Space3 → ℝ → ℝ → ℝ}
    {I_ε : ℝ → ℝ → Space3 → Sphere3 → ℝ → ℝ} {T_ε : ℝ → ℝ → Space3 → ℝ}
    {I0 I1 : ℝ → Space3 → Sphere3 → ℝ → ℝ} {T0 T1 : ℝ → Space3 → ℝ}
    {t : ℝ} {x : Space3} {δ r : ℝ} (hδ : 0 < δ) (hr : 0 < r)
    (hT0_reg : (∀ s ∈ Metric.ball t δ, ∀ y ∈ Metric.ball x r, 0 < T0 s y) ∧
      ∀ y ∈ Metric.ball x r, DifferentiableAt ℝ (T0 t) y)
    (hσ_reg : ∀ s ∈ Metric.ball t δ, ∀ y ∈ Metric.ball x r, ∀ ν, 0 < ν →
      σ_a y ν (T0 s y) ≠ 0 ∧ ContinuousAt (σ_a y ν) (T0 s y) ∧ ContinuousAt (σ_s y ν) (T0 s y))
    (hsol : ∀ᶠ ε in 𝓝[>] 0, ∀ s ∈ Metric.ball t δ, ∀ y ∈ Metric.ball x r,
      SolvesScaledFRTE ε C_v (1 / ε) ε σ_a σ_s (I_ε ε) (T_ε ε) s y)
    (h_exp : (∀ s ∈ Metric.ball t δ, ∀ y ∈ Metric.ball x r, ∀ Ω ν, 0 < ν →
        Tendsto (fun ε ↦ (I_ε ε s y Ω ν - I0 s y Ω ν) / ε) (𝓝[>] 0) (𝓝 (I1 s y Ω ν)) ∧
        Tendsto (fun ε ↦ deriv (fun s' ↦ I_ε ε s' y Ω ν) s) (𝓝[>] 0)
          (𝓝 (deriv (fun s' ↦ I0 s' y Ω ν) s)) ∧
        Tendsto (fun ε ↦ gradient (fun z ↦ I_ε ε s z Ω ν) y) (𝓝[>] 0)
          (𝓝 (gradient (fun z ↦ I0 s z Ω ν) y))) ∧
      (∀ s ∈ Metric.ball t δ, ∀ y ∈ Metric.ball x r,
        Tendsto (fun ε ↦ (T_ε ε s y - T0 s y) / ε) (𝓝[>] 0) (𝓝 (T1 s y))) ∧
      ∀ s ∈ Metric.ball t δ, ∀ y ∈ Metric.ball x r, ∀ ν, 0 < ν →
        Tendsto (fun ε ↦ angAvg (fun Ω' ↦ I_ε ε s y Ω' ν)) (𝓝[>] 0)
          (𝓝 (angAvg (fun Ω' ↦ I0 s y Ω' ν))))
    (hflux_diff : DifferentiableAt ℝ (fun y ↦ T1 t y) x ∧
      ∀ ν, 0 < ν → DifferentiableAt ℝ (fun y ↦
        (1 / (1 * σ_a y ν (T0 t y) + 0 * σ_s y ν (T0 t y))) •
          gradient (fun z ↦ dimensionlessPlanck ν (T0 t z)) y) x)
    (hbal : (∀ᶠ ε in 𝓝[>] 0,
        4 * Real.pi * deriv (fun s ↦ ∫ ν in Ioi (0 : ℝ), angAvg (fun Ω ↦ I_ε ε s x Ω ν)) t +
          (1 / ε) * ∫ Ω, (∫ ν in Ioi (0 : ℝ), ⟪Ω.1, gradient (fun y ↦ I_ε ε t y Ω ν) x⟫_ℝ)
            ∂sphereMeasure 3 + C_v * deriv (fun s ↦ T_ε ε s x) t = 0) ∧
      Tendsto (fun ε ↦ deriv (fun s ↦ ∫ ν in Ioi (0 : ℝ), angAvg (fun Ω ↦ I_ε ε s x Ω ν)) t)
        (𝓝[>] 0) (𝓝 (deriv (fun s ↦ ∫ ν in Ioi (0 : ℝ), angAvg (fun Ω ↦ I0 s x Ω ν)) t)) ∧
      Tendsto (fun ε ↦ deriv (fun s ↦ T_ε ε s x) t) (𝓝[>] 0)
        (𝓝 (deriv (fun s ↦ T0 s x) t)))
    (hgrad_dc : ∃ bd : Sphere3 × ℝ → ℝ,
      Integrable (fun p : Sphere3 × ℝ ↦ ⟪p.1.1, gradient (fun y ↦ I1 t y p.1 p.2) x⟫_ℝ)
        ((sphereMeasure 3).prod (volume.restrict (Ioi 0))) ∧
      Integrable bd ((sphereMeasure 3).prod (volume.restrict (Ioi 0))) ∧
      (∀ᶠ ε in 𝓝[>] 0,
        Integrable (fun p : Sphere3 × ℝ ↦ ⟪p.1.1, gradient (fun y ↦ I_ε ε t y p.1 p.2) x⟫_ℝ)
          ((sphereMeasure 3).prod (volume.restrict (Ioi 0))) ∧
        (∀ Ω ν, 0 < ν → DifferentiableAt ℝ (fun y ↦ I_ε ε t y Ω ν) x) ∧
        AEStronglyMeasurable (fun p : Sphere3 × ℝ ↦
          ⟪p.1.1, gradient (fun y ↦ (I_ε ε t y p.1 p.2 - I0 t y p.1 p.2) / ε) x⟫_ℝ)
          ((sphereMeasure 3).prod (volume.restrict (Ioi 0))) ∧
        ∀ᵐ p ∂((sphereMeasure 3).prod (volume.restrict (Ioi 0))),
          ‖⟪p.1.1, gradient (fun y ↦ (I_ε ε t y p.1 p.2 - I0 t y p.1 p.2) / ε) x⟫_ℝ‖ ≤ bd p) ∧
      ∀ᵐ p ∂((sphereMeasure 3).prod (volume.restrict (Ioi 0))), Tendsto
        (fun ε ↦ ⟪p.1.1, gradient (fun y ↦ (I_ε ε t y p.1 p.2 - I0 t y p.1 p.2) / ε) x⟫_ℝ)
        (𝓝[>] 0) (𝓝 ⟪p.1.1, gradient (fun y ↦ I1 t y p.1 p.2) x⟫_ℝ))
    (hF_leibniz : ∃ bdF : ℝ → ℝ,
      (∀ᶠ y in 𝓝 x, AEStronglyMeasurable
        (grayDiffusionFluxDensity 1 0 σ_a σ_s (T0 t) y) (volume.restrict (Ioi 0))) ∧
      Integrable (grayDiffusionFluxDensity 1 0 σ_a σ_s (T0 t) x) (volume.restrict (Ioi 0)) ∧
      AEStronglyMeasurable (fun ν : ℝ ↦
        fderiv ℝ (fun y ↦ grayDiffusionFluxDensity 1 0 σ_a σ_s (T0 t) y ν) x)
        (volume.restrict (Ioi 0)) ∧
      Integrable bdF (volume.restrict (Ioi 0)) ∧
      ∀ᵐ ν ∂volume.restrict (Ioi 0), ∀ y ∈ Metric.ball x r,
        DifferentiableAt ℝ (fun z ↦ grayDiffusionFluxDensity 1 0 σ_a σ_s (T0 t) z ν) y ∧
        ‖fderiv ℝ (fun z ↦ grayDiffusionFluxDensity 1 0 σ_a σ_s (T0 t) z ν) y‖ ≤ bdF ν) :
    SolvesGrayDiffusion C_v
      (fun y T_val ↦ contMeanOpacityInv 1 0 1
        (fun ν ↦ σ_a y ν T_val) (fun ν ↦ σ_s y ν T_val) T_val) T0 t x := by
  have hx_mem : x ∈ Metric.ball x r := Metric.mem_ball_self hr
  have ht_mem : t ∈ Metric.ball t δ := Metric.mem_ball_self hδ
  have hord : ∀ s ∈ Metric.ball t δ, ∀ y ∈ Metric.ball x r, ∀ Ω ν, 0 < ν →
      I0 s y Ω ν = dimensionlessPlanck ν (T0 s y) ∧ ⟪Ω.1, gradient (fun z ↦ I0 s z Ω ν) y⟫_ℝ =
        σ_a y ν (T0 s y) * (dimensionlessPlanckDerivT ν (T0 s y) * T1 s y - I1 s y Ω ν) :=
    fun s hs y hy Ω ν hν ↦ scaling25a_leading_orders hν (hT0_reg.1 s hs y hy)
      (hσ_reg s hs y hy ν hν).1 ⟨(hσ_reg s hs y hy ν hν).2.1, (hσ_reg s hs y hy ν hν).2.2⟩
      (hsol.mono fun ε h ↦ h s hs y hy) (h_exp.1 s hs y hy Ω ν hν).1 (h_exp.2.1 s hs y hy)
      ⟨(h_exp.1 s hs y hy Ω ν hν).2.1, (h_exp.1 s hs y hy Ω ν hν).2.2⟩
      (h_exp.2.2 s hs y hy ν hν)
  have hI0_x : ∀ y ∈ Metric.ball x r, ∀ Ω ν, 0 < ν →
      I0 t y Ω ν = dimensionlessPlanck ν (T0 t y) :=
    fun y hy Ω ν hν ↦ (hord t ht_mem y hy Ω ν hν).1
  refine grayDiffusion_of_asymptotic_balance
    (fun s y ν ↦ dimensionlessPlanckDerivT ν (T0 s y) * T1 s y) hδ hr
    ⟨fun s hs ↦ hT0_reg.1 s hs x hx_mem, fun y hy ↦ ⟨hT0_reg.1 t ht_mem y hy, hT0_reg.2 y hy⟩⟩
    ⟨fun s hs Ω ν hν ↦ (hord s hs x hx_mem Ω ν hν).1, fun y hy Ω ν hν ↦ ⟨hI0_x y hy Ω ν hν, by
      have heq := (hord t ht_mem y hy Ω ν hν).2
      rw [Filter.EventuallyEq.gradient_eq (Filter.Eventually.mono
        (Metric.isOpen_ball.mem_nhds hy) fun z hz ↦ hI0_x z hz Ω ν hν)] at heq
      have hσ := (hσ_reg t ht_mem y hy ν hν).1; field_simp [hσ] at heq ⊢; linarith⟩⟩
    ⟨fun ν hν ↦ (differentiableAt_planckDerivT_comp hν (hT0_reg.1 t ht_mem x hx_mem)
      (hT0_reg.2 x hx_mem)).mul hflux_diff.1, hflux_diff.2⟩
    hbal hgrad_dc hF_leibniz

/-- Gray radiation diffusion limit for scaling (2.5b): `L_a = 1, L_s = 1/ε` yields
`SolvesGrayDiffusion C_v (contMeanOpacityInv 0 1 1)` (scattering mean opacity `1/σ_S`, eq. A.7). -/
theorem scaling25b_grayDiffusion {C_v : ℝ} {σ_a σ_s : Space3 → ℝ → ℝ → ℝ}
    {I_ε : ℝ → ℝ → Space3 → Sphere3 → ℝ → ℝ} {T_ε : ℝ → ℝ → Space3 → ℝ}
    {I0 I1 : ℝ → Space3 → Sphere3 → ℝ → ℝ} {T0 T1 : ℝ → Space3 → ℝ}
    {t : ℝ} {x : Space3} {δ r : ℝ} (hδ : 0 < δ) (hr : 0 < r)
    (hT0_reg : (∀ s ∈ Metric.ball t δ, ∀ y ∈ Metric.ball x r, 0 < T0 s y) ∧
      ∀ y ∈ Metric.ball x r, DifferentiableAt ℝ (T0 t) y)
    (hσ_reg : ∀ s ∈ Metric.ball t δ, ∀ y ∈ Metric.ball x r, ∀ ν, 0 < ν →
      σ_a y ν (T0 s y) ≠ 0 ∧ σ_s y ν (T0 s y) ≠ 0 ∧
      ContinuousAt (σ_a y ν) (T0 s y) ∧ ContinuousAt (σ_s y ν) (T0 s y))
    (hsol : ∀ᶠ ε in 𝓝[>] 0, ∀ s ∈ Metric.ball t δ, ∀ y ∈ Metric.ball x r,
      SolvesScaledFRTE ε C_v 1 (1 / ε) σ_a σ_s (I_ε ε) (T_ε ε) s y)
    (h_exp : (∀ s ∈ Metric.ball t δ, ∀ y ∈ Metric.ball x r, ∀ Ω ν, 0 < ν →
        Tendsto (fun ε ↦ (I_ε ε s y Ω ν - I0 s y Ω ν) / ε) (𝓝[>] 0) (𝓝 (I1 s y Ω ν)) ∧
        Tendsto (fun ε ↦ deriv (fun s' ↦ I_ε ε s' y Ω ν) s) (𝓝[>] 0)
          (𝓝 (deriv (fun s' ↦ I0 s' y Ω ν) s)) ∧
        Tendsto (fun ε ↦ gradient (fun z ↦ I_ε ε s z Ω ν) y) (𝓝[>] 0)
          (𝓝 (gradient (fun z ↦ I0 s z Ω ν) y))) ∧
      (∀ s ∈ Metric.ball t δ, ∀ y ∈ Metric.ball x r,
        Tendsto (fun ε ↦ (T_ε ε s y - T0 s y) / ε) (𝓝[>] 0) (𝓝 (T1 s y))) ∧
      (∀ s ∈ Metric.ball t δ, ∀ y ∈ Metric.ball x r, ∀ ν, 0 < ν →
        Tendsto (fun ε ↦ (angAvg (fun Ω' ↦ I_ε ε s y Ω' ν) - angAvg (fun Ω' ↦ I0 s y Ω' ν)) / ε)
          (𝓝[>] 0) (𝓝 (angAvg (fun Ω' ↦ I1 s y Ω' ν))) ∧
        Integrable (fun Ω : Sphere3 ↦ I1 s y Ω ν) (sphereMeasure 3)))
    (hflux_diff : (∀ ν, 0 < ν → DifferentiableAt ℝ (fun y ↦ angAvg (fun Ω' ↦ I1 t y Ω' ν)) x) ∧
      ∀ ν, 0 < ν → DifferentiableAt ℝ (fun y ↦
        (1 / (0 * σ_a y ν (T0 t y) + 1 * σ_s y ν (T0 t y))) •
          gradient (fun z ↦ dimensionlessPlanck ν (T0 t z)) y) x)
    (hbal : (∀ᶠ ε in 𝓝[>] 0,
        4 * Real.pi * deriv (fun s ↦ ∫ ν in Ioi (0 : ℝ), angAvg (fun Ω ↦ I_ε ε s x Ω ν)) t +
          (1 / ε) * ∫ Ω, (∫ ν in Ioi (0 : ℝ), ⟪Ω.1, gradient (fun y ↦ I_ε ε t y Ω ν) x⟫_ℝ)
            ∂sphereMeasure 3 + C_v * deriv (fun s ↦ T_ε ε s x) t = 0) ∧
      Tendsto (fun ε ↦ deriv (fun s ↦ ∫ ν in Ioi (0 : ℝ), angAvg (fun Ω ↦ I_ε ε s x Ω ν)) t)
        (𝓝[>] 0) (𝓝 (deriv (fun s ↦ ∫ ν in Ioi (0 : ℝ), angAvg (fun Ω ↦ I0 s x Ω ν)) t)) ∧
      Tendsto (fun ε ↦ deriv (fun s ↦ T_ε ε s x) t) (𝓝[>] 0)
        (𝓝 (deriv (fun s ↦ T0 s x) t)))
    (hgrad_dc : ∃ bd : Sphere3 × ℝ → ℝ,
      Integrable (fun p : Sphere3 × ℝ ↦ ⟪p.1.1, gradient (fun y ↦ I1 t y p.1 p.2) x⟫_ℝ)
        ((sphereMeasure 3).prod (volume.restrict (Ioi 0))) ∧
      Integrable bd ((sphereMeasure 3).prod (volume.restrict (Ioi 0))) ∧
      (∀ᶠ ε in 𝓝[>] 0,
        Integrable (fun p : Sphere3 × ℝ ↦ ⟪p.1.1, gradient (fun y ↦ I_ε ε t y p.1 p.2) x⟫_ℝ)
          ((sphereMeasure 3).prod (volume.restrict (Ioi 0))) ∧
        (∀ Ω ν, 0 < ν → DifferentiableAt ℝ (fun y ↦ I_ε ε t y Ω ν) x) ∧
        AEStronglyMeasurable (fun p : Sphere3 × ℝ ↦
          ⟪p.1.1, gradient (fun y ↦ (I_ε ε t y p.1 p.2 - I0 t y p.1 p.2) / ε) x⟫_ℝ)
          ((sphereMeasure 3).prod (volume.restrict (Ioi 0))) ∧
        ∀ᵐ p ∂((sphereMeasure 3).prod (volume.restrict (Ioi 0))),
          ‖⟪p.1.1, gradient (fun y ↦ (I_ε ε t y p.1 p.2 - I0 t y p.1 p.2) / ε) x⟫_ℝ‖ ≤ bd p) ∧
      ∀ᵐ p ∂((sphereMeasure 3).prod (volume.restrict (Ioi 0))), Tendsto
        (fun ε ↦ ⟪p.1.1, gradient (fun y ↦ (I_ε ε t y p.1 p.2 - I0 t y p.1 p.2) / ε) x⟫_ℝ)
        (𝓝[>] 0) (𝓝 ⟪p.1.1, gradient (fun y ↦ I1 t y p.1 p.2) x⟫_ℝ))
    (hF_leibniz : ∃ bdF : ℝ → ℝ,
      (∀ᶠ y in 𝓝 x, AEStronglyMeasurable
        (grayDiffusionFluxDensity 0 1 σ_a σ_s (T0 t) y) (volume.restrict (Ioi 0))) ∧
      Integrable (grayDiffusionFluxDensity 0 1 σ_a σ_s (T0 t) x) (volume.restrict (Ioi 0)) ∧
      AEStronglyMeasurable (fun ν : ℝ ↦
        fderiv ℝ (fun y ↦ grayDiffusionFluxDensity 0 1 σ_a σ_s (T0 t) y ν) x)
        (volume.restrict (Ioi 0)) ∧
      Integrable bdF (volume.restrict (Ioi 0)) ∧
      ∀ᵐ ν ∂volume.restrict (Ioi 0), ∀ y ∈ Metric.ball x r,
        DifferentiableAt ℝ (fun z ↦ grayDiffusionFluxDensity 0 1 σ_a σ_s (T0 t) z ν) y ∧
        ‖fderiv ℝ (fun z ↦ grayDiffusionFluxDensity 0 1 σ_a σ_s (T0 t) z ν) y‖ ≤ bdF ν) :
    SolvesGrayDiffusion C_v
      (fun y T_val ↦ contMeanOpacityInv 0 1 1
        (fun ν ↦ σ_a y ν T_val) (fun ν ↦ σ_s y ν T_val) T_val) T0 t x := by
  have hx_mem : x ∈ Metric.ball x r := Metric.mem_ball_self hr
  have ht_mem : t ∈ Metric.ball t δ := Metric.mem_ball_self hδ
  have hord_raw : ∀ s ∈ Metric.ball t δ, ∀ y ∈ Metric.ball x r, ∀ Ω ν, 0 < ν →
      I0 s y Ω ν = angAvg (fun Ω' ↦ I0 s y Ω' ν) ∧ ⟪Ω.1, gradient (fun z ↦ I0 s z Ω ν) y⟫_ℝ =
        σ_a y ν (T0 s y) * (dimensionlessPlanck ν (T0 s y) - I0 s y Ω ν) +
          σ_s y ν (T0 s y) * (angAvg (fun Ω' ↦ I1 s y Ω' ν) - I1 s y Ω ν) :=
    fun s hs y hy Ω ν hν ↦ scaling25b_leading_orders hν (hT0_reg.1 s hs y hy)
      (hσ_reg s hs y hy ν hν).2.1 ⟨(hσ_reg s hs y hy ν hν).2.2.1, (hσ_reg s hs y hy ν hν).2.2.2⟩
      (hsol.mono fun ε h ↦ h s hs y hy) (h_exp.1 s hs y hy Ω ν hν).1 (h_exp.2.1 s hs y hy)
      ⟨(h_exp.1 s hs y hy Ω ν hν).2.1, (h_exp.1 s hs y hy Ω ν hν).2.2⟩
      (h_exp.2.2 s hs y hy ν hν).1
  have hred : ∀ s ∈ Metric.ball t δ, ∀ y ∈ Metric.ball x r, ∀ ν, 0 < ν →
      (∀ Ω : Sphere3, I0 s y Ω ν = dimensionlessPlanck ν (T0 s y)) ∧
        ∀ Ω : Sphere3, ⟪Ω.1, gradient (fun z ↦ I0 s z Ω ν) y⟫_ℝ =
          σ_s y ν (T0 s y) * (angAvg (fun Ω' ↦ I1 s y Ω' ν) - I1 s y Ω ν) :=
    fun s hs y hy ν hν ↦ by
      obtain ⟨r', hr', hball_sub⟩ := Metric.mem_nhds_iff.mp (Metric.isOpen_ball.mem_nhds hy)
      exact scaling25b_angAvg_reduction hr' (hσ_reg s hs y hy ν hν).1
        (fun z hz Ω ↦ (hord_raw s hs z (hball_sub hz) Ω ν hν).1)
        (fun Ω ↦ (hord_raw s hs y hy Ω ν hν).2) (h_exp.2.2 s hs y hy ν hν).2
  have hI0_x : ∀ y ∈ Metric.ball x r, ∀ Ω ν, 0 < ν →
      I0 t y Ω ν = dimensionlessPlanck ν (T0 t y) :=
    fun y hy Ω ν hν ↦ (hred t ht_mem y hy ν hν).1 Ω
  refine grayDiffusion_of_asymptotic_balance (fun s y ν ↦ angAvg (fun Ω' ↦ I1 s y Ω' ν))
    hδ hr ⟨fun s hs ↦ hT0_reg.1 s hs x hx_mem, fun y hy ↦ ⟨hT0_reg.1 t ht_mem y hy, hT0_reg.2 y hy⟩⟩
    ⟨fun s hs Ω ν hν ↦ (hred s hs x hx_mem ν hν).1 Ω, fun y hy Ω ν hν ↦ ⟨hI0_x y hy Ω ν hν, by
      have heq := (hred t ht_mem y hy ν hν).2 Ω
      rw [Filter.EventuallyEq.gradient_eq (Filter.Eventually.mono
        (Metric.isOpen_ball.mem_nhds hy) fun z hz ↦ hI0_x z hz Ω ν hν)] at heq
      have hσ := (hσ_reg t ht_mem y hy ν hν).2.1; field_simp [hσ] at heq ⊢; linarith⟩⟩
    hflux_diff hbal hgrad_dc hF_leibniz

/-- Gray radiation diffusion limit for scaling (2.5c): `L_a = 1/ε, L_s = 1/ε` yields
`SolvesGrayDiffusion C_v (contMeanOpacityInv 1 1 1)` (total mean opacity `1/σ_T`, eq. A.9). -/
theorem scaling25c_grayDiffusion {C_v : ℝ} {σ_a σ_s : Space3 → ℝ → ℝ → ℝ}
    {I_ε : ℝ → ℝ → Space3 → Sphere3 → ℝ → ℝ} {T_ε : ℝ → ℝ → Space3 → ℝ}
    {I0 I1 : ℝ → Space3 → Sphere3 → ℝ → ℝ} {T0 T1 : ℝ → Space3 → ℝ}
    {t : ℝ} {x : Space3} {δ r : ℝ} (hδ : 0 < δ) (hr : 0 < r)
    (hT0_reg : (∀ s ∈ Metric.ball t δ, ∀ y ∈ Metric.ball x r, 0 < T0 s y) ∧
      ∀ y ∈ Metric.ball x r, DifferentiableAt ℝ (T0 t) y)
    (hσ_reg : ∀ s ∈ Metric.ball t δ, ∀ y ∈ Metric.ball x r, ∀ ν, 0 < ν →
      σ_a y ν (T0 s y) ≠ 0 ∧ σ_a y ν (T0 s y) + σ_s y ν (T0 s y) ≠ 0 ∧
      ContinuousAt (σ_a y ν) (T0 s y) ∧ ContinuousAt (σ_s y ν) (T0 s y))
    (hsol : ∀ᶠ ε in 𝓝[>] 0, ∀ s ∈ Metric.ball t δ, ∀ y ∈ Metric.ball x r,
      SolvesScaledFRTE ε C_v (1 / ε) (1 / ε) σ_a σ_s (I_ε ε) (T_ε ε) s y)
    (h_exp : (∀ s ∈ Metric.ball t δ, ∀ y ∈ Metric.ball x r, ∀ Ω ν, 0 < ν →
        Tendsto (fun ε ↦ (I_ε ε s y Ω ν - I0 s y Ω ν) / ε) (𝓝[>] 0) (𝓝 (I1 s y Ω ν)) ∧
        Tendsto (fun ε ↦ deriv (fun s' ↦ I_ε ε s' y Ω ν) s) (𝓝[>] 0)
          (𝓝 (deriv (fun s' ↦ I0 s' y Ω ν) s)) ∧
        Tendsto (fun ε ↦ gradient (fun z ↦ I_ε ε s z Ω ν) y) (𝓝[>] 0)
          (𝓝 (gradient (fun z ↦ I0 s z Ω ν) y))) ∧
      (∀ s ∈ Metric.ball t δ, ∀ y ∈ Metric.ball x r,
        Tendsto (fun ε ↦ (T_ε ε s y - T0 s y) / ε) (𝓝[>] 0) (𝓝 (T1 s y))) ∧
      (∀ s ∈ Metric.ball t δ, ∀ y ∈ Metric.ball x r, ∀ ν, 0 < ν →
        Tendsto (fun ε ↦ (angAvg (fun Ω' ↦ I_ε ε s y Ω' ν) - angAvg (fun Ω' ↦ I0 s y Ω' ν)) / ε)
          (𝓝[>] 0) (𝓝 (angAvg (fun Ω' ↦ I1 s y Ω' ν)))) ∧
      ∀ y ∈ Metric.ball x r, ∀ ν, 0 < ν →
        Integrable (fun Ω : Sphere3 ↦ I1 t y Ω ν) (sphereMeasure 3))
    (hflux_diff : DifferentiableAt ℝ (fun y ↦ T1 t y) x ∧
      ∀ ν, 0 < ν → DifferentiableAt ℝ (fun y ↦
        (1 / (1 * σ_a y ν (T0 t y) + 1 * σ_s y ν (T0 t y))) •
          gradient (fun z ↦ dimensionlessPlanck ν (T0 t z)) y) x)
    (hbal : (∀ᶠ ε in 𝓝[>] 0,
        4 * Real.pi * deriv (fun s ↦ ∫ ν in Ioi (0 : ℝ), angAvg (fun Ω ↦ I_ε ε s x Ω ν)) t +
          (1 / ε) * ∫ Ω, (∫ ν in Ioi (0 : ℝ), ⟪Ω.1, gradient (fun y ↦ I_ε ε t y Ω ν) x⟫_ℝ)
            ∂sphereMeasure 3 + C_v * deriv (fun s ↦ T_ε ε s x) t = 0) ∧
      Tendsto (fun ε ↦ deriv (fun s ↦ ∫ ν in Ioi (0 : ℝ), angAvg (fun Ω ↦ I_ε ε s x Ω ν)) t)
        (𝓝[>] 0) (𝓝 (deriv (fun s ↦ ∫ ν in Ioi (0 : ℝ), angAvg (fun Ω ↦ I0 s x Ω ν)) t)) ∧
      Tendsto (fun ε ↦ deriv (fun s ↦ T_ε ε s x) t) (𝓝[>] 0)
        (𝓝 (deriv (fun s ↦ T0 s x) t)))
    (hgrad_dc : ∃ bd : Sphere3 × ℝ → ℝ,
      Integrable (fun p : Sphere3 × ℝ ↦ ⟪p.1.1, gradient (fun y ↦ I1 t y p.1 p.2) x⟫_ℝ)
        ((sphereMeasure 3).prod (volume.restrict (Ioi 0))) ∧
      Integrable bd ((sphereMeasure 3).prod (volume.restrict (Ioi 0))) ∧
      (∀ᶠ ε in 𝓝[>] 0,
        Integrable (fun p : Sphere3 × ℝ ↦ ⟪p.1.1, gradient (fun y ↦ I_ε ε t y p.1 p.2) x⟫_ℝ)
          ((sphereMeasure 3).prod (volume.restrict (Ioi 0))) ∧
        (∀ Ω ν, 0 < ν → DifferentiableAt ℝ (fun y ↦ I_ε ε t y Ω ν) x) ∧
        AEStronglyMeasurable (fun p : Sphere3 × ℝ ↦
          ⟪p.1.1, gradient (fun y ↦ (I_ε ε t y p.1 p.2 - I0 t y p.1 p.2) / ε) x⟫_ℝ)
          ((sphereMeasure 3).prod (volume.restrict (Ioi 0))) ∧
        ∀ᵐ p ∂((sphereMeasure 3).prod (volume.restrict (Ioi 0))),
          ‖⟪p.1.1, gradient (fun y ↦ (I_ε ε t y p.1 p.2 - I0 t y p.1 p.2) / ε) x⟫_ℝ‖ ≤ bd p) ∧
      ∀ᵐ p ∂((sphereMeasure 3).prod (volume.restrict (Ioi 0))), Tendsto
        (fun ε ↦ ⟪p.1.1, gradient (fun y ↦ (I_ε ε t y p.1 p.2 - I0 t y p.1 p.2) / ε) x⟫_ℝ)
        (𝓝[>] 0) (𝓝 ⟪p.1.1, gradient (fun y ↦ I1 t y p.1 p.2) x⟫_ℝ))
    (hF_leibniz : ∃ bdF : ℝ → ℝ,
      (∀ᶠ y in 𝓝 x, AEStronglyMeasurable
        (grayDiffusionFluxDensity 1 1 σ_a σ_s (T0 t) y) (volume.restrict (Ioi 0))) ∧
      Integrable (grayDiffusionFluxDensity 1 1 σ_a σ_s (T0 t) x) (volume.restrict (Ioi 0)) ∧
      AEStronglyMeasurable (fun ν : ℝ ↦
        fderiv ℝ (fun y ↦ grayDiffusionFluxDensity 1 1 σ_a σ_s (T0 t) y ν) x)
        (volume.restrict (Ioi 0)) ∧
      Integrable bdF (volume.restrict (Ioi 0)) ∧
      ∀ᵐ ν ∂volume.restrict (Ioi 0), ∀ y ∈ Metric.ball x r,
        DifferentiableAt ℝ (fun z ↦ grayDiffusionFluxDensity 1 1 σ_a σ_s (T0 t) z ν) y ∧
        ‖fderiv ℝ (fun z ↦ grayDiffusionFluxDensity 1 1 σ_a σ_s (T0 t) z ν) y‖ ≤ bdF ν) :
    SolvesGrayDiffusion C_v
      (fun y T_val ↦ contMeanOpacityInv 1 1 1
        (fun ν ↦ σ_a y ν T_val) (fun ν ↦ σ_s y ν T_val) T_val) T0 t x := by
  have hx_mem : x ∈ Metric.ball x r := Metric.mem_ball_self hr
  have ht_mem : t ∈ Metric.ball t δ := Metric.mem_ball_self hδ
  have hI0_all : ∀ s ∈ Metric.ball t δ, ∀ y ∈ Metric.ball x r, ∀ Ω ν, 0 < ν →
      I0 s y Ω ν = dimensionlessPlanck ν (T0 s y) := fun s hs y hy Ω ν hν ↦
    (scaling25c_angAvg_zero_reduction (hσ_reg s hs y hy ν hν).1 (hσ_reg s hs y hy ν hν).2.1
      fun Ω' ↦ scaling25c_leading_order_zero hν (hT0_reg.1 s hs y hy)
        ⟨(hσ_reg s hs y hy ν hν).2.2.1, (hσ_reg s hs y hy ν hν).2.2.2⟩
        (hsol.mono fun ε h ↦ h s hs y hy) (h_exp.1 s hs y hy Ω' ν hν).1 (h_exp.2.1 s hs y hy)
        ⟨(h_exp.1 s hs y hy Ω' ν hν).2.1, (h_exp.1 s hs y hy Ω' ν hν).2.2⟩
        (tendsto_of_expansion (h_exp.2.2.1 s hs y hy ν hν))).2 Ω
  have hI0_x : ∀ y ∈ Metric.ball x r, ∀ Ω ν, 0 < ν →
      I0 t y Ω ν = dimensionlessPlanck ν (T0 t y) :=
    fun y hy Ω ν hν ↦ hI0_all t ht_mem y hy Ω ν hν
  refine grayDiffusion_of_asymptotic_balance
    (fun s y ν ↦ dimensionlessPlanckDerivT ν (T0 s y) * T1 s y) hδ hr
    ⟨fun s hs ↦ hT0_reg.1 s hs x hx_mem, fun y hy ↦ ⟨hT0_reg.1 t ht_mem y hy, hT0_reg.2 y hy⟩⟩
    ⟨fun s hs Ω ν hν ↦ hI0_all s hs x hx_mem Ω ν hν, fun y hy Ω ν hν ↦ ⟨hI0_x y hy Ω ν hν, by
      obtain ⟨r', hr', hball_sub⟩ := Metric.mem_nhds_iff.mp (Metric.isOpen_ball.mem_nhds hy)
      have hord1 : ∀ Ω' : Sphere3, ⟪Ω'.1, gradient (fun z ↦ I0 t z Ω' ν) y⟫_ℝ =
          σ_a y ν (T0 t y) * (dimensionlessPlanckDerivT ν (T0 t y) * T1 t y - I1 t y Ω' ν) +
            σ_s y ν (T0 t y) * (angAvg (fun Ω'' ↦ I1 t y Ω'' ν) - I1 t y Ω' ν) := fun Ω' ↦
        scaling25c_leading_order_one hν (hT0_reg.1 t ht_mem y hy)
          ⟨(hσ_reg t ht_mem y hy ν hν).2.2.1, (hσ_reg t ht_mem y hy ν hν).2.2.2⟩
          (fun Ω'' ↦ hI0_x y hy Ω'' ν hν) (hsol.mono fun ε h ↦ h t ht_mem y hy)
          (h_exp.1 t ht_mem y hy Ω' ν hν).1 (h_exp.2.1 t ht_mem y hy)
          ⟨(h_exp.1 t ht_mem y hy Ω' ν hν).2.1, (h_exp.1 t ht_mem y hy Ω' ν hν).2.2⟩
          (h_exp.2.2.1 t ht_mem y hy ν hν)
      have heq := (scaling25c_angAvg_one_reduction hr' (hσ_reg t ht_mem y hy ν hν).1
        (fun z hz Ω' ↦ hI0_x z (hball_sub hz) Ω' ν hν) hord1
        (h_exp.2.2.2 y hy ν hν)).2 Ω
      rw [Filter.EventuallyEq.gradient_eq (Filter.Eventually.mono
        (Metric.isOpen_ball.mem_nhds hy) fun z hz ↦ hI0_x z hz Ω ν hν)] at heq
      have hσ := (hσ_reg t ht_mem y hy ν hν).2.1; field_simp [hσ] at heq ⊢; linarith⟩⟩
    ⟨fun ν hν ↦ (differentiableAt_planckDerivT_comp hν (hT0_reg.1 t ht_mem x hx_mem)
      (hT0_reg.2 x hx_mem)).mul hflux_diff.1, hflux_diff.2⟩
    hbal hgrad_dc hF_leibniz

end Papers.arxiv_2211_16695

end
