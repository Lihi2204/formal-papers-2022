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

public import Papers.arxiv_2211_16695.MomentCalculus
public import Papers.arxiv_2211_16695.Errata

import PaperLib.Analysis.ParabolicCauchyRegularity.DivergenceSystem
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Classical Multi-Group FDDL Limit and Planck-Weighted FDDL (`arXiv:2211.16695v1`)

Formalizes Sections 3.2.2 and 3.3 of Zhang, Song, Shi, and Tang (`arXiv:2211.16695v1`):
1. Frequency-dependent diffusion limit (`L_a = ε`, `L_s = 1/ε`) of the classical multi-group
   scheme: Chapman–Enskog expansion, zeroth-moment equation, limiting FDDL multi-group PDE,
   piecewise-constant coefficients `(σ^c_{a,g}, 1 / σ^c_{s,g})`, and limiting Rosseland
   coefficients `(σ^r_{a,g}, 1 / σ^r_{s,g})`.
2. Planck-weighted multi-group frequency discretization of the FDDL (`SolvesPlanckFDDL` with
   the repaired diffusion sign `- ∇ · ((1 / (3 σ_{s,g})) ∇ ρ_g)`), total energy conservation,
   Planck-weight consistency, homogeneous equilibrium uniqueness, and non-vacuity.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2211_16695

open MeasureTheory Set Filter Topology KineticTransport TauCeti.PDE
open scoped InnerProductSpace

/-! ### 1. FDDL limit of classical multi-group (Section 3.2.2) -/

/-- Exact Chapman–Enskog rearrangement in the FDDL regime `L_a = ε`, `L_s = 1/ε`. -/
theorem classicalMultiGroup_chapmanEnskog_fddl {G : ℕ} {ε C_v : ℝ} (hε : ε ≠ 0)
    {σ_a_g σ_s_g : Fin G → Space3 → ℝ → ℝ} {B_g : Fin G → ℝ → ℝ}
    {I_g : Fin G → ℝ → Space3 → Sphere3 → ℝ} {T : ℝ → Space3 → ℝ} {t : ℝ} {x : Space3}
    (hsol : SolvesClassicalMultiGroup (1 / ε) 1 C_v ε (1 / ε) σ_a_g σ_s_g B_g I_g T t x)
    (g : Fin G) (Ω : Sphere3) (hden : ε ^ 2 * σ_a_g g x (T t x) + σ_s_g g x (T t x) ≠ 0) :
    I_g g t x Ω =
      (ε ^ 2 * σ_a_g g x (T t x) / (ε ^ 2 * σ_a_g g x (T t x) + σ_s_g g x (T t x))) *
          B_g g (T t x) +
        (σ_s_g g x (T t x) / (ε ^ 2 * σ_a_g g x (T t x) + σ_s_g g x (T t x))) *
          angAvg (fun Ω' ↦ I_g g t x Ω') -
        (ε / (ε ^ 2 * σ_a_g g x (T t x) + σ_s_g g x (T t x))) *
          (ε * deriv (fun s ↦ I_g g s x Ω) t + ⟪Ω.1, gradient (fun y ↦ I_g g t y Ω) x⟫_ℝ) := by
  have h1 := (solvesClassicalMultiGroup_iff.mp hsol).1 g Ω
  simp only [one_div, inv_inv] at h1
  rw [h1]; field_simp [hε, hden]; ring

/-- Exact zeroth-moment equation in the FDDL regime `L_a = ε`, `L_s = 1/ε`. -/
theorem classicalMultiGroup_fddl_zeroth_moment {G : ℕ} {ε C_v : ℝ} (hε : ε ≠ 0)
    {σ_a_g σ_s_g : Fin G → Space3 → ℝ → ℝ} {B_g : Fin G → ℝ → ℝ}
    {I_g : Fin G → ℝ → Space3 → Sphere3 → ℝ} {T : ℝ → Space3 → ℝ} {t : ℝ} {x : Space3}
    {δ r : ℝ} (hδ : 0 < δ) (hr : 0 < r)
    (hsol : SolvesClassicalMultiGroup (1 / ε) 1 C_v ε (1 / ε) σ_a_g σ_s_g B_g I_g T t x)
    (g : Fin G)
    (ht_reg : (∀ s ∈ Metric.ball t δ, Continuous (I_g g s x)) ∧
      (∀ s ∈ Metric.ball t δ, ∀ Ω, DifferentiableAt ℝ (fun u ↦ I_g g u x Ω) s) ∧
      ContinuousOn (fun p : ℝ × Sphere3 ↦ deriv (fun u ↦ I_g g u x p.2) p.1)
        (Metric.ball t δ ×ˢ Set.univ))
    (hx_reg : (∀ y ∈ Metric.ball x r, Continuous (I_g g t y)) ∧
      (∀ y ∈ Metric.ball x r, ∀ Ω, DifferentiableAt ℝ (fun z ↦ I_g g t z Ω) y) ∧
      ContinuousOn (fun p : Space3 × Sphere3 ↦ fderiv ℝ (fun z ↦ I_g g t z p.2) p.1)
        (Metric.ball x r ×ˢ Set.univ)) :
    deriv (fun s ↦ angAvg (fun Ω ↦ I_g g s x Ω)) t +
      (1 / ε) * pointwiseDiv (fun y ↦ (1 / 3 : ℝ) • angR (I_g g t y)) x =
      σ_a_g g x (T t x) * (B_g g (T t x) - angAvg (fun Ω ↦ I_g g t x Ω)) := by
  have hx_mem : x ∈ Metric.ball x r := Metric.mem_ball_self hr
  have ht_mem : t ∈ Metric.ball t δ := Metric.mem_ball_self hδ
  have hI_int : Integrable (I_g g t x) (sphereMeasure 3) :=
    integrable_of_continuous_sphere3 (hx_reg.1 x hx_mem)
  have hdt_int : Integrable (fun Ω : Sphere3 ↦ deriv (fun s ↦ I_g g s x Ω) t)
      (sphereMeasure 3) :=
    integrable_of_continuous_sphere3
      (ht_reg.2.2.comp_continuous (continuous_const.prodMk continuous_id)
        fun _ ↦ ⟨ht_mem, trivial⟩)
  have hgrad_int : Integrable (fun Ω : Sphere3 ↦ ⟪Ω.1, gradient (fun y ↦ I_g g t y Ω) x⟫_ℝ)
      (sphereMeasure 3) :=
    integrable_of_continuous_sphere3 (continuous_inner_gradient_of_reg hx_mem hx_reg.2.2)
  have havg : angAvg (fun Ω ↦ ε * deriv (fun s ↦ I_g g s x Ω) t +
        ⟪Ω.1, gradient (fun y ↦ I_g g t y Ω) x⟫_ℝ) =
      angAvg (fun Ω ↦ ε * σ_a_g g x (T t x) * (B_g g (T t x) - I_g g t x Ω) +
        (1 / ε) * σ_s_g g x (T t x) * (angAvg (fun Ω' ↦ I_g g t x Ω') - I_g g t x Ω)) := by
    congr 1; funext Ω
    simpa only [one_div, inv_inv] using (solvesClassicalMultiGroup_iff.mp hsol).1 g Ω
  have ha_int : Integrable (fun Ω : Sphere3 ↦
      ε * σ_a_g g x (T t x) * (B_g g (T t x) - I_g g t x Ω)) (sphereMeasure 3) :=
    ((integrable_const _).sub hI_int).const_mul _
  have hs_int : Integrable (fun Ω : Sphere3 ↦
      (1 / ε) * σ_s_g g x (T t x) * (angAvg (fun Ω' ↦ I_g g t x Ω') - I_g g t x Ω))
      (sphereMeasure 3) := ((integrable_const _).sub hI_int).const_mul _
  rw [angAvg_add (hdt_int.const_mul ε) hgrad_int, angAvg_const_mul,
    ← (hasDerivAt_angAvg ((sphereTimeReg_iff _ _).mpr ⟨δ, hδ, ht_reg⟩)).deriv,
    ← pointwiseDiv_third_angR ((sphereSpaceReg_iff _ _).mpr ⟨r, hr, hx_reg⟩),
    angAvg_add ha_int hs_int, angAvg_const_mul, angAvg_const_mul,
    angAvg_sub (integrable_const _) hI_int, angAvg_sub (integrable_const _) hI_int,
    angAvg_const, angAvg_const, sub_self, mul_zero, add_zero] at havg
  have h2 := congrArg (fun z ↦ ε⁻¹ * z) havg
  field_simp [hε] at h2 ⊢; linarith

/-- Limiting FDDL multi-group PDE and temperature equation as `ε → 0⁺`. -/
theorem classicalMultiGroup_fddl_limit {G : ℕ} {C_v : ℝ}
    {σ_a_g_ε σ_s_g_ε : ℝ → Fin G → Space3 → ℝ → ℝ}
    {σ_a_g_lim σ_s_g_lim : Fin G → Space3 → ℝ → ℝ}
    {B_g : Fin G → ℝ → ℝ} {I_g_ε : ℝ → Fin G → ℝ → Space3 → Sphere3 → ℝ}
    {T_ε : ℝ → ℝ → Space3 → ℝ} {ρ0 : Fin G → ℝ → Space3 → ℝ} {T0 : ℝ → Space3 → ℝ}
    {t : ℝ} {x : Space3} {δ r : ℝ} (hδ : 0 < δ) (hr : 0 < r)
    (hσs_ne : ∀ g : Fin G, ∀ y ∈ Metric.ball x r, σ_s_g_lim g y (T0 t y) ≠ 0)
    (hsol : ∀ᶠ ε in 𝓝[>] 0, ∀ y ∈ Metric.ball x r,
      SolvesClassicalMultiGroup (1 / ε) 1 C_v ε (1 / ε) (σ_a_g_ε ε) (σ_s_g_ε ε) B_g
        (I_g_ε ε) (T_ε ε) t y)
    (hσ_lim : ∀ g : Fin G, ∀ y ∈ Metric.ball x r,
      Tendsto (fun ε ↦ σ_a_g_ε ε g y (T_ε ε t y)) (𝓝[>] 0) (𝓝 (σ_a_g_lim g y (T0 t y))) ∧
      Tendsto (fun ε ↦ σ_s_g_ε ε g y (T_ε ε t y)) (𝓝[>] 0) (𝓝 (σ_s_g_lim g y (T0 t y))))
    (hT_lim : Tendsto (fun ε ↦ T_ε ε t x) (𝓝[>] 0) (𝓝 (T0 t x)))
    (hB_cont : ∀ g : Fin G, ContinuousAt (B_g g) (T0 t x))
    (hρ_lim : ∀ g : Fin G,
      Tendsto (fun ε ↦ angAvg (fun Ω ↦ I_g_ε ε g t x Ω)) (𝓝[>] 0) (𝓝 (ρ0 g t x)))
    (hρ_dt_lim : ∀ g : Fin G,
      Tendsto (fun ε ↦ deriv (fun s ↦ angAvg (fun Ω ↦ I_g_ε ε g s x Ω)) t)
        (𝓝[>] 0) (𝓝 (deriv (fun s ↦ ρ0 g s x) t)))
    (hT_dt_lim : Tendsto (fun ε ↦ deriv (fun s ↦ T_ε ε s x) t) (𝓝[>] 0)
      (𝓝 (deriv (fun s ↦ T0 s x) t)))
    (hI_dt_grad : ∀ g : Fin G, ∀ y ∈ Metric.ball x r, ∃ M_g : ℝ,
      (∀ᶠ ε in 𝓝[>] 0, ∀ Ω : Sphere3,
        ‖ε * deriv (fun s ↦ I_g_ε ε g s y Ω) t +
          ⟪Ω.1, gradient (fun z ↦ I_g_ε ε g t z Ω) y⟫_ℝ‖ ≤ M_g) ∧
      ∀ Ω : Sphere3,
        Tendsto (fun ε ↦ ε * deriv (fun s ↦ I_g_ε ε g s y Ω) t) (𝓝[>] 0) (𝓝 0) ∧
        Tendsto (fun ε ↦ gradient (fun z ↦ I_g_ε ε g t z Ω) y) (𝓝[>] 0)
          (𝓝 (gradient (fun z ↦ ρ0 g t z) y)))
    (hreg : ∀ᶠ ε in 𝓝[>] 0, ∀ g : Fin G,
      ((∀ s ∈ Metric.ball t δ, Continuous (I_g_ε ε g s x)) ∧
        (∀ s ∈ Metric.ball t δ, ∀ Ω, DifferentiableAt ℝ (fun u ↦ I_g_ε ε g u x Ω) s) ∧
        ContinuousOn (fun p : ℝ × Sphere3 ↦ deriv (fun u ↦ I_g_ε ε g u x p.2) p.1)
          (Metric.ball t δ ×ˢ Set.univ)) ∧
      ((∀ y ∈ Metric.ball x r, Continuous (I_g_ε ε g t y)) ∧
        (∀ y ∈ Metric.ball x r, ∀ Ω, DifferentiableAt ℝ (fun z ↦ I_g_ε ε g t z Ω) y) ∧
        ContinuousOn (fun p : Space3 × Sphere3 ↦ fderiv ℝ (fun z ↦ I_g_ε ε g t z p.2) p.1)
          (Metric.ball x r ×ˢ Set.univ)) ∧
      ∀ y ∈ Metric.ball x r, Continuous (fun Ω ↦ deriv (fun s ↦ I_g_ε ε g s y Ω) t))
    (hflux_unif : ∀ g : Fin G, ∃ G' : Space3 → Space3 →L[ℝ] Space3,
      (∀ᶠ p : ℝ × Space3 in (𝓝[>] 0) ×ˢ 𝓝 x, HasFDerivAt
        (fun y ↦ (1 / p.1) • ((1 / 3 : ℝ) • angR (I_g_ε p.1 g t y)))
        (fderiv ℝ (fun y ↦ (1 / p.1) • ((1 / 3 : ℝ) • angR (I_g_ε p.1 g t y))) p.2) p.2) ∧
      TendstoUniformlyOnFilter
        (fun ε y ↦ fderiv ℝ (fun z ↦ (1 / ε) • ((1 / 3 : ℝ) • angR (I_g_ε ε g t z))) y)
        G' (𝓝[>] 0) (𝓝 x)) :
    (∀ g : Fin G,
      deriv (fun s ↦ ρ0 g s x) t -
        pointwiseDiv (fun y ↦ (1 / (3 * σ_s_g_lim g y (T0 t y))) •
          gradient (fun z ↦ ρ0 g t z) y) x =
      σ_a_g_lim g x (T0 t x) * (B_g g (T0 t x) - ρ0 g t x)) ∧
    C_v * deriv (fun s ↦ T0 s x) t =
      4 * Real.pi * ∑ g : Fin G, σ_a_g_lim g x (T0 t x) * (ρ0 g t x - B_g g (T0 t x)) := by
  have hx_mem : x ∈ Metric.ball x r := Metric.mem_ball_self hr
  let F_lim : Fin G → Space3 → Space3 := fun g y ↦
    -(1 / (3 * σ_s_g_lim g y (T0 t y))) • gradient (fun z ↦ ρ0 g t z) y
  have hF_lim : ∀ g : Fin G, ∀ y ∈ Metric.ball x r,
      Tendsto (fun ε ↦ (1 / ε) • ((1 / 3 : ℝ) • angR (I_g_ε ε g t y))) (𝓝[>] 0)
        (𝓝 (F_lim g y)) := fun g y hy ↦ by
    obtain ⟨M_g, hM_ev, hlim_pt⟩ := hI_dt_grad g y hy
    have hid : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have hden_lim : Tendsto
        (fun ε ↦ ε ^ 2 * σ_a_g_ε ε g y (T_ε ε t y) + σ_s_g_ε ε g y (T_ε ε t y))
        (𝓝[>] 0) (𝓝 (σ_s_g_lim g y (T0 t y))) := by
      have h1 := ((hid.pow 2).mul (hσ_lim g y hy).1).add (hσ_lim g y hy).2
      simpa only [Pi.pow_apply, Pi.mul_apply, zero_pow two_ne_zero, zero_mul, zero_add] using h1
    have hCE : (fun ε ↦ (1 / ε) • ((1 / 3 : ℝ) • angR (I_g_ε ε g t y))) =ᶠ[𝓝[>] 0]
        fun ε ↦ -(1 / (3 * (ε ^ 2 * σ_a_g_ε ε g y (T_ε ε t y) +
          σ_s_g_ε ε g y (T_ε ε t y)))) •
          angR (fun Ω ↦ ε * deriv (fun s ↦ I_g_ε ε g s y Ω) t +
            ⟪Ω.1, gradient (fun z ↦ I_g_ε ε g t z Ω) y⟫_ℝ) := by
      filter_upwards [self_mem_nhdsWithin, hsol, hden_lim.eventually_ne (hσs_ne g y hy), hreg]
        with ε (hε : 0 < ε) hε_sol hε_den hε_reg
      obtain ⟨_, hx_r, hdt_cont⟩ := hε_reg g
      have h_rhs : Continuous (fun Ω : Sphere3 ↦ ε * deriv (fun s ↦ I_g_ε ε g s y Ω) t +
          ⟪Ω.1, gradient (fun z ↦ I_g_ε ε g t z Ω) y⟫_ℝ) :=
        (continuous_const.mul (hdt_cont y hy)).add (continuous_inner_gradient_of_reg hy hx_r.2.2)
      have hpt : I_g_ε ε g t y = fun Ω ↦
          ((ε ^ 2 * σ_a_g_ε ε g y (T_ε ε t y) /
              (ε ^ 2 * σ_a_g_ε ε g y (T_ε ε t y) + σ_s_g_ε ε g y (T_ε ε t y))) *
            B_g g (T_ε ε t y) +
           (σ_s_g_ε ε g y (T_ε ε t y) /
              (ε ^ 2 * σ_a_g_ε ε g y (T_ε ε t y) + σ_s_g_ε ε g y (T_ε ε t y))) *
            angAvg (fun Ω' ↦ I_g_ε ε g t y Ω')) -
          (ε / (ε ^ 2 * σ_a_g_ε ε g y (T_ε ε t y) + σ_s_g_ε ε g y (T_ε ε t y))) *
            (ε * deriv (fun s ↦ I_g_ε ε g s y Ω) t +
              ⟪Ω.1, gradient (fun z ↦ I_g_ε ε g t z Ω) y⟫_ℝ) :=
        funext fun Ω ↦ classicalMultiGroup_chapmanEnskog_fddl hε.ne' (hε_sol y hy) g Ω hε_den
      conv_lhs => rw [hpt]
      rw [angR_sub (integrable_const _) ((integrable_of_continuous_sphere3 h_rhs).const_mul _),
        angR_const, zero_sub,
        angR_const_mul _ (integrable_of_continuous_sphere3 h_rhs), smul_neg, smul_neg,
        smul_smul, smul_smul, ← neg_smul]
      congr 1; field_simp [hε.ne', hε_den]
    have h_angR_lim : Tendsto (fun ε ↦ angR (fun Ω ↦ ε * deriv (fun s ↦ I_g_ε ε g s y Ω) t +
          ⟪Ω.1, gradient (fun z ↦ I_g_ε ε g t z Ω) y⟫_ℝ)) (𝓝[>] 0)
        (𝓝 (gradient (fun z ↦ ρ0 g t z) y)) := by
      rw [← angR_inner_self (gradient (fun z ↦ ρ0 g t z) y)]
      simp_rw [angR_def, sphereFirstMoment_def]
      refine tendsto_const_nhds.smul (tendsto_integral_filter_of_dominated_convergence
        (fun _ ↦ max M_g 0) ?_ ?_ (integrable_const _) ?_)
      · filter_upwards [hreg] with ε hε_reg
        obtain ⟨_, hx_r, hdt_cont⟩ := hε_reg g
        exact (((continuous_const.mul (hdt_cont y hy)).add
          (continuous_inner_gradient_of_reg hy hx_r.2.2)).smul
            continuous_subtype_val).aestronglyMeasurable
      · filter_upwards [hM_ev] with ε hM
        refine ae_of_all _ fun Ω ↦ ?_
        rw [norm_smul, mem_sphere_zero_iff_norm.mp Ω.2, mul_one]
        exact (hM Ω).trans (le_max_left _ _)
      · refine ae_of_all _ fun Ω ↦ ?_
        have h1 := (hlim_pt Ω).1.add
          ((innerSL ℝ Ω.1).continuous.continuousAt.tendsto.comp (hlim_pt Ω).2)
        rw [zero_add] at h1
        exact h1.smul tendsto_const_nhds
    have hcoeff : Tendsto (fun ε ↦ -(1 / (3 * (ε ^ 2 * σ_a_g_ε ε g y (T_ε ε t y) +
        σ_s_g_ε ε g y (T_ε ε t y))))) (𝓝[>] 0)
        (𝓝 (-(1 / (3 * σ_s_g_lim g y (T0 t y))))) :=
      (tendsto_const_nhds.div (tendsto_const_nhds.mul hden_lim)
        (mul_ne_zero three_ne_zero (hσs_ne g y hy))).neg
    exact (hcoeff.smul h_angR_lim).congr' hCE.symm
  refine ⟨fun g ↦ ?_, ?_⟩
  · obtain ⟨G', hF_ev, hUnif⟩ := hflux_unif g
    obtain ⟨hF_diff, hdiv_lim⟩ :=
      hasFDerivAt_and_tendsto_pointwiseDiv_of_tendstoUniformlyOnFilter
        (F' := fun ε y ↦ fderiv ℝ (fun z ↦ (1 / ε) • ((1 / 3 : ℝ) • angR (I_g_ε ε g t z))) y)
        hUnif hF_ev (Filter.Eventually.mono (Metric.ball_mem_nhds x hr) fun y hy ↦ hF_lim g y hy)
    have heq_fddl : (fun ε ↦ deriv (fun s ↦ angAvg (fun Ω ↦ I_g_ε ε g s x Ω)) t +
        pointwiseDiv (fun y ↦ (1 / ε) • ((1 / 3 : ℝ) • angR (I_g_ε ε g t y))) x) =ᶠ[𝓝[>] 0]
        fun ε ↦ σ_a_g_ε ε g x (T_ε ε t x) *
          (B_g g (T_ε ε t x) - angAvg (fun Ω ↦ I_g_ε ε g t x Ω)) := by
      filter_upwards [self_mem_nhdsWithin, hsol, hreg] with ε (hε : 0 < ε) hε_sol hε_reg
      have hzm := classicalMultiGroup_fddl_zeroth_moment hε.ne' hδ hr (hε_sol x hx_mem) g
        (hε_reg g).1 (hε_reg g).2.1
      have hR_diff : DifferentiableAt ℝ (fun y ↦ (1 / 3 : ℝ) • angR (I_g_ε ε g t y)) x :=
        (differentiableAt_angR_of_spaceReg
          ((sphereSpaceReg_iff _ _).mpr ⟨r, hr, (hε_reg g).2.1⟩)).const_smul (1 / 3 : ℝ)
      rw [pointwiseDiv_const_smul (1 / ε) hR_diff]
      exact hzm
    have hrhs_lim : Tendsto (fun ε ↦ σ_a_g_ε ε g x (T_ε ε t x) *
        (B_g g (T_ε ε t x) - angAvg (fun Ω ↦ I_g_ε ε g t x Ω))) (𝓝[>] 0)
        (𝓝 (σ_a_g_lim g x (T0 t x) * (B_g g (T0 t x) - ρ0 g t x))) :=
      (hσ_lim g x hx_mem).1.mul (((hB_cont g).tendsto.comp hT_lim).sub (hρ_lim g))
    have hlim := tendsto_nhds_unique ((hρ_dt_lim g).add hdiv_lim) (hrhs_lim.congr' heq_fddl.symm)
    have heq_neg : -pointwiseDiv (F_lim g) x =
        pointwiseDiv (fun y ↦ (1 / (3 * σ_s_g_lim g y (T0 t y))) •
          gradient (fun z ↦ ρ0 g t z) y) x := by
      rw [← neg_one_mul, ← pointwiseDiv_const_smul (-1 : ℝ) hF_diff.differentiableAt]
      congr 1; funext y; dsimp only [F_lim]; module
    linarith
  · have hT_eq : (fun ε ↦ C_v * deriv (fun s ↦ T_ε ε s x) t) =ᶠ[𝓝[>] 0]
        fun ε ↦ 4 * Real.pi * ∑ g : Fin G, σ_a_g_ε ε g x (T_ε ε t x) *
          (angAvg (fun Ω ↦ I_g_ε ε g t x Ω) - B_g g (T_ε ε t x)) := by
      filter_upwards [self_mem_nhdsWithin, hsol, hreg] with ε (hε : 0 < ε) hε_sol hε_reg
      have h2 := (solvesClassicalMultiGroup_iff.mp (hε_sol x hx_mem)).2
      simp only [one_div, mul_one] at h2
      have hI_int : ∀ g : Fin G, Integrable (I_g_ε ε g t x) (sphereMeasure 3) := fun g ↦
        integrable_of_continuous_sphere3 ((hε_reg g).2.1.1 x hx_mem)
      have hterm_int : ∀ g : Fin G, Integrable (fun Ω : Sphere3 ↦
          ε * σ_a_g_ε ε g x (T_ε ε t x) * (I_g_ε ε g t x Ω - B_g g (T_ε ε t x)))
          (sphereMeasure 3) := fun g ↦ ((hI_int g).sub (integrable_const _)).const_mul _
      rw [integral_finsetSum Finset.univ fun g _ ↦ hterm_int g] at h2
      have heval : ∀ g : Fin G, ∫ Ω, ε * σ_a_g_ε ε g x (T_ε ε t x) *
          (I_g_ε ε g t x Ω - B_g g (T_ε ε t x)) ∂sphereMeasure 3 =
          ε * (4 * Real.pi * (σ_a_g_ε ε g x (T_ε ε t x) *
            (angAvg (fun Ω ↦ I_g_ε ε g t x Ω) - B_g g (T_ε ε t x)))) := fun g ↦ by
        rw [integral_const_mul, integral_sub (hI_int g) (integrable_const _),
          integral_const, smul_eq_mul, ← sphereArea_def, sphereArea_three, ← four_pi_mul_angAvg]
        ring
      simp_rw [heval, ← Finset.mul_sum] at h2
      rw [h2]; field_simp [hε.ne']
    have hrhs_lim : Tendsto (fun ε ↦ 4 * Real.pi * ∑ g : Fin G, σ_a_g_ε ε g x (T_ε ε t x) *
        (angAvg (fun Ω ↦ I_g_ε ε g t x Ω) - B_g g (T_ε ε t x))) (𝓝[>] 0)
        (𝓝 (4 * Real.pi * ∑ g : Fin G,
          σ_a_g_lim g x (T0 t x) * (ρ0 g t x - B_g g (T0 t x)))) :=
      tendsto_const_nhds.mul (tendsto_finsetSum Finset.univ fun g _ ↦
        (hσ_lim g x hx_mem).1.mul ((hρ_lim g).sub ((hB_cont g).tendsto.comp hT_lim)))
    exact tendsto_nhds_unique (tendsto_const_nhds.mul hT_dt_lim) (hrhs_lim.congr' hT_eq.symm)

/-- Piecewise-constant FDDL group coefficients `σ^c_{a,g}` and `1 / σ^c_{s,g}`. -/
theorem classicalMultiGroup_fddl_piecewise {G : ℕ} (grid : FreqGrid G) (g : Fin G)
    (σ_a σ_s : Space3 → ℝ → ℝ → ℝ) (y : Space3) (T_val : ℝ) :
    piecewiseMean grid g (fun ν ↦ σ_a y ν T_val) =
      (grid.width g)⁻¹ * grid.groupInt g (fun ν ↦ σ_a y ν T_val) ∧
    (piecewiseMean grid g (fun ν ↦ σ_s y ν T_val))⁻¹ =
      grid.width g / grid.groupInt g (fun ν ↦ σ_s y ν T_val) := by
  refine ⟨piecewiseMean_def grid g _, ?_⟩
  rw [piecewiseMean_def, mul_inv, inv_inv, div_eq_mul_inv, mul_comm]

/-- Limiting Rosseland absorption coefficient `σ^r_{a,g}` in the FDDL regime `L_a = ε`, `L_s = 1/ε`
as `ε → 0⁺`. -/
theorem rosselandAbsorb_fddl_tendsto {G : ℕ} (grid : FreqGrid G) (g : Fin G) {T : ℝ} (hT : 0 < T)
    {σ_a σ_s : ℝ → ℝ}
    (hσa_nn : ∀ ν ∈ Ioc (grid.lo g) (grid.hi g), 0 ≤ σ_a ν)
    (hσs_pos : ∀ ν ∈ Ioc (grid.lo g) (grid.hi g), 0 < σ_s ν)
    (hσa_meas : AEStronglyMeasurable σ_a (volume.restrict (Ioc (grid.lo g) (grid.hi g))))
    (hσs_meas : AEStronglyMeasurable σ_s (volume.restrict (Ioc (grid.lo g) (grid.hi g))))
    (h_num_int : IntervalIntegrable (fun ν ↦ (σ_a ν / σ_s ν) * dimensionlessPlanckDerivT ν T)
      volume (grid.lo g) (grid.hi g))
    (h_den_int : IntervalIntegrable (fun ν ↦ (1 / σ_s ν) * dimensionlessPlanckDerivT ν T)
      volume (grid.lo g) (grid.hi g)) :
    Tendsto (fun ε ↦ rosselandAbsorb grid g ε (1 / ε) σ_a σ_s T) (𝓝[>] 0)
      (𝓝 (grid.groupInt g (fun ν ↦ (σ_a ν / σ_s ν) * dimensionlessPlanckDerivT ν T) /
        grid.groupInt g (fun ν ↦ (1 / σ_s ν) * dimensionlessPlanckDerivT ν T))) := by
  let S := Ioc (grid.lo g) (grid.hi g); let μ := volume.restrict S
  have hle := grid.lo_le_hi g
  have hdB := ((intervalIntegrable_iff_integrableOn_Ioc_of_le hle).mp
    (grid.intervalIntegrable_dimensionlessPlanckDerivT g hT)).aestronglyMeasurable
  have hnum_dom : Integrable (fun ν ↦ (σ_a ν / σ_s ν) * dimensionlessPlanckDerivT ν T) μ :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hle).mp h_num_int
  have hden_dom : Integrable (fun ν ↦ (1 / σ_s ν) * dimensionlessPlanckDerivT ν T) μ :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hle).mp h_den_int
  have hden_pos : 0 < grid.groupInt g (fun ν ↦ (1 / σ_s ν) * dimensionlessPlanckDerivT ν T) :=
    grid.groupInt_pos_of_pos g h_den_int fun ν hν ↦ mul_pos
      (one_div_pos.mpr (hσs_pos ν ⟨hν.1, hν.2.le⟩))
      (dimensionlessPlanckDerivT_pos (lt_of_le_of_lt (grid.lo_nonneg g) hν.1) hT)
  have hid : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hnum_lim : Tendsto (fun ε ↦ grid.groupInt g (fun ν ↦
      (σ_a ν / (ε ^ 2 * σ_a ν + σ_s ν)) * dimensionlessPlanckDerivT ν T)) (𝓝[>] 0)
      (𝓝 (grid.groupInt g (fun ν ↦ (σ_a ν / σ_s ν) * dimensionlessPlanckDerivT ν T))) := by
    simp_rw [FreqGrid.groupInt_def, intervalIntegral.integral_of_le hle]
    refine tendsto_integral_filter_of_dominated_convergence _ (Eventually.of_forall fun ε ↦
      (hσa_meas.div₀ (((hσa_meas.const_mul _).add hσs_meas))).mul hdB) ?_ hnum_dom ?_
    · filter_upwards [self_mem_nhdsWithin] with ε _
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with ν hν
      have ha := hσa_nn ν hν; have hs := hσs_pos ν hν
      have hd := (dimensionlessPlanckDerivT_pos (lt_of_le_of_lt (grid.lo_nonneg g) hν.1) hT).le
      rw [Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left ha hs (by linarith [mul_nonneg (sq_nonneg ε) ha])) hd
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with ν hν
      have h1 : Tendsto (fun ε : ℝ ↦ (σ_a ν / (ε ^ 2 * σ_a ν + σ_s ν)) *
          dimensionlessPlanckDerivT ν T) (𝓝[>] 0)
          (𝓝 ((σ_a ν / (0 ^ 2 * σ_a ν + σ_s ν)) * dimensionlessPlanckDerivT ν T)) :=
        ((tendsto_const_nhds.div (((hid.pow 2).mul tendsto_const_nhds).add tendsto_const_nhds)
          (by simpa using (hσs_pos ν hν).ne')).mul tendsto_const_nhds)
      simpa using h1
  have hden_lim : Tendsto (fun ε ↦ grid.groupInt g (fun ν ↦
      (1 / (ε ^ 2 * σ_a ν + σ_s ν)) * dimensionlessPlanckDerivT ν T)) (𝓝[>] 0)
      (𝓝 (grid.groupInt g (fun ν ↦ (1 / σ_s ν) * dimensionlessPlanckDerivT ν T))) := by
    simp_rw [FreqGrid.groupInt_def, intervalIntegral.integral_of_le hle]
    refine tendsto_integral_filter_of_dominated_convergence _ (Eventually.of_forall fun ε ↦
      (aestronglyMeasurable_const.div₀ ((hσa_meas.const_mul _).add hσs_meas)).mul hdB)
      ?_ hden_dom ?_
    · filter_upwards [self_mem_nhdsWithin] with ε _
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with ν hν
      have ha := hσa_nn ν hν; have hs := hσs_pos ν hν
      have hd := (dimensionlessPlanckDerivT_pos (lt_of_le_of_lt (grid.lo_nonneg g) hν.1) hT).le
      rw [Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left zero_le_one hs (by linarith [mul_nonneg (sq_nonneg ε) ha])) hd
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with ν hν
      have h1 : Tendsto (fun ε : ℝ ↦ (1 / (ε ^ 2 * σ_a ν + σ_s ν)) *
          dimensionlessPlanckDerivT ν T) (𝓝[>] 0)
          (𝓝 ((1 / (0 ^ 2 * σ_a ν + σ_s ν)) * dimensionlessPlanckDerivT ν T)) :=
        ((tendsto_const_nhds.div (((hid.pow 2).mul tendsto_const_nhds).add tendsto_const_nhds)
          (by simpa using (hσs_pos ν hν).ne')).mul tendsto_const_nhds)
      simpa using h1
  refine (hnum_lim.div hden_lim hden_pos.ne').congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  rw [rosselandAbsorb_def]
  have h1 : grid.groupInt g (fun ν ↦
      (σ_a ν / (ε * σ_a ν + (1 / ε) * σ_s ν)) * dimensionlessPlanckDerivT ν T) =
      ε * grid.groupInt g (fun ν ↦ (σ_a ν / (ε ^ 2 * σ_a ν + σ_s ν)) *
        dimensionlessPlanckDerivT ν T) := by
    rw [← grid.groupInt_const_mul]; exact grid.groupInt_congr g fun ν _ ↦ by field_simp [hε.ne']
  have h2 : grid.groupInt g (fun ν ↦
      (1 / (ε * σ_a ν + (1 / ε) * σ_s ν)) * dimensionlessPlanckDerivT ν T) =
      ε * grid.groupInt g (fun ν ↦ (1 / (ε ^ 2 * σ_a ν + σ_s ν)) *
        dimensionlessPlanckDerivT ν T) := by
    rw [← grid.groupInt_const_mul]; exact grid.groupInt_congr g fun ν _ ↦ by field_simp [hε.ne']
  rw [h1, h2, mul_div_mul_left _ _ hε.ne']; rfl

/-- Limiting inverse Rosseland scattering coefficient `1 / σ^r_{s,g}` in the FDDL regime
`L_a = ε`, `L_s = 1/ε` as `ε → 0⁺`. -/
theorem rosselandScatter_inv_fddl_tendsto {G : ℕ} (grid : FreqGrid G) (g : Fin G) {T : ℝ}
    (hT : 0 < T) {σ_a σ_s : ℝ → ℝ}
    (hσa_nn : ∀ ν ∈ Ioc (grid.lo g) (grid.hi g), 0 ≤ σ_a ν)
    (hσs_pos : ∀ ν ∈ Ioc (grid.lo g) (grid.hi g), 0 < σ_s ν)
    (hσa_meas : AEStronglyMeasurable σ_a (volume.restrict (Ioc (grid.lo g) (grid.hi g))))
    (hσs_meas : AEStronglyMeasurable σ_s (volume.restrict (Ioc (grid.lo g) (grid.hi g))))
    (h_den_int : IntervalIntegrable (fun ν ↦ (1 / σ_s ν) * dimensionlessPlanckDerivT ν T)
      volume (grid.lo g) (grid.hi g)) :
    Tendsto (fun ε ↦ (rosselandScatter grid g ε (1 / ε) σ_a σ_s T)⁻¹) (𝓝[>] 0)
      (𝓝 (grid.groupInt g (fun ν ↦ (1 / σ_s ν) * dimensionlessPlanckDerivT ν T) /
        grid.groupPlanckDerivT g T)) := by
  let S := Ioc (grid.lo g) (grid.hi g); let μ := volume.restrict S
  have hle := grid.lo_le_hi g
  have hP_int : Integrable (fun ν ↦ dimensionlessPlanckDerivT ν T) μ :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hle).mp
      (grid.intervalIntegrable_dimensionlessPlanckDerivT g hT)
  have hdB := hP_int.aestronglyMeasurable
  have hden_dom : Integrable (fun ν ↦ (1 / σ_s ν) * dimensionlessPlanckDerivT ν T) μ :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hle).mp h_den_int
  have hid : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hnum_lim : Tendsto (fun ε ↦ grid.groupInt g (fun ν ↦
      (σ_s ν / (ε ^ 2 * σ_a ν + σ_s ν)) * dimensionlessPlanckDerivT ν T)) (𝓝[>] 0)
      (𝓝 (grid.groupPlanckDerivT g T)) := by
    rw [FreqGrid.groupPlanckDerivT_def]
    simp_rw [FreqGrid.groupInt_def, intervalIntegral.integral_of_le hle]
    refine tendsto_integral_filter_of_dominated_convergence _ (Eventually.of_forall fun ε ↦
      (hσs_meas.div₀ (((hσa_meas.const_mul _).add hσs_meas))).mul hdB) ?_ hP_int ?_
    · filter_upwards [self_mem_nhdsWithin] with ε _
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with ν hν
      have ha := hσa_nn ν hν; have hs := hσs_pos ν hν
      have hd := (dimensionlessPlanckDerivT_pos (lt_of_le_of_lt (grid.lo_nonneg g) hν.1) hT).le
      rw [Real.norm_of_nonneg (by positivity)]
      calc (σ_s ν / (ε ^ 2 * σ_a ν + σ_s ν)) * dimensionlessPlanckDerivT ν T
          ≤ 1 * dimensionlessPlanckDerivT ν T := mul_le_mul_of_nonneg_right
            ((div_le_one (by linarith [mul_nonneg (sq_nonneg ε) ha])).mpr
              (by linarith [mul_nonneg (sq_nonneg ε) ha])) hd
        _ = dimensionlessPlanckDerivT ν T := one_mul _
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with ν hν
      have hs := (hσs_pos ν hν).ne'
      have h1 : Tendsto (fun ε : ℝ ↦ (σ_s ν / (ε ^ 2 * σ_a ν + σ_s ν)) *
          dimensionlessPlanckDerivT ν T) (𝓝[>] 0)
          (𝓝 ((σ_s ν / (0 ^ 2 * σ_a ν + σ_s ν)) * dimensionlessPlanckDerivT ν T)) :=
        ((tendsto_const_nhds.div (((hid.pow 2).mul tendsto_const_nhds).add tendsto_const_nhds)
          (by simpa using hs)).mul tendsto_const_nhds)
      simpa [div_self hs] using h1
  have hden_lim : Tendsto (fun ε ↦ grid.groupInt g (fun ν ↦
      (1 / (ε ^ 2 * σ_a ν + σ_s ν)) * dimensionlessPlanckDerivT ν T)) (𝓝[>] 0)
      (𝓝 (grid.groupInt g (fun ν ↦ (1 / σ_s ν) * dimensionlessPlanckDerivT ν T))) := by
    simp_rw [FreqGrid.groupInt_def, intervalIntegral.integral_of_le hle]
    refine tendsto_integral_filter_of_dominated_convergence _ (Eventually.of_forall fun ε ↦
      (aestronglyMeasurable_const.div₀ ((hσa_meas.const_mul _).add hσs_meas)).mul hdB)
      ?_ hden_dom ?_
    · filter_upwards [self_mem_nhdsWithin] with ε _
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with ν hν
      have ha := hσa_nn ν hν; have hs := hσs_pos ν hν
      have hd := (dimensionlessPlanckDerivT_pos (lt_of_le_of_lt (grid.lo_nonneg g) hν.1) hT).le
      rw [Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left zero_le_one hs (by linarith [mul_nonneg (sq_nonneg ε) ha])) hd
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with ν hν
      have h1 : Tendsto (fun ε : ℝ ↦ (1 / (ε ^ 2 * σ_a ν + σ_s ν)) *
          dimensionlessPlanckDerivT ν T) (𝓝[>] 0)
          (𝓝 ((1 / (0 ^ 2 * σ_a ν + σ_s ν)) * dimensionlessPlanckDerivT ν T)) :=
        ((tendsto_const_nhds.div (((hid.pow 2).mul tendsto_const_nhds).add tendsto_const_nhds)
          (by simpa using (hσs_pos ν hν).ne')).mul tendsto_const_nhds)
      simpa using h1
  refine (hden_lim.div hnum_lim (grid.groupPlanckDerivT_pos g hT).ne').congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  rw [rosselandScatter_def, inv_div]
  have h1 : grid.groupInt g (fun ν ↦
      (σ_s ν / (ε * σ_a ν + (1 / ε) * σ_s ν)) * dimensionlessPlanckDerivT ν T) =
      ε * grid.groupInt g (fun ν ↦ (σ_s ν / (ε ^ 2 * σ_a ν + σ_s ν)) *
        dimensionlessPlanckDerivT ν T) := by
    rw [← grid.groupInt_const_mul]; exact grid.groupInt_congr g fun ν _ ↦ by field_simp [hε.ne']
  have h2 : grid.groupInt g (fun ν ↦
      (1 / (ε * σ_a ν + (1 / ε) * σ_s ν)) * dimensionlessPlanckDerivT ν T) =
      ε * grid.groupInt g (fun ν ↦ (1 / (ε ^ 2 * σ_a ν + σ_s ν)) *
        dimensionlessPlanckDerivT ν T) := by
    rw [← grid.groupInt_const_mul]; exact grid.groupInt_congr g fun ν _ ↦ by field_simp [hε.ne']
  rw [h1, h2, mul_div_mul_left _ _ hε.ne']; rfl

/-! ### 2. Planck-weighted multi-group FDDL (Section 3.3) -/

/-- Planck-weighted multi-group FDDL system (Section 3.3, eqs. 3.25a–3.25b) at `(t, x)`.

Note: the source prints `+ ∇ · ((1 / (3 σ_{s,g})) ∇ ρ_g)` on the left-hand side of eq. (3.25a),
a sign typo relative to the FDDL diffusion equation eq. (3.23) (which has `- ∇ · (...)`) and
total energy conservation. This predicate uses the repaired `- ∇ · (...)` sign. -/
def SolvesPlanckFDDL {G : ℕ} (C_v : ℝ) (σ_a_e σ_a_a σ_s_g : Fin G → Space3 → ℝ → ℝ)
    (B_g : Fin G → ℝ → ℝ) (ρ_g : Fin G → ℝ → Space3 → ℝ) (T_r T : ℝ → Space3 → ℝ)
    (t : ℝ) (x : Space3) : Prop :=
  (∀ g : Fin G,
    deriv (fun s ↦ ρ_g g s x) t -
      pointwiseDiv (fun y ↦ (1 / (3 * σ_s_g g y (T_r t y))) •
        gradient (fun z ↦ ρ_g g t z) y) x =
    σ_a_e g x (T t x) * B_g g (T t x) - σ_a_a g x (T_r t x) * ρ_g g t x) ∧
  C_v * deriv (fun s ↦ T s x) t =
    4 * Real.pi * ∑ g : Fin G,
      (σ_a_a g x (T_r t x) * ρ_g g t x - σ_a_e g x (T t x) * B_g g (T t x))

/-- Unfolding equality for `SolvesPlanckFDDL`. -/
theorem solvesPlanckFDDL_def {G : ℕ} {C_v : ℝ} {σ_a_e σ_a_a σ_s_g : Fin G → Space3 → ℝ → ℝ}
    {B_g : Fin G → ℝ → ℝ} {ρ_g : Fin G → ℝ → Space3 → ℝ} {T_r T : ℝ → Space3 → ℝ}
    {t : ℝ} {x : Space3} :
    SolvesPlanckFDDL C_v σ_a_e σ_a_a σ_s_g B_g ρ_g T_r T t x =
      ((∀ g : Fin G,
        deriv (fun s ↦ ρ_g g s x) t -
          pointwiseDiv (fun y ↦ (1 / (3 * σ_s_g g y (T_r t y))) •
            gradient (fun z ↦ ρ_g g t z) y) x =
        σ_a_e g x (T t x) * B_g g (T t x) - σ_a_a g x (T_r t x) * ρ_g g t x) ∧
      C_v * deriv (fun s ↦ T s x) t =
        4 * Real.pi * ∑ g : Fin G,
          (σ_a_a g x (T_r t x) * ρ_g g t x - σ_a_e g x (T t x) * B_g g (T t x))) := by
  rw [SolvesPlanckFDDL]

/-- Unfolding equivalence for `SolvesPlanckFDDL`. -/
@[simp] theorem solvesPlanckFDDL_iff {G : ℕ} {C_v : ℝ}
    {σ_a_e σ_a_a σ_s_g : Fin G → Space3 → ℝ → ℝ} {B_g : Fin G → ℝ → ℝ}
    {ρ_g : Fin G → ℝ → Space3 → ℝ} {T_r T : ℝ → Space3 → ℝ} {t : ℝ} {x : Space3} :
    SolvesPlanckFDDL C_v σ_a_e σ_a_a σ_s_g B_g ρ_g T_r T t x ↔
      (∀ g : Fin G,
        deriv (fun s ↦ ρ_g g s x) t -
          pointwiseDiv (fun y ↦ (1 / (3 * σ_s_g g y (T_r t y))) •
            gradient (fun z ↦ ρ_g g t z) y) x =
        σ_a_e g x (T t x) * B_g g (T t x) - σ_a_a g x (T_r t x) * ρ_g g t x) ∧
      C_v * deriv (fun s ↦ T s x) t =
        4 * Real.pi * ∑ g : Fin G,
          (σ_a_a g x (T_r t x) * ρ_g g t x - σ_a_e g x (T t x) * B_g g (T t x)) :=
  Iff.rfl

/-- Total energy conservation for `SolvesPlanckFDDL`: summing `4π` times the group equations and
adding the material temperature equation cancels the absorption–emission exchange terms. -/
theorem planckFDDL_energy_conservation {G : ℕ} {C_v : ℝ}
    {σ_a_e σ_a_a σ_s_g : Fin G → Space3 → ℝ → ℝ} {B_g : Fin G → ℝ → ℝ}
    {ρ_g : Fin G → ℝ → Space3 → ℝ} {T_r T : ℝ → Space3 → ℝ} {t : ℝ} {x : Space3}
    (hsol : SolvesPlanckFDDL C_v σ_a_e σ_a_a σ_s_g B_g ρ_g T_r T t x) :
    4 * Real.pi * ∑ g : Fin G, deriv (fun s ↦ ρ_g g s x) t + C_v * deriv (fun s ↦ T s x) t =
      4 * Real.pi * ∑ g : Fin G, pointwiseDiv (fun y ↦
        (1 / (3 * σ_s_g g y (T_r t y))) • gradient (fun z ↦ ρ_g g t z) y) x := by
  obtain ⟨hgrp, hT⟩ := solvesPlanckFDDL_iff.mp hsol
  have hsum : ∑ g : Fin G, (deriv (fun s ↦ ρ_g g s x) t - pointwiseDiv (fun y ↦
      (1 / (3 * σ_s_g g y (T_r t y))) • gradient (fun z ↦ ρ_g g t z) y) x) =
      ∑ g : Fin G, (σ_a_e g x (T t x) * B_g g (T t x) -
        σ_a_a g x (T_r t x) * ρ_g g t x) :=
    Finset.sum_congr rfl fun g _ ↦ hgrp g
  rw [Finset.sum_sub_distrib] at hsum
  have hneg : ∑ g : Fin G, (σ_a_a g x (T_r t x) * ρ_g g t x -
      σ_a_e g x (T t x) * B_g g (T t x)) =
      -(∑ g : Fin G, (σ_a_e g x (T t x) * B_g g (T t x) -
        σ_a_a g x (T_r t x) * ρ_g g t x)) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun g _ ↦ by ring
  rw [hT, hneg, ← hsum]; ring

/-- Consistency of the Planck-weighted absorption opacities `σ^e_{a,g}` and `σ^a_{a,g}` (eq. 3.24)
when the unknown `ρ(ν)` is replaced by `B(ν, T_r)`. -/
theorem planckWeights_fddl_consistency {G : ℕ} (grid : FreqGrid G) (g : Fin G)
    (σ_a : ℝ → ℝ) (T T_r : ℝ) :
    grid.groupInt g (fun ν ↦ σ_a ν * dimensionlessPlanck ν T) /
        grid.groupInt g (fun ν ↦ dimensionlessPlanck ν T) =
      planckMeanAbsorb grid g σ_a T ∧
    grid.groupInt g (fun ν ↦ σ_a ν * dimensionlessPlanck ν T_r) /
        grid.groupInt g (fun ν ↦ dimensionlessPlanck ν T_r) =
      planckMeanAbsorb grid g σ_a T_r := by
  simp only [planckMeanAbsorb_def, FreqGrid.groupPlanck_def, and_self]

/-- Uniqueness of homogeneous radiative–material equilibrium for `SolvesPlanckFDDL` with
Planck-weighted absorption opacities `planckMeanAbsorb`: any steady, zero-divergence state with
positive temperatures and total energy closure `∑_g ρ_g = ∑_g B_g(T_r)` satisfies `T_r = T` and
`ρ_g = B_g(T)` for all `g`. -/
theorem planckFDDL_equilibrium_unique {G : ℕ} [NeZero G] (grid : FreqGrid G)
    {C_v : ℝ} {σ_a : Space3 → ℝ → ℝ → ℝ} {σ_s_g : Fin G → Space3 → ℝ → ℝ}
    {ρ_g : Fin G → ℝ → Space3 → ℝ} {T_r T : ℝ → Space3 → ℝ} {t : ℝ} {x : Space3}
    (hT : 0 < T t x) (hTr : 0 < T_r t x)
    (hσ_pos : ∀ g : Fin G, ∀ ν ∈ Ioo (grid.lo g) (grid.hi g), 0 < σ_a x ν (T t x))
    (hσ_int_T : ∀ g : Fin G, IntervalIntegrable
      (fun ν ↦ σ_a x ν (T t x) * dimensionlessPlanck ν (T t x)) volume (grid.lo g) (grid.hi g))
    (hσ_int_Tr : ∀ g : Fin G, IntervalIntegrable
      (fun ν ↦ σ_a x ν (T t x) * dimensionlessPlanck ν (T_r t x)) volume (grid.lo g) (grid.hi g))
    (hsol : SolvesPlanckFDDL C_v
      (fun g y τ ↦ planckMeanAbsorb grid g (fun ν ↦ σ_a y ν (T t y)) τ)
      (fun g y τ ↦ planckMeanAbsorb grid g (fun ν ↦ σ_a y ν (T t y)) τ)
      σ_s_g (fun g τ ↦ grid.groupPlanck g τ) ρ_g T_r T t x)
    (hdt_ρ : ∀ g : Fin G, deriv (fun s ↦ ρ_g g s x) t = 0)
    (hdiv_ρ : ∀ g : Fin G, pointwiseDiv (fun y ↦
      (1 / (3 * σ_s_g g y (T_r t y))) • gradient (fun z ↦ ρ_g g t z) y) x = 0)
    (hsum : ∑ g : Fin G, ρ_g g t x = ∑ g : Fin G, grid.groupPlanck g (T_r t x)) :
    T_r t x = T t x ∧ ∀ g : Fin G, ρ_g g t x = grid.groupPlanck g (T t x) := by
  have hbal : ∀ g : Fin G,
      planckMeanAbsorb grid g (fun ν ↦ σ_a x ν (T t x)) (T_r t x) * ρ_g g t x =
        planckMeanAbsorb grid g (fun ν ↦ σ_a x ν (T t x)) (T t x) *
          grid.groupPlanck g (T t x) := fun g ↦ by
    have hg := (solvesPlanckFDDL_iff.mp hsol).1 g
    rw [hdt_ρ g, hdiv_ρ g, sub_self] at hg
    linarith
  exact planckWeights_equilibrium_unique grid hT hTr hσ_pos hσ_int_T hσ_int_Tr hbal hsum

/-- Non-vacuity witness for `SolvesPlanckFDDL` on a two-group `FreqGrid 2`, with strictly positive
`C_v`, opacities, temperatures, and nonzero time derivative `∂_t T`. -/
theorem nonvacuity_solvesPlanckFDDL :
    ∃ (C_v : ℝ) (σ_a_e σ_a_a σ_s_g : Fin 2 → Space3 → ℝ → ℝ) (B_g : Fin 2 → ℝ → ℝ)
      (ρ_g : Fin 2 → ℝ → Space3 → ℝ) (T_r T : ℝ → Space3 → ℝ) (t : ℝ) (x : Space3),
      0 < C_v ∧
      (∀ g y τ, 0 < σ_a_e g y τ ∧ 0 < σ_a_a g y τ ∧ 0 < σ_s_g g y τ) ∧
      0 < T_r t x ∧ 0 < T t x ∧ deriv (fun s ↦ T s x) t ≠ 0 ∧
      SolvesPlanckFDDL C_v σ_a_e σ_a_a σ_s_g B_g ρ_g T_r T t x := by
  let grid : FreqGrid 2 :=
    { bounds := ![1, 2, 3]
      bounds_nonneg := by simp
      strictMono := Fin.strictMono_iff_lt_succ.mpr (fun i ↦ by fin_cases i <;> norm_num) }
  let B_g : Fin 2 → ℝ → ℝ := fun g τ ↦ grid.groupPlanck g τ
  let ρ_g : Fin 2 → ℝ → Space3 → ℝ := fun g t _ ↦ (2 - t) * B_g g 1
  let T : ℝ → Space3 → ℝ := fun t _ ↦ 1 + t
  let C_v : ℝ := 4 * Real.pi * ∑ g : Fin 2, B_g g 1
  have hCv_pos : 0 < C_v := mul_pos (by positivity)
    (Finset.sum_pos (fun g _ ↦ grid.groupPlanck_pos g one_pos) Finset.univ_nonempty)
  have hdtT : deriv (fun s : ℝ ↦ T s 0) 0 = 1 :=
    ((hasDerivAt_id (0 : ℝ)).const_add 1).deriv
  refine ⟨C_v, fun _ _ _ ↦ 1, fun _ _ _ ↦ 1, fun _ _ _ ↦ 1, B_g, ρ_g, T, T, 0, 0,
    hCv_pos, fun _ _ _ ↦ ⟨one_pos, one_pos, one_pos⟩, by norm_num [T], by norm_num [T],
    by rw [hdtT]; exact one_ne_zero, ?_⟩
  rw [solvesPlanckFDDL_iff]; constructor
  · intro g
    have hdt : deriv (fun s : ℝ ↦ ρ_g g s 0) 0 = -B_g g 1 := by simp [ρ_g]
    have hdiv : pointwiseDiv (fun y : Space3 ↦
        (1 / (3 * (1 : ℝ))) • gradient (fun z ↦ ρ_g g 0 z) y) 0 = 0 := by
      have hz : (fun y : Space3 ↦ (1 / (3 * (1 : ℝ))) •
          gradient (fun z ↦ ρ_g g 0 z) y) = fun _ ↦ 0 := funext fun _ ↦ by
        simp [ρ_g]
      rw [hz, pointwiseDiv_eq_sum (differentiableAt_const (0 : Space3))]
      simp
    rw [hdt, hdiv]
    simp only [ρ_g, T, sub_zero, add_zero, one_mul]
    ring
  · simp only [ρ_g, T, sub_zero, add_zero, hdtT, mul_one, one_mul]
    have hsum : ∑ g : Fin 2, (2 * B_g g 1 - B_g g 1) = ∑ g : Fin 2, B_g g 1 :=
      Finset.sum_congr rfl fun g _ ↦ by ring
    rw [hsum]

end Papers.arxiv_2211_16695

end
