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

public import Papers.arxiv_2211_16695.DecomposedMultiGroup
public import Papers.arxiv_2211_16695.Errata

import PaperLib.Analysis.ParabolicCauchyRegularity.DivergenceSystem
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.Gradient

/-!
# Decomposed Multi-Group Gray Diffusion Limit (`arXiv:2211.16695v1`, Sec. 4.2.1)

Formalizes Section 4.2.1 of Zhang, Song, Shi, and Tang (`arXiv:2211.16695v1`), the gray radiation
diffusion regime (`L_a = L_s = 1/ε`, eqs. 4.8–4.17):
- Exact scaled system (`decomposed_gray_system_eq`) and finite-`ε` zeroth-moment Chapman–Enskog
  leading-order balance (`decomposed_gray_leading_order_id`, `decomposed_gray_leading_orders`);
- Sharp valid closures for `ρ_g → B_g` (`decomposed_gray_rho_tendsto_equalWeights` for equal
  weights `ω₁ = ω₂` and `decomposed_gray_planckWeights_unique` for Planck weights via
  `planckWeights_equilibrium_unique`);
- Exact gray-regime energy balance (`decomposed_gray_energy_balance`), second-moment vanishing
  `K_{Q_g} → 0` (`decomposed_gray_KQ_id`, `decomposed_gray_KQ_tendsto`), and first-moment flux
  identity and limit (`decomposed_gray_first_moment_eq`, `decomposed_gray_flux_tendsto`);
- Gray diffusion limit eq. (4.17) and the unnumbered `1/\widehat σ_R` display
  (`decomposed_gray_limit`), plus opacity consistency with `contMeanOpacityInv`
  (`decomposed_gray_opacity_consistent`).

Section 4.2.2 (the frequency-dependent diffusion regime, eqs. 4.18–4.24) is formalized in
`Papers.arxiv_2211_16695.DecomposedMultiGroupFDDL`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2211_16695

open MeasureTheory Set Filter KineticTransport TauCeti.PDE
open scoped InnerProductSpace Topology

/-! ### Helper lemmas for angular moments and opacity scaling -/

private lemma integrable_angQ_of_cont {f : Sphere3 → ℝ} (hf : Continuous f) :
    Integrable (angQ f) (sphereMeasure 3) := by
  rw [show angQ f = fun Ω ↦ f Ω - angRho f - ⟪Ω.1, angR f⟫_ℝ from funext (angQ_eq f)]
  exact ((integrable_of_continuous_sphere3 hf).sub (integrable_const _)).sub
    (integrable_sphere_inner _)

private lemma gray_totalOpacity_mul_eq {G : ℕ} (grid : FreqGrid G) (g : Fin G)
    {ε T : ℝ} (hε : 0 < ε) (σ_a σ_s : ℝ → ℝ) :
    (1 / ε + 1 / ε) * decomposedTotalOpacity grid g (1 / ε) (1 / ε) σ_a σ_s T =
      1 / (grid.groupInt g (fun ν ↦ (ε / (σ_a ν + σ_s ν)) *
        dimensionlessPlanckDerivT ν T) / grid.groupPlanckDerivT g T) := by
  have h2ε : (1 / ε + 1 / ε : ℝ) ≠ 0 := by positivity
  rw [decomposedTotalOpacity_def, mul_div_assoc', mul_inv_cancel₀ h2ε]
  congr 2
  refine grid.groupInt_congr g fun ν _ ↦ ?_
  have hε0 : ε ≠ 0 := hε.ne'
  by_cases hσ : σ_a ν + σ_s ν = 0
  · have h0 : (1 / ε) * σ_a ν + (1 / ε) * σ_s ν = 0 := by rw [← mul_add, hσ, mul_zero]
    rw [hσ, h0, div_zero, div_zero]
  · field_simp [hε0, hσ]

private lemma gray_diffCoeff_eq {G : ℕ} (grid : FreqGrid G) (g : Fin G)
    (ε T : ℝ) (σ_a σ_s : ℝ → ℝ) :
    grid.groupInt g (fun ν ↦ (ε / (σ_a ν + σ_s ν)) * dimensionlessPlanckDerivT ν T) /
        grid.groupPlanckDerivT g T =
      ε * (grid.groupInt g (fun ν ↦ (1 / (σ_a ν + σ_s ν)) * dimensionlessPlanckDerivT ν T) /
        grid.groupPlanckDerivT g T) := by
  have hcongr : grid.groupInt g (fun ν ↦ (ε / (σ_a ν + σ_s ν)) *
        dimensionlessPlanckDerivT ν T) =
      ε * grid.groupInt g (fun ν ↦ (1 / (σ_a ν + σ_s ν)) *
        dimensionlessPlanckDerivT ν T) := by
    rw [← grid.groupInt_const_mul]
    exact grid.groupInt_congr g fun ν _ ↦ by ring
  rw [hcongr, mul_div_assoc]

private lemma angAvgVec_add {v₁ v₂ : Sphere3 → Space3}
    (h₁ : Integrable v₁ (sphereMeasure 3)) (h₂ : Integrable v₂ (sphereMeasure 3)) :
    angAvgVec (fun Ω ↦ v₁ Ω + v₂ Ω) = angAvgVec v₁ + angAvgVec v₂ := by
  rw [angAvgVec_def, angAvgVec_def, angAvgVec_def, integral_add h₁ h₂, smul_add]

private lemma angAvgVec_sub {v₁ v₂ : Sphere3 → Space3}
    (h₁ : Integrable v₁ (sphereMeasure 3)) (h₂ : Integrable v₂ (sphereMeasure 3)) :
    angAvgVec (fun Ω ↦ v₁ Ω - v₂ Ω) = angAvgVec v₁ - angAvgVec v₂ := by
  rw [angAvgVec_def, angAvgVec_def, angAvgVec_def, integral_sub h₁ h₂, smul_sub]

private lemma angAvgVec_const_smul (c : ℝ) (v : Sphere3 → Space3) :
    angAvgVec (fun Ω ↦ c • v Ω) = c • angAvgVec v := by
  rw [angAvgVec_def, angAvgVec_def, integral_smul, smul_comm]

private lemma norm_angAvg_le {f : Sphere3 → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ Ω : Sphere3, ‖f Ω‖ ≤ M) : ‖angAvg f‖ ≤ M := by
  by_cases hint : Integrable f (sphereMeasure 3)
  · rw [angAvg_def, norm_mul, Real.norm_of_nonneg (by positivity)]
    calc (4 * Real.pi)⁻¹ * ‖∫ Ω, f Ω ∂sphereMeasure 3‖
        ≤ (4 * Real.pi)⁻¹ * ∫ Ω, ‖f Ω‖ ∂sphereMeasure 3 :=
          mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)
      _ ≤ (4 * Real.pi)⁻¹ * ∫ _ : Sphere3, M ∂sphereMeasure 3 :=
          mul_le_mul_of_nonneg_left
            (integral_mono_ae hint.norm (integrable_const M) (ae_of_all _ hf)) (by positivity)
      _ = M := by
          rw [integral_const, smul_eq_mul, ← sphereArea_def, sphereArea_three]
          have hpi : 4 * Real.pi ≠ 0 := by positivity
          field_simp [hpi]
  · rw [angAvg_def, integral_undef hint, mul_zero, norm_zero]; exact hM

private lemma angAvg_triple_coord_inner_eq_zero (i j : Fin 3) (w : Space3) :
    angAvg (fun Ω : Sphere3 ↦ (Ω.1.ofLp i * Ω.1.ofLp j) * ⟪Ω.1, w⟫_ℝ) = 0 := by
  simpa [EuclideanSpace.inner_single_right] using angAvg_triple_inner_eq_zero
    (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) w

private lemma tendsto_divSecondMoment_zero_of_unif {I_g_ε : ℝ → Space3 → Sphere3 → ℝ}
    {y₀ : Space3} {r : ℝ} (hr : 0 < r)
    (hKQ_lim : ∀ i j : Fin 3, ∀ y ∈ Metric.ball y₀ r,
      Tendsto (fun ε ↦ angSecondMoment (angQ (I_g_ε ε y)) i j) (𝓝[>] 0) (𝓝 0))
    (hKQ_unif : ∀ i j : Fin 3, ∃ K' : Space3 → Space3 →L[ℝ] ℝ,
      (∀ᶠ p : ℝ × Space3 in (𝓝[>] 0) ×ˢ 𝓝 y₀, HasFDerivAt
        (fun y ↦ angSecondMoment (angQ (I_g_ε p.1 y)) i j)
        (fderiv ℝ (fun y ↦ angSecondMoment (angQ (I_g_ε p.1 y)) i j) p.2) p.2) ∧
      TendstoUniformlyOnFilter
        (fun ε y ↦ fderiv ℝ (fun z ↦ angSecondMoment (angQ (I_g_ε ε z)) i j) y)
        K' (𝓝[>] 0) (𝓝 y₀)) :
    Tendsto (fun ε ↦ divSecondMoment (fun y ↦ angQ (I_g_ε ε y)) y₀) (𝓝[>] 0) (𝓝 0) := by
  have hpi : Tendsto
      (fun ε ↦ fun i : Fin 3 ↦ (divSecondMoment (fun y ↦ angQ (I_g_ε ε y)) y₀).ofLp i)
      (𝓝[>] 0) (𝓝 (fun _ : Fin 3 ↦ (0 : ℝ))) := by
    refine tendsto_pi_nhds.mpr fun i ↦ ?_
    simp_rw [divSecondMoment_ofLp]
    have h0 : (0 : ℝ) = ∑ _j : Fin 3, (0 : ℝ) := by simp
    rw [h0]
    refine tendsto_finsetSum Finset.univ fun j _ ↦ ?_
    obtain ⟨K', hF_ev, hUnif⟩ := hKQ_unif i j
    have hlim := (hasFDerivAt_and_tendsto_fderiv_of_tendstoUniformlyOnFilter
      (g := fun _ : Space3 ↦ (0 : ℝ)) hUnif hF_ev
      (Filter.Eventually.mono (Metric.ball_mem_nhds y₀ hr) fun y hy ↦ hKQ_lim i j y hy)).2
    have hev := (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))
      ).continuous.continuousAt.tendsto.comp hlim
    simpa [Function.comp_def] using hev
  have hcomp := (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.continuousAt.tendsto.comp hpi
  have hzero : (EuclideanSpace.equiv (Fin 3) ℝ).symm (fun _ : Fin 3 ↦ (0 : ℝ)) = 0 := by
    ext i; rfl
  rw [hzero] at hcomp
  refine hcomp.congr fun ε ↦ ?_
  ext i; rfl

/-! ### Section 4.2.1 — Gray radiation diffusion regime (`L_a = L_s = 1/ε`, eqs. 4.8–4.17) -/

/-- Exact scaled decomposed multi-group system in the gray diffusion regime
`L_a = L_s = 1/ε`, `C = 1/ε`, `P_0 = 1` (eqs. 4.8a–b, `main.tex` L1072–1080). -/
theorem decomposed_gray_system_eq {G : ℕ} (grid : FreqGrid G)
    {ε C_v : ℝ} (hε : 0 < ε)
    {σ_a1 σ_a2 σ_a_g σ_s_g : Fin G → Space3 → ℝ → ℝ}
    {σ_a σ_s : Space3 → ℝ → ℝ → ℝ} {B_g : Fin G → ℝ → ℝ}
    {I_g : Fin G → ℝ → Space3 → Sphere3 → ℝ} {T : ℝ → Space3 → ℝ}
    {t : ℝ} {x : Space3} :
    SolvesDecomposedMultiGroup (1 / ε) 1 C_v (1 / ε) (1 / ε) σ_a1 σ_a2 σ_a_g σ_s_g
      (fun g y τ ↦ decomposedTotalOpacity grid g (1 / ε) (1 / ε)
        (fun ν ↦ σ_a y ν τ) (fun ν ↦ σ_s y ν τ) τ) B_g I_g T t x ↔
      (∀ (g : Fin G) (Ω : Sphere3),
        ε * deriv (fun s ↦ I_g g s x Ω) t + ⟪Ω.1, gradient (fun y ↦ I_g g t y Ω) x⟫_ℝ =
        (1 / ε) * (σ_a2 g x (T t x) * B_g g (T t x) -
            σ_a1 g x (T t x) * angRho (I_g g t x)) -
          ⟪Ω.1, angR (I_g g t x)⟫_ℝ /
            (grid.groupInt g (fun ν ↦ (ε / (σ_a x ν (T t x) + σ_s x ν (T t x))) *
              dimensionlessPlanckDerivT ν (T t x)) / grid.groupPlanckDerivT g (T t x)) -
          ((σ_a_g g x (T t x) + σ_s_g g x (T t x)) / ε) * angQ (I_g g t x) Ω) ∧
      ε * C_v * deriv (fun s ↦ T s x) t =
        4 * Real.pi * ∑ g : Fin G,
          (1 / ε) * (σ_a1 g x (T t x) * angRho (I_g g t x) -
            σ_a2 g x (T t x) * B_g g (T t x)) := by
  rw [solvesDecomposedMultiGroup_iff]
  have hε0 : ε ≠ 0 := hε.ne'
  refine and_congr (forall₂_congr fun g Ω ↦ ?_) ?_
  · rw [one_div_one_div, gray_totalOpacity_mul_eq grid g hε]
    constructor <;> intro h <;> linarith [show (1 / ε) * σ_a2 g x (T t x) * B_g g (T t x) -
        (1 / ε) * σ_a1 g x (T t x) * angRho (I_g g t x) -
        1 / (grid.groupInt g (fun ν ↦ (ε / (σ_a x ν (T t x) + σ_s x ν (T t x))) *
          dimensionlessPlanckDerivT ν (T t x)) / grid.groupPlanckDerivT g (T t x)) *
          ⟪Ω.1, angR (I_g g t x)⟫_ℝ -
        ((1 / ε) * σ_a_g g x (T t x) + (1 / ε) * σ_s_g g x (T t x)) * angQ (I_g g t x) Ω =
      (1 / ε) * (σ_a2 g x (T t x) * B_g g (T t x) - σ_a1 g x (T t x) * angRho (I_g g t x)) -
        ⟪Ω.1, angR (I_g g t x)⟫_ℝ /
          (grid.groupInt g (fun ν ↦ (ε / (σ_a x ν (T t x) + σ_s x ν (T t x))) *
            dimensionlessPlanckDerivT ν (T t x)) / grid.groupPlanckDerivT g (T t x)) -
        ((σ_a_g g x (T t x) + σ_s_g g x (T t x)) / ε) * angQ (I_g g t x) Ω by ring]
  · constructor <;> intro h
    · calc ε * C_v * deriv (fun s ↦ T s x) t
          = ε * (C_v * deriv (fun s ↦ T s x) t) := by ring
        _ = ε * (4 * Real.pi * (1 / ε) * 1 * ∑ g : Fin G,
              (1 / ε) * (σ_a1 g x (T t x) * angRho (I_g g t x) -
                σ_a2 g x (T t x) * B_g g (T t x))) := by rw [h]
        _ = _ := by field_simp [hε0]
    · calc C_v * deriv (fun s ↦ T s x) t
          = (1 / ε) * (ε * C_v * deriv (fun s ↦ T s x) t) := by field_simp [hε0]
        _ = (1 / ε) * (4 * Real.pi * ∑ g : Fin G,
              (1 / ε) * (σ_a1 g x (T t x) * angRho (I_g g t x) -
                σ_a2 g x (T t x) * B_g g (T t x))) := by rw [h]
        _ = _ := by ring

/-- Exact finite-`ε` zeroth-moment identity in the gray diffusion regime (eqs. 4.9–4.10):
`σ_{a,g}^2 B_g - σ_{a,g}^1 ρ_g = ε (ε ∂_t ρ_g + ∇ · ((1/3) R_g))`. -/
theorem decomposed_gray_leading_order_id {G : ℕ}
    {ε C_v : ℝ} (hε : ε ≠ 0)
    {σ_a1 σ_a2 σ_a_g σ_s_g σ_t : Fin G → Space3 → ℝ → ℝ} {B_g : Fin G → ℝ → ℝ}
    {I_g : Fin G → ℝ → Space3 → Sphere3 → ℝ} {T : ℝ → Space3 → ℝ}
    {t : ℝ} {x : Space3}
    (hsol : SolvesDecomposedMultiGroup (1 / ε) 1 C_v (1 / ε) (1 / ε)
      σ_a1 σ_a2 σ_a_g σ_s_g σ_t B_g I_g T t x)
    (g : Fin G)
    (ht : SphereTimeReg (fun s Ω ↦ I_g g s x Ω) t)
    (hx : SphereSpaceReg (fun y Ω ↦ I_g g t y Ω) x) :
    σ_a2 g x (T t x) * B_g g (T t x) - σ_a1 g x (T t x) * angRho (I_g g t x) =
      ε * (ε * deriv (fun s ↦ angRho (I_g g s x)) t +
        pointwiseDiv (fun y ↦ (1 / 3 : ℝ) • angR (I_g g t y)) x) := by
  have hteq := (solvesDecomposedMultiGroup_iff.mp hsol).1 g
  have hdt_int : Integrable (fun Ω : Sphere3 ↦ deriv (fun s ↦ I_g g s x Ω) t)
      (sphereMeasure 3) := by
    obtain ⟨δ, hδ, _, _, hdcont⟩ := sphereTimeReg_iff _ _ |>.mp ht
    exact integrable_of_continuous_sphere3 (hdcont.comp_continuous
      (continuous_const.prodMk continuous_id) fun _ ↦ ⟨Metric.mem_ball_self hδ, trivial⟩)
  have hcont_x : Continuous (I_g g t x) := by
    obtain ⟨r, hr, hcont, _, _⟩ := sphereSpaceReg_iff _ _ |>.mp hx
    exact hcont x (Metric.mem_ball_self hr)
  have hgrad_int : Integrable (fun Ω : Sphere3 ↦ ⟪Ω.1, gradient (fun y ↦ I_g g t y Ω) x⟫_ℝ)
      (sphereMeasure 3) := integrable_inner_gradient_of_reg hx
  have hQ_int : Integrable (angQ (I_g g t x)) (sphereMeasure 3) := integrable_angQ_of_cont hcont_x
  have hLHS : angAvg (fun Ω ↦ ε * deriv (fun s ↦ I_g g s x Ω) t +
        ⟪Ω.1, gradient (fun y ↦ I_g g t y Ω) x⟫_ℝ) =
      ε * deriv (fun s ↦ angRho (I_g g s x)) t +
        pointwiseDiv (fun y ↦ (1 / 3 : ℝ) • angR (I_g g t y)) x := by
    rw [angAvg_add (hdt_int.const_mul ε) hgrad_int, angAvg_const_mul,
      pointwiseDiv_third_angR hx]
    congr 2
    simp_rw [angRho_def]
    exact (hasDerivAt_angAvg ht).deriv.symm
  let c₀ := (1 / ε) * σ_a2 g x (T t x) * B_g g (T t x) -
    (1 / ε) * σ_a1 g x (T t x) * angRho (I_g g t x)
  have hR_int : Integrable (fun Ω : Sphere3 ↦
      (1 / ε + 1 / ε) * σ_t g x (T t x) * ⟪Ω.1, angR (I_g g t x)⟫_ℝ) (sphereMeasure 3) :=
    (integrable_sphere_inner _).const_mul _
  have hQ_int' : Integrable (fun Ω : Sphere3 ↦
      ((1 / ε) * σ_a_g g x (T t x) + (1 / ε) * σ_s_g g x (T t x)) * angQ (I_g g t x) Ω)
      (sphereMeasure 3) := hQ_int.const_mul _
  have hRHS : angAvg (fun Ω ↦
        (c₀ - (1 / ε + 1 / ε) * σ_t g x (T t x) * ⟪Ω.1, angR (I_g g t x)⟫_ℝ) -
        ((1 / ε) * σ_a_g g x (T t x) + (1 / ε) * σ_s_g g x (T t x)) * angQ (I_g g t x) Ω) =
      (1 / ε) * (σ_a2 g x (T t x) * B_g g (T t x) - σ_a1 g x (T t x) * angRho (I_g g t x)) := by
    rw [angAvg_sub (f := fun Ω ↦ c₀ - (1 / ε + 1 / ε) * σ_t g x (T t x) *
          ⟪Ω.1, angR (I_g g t x)⟫_ℝ) ((integrable_const c₀).sub hR_int) hQ_int',
      angAvg_sub (integrable_const c₀) hR_int, angAvg_const,
      angAvg_const_mul, angAvg_inner, mul_zero, sub_zero,
      angAvg_const_mul, angAvg_angQ_eq_zero (integrable_of_continuous_sphere3 hcont_x),
      mul_zero, sub_zero]
    dsimp only [c₀]; ring
  have heq : (fun Ω : Sphere3 ↦ ε * deriv (fun s ↦ I_g g s x Ω) t +
        ⟪Ω.1, gradient (fun y ↦ I_g g t y Ω) x⟫_ℝ) =
      fun Ω ↦ (c₀ - (1 / ε + 1 / ε) * σ_t g x (T t x) * ⟪Ω.1, angR (I_g g t x)⟫_ℝ) -
        ((1 / ε) * σ_a_g g x (T t x) + (1 / ε) * σ_s_g g x (T t x)) * angQ (I_g g t x) Ω :=
    funext fun Ω ↦ by dsimp only [c₀]; simpa [one_div_one_div] using hteq Ω
  have hav : ε * deriv (fun s ↦ angRho (I_g g s x)) t +
        pointwiseDiv (fun y ↦ (1 / 3 : ℝ) • angR (I_g g t y)) x =
      (1 / ε) * (σ_a2 g x (T t x) * B_g g (T t x) - σ_a1 g x (T t x) * angRho (I_g g t x)) := by
    rw [← hLHS, heq, hRHS]
  calc σ_a2 g x (T t x) * B_g g (T t x) - σ_a1 g x (T t x) * angRho (I_g g t x)
      = ε * ((1 / ε) * (σ_a2 g x (T t x) * B_g g (T t x) -
          σ_a1 g x (T t x) * angRho (I_g g t x))) := by field_simp [hε]
    _ = _ := by rw [← hav]

/-- Leading-order balance (eq. 4.10, `main.tex` L1086–1089):
as `ε → 0⁺`, `σ^1_{a,g} ρ_g - σ^2_{a,g} B_g → 0`. -/
theorem decomposed_gray_leading_orders {G : ℕ} {C_v : ℝ}
    {σ_a1_ε σ_a2_ε σ_a_g_ε σ_s_g_ε σ_t_ε : ℝ → Fin G → Space3 → ℝ → ℝ}
    {B_g : Fin G → ℝ → ℝ} {I_g_ε : ℝ → Fin G → ℝ → Space3 → Sphere3 → ℝ}
    {T_ε : ℝ → ℝ → Space3 → ℝ} {t : ℝ} {x : Space3} (g : Fin G)
    (hsol : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      SolvesDecomposedMultiGroup (1 / ε) 1 C_v (1 / ε) (1 / ε)
        (σ_a1_ε ε) (σ_a2_ε ε) (σ_a_g_ε ε) (σ_s_g_ε ε) (σ_t_ε ε) B_g (I_g_ε ε) (T_ε ε) t x)
    (hreg : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      SphereTimeReg (fun s Ω ↦ I_g_ε ε g s x Ω) t ∧
      SphereSpaceReg (fun y Ω ↦ I_g_ε ε g t y Ω) x)
    (hdt_bdd : ∃ M₁ : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ‖deriv (fun s ↦ angRho (I_g_ε ε g s x)) t‖ ≤ M₁)
    (hdiv_bdd : ∃ M₂ : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ‖pointwiseDiv (fun y ↦ (1 / 3 : ℝ) • angR (I_g_ε ε g t y)) x‖ ≤ M₂) :
    Tendsto (fun ε ↦ σ_a1_ε ε g x (T_ε ε t x) * angRho (I_g_ε ε g t x) -
        σ_a2_ε ε g x (T_ε ε t x) * B_g g (T_ε ε t x))
      (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨M₁, hM₁⟩ := hdt_bdd
  obtain ⟨M₂, hM₂⟩ := hdiv_bdd
  have hε0 : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 0) :=
    continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds
  have hbound : Tendsto (fun ε : ℝ ↦ ε * (ε * max M₁ 0 + max M₂ 0)) (𝓝[>] 0) (𝓝 0) := by
    simpa using hε0.mul ((hε0.mul tendsto_const_nhds).add tendsto_const_nhds)
  refine squeeze_zero_norm' ?_ hbound
  filter_upwards [self_mem_nhdsWithin, hsol, hreg, hM₁, hM₂]
    with ε (hε : 0 < ε) hε_sol hε_reg h1 h2
  have hid := decomposed_gray_leading_order_id hε.ne' hε_sol g hε_reg.1 hε_reg.2
  have hneg : σ_a1_ε ε g x (T_ε ε t x) * angRho (I_g_ε ε g t x) -
      σ_a2_ε ε g x (T_ε ε t x) * B_g g (T_ε ε t x) =
      -(ε * (ε * deriv (fun s ↦ angRho (I_g_ε ε g s x)) t +
        pointwiseDiv (fun y ↦ (1 / 3 : ℝ) • angR (I_g_ε ε g t y)) x)) := by linarith
  rw [hneg, norm_neg, norm_mul, Real.norm_of_nonneg hε.le]
  refine mul_le_mul_of_nonneg_left ?_ hε.le
  calc ‖ε * deriv (fun s ↦ angRho (I_g_ε ε g s x)) t +
          pointwiseDiv (fun y ↦ (1 / 3 : ℝ) • angR (I_g_ε ε g t y)) x‖
      ≤ ‖ε * deriv (fun s ↦ angRho (I_g_ε ε g s x)) t‖ +
          ‖pointwiseDiv (fun y ↦ (1 / 3 : ℝ) • angR (I_g_ε ε g t y)) x‖ := norm_add_le _ _
    _ = ε * ‖deriv (fun s ↦ angRho (I_g_ε ε g s x)) t‖ +
          ‖pointwiseDiv (fun y ↦ (1 / 3 : ℝ) • angR (I_g_ε ε g t y)) x‖ := by
        rw [norm_mul, Real.norm_of_nonneg hε.le]
    _ ≤ ε * max M₁ 0 + max M₂ 0 :=
        add_le_add (mul_le_mul_of_nonneg_left (h1.trans (le_max_left _ _)) hε.le)
          (h2.trans (le_max_left _ _))

/-- Sharp closure 1 for eq. (4.12) (`main.tex` L1095–1097): when `σ^1_{a,g} = σ^2_{a,g}`
(e.g., equal weights `ω₁ = ω₂`) with nonzero limit `σa0 ≠ 0`, `ρ_g - B_g → 0` as `ε → 0⁺`. -/
theorem decomposed_gray_rho_tendsto_equalWeights {G : ℕ} {C_v : ℝ}
    {σ_a1_ε σ_a2_ε σ_a_g_ε σ_s_g_ε σ_t_ε : ℝ → Fin G → Space3 → ℝ → ℝ}
    {B_g : Fin G → ℝ → ℝ} {I_g_ε : ℝ → Fin G → ℝ → Space3 → Sphere3 → ℝ}
    {T_ε : ℝ → ℝ → Space3 → ℝ} {t : ℝ} {x : Space3} (g : Fin G) {σa0 : ℝ} (hσa0 : σa0 ≠ 0)
    (heq_w : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      σ_a1_ε ε g x (T_ε ε t x) = σ_a2_ε ε g x (T_ε ε t x))
    (hσ_lim : Tendsto (fun ε ↦ σ_a1_ε ε g x (T_ε ε t x)) (𝓝[>] 0) (𝓝 σa0))
    (hsol : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      SolvesDecomposedMultiGroup (1 / ε) 1 C_v (1 / ε) (1 / ε)
        (σ_a1_ε ε) (σ_a2_ε ε) (σ_a_g_ε ε) (σ_s_g_ε ε) (σ_t_ε ε) B_g (I_g_ε ε) (T_ε ε) t x)
    (hreg : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      SphereTimeReg (fun s Ω ↦ I_g_ε ε g s x Ω) t ∧
      SphereSpaceReg (fun y Ω ↦ I_g_ε ε g t y Ω) x)
    (hdt_bdd : ∃ M₁ : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ‖deriv (fun s ↦ angRho (I_g_ε ε g s x)) t‖ ≤ M₁)
    (hdiv_bdd : ∃ M₂ : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ‖pointwiseDiv (fun y ↦ (1 / 3 : ℝ) • angR (I_g_ε ε g t y)) x‖ ≤ M₂) :
    Tendsto (fun ε ↦ angRho (I_g_ε ε g t x) - B_g g (T_ε ε t x)) (𝓝[>] 0) (𝓝 0) := by
  have hbal := decomposed_gray_leading_orders g hsol hreg hdt_bdd hdiv_bdd
  have hdiv : Tendsto (fun ε ↦
      (σ_a1_ε ε g x (T_ε ε t x) * angRho (I_g_ε ε g t x) -
        σ_a2_ε ε g x (T_ε ε t x) * B_g g (T_ε ε t x)) /
      σ_a1_ε ε g x (T_ε ε t x)) (𝓝[>] 0) (𝓝 (0 / σa0)) :=
    hbal.div hσ_lim hσa0
  rw [zero_div] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [heq_w, hσ_lim.eventually_ne hσa0] with ε hw hne
  rw [hw, ← mul_sub, mul_div_cancel_left₀ _ (hw ▸ hne)]

/-- Sharp closure 2 for eq. (4.12) (`main.tex` L1095–1097): under Planck weights with radiation
temperature `T_r` matching total energy `∑_g ρ0_g = ∑_g B_g(T_r)`, global uniqueness forces
`T_r = T0` and `ρ0_g = B_g(T0)` for every group `g`. -/
theorem decomposed_gray_planckWeights_unique {G : ℕ} [NeZero G] (grid : FreqGrid G)
    {σ_a : ℝ → ℝ} {T0 T_r : ℝ} {ρ0 : Fin G → ℝ} (hT0 : 0 < T0) (hTr : 0 < T_r)
    (hσ_pos : ∀ g : Fin G, ∀ ν ∈ Ioo (grid.lo g) (grid.hi g), 0 < σ_a ν)
    (hσ_int_T0 : ∀ g : Fin G, IntervalIntegrable
      (fun ν ↦ σ_a ν * dimensionlessPlanck ν T0) volume (grid.lo g) (grid.hi g))
    (hσ_int_Tr : ∀ g : Fin G, IntervalIntegrable
      (fun ν ↦ σ_a ν * dimensionlessPlanck ν T_r) volume (grid.lo g) (grid.hi g))
    (hbal : ∀ g : Fin G,
      planckMeanAbsorb grid g σ_a T_r * ρ0 g =
        planckMeanAbsorb grid g σ_a T0 * grid.groupPlanck g T0)
    (hsum : ∑ g : Fin G, ρ0 g = ∑ g : Fin G, grid.groupPlanck g T_r) :
    T_r = T0 ∧ ∀ g : Fin G, ρ0 g = grid.groupPlanck g T0 :=
  planckWeights_equilibrium_unique grid hT0 hTr hσ_pos hσ_int_T0 hσ_int_Tr hbal hsum

/-- Exact gray-regime energy balance (eq. 4.13, `main.tex` L1098–1100):
`4π ∂_t (∑_g ρ_g) + (4π / (3ε)) ∑_g ∇ · R_g + C_v ∂_t T = 0`. -/
theorem decomposed_gray_energy_balance {G : ℕ}
    {ε C_v : ℝ} (hε : ε ≠ 0)
    {σ_a1 σ_a2 σ_a_g σ_s_g σ_t : Fin G → Space3 → ℝ → ℝ} {B_g : Fin G → ℝ → ℝ}
    {I_g : Fin G → ℝ → Space3 → Sphere3 → ℝ} {T : ℝ → Space3 → ℝ}
    {t : ℝ} {x : Space3}
    (hsol : SolvesDecomposedMultiGroup (1 / ε) 1 C_v (1 / ε) (1 / ε)
      σ_a1 σ_a2 σ_a_g σ_s_g σ_t B_g I_g T t x)
    (ht : ∀ g : Fin G, SphereTimeReg (fun s Ω ↦ I_g g s x Ω) t)
    (hx : ∀ g : Fin G, SphereSpaceReg (fun y Ω ↦ I_g g t y Ω) x) :
    4 * Real.pi * deriv (fun s ↦ ∑ g : Fin G, angRho (I_g g s x)) t +
      (4 * Real.pi / (3 * ε)) * ∑ g : Fin G, pointwiseDiv (fun y ↦ angR (I_g g t y)) x +
      C_v * deriv (fun s ↦ T s x) t = 0 := by
  have hdt_sum : deriv (fun s ↦ ∑ g : Fin G, angRho (I_g g s x)) t =
      ∑ g : Fin G, deriv (fun s ↦ angRho (I_g g s x)) t := by
    have hd : ∀ g : Fin G, DifferentiableAt ℝ (fun s ↦ angRho (I_g g s x)) t := fun g ↦ by
      simp_rw [angRho_def]; exact (hasDerivAt_angAvg (ht g)).differentiableAt
    exact (HasDerivAt.fun_sum fun g _ ↦ (hd g).hasDerivAt).deriv
  have hterm : ∀ g : Fin G,
      4 * Real.pi * deriv (fun s ↦ angRho (I_g g s x)) t +
        (4 * Real.pi / (3 * ε)) * pointwiseDiv (fun y ↦ angR (I_g g t y)) x =
      4 * Real.pi * (1 / ε) * 1 * ((1 / ε) *
        (σ_a2 g x (T t x) * B_g g (T t x) - σ_a1 g x (T t x) * angRho (I_g g t x))) := fun g ↦ by
    have hid := decomposed_gray_leading_order_id hε hsol g (ht g) (hx g)
    rw [pointwiseDiv_const_smul (1 / 3 : ℝ) (differentiableAt_angR_of_spaceReg (hx g))] at hid
    have h1 : 4 * Real.pi * (1 / ε) * 1 * ((1 / ε) *
        (σ_a2 g x (T t x) * B_g g (T t x) - σ_a1 g x (T t x) * angRho (I_g g t x))) =
        (4 * Real.pi / ε ^ 2) * (ε * (ε * deriv (fun s ↦ angRho (I_g g s x)) t +
          (1 / 3 : ℝ) * pointwiseDiv (fun y ↦ angR (I_g g t y)) x)) := by
      rw [hid]; ring
    rw [h1]; field_simp [hε]
  rw [hdt_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    Finset.sum_congr rfl fun g _ ↦ hterm g, (solvesDecomposedMultiGroup_iff.mp hsol).2,
    ← Finset.mul_sum, ← mul_add, ← Finset.sum_add_distrib]
  convert mul_zero _
  exact Finset.sum_eq_zero fun g _ ↦ by ring

/-- Exact finite-`ε` second-moment identity for `K_{Q_g} = ⟨Ω_i Ω_j Q_g⟩` in the gray regime
(`main.tex` L1107–1110). -/
theorem decomposed_gray_KQ_id {G : ℕ}
    {ε C_v : ℝ} (hε : ε ≠ 0)
    {σ_a1 σ_a2 σ_a_g σ_s_g σ_t : Fin G → Space3 → ℝ → ℝ} {B_g : Fin G → ℝ → ℝ}
    {I_g : Fin G → ℝ → Space3 → Sphere3 → ℝ} {T : ℝ → Space3 → ℝ}
    {t : ℝ} {x : Space3}
    (hsol : SolvesDecomposedMultiGroup (1 / ε) 1 C_v (1 / ε) (1 / ε)
      σ_a1 σ_a2 σ_a_g σ_s_g σ_t B_g I_g T t x)
    (g : Fin G)
    (hx : SphereSpaceReg (fun y Ω ↦ I_g g t y Ω) x) (i j : Fin 3) :
    (σ_a_g g x (T t x) + σ_s_g g x (T t x)) * angSecondMoment (angQ (I_g g t x)) i j =
      (if i = j then (1 / 3 : ℝ) else 0) *
          (σ_a2 g x (T t x) * B_g g (T t x) - σ_a1 g x (T t x) * angRho (I_g g t x)) -
        ε * angAvg (fun Ω ↦ (Ω.1.ofLp i * Ω.1.ofLp j) *
          (ε * deriv (fun s ↦ I_g g s x Ω) t + ⟪Ω.1, gradient (fun y ↦ I_g g t y Ω) x⟫_ℝ)) := by
  have hteq := (solvesDecomposedMultiGroup_iff.mp hsol).1 g
  have hcont_x : Continuous (I_g g t x) := by
    obtain ⟨r, hr, hcont, _, _⟩ := sphereSpaceReg_iff _ _ |>.mp hx
    exact hcont x (Metric.mem_ball_self hr)
  let φ : Sphere3 → ℝ := fun Ω ↦ Ω.1.ofLp i * Ω.1.ofLp j
  have hφ : Continuous φ :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_subtype_val).mul
      ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp continuous_subtype_val)
  let c₀ := σ_a2 g x (T t x) * B_g g (T t x) - σ_a1 g x (T t x) * angRho (I_g g t x)
  let cR := 2 * σ_t g x (T t x)
  let cQ := σ_a_g g x (T t x) + σ_s_g g x (T t x)
  have hpt : (fun Ω : Sphere3 ↦ ε * (φ Ω *
        (ε * deriv (fun s ↦ I_g g s x Ω) t + ⟪Ω.1, gradient (fun y ↦ I_g g t y Ω) x⟫_ℝ))) =
      fun Ω ↦ (c₀ * φ Ω - cR * (φ Ω * ⟪Ω.1, angR (I_g g t x)⟫_ℝ)) -
        cQ * (φ Ω * angQ (I_g g t x) Ω) := funext fun Ω ↦ by
    have hΩ := hteq Ω; rw [one_div_one_div] at hΩ
    have hmul := congrArg (fun v ↦ (ε * φ Ω) * v) hΩ
    dsimp only [c₀, cR, cQ]
    calc ε * (φ Ω * (ε * deriv (fun s ↦ I_g g s x Ω) t +
            ⟪Ω.1, gradient (fun y ↦ I_g g t y Ω) x⟫_ℝ))
        = (ε * φ Ω) * (ε * deriv (fun s ↦ I_g g s x Ω) t +
            ⟪Ω.1, gradient (fun y ↦ I_g g t y Ω) x⟫_ℝ) := by ring
      _ = (ε * φ Ω) * ((1 / ε) * σ_a2 g x (T t x) * B_g g (T t x) -
            (1 / ε) * σ_a1 g x (T t x) * angRho (I_g g t x) -
            (1 / ε + 1 / ε) * σ_t g x (T t x) * ⟪Ω.1, angR (I_g g t x)⟫_ℝ -
            ((1 / ε) * σ_a_g g x (T t x) + (1 / ε) * σ_s_g g x (T t x)) *
              angQ (I_g g t x) Ω) := hmul
      _ = _ := by field_simp [hε]; ring
  have h1 : Integrable (fun Ω : Sphere3 ↦ c₀ * φ Ω) (sphereMeasure 3) :=
    integrable_of_continuous_sphere3 (continuous_const.mul hφ)
  have h2 : Integrable (fun Ω : Sphere3 ↦ cR * (φ Ω * ⟪Ω.1, angR (I_g g t x)⟫_ℝ))
      (sphereMeasure 3) :=
    integrable_of_continuous_sphere3
      (continuous_const.mul (hφ.mul (continuous_subtype_val.inner continuous_const)))
  have h3 : Integrable (fun Ω : Sphere3 ↦ cQ * (φ Ω * angQ (I_g g t x) Ω)) (sphereMeasure 3) := by
    have hq : Continuous (angQ (I_g g t x)) := by
      rw [show angQ (I_g g t x) = fun Ω ↦ I_g g t x Ω - angRho (I_g g t x) -
          ⟪Ω.1, angR (I_g g t x)⟫_ℝ from funext (angQ_eq _)]
      exact (hcont_x.sub continuous_const).sub (continuous_subtype_val.inner continuous_const)
    exact integrable_of_continuous_sphere3 (continuous_const.mul (hφ.mul hq))
  have hav := congrArg angAvg hpt
  rw [angAvg_const_mul,
    angAvg_sub (f := fun Ω ↦ c₀ * φ Ω - cR * (φ Ω * ⟪Ω.1, angR (I_g g t x)⟫_ℝ)) (h1.sub h2) h3,
    angAvg_sub h1 h2,
    angAvg_const_mul, angAvg_coord_mul_coord, angAvg_const_mul,
    angAvg_triple_coord_inner_eq_zero, mul_zero, sub_zero,
    angAvg_const_mul, ← angSecondMoment_def (angQ (I_g g t x)) i j] at hav
  dsimp only [c₀, cQ] at hav
  linarith

/-- Second-moment vanishing `K_{Q_g} → 0` as `ε → 0⁺` in the gray diffusion regime
(`main.tex` L1107–1110). -/
theorem decomposed_gray_KQ_tendsto {G : ℕ} {C_v : ℝ}
    {σ_a1_ε σ_a2_ε σ_a_g_ε σ_s_g_ε σ_t_ε : ℝ → Fin G → Space3 → ℝ → ℝ}
    {B_g : Fin G → ℝ → ℝ} {I_g_ε : ℝ → Fin G → ℝ → Space3 → Sphere3 → ℝ}
    {T_ε : ℝ → ℝ → Space3 → ℝ} {t : ℝ} {x : Space3} (g : Fin G) (i j : Fin 3)
    {σt0 : ℝ} (hσt0 : σt0 ≠ 0)
    (hσ_lim : Tendsto (fun ε ↦ σ_a_g_ε ε g x (T_ε ε t x) + σ_s_g_ε ε g x (T_ε ε t x))
      (𝓝[>] 0) (𝓝 σt0))
    (hsol : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      SolvesDecomposedMultiGroup (1 / ε) 1 C_v (1 / ε) (1 / ε)
        (σ_a1_ε ε) (σ_a2_ε ε) (σ_a_g_ε ε) (σ_s_g_ε ε) (σ_t_ε ε) B_g (I_g_ε ε) (T_ε ε) t x)
    (hreg : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      SphereTimeReg (fun s Ω ↦ I_g_ε ε g s x Ω) t ∧
      SphereSpaceReg (fun y Ω ↦ I_g_ε ε g t y Ω) x)
    (hdt_bdd : ∃ M₁ : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ‖deriv (fun s ↦ angRho (I_g_ε ε g s x)) t‖ ≤ M₁)
    (hdiv_bdd : ∃ M₂ : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ‖pointwiseDiv (fun y ↦ (1 / 3 : ℝ) • angR (I_g_ε ε g t y)) x‖ ≤ M₂)
    (htrans_bdd : ∃ M₃ : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ Ω : Sphere3,
      ‖ε * deriv (fun s ↦ I_g_ε ε g s x Ω) t +
        ⟪Ω.1, gradient (fun y ↦ I_g_ε ε g t y Ω) x⟫_ℝ‖ ≤ M₃) :
    Tendsto (fun ε ↦ angSecondMoment (angQ (I_g_ε ε g t x)) i j) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨M₃, hM₃⟩ := htrans_bdd
  have hbal := (decomposed_gray_leading_orders g hsol hreg hdt_bdd hdiv_bdd).neg
  rw [neg_zero] at hbal
  have hbal' : Tendsto (fun ε ↦ σ_a2_ε ε g x (T_ε ε t x) * B_g g (T_ε ε t x) -
      σ_a1_ε ε g x (T_ε ε t x) * angRho (I_g_ε ε g t x)) (𝓝[>] 0) (𝓝 0) := by
    refine hbal.congr fun ε ↦ by ring
  have hε0 : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 0) :=
    continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds
  have hrem : Tendsto (fun ε ↦ ε * angAvg (fun Ω ↦ (Ω.1.ofLp i * Ω.1.ofLp j) *
      (ε * deriv (fun s ↦ I_g_ε ε g s x Ω) t +
        ⟪Ω.1, gradient (fun y ↦ I_g_ε ε g t y Ω) x⟫_ℝ))) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa using hε0.mul (tendsto_const_nhds (x := max M₃ 0)))
    filter_upwards [self_mem_nhdsWithin, hM₃] with ε (hε : 0 < ε) h3
    rw [norm_mul, Real.norm_of_nonneg hε.le]
    refine mul_le_mul_of_nonneg_left (norm_angAvg_le (le_max_right M₃ 0) fun Ω ↦ ?_) hε.le
    rw [norm_mul, norm_mul]
    have hci : ‖Ω.1.ofLp i‖ ≤ 1 := by
      calc ‖Ω.1.ofLp i‖ ≤ ‖Ω.1‖ := PiLp.norm_apply_le Ω.1 i
        _ = 1 := mem_sphere_zero_iff_norm.mp Ω.2
    have hcj : ‖Ω.1.ofLp j‖ ≤ 1 := by
      calc ‖Ω.1.ofLp j‖ ≤ ‖Ω.1‖ := PiLp.norm_apply_le Ω.1 j
        _ = 1 := mem_sphere_zero_iff_norm.mp Ω.2
    calc ‖Ω.1.ofLp i‖ * ‖Ω.1.ofLp j‖ * ‖ε * deriv (fun s ↦ I_g_ε ε g s x Ω) t +
            ⟪Ω.1, gradient (fun y ↦ I_g_ε ε g t y Ω) x⟫_ℝ‖
        ≤ 1 * 1 * max M₃ 0 := mul_le_mul (mul_le_mul hci hcj (norm_nonneg _) zero_le_one)
            ((h3 Ω).trans (le_max_left _ _)) (norm_nonneg _) (by positivity)
      _ = max M₃ 0 := by ring
  have hnum : Tendsto (fun ε ↦ (σ_a_g_ε ε g x (T_ε ε t x) + σ_s_g_ε ε g x (T_ε ε t x)) *
      angSecondMoment (angQ (I_g_ε ε g t x)) i j) (𝓝[>] 0) (𝓝 0) := by
    have hcomb := ((tendsto_const_nhds (x := if i = j then (1 / 3 : ℝ) else 0)).mul hbal').sub hrem
    rw [mul_zero, sub_zero] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [self_mem_nhdsWithin, hsol, hreg] with ε (hε : 0 < ε) hε_sol hε_reg
    exact (decomposed_gray_KQ_id hε.ne' hε_sol g hε_reg.2 i j).symm
  have hdiv := hnum.div hσ_lim hσt0
  rw [zero_div] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [hσ_lim.eventually_ne hσt0] with ε hne
  exact mul_div_cancel_left₀ _ hne

/-- Exact finite-`ε` first-moment flux identity in the gray diffusion regime (eq. 4.14,
`main.tex` L1103–1106). -/
theorem decomposed_gray_first_moment_eq {G : ℕ} (grid : FreqGrid G)
    {ε C_v : ℝ} (hε : 0 < ε)
    {σ_a1 σ_a2 σ_a_g σ_s_g : Fin G → Space3 → ℝ → ℝ}
    {σ_a σ_s : Space3 → ℝ → ℝ → ℝ} {B_g : Fin G → ℝ → ℝ}
    {I_g : Fin G → ℝ → Space3 → Sphere3 → ℝ} {T : ℝ → Space3 → ℝ}
    {t : ℝ} {x : Space3} (g : Fin G) (hT : 0 < T t x)
    (hD_ne : grid.groupInt g (fun ν ↦ (1 / (σ_a x ν (T t x) + σ_s x ν (T t x))) *
      dimensionlessPlanckDerivT ν (T t x)) ≠ 0)
    (hsol : SolvesDecomposedMultiGroup (1 / ε) 1 C_v (1 / ε) (1 / ε) σ_a1 σ_a2 σ_a_g σ_s_g
      (fun g' y τ ↦ decomposedTotalOpacity grid g' (1 / ε) (1 / ε)
        (fun ν ↦ σ_a y ν τ) (fun ν ↦ σ_s y ν τ) τ) B_g I_g T t x)
    (ht : SphereTimeReg (fun s Ω ↦ I_g g s x Ω) t)
    (hx : SphereSpaceReg (fun y Ω ↦ I_g g t y Ω) x) :
    -(1 / ε) • angR (I_g g t x) =
      (grid.groupInt g (fun ν ↦ (1 / (σ_a x ν (T t x) + σ_s x ν (T t x))) *
          dimensionlessPlanckDerivT ν (T t x)) / grid.groupPlanckDerivT g (T t x)) •
        (gradient (fun y ↦ angRho (I_g g t y)) x +
          (3 : ℝ) • divSecondMoment (fun y ↦ angQ (I_g g t y)) x +
          ε • deriv (fun s ↦ angR (I_g g s x)) t) := by
  have hteq := (solvesDecomposedMultiGroup_iff.mp hsol).1 g
  have hcont_x : Continuous (I_g g t x) := by
    obtain ⟨r, hr, hcont, _, _⟩ := sphereSpaceReg_iff _ _ |>.mp hx
    exact hcont x (Metric.mem_ball_self hr)
  have hdt_cont : Continuous (fun Ω : Sphere3 ↦ deriv (fun s ↦ I_g g s x Ω) t) := by
    obtain ⟨δ, hδ, _, _, hdcont⟩ := sphereTimeReg_iff _ _ |>.mp ht
    exact hdcont.comp_continuous (continuous_const.prodMk continuous_id)
      fun _ ↦ ⟨Metric.mem_ball_self hδ, trivial⟩
  have hgr_cont : Continuous (fun Ω : Sphere3 ↦ ⟪Ω.1, gradient (fun y ↦ I_g g t y Ω) x⟫_ℝ) := by
    obtain ⟨r, hr, _, _, hdcont⟩ := sphereSpaceReg_iff _ _ |>.mp hx
    exact continuous_inner_gradient_of_reg (Metric.mem_ball_self hr) hdcont
  let D_g := grid.groupInt g (fun ν ↦ (1 / (σ_a x ν (T t x) + σ_s x ν (T t x))) *
    dimensionlessPlanckDerivT ν (T t x)) / grid.groupPlanckDerivT g (T t x)
  have hD_pos_ne : D_g ≠ 0 := div_ne_zero hD_ne (grid.groupPlanckDerivT_pos g hT).ne'
  let c₀ := (1 / ε) * (σ_a2 g x (T t x) * B_g g (T t x) - σ_a1 g x (T t x) * angRho (I_g g t x))
  let cR := (1 / ε + 1 / ε) * decomposedTotalOpacity grid g (1 / ε) (1 / ε)
    (fun ν ↦ σ_a x ν (T t x)) (fun ν ↦ σ_s x ν (T t x)) (T t x)
  let cQ := (1 / ε) * σ_a_g g x (T t x) + (1 / ε) * σ_s_g g x (T t x)
  have hcR : cR = (1 / ε) / D_g := by
    dsimp only [cR, D_g]
    rw [gray_totalOpacity_mul_eq grid g hε, gray_diffCoeff_eq]
    field_simp [hε.ne', hD_pos_ne]
  have hpt : (fun Ω : Sphere3 ↦ (ε * deriv (fun s ↦ I_g g s x Ω) t) • Ω.1 +
        ⟪Ω.1, gradient (fun y ↦ I_g g t y Ω) x⟫_ℝ • Ω.1) =
      fun Ω ↦ (c₀ • Ω.1 - cR • (⟪Ω.1, angR (I_g g t x)⟫_ℝ • Ω.1)) -
        cQ • (angQ (I_g g t x) Ω • Ω.1) := funext fun Ω ↦ by
    have hΩ := hteq Ω; rw [one_div_one_div] at hΩ
    have heq_s : ε * deriv (fun s ↦ I_g g s x Ω) t +
        ⟪Ω.1, gradient (fun y ↦ I_g g t y Ω) x⟫_ℝ =
        (c₀ - cR * ⟪Ω.1, angR (I_g g t x)⟫_ℝ) - cQ * angQ (I_g g t x) Ω := by
      dsimp only [c₀, cR, cQ]; linarith
    calc (ε * deriv (fun s ↦ I_g g s x Ω) t) • Ω.1 +
            ⟪Ω.1, gradient (fun y ↦ I_g g t y Ω) x⟫_ℝ • Ω.1
        = (ε * deriv (fun s ↦ I_g g s x Ω) t +
            ⟪Ω.1, gradient (fun y ↦ I_g g t y Ω) x⟫_ℝ) • Ω.1 := (add_smul _ _ _).symm
      _ = ((c₀ - cR * ⟪Ω.1, angR (I_g g t x)⟫_ℝ) - cQ * angQ (I_g g t x) Ω) • Ω.1 := by
          rw [heq_s]
      _ = _ := by simp only [sub_smul, mul_smul]
  have hL1 : Integrable (fun Ω : Sphere3 ↦ (ε * deriv (fun s ↦ I_g g s x Ω) t) • Ω.1)
      (sphereMeasure 3) :=
    integrable_of_continuous_sphere3 ((continuous_const.mul hdt_cont).smul continuous_subtype_val)
  have hL2 : Integrable (fun Ω : Sphere3 ↦ ⟪Ω.1, gradient (fun y ↦ I_g g t y Ω) x⟫_ℝ • Ω.1)
      (sphereMeasure 3) :=
    integrable_of_continuous_sphere3 (hgr_cont.smul continuous_subtype_val)
  have hR1 : Integrable (fun Ω : Sphere3 ↦ c₀ • Ω.1) (sphereMeasure 3) :=
    integrable_of_continuous_sphere3 (continuous_subtype_val.const_smul c₀)
  have hR2 : Integrable (fun Ω : Sphere3 ↦ cR • (⟪Ω.1, angR (I_g g t x)⟫_ℝ • Ω.1))
      (sphereMeasure 3) :=
    integrable_of_continuous_sphere3 (by fun_prop)
  have hR3 : Integrable (fun Ω : Sphere3 ↦ cQ • (angQ (I_g g t x) Ω • Ω.1)) (sphereMeasure 3) := by
    have hq : Continuous (angQ (I_g g t x)) := by
      rw [show angQ (I_g g t x) = fun Ω ↦ I_g g t x Ω - angRho (I_g g t x) -
          ⟪Ω.1, angR (I_g g t x)⟫_ℝ from funext (angQ_eq _)]
      exact (hcont_x.sub continuous_const).sub (continuous_subtype_val.inner continuous_const)
    exact integrable_of_continuous_sphere3 ((hq.smul continuous_subtype_val).const_smul cQ)
  have hav := congrArg angAvgVec hpt
  rw [angAvgVec_add hL1 hL2,
    angAvgVec_sub (v₁ := fun Ω ↦ c₀ • Ω.1 - cR • (⟪Ω.1, angR (I_g g t x)⟫_ℝ • Ω.1))
      (hR1.sub hR2) hR3,
    angAvgVec_sub hR1 hR2,
    angAvgVec_const_smul_sphere, angAvgVec_const_smul, angAvgVec_inner_smul_self,
    angAvgVec_const_smul, angAvgVec_angQ_smul_sphere (integrable_of_continuous_sphere3 hcont_x),
    smul_zero, sub_zero, zero_sub, angAvgVec_inner_gradient_ang_decomp hx] at hav
  have hdtR : angAvgVec (fun Ω : Sphere3 ↦ (ε * deriv (fun s ↦ I_g g s x Ω) t) • Ω.1) =
      (ε / 3) • deriv (fun s ↦ angR (I_g g s x)) t := by
    have h1 : (fun Ω : Sphere3 ↦ (ε * deriv (fun s ↦ I_g g s x Ω) t) • Ω.1) =
        fun Ω ↦ ε • (deriv (fun s ↦ I_g g s x Ω) t • Ω.1) := funext fun Ω ↦ mul_smul _ _ _
    rw [h1, angAvgVec_const_smul, (hasDerivAt_angR ht).deriv, smul_smul]
    congr 1; ring
  rw [hdtR, hcR, smul_smul] at hav
  have hmul := congrArg (fun v : Space3 ↦ (3 * D_g) • v) hav
  rw [smul_neg, smul_smul, smul_add, smul_add, smul_smul, smul_smul] at hmul
  have hc1 : 3 * D_g * ((1 / ε) / D_g * (1 / 3 : ℝ)) = 1 / ε := by
    field_simp [hε.ne', hD_pos_ne]
  have hc2 : 3 * D_g * (ε / 3) = D_g * ε := by ring
  have hc3 : 3 * D_g * (1 / 3 : ℝ) = D_g := by ring
  rw [hc1, hc2, hc3, ← neg_smul] at hmul
  rw [← hmul, smul_add, smul_add, smul_smul, smul_smul]
  module

/-- Gray-regime scaled flux limit (eq. 4.15, `main.tex` L1112):
as `ε → 0⁺`, `(1/ε) ((1/3) R_g) → -(1/3) D_g(y, T0) ∇ B_g(T0)`. -/
theorem decomposed_gray_flux_tendsto {G : ℕ} (grid : FreqGrid G) {C_v : ℝ}
    {σ_a1_ε σ_a2_ε σ_a_g_ε σ_s_g_ε : ℝ → Fin G → Space3 → ℝ → ℝ}
    {σ_a σ_s : Space3 → ℝ → ℝ → ℝ} {B_g : Fin G → ℝ → ℝ}
    {I_g_ε : ℝ → Fin G → ℝ → Space3 → Sphere3 → ℝ}
    {T_ε : ℝ → ℝ → Space3 → ℝ} {T0 : ℝ → Space3 → ℝ}
    {t : ℝ} {y : Space3} (g : Fin G) (hT0 : 0 < T0 t y)
    (hT_lim : Tendsto (fun ε ↦ T_ε ε t y) (𝓝[>] 0) (𝓝 (T0 t y)))
    (hsol : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      SolvesDecomposedMultiGroup (1 / ε) 1 C_v (1 / ε) (1 / ε)
        (σ_a1_ε ε) (σ_a2_ε ε) (σ_a_g_ε ε) (σ_s_g_ε ε)
        (fun g' z τ ↦ decomposedTotalOpacity grid g' (1 / ε) (1 / ε)
          (fun ν ↦ σ_a z ν τ) (fun ν ↦ σ_s z ν τ) τ) B_g (I_g_ε ε) (T_ε ε) t y)
    (hreg : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      SphereTimeReg (fun s Ω ↦ I_g_ε ε g s y Ω) t ∧
      SphereSpaceReg (fun z Ω ↦ I_g_ε ε g t z Ω) y)
    (hW_meas : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      AEStronglyMeasurable (fun ν ↦ 1 / (σ_a y ν (T_ε ε t y) + σ_s y ν (T_ε ε t y)))
        (volume.restrict (Ioc (grid.lo g) (grid.hi g))))
    (hW_bound : ∃ M : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ ν ∈ Ioc (grid.lo g) (grid.hi g),
      ‖1 / (σ_a y ν (T_ε ε t y) + σ_s y ν (T_ε ε t y))‖ ≤ M)
    (hW_lim : ∀ ν ∈ Ioc (grid.lo g) (grid.hi g),
      Tendsto (fun ε ↦ 1 / (σ_a y ν (T_ε ε t y) + σ_s y ν (T_ε ε t y))) (𝓝[>] 0)
        (𝓝 (1 / (σ_a y ν (T0 t y) + σ_s y ν (T0 t y)))))
    (hD0_ne : grid.groupInt g (fun ν ↦ (1 / (σ_a y ν (T0 t y) + σ_s y ν (T0 t y))) *
      dimensionlessPlanckDerivT ν (T0 t y)) ≠ 0)
    (hgrad_lim : Tendsto (fun ε ↦ gradient (fun z ↦ angRho (I_g_ε ε g t z)) y) (𝓝[>] 0)
      (𝓝 (gradient (fun z ↦ grid.groupPlanck g (T0 t z)) y)))
    (hdivQ_lim : Tendsto (fun ε ↦ divSecondMoment (fun z ↦ angQ (I_g_ε ε g t z)) y)
      (𝓝[>] 0) (𝓝 0))
    (hdtR_lim : Tendsto (fun ε ↦ ε • deriv (fun s ↦ angR (I_g_ε ε g s y)) t)
      (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun ε ↦ (1 / ε) • ((1 / 3 : ℝ) • angR (I_g_ε ε g t y))) (𝓝[>] 0)
      (𝓝 (-((1 / 3 : ℝ) * (grid.groupInt g (fun ν ↦ (1 / (σ_a y ν (T0 t y) +
          σ_s y ν (T0 t y))) * dimensionlessPlanckDerivT ν (T0 t y)) /
        grid.groupPlanckDerivT g (T0 t y))) •
        gradient (fun z ↦ grid.groupPlanck g (T0 t z)) y)) := by
  have hnum_lim : Tendsto (fun ε ↦ grid.groupInt g (fun ν ↦
      (1 / (σ_a y ν (T_ε ε t y) + σ_s y ν (T_ε ε t y))) *
        dimensionlessPlanckDerivT ν (T_ε ε t y))) (𝓝[>] 0)
      (𝓝 (grid.groupInt g (fun ν ↦ (1 / (σ_a y ν (T0 t y) + σ_s y ν (T0 t y))) *
        dimensionlessPlanckDerivT ν (T0 t y)))) :=
    tendsto_groupInt_mul_dimensionlessPlanckDerivT grid g hT0 hT_lim hW_meas hW_bound hW_lim
  have hden_lim : Tendsto (fun ε ↦ grid.groupPlanckDerivT g (T_ε ε t y)) (𝓝[>] 0)
      (𝓝 (grid.groupPlanckDerivT g (T0 t y))) := by
    simp_rw [FreqGrid.groupPlanckDerivT_def]
    simpa using tendsto_groupInt_mul_dimensionlessPlanckDerivT grid g (W := fun _ _ ↦ (1 : ℝ))
      (w := fun _ ↦ (1 : ℝ)) hT0 hT_lim
      (Eventually.of_forall fun _ ↦ aestronglyMeasurable_const)
      ⟨1, Eventually.of_forall fun _ _ _ ↦ by norm_num⟩
      (fun _ _ ↦ tendsto_const_nhds)
  have hD_lim := hnum_lim.div hden_lim (grid.groupPlanckDerivT_pos g hT0).ne'
  have hvec_lim : Tendsto (fun ε ↦ gradient (fun z ↦ angRho (I_g_ε ε g t z)) y +
      (3 : ℝ) • divSecondMoment (fun z ↦ angQ (I_g_ε ε g t z)) y +
      ε • deriv (fun s ↦ angR (I_g_ε ε g s y)) t) (𝓝[>] 0)
      (𝓝 (gradient (fun z ↦ grid.groupPlanck g (T0 t z)) y)) := by
    simpa using (hgrad_lim.add ((tendsto_const_nhds (x := (3 : ℝ))).smul hdivQ_lim)).add hdtR_lim
  have hlim := ((tendsto_const_nhds (x := (1 / 3 : ℝ)).mul hD_lim).neg).smul hvec_lim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hT_lim.eventually (isOpen_Ioi.mem_nhds hT0),
    hnum_lim.eventually_ne hD0_ne, hsol, hreg] with ε (hε : 0 < ε) hTε hDε hε_sol hε_reg
  have hfm := decomposed_gray_first_moment_eq grid hε g hTε hDε hε_sol hε_reg.1 hε_reg.2
  have hmul := congrArg (fun v : Space3 ↦ (1 / 3 : ℝ) • v) hfm
  simp only [smul_smul] at hmul
  simp only [Pi.div_apply, neg_smul, smul_smul]
  rw [← hmul, ← neg_smul]; congr 1; ring

private lemma decomposed_gray_first_moment_eq_ext {G : ℕ} (grid : FreqGrid G)
    {ε C_v : ℝ} (hε : 0 < ε)
    {σ_a1 σ_a2 σ_a_g σ_s_g : Fin (G + 1) → Space3 → ℝ → ℝ}
    {σ_a σ_s : Space3 → ℝ → ℝ → ℝ} {B_g : Fin (G + 1) → ℝ → ℝ}
    {I_g : Fin (G + 1) → ℝ → Space3 → Sphere3 → ℝ} {T : ℝ → Space3 → ℝ}
    {t : ℝ} {x : Space3} (g : Fin (G + 1)) (hT : 0 < T t x)
    (hD_ne : extGroupInt grid g (fun ν ↦ (1 / (σ_a x ν (T t x) + σ_s x ν (T t x))) *
      dimensionlessPlanckDerivT ν (T t x)) ≠ 0)
    (hsol : SolvesDecomposedMultiGroup (1 / ε) 1 C_v (1 / ε) (1 / ε) σ_a1 σ_a2 σ_a_g σ_s_g
      (fun g' y τ ↦ extDecomposedTotalOpacity grid g' (1 / ε) (1 / ε)
        (fun ν ↦ σ_a y ν τ) (fun ν ↦ σ_s y ν τ) τ) B_g I_g T t x)
    (ht : SphereTimeReg (fun s Ω ↦ I_g g s x Ω) t)
    (hx : SphereSpaceReg (fun y Ω ↦ I_g g t y Ω) x) :
    -(1 / ε) • angR (I_g g t x) =
      (extGroupInt grid g (fun ν ↦ (1 / (σ_a x ν (T t x) + σ_s x ν (T t x))) *
          dimensionlessPlanckDerivT ν (T t x)) / extGroupPlanckDerivT grid g (T t x)) •
        (gradient (fun y ↦ angRho (I_g g t y)) x +
          (3 : ℝ) • divSecondMoment (fun y ↦ angQ (I_g g t y)) x +
          ε • deriv (fun s ↦ angR (I_g g s x)) t) := by
  have hteq := (solvesDecomposedMultiGroup_iff.mp hsol).1 g
  have hcont_x : Continuous (I_g g t x) := by
    obtain ⟨r, hr, hcont, _, _⟩ := sphereSpaceReg_iff _ _ |>.mp hx
    exact hcont x (Metric.mem_ball_self hr)
  have hdt_cont : Continuous (fun Ω : Sphere3 ↦ deriv (fun s ↦ I_g g s x Ω) t) := by
    obtain ⟨δ, hδ, _, _, hdcont⟩ := sphereTimeReg_iff _ _ |>.mp ht
    exact hdcont.comp_continuous (continuous_const.prodMk continuous_id)
      fun _ ↦ ⟨Metric.mem_ball_self hδ, trivial⟩
  have hgr_cont : Continuous (fun Ω : Sphere3 ↦ ⟪Ω.1, gradient (fun y ↦ I_g g t y Ω) x⟫_ℝ) := by
    obtain ⟨r, hr, _, _, hdcont⟩ := sphereSpaceReg_iff _ _ |>.mp hx
    exact continuous_inner_gradient_of_reg (Metric.mem_ball_self hr) hdcont
  let D_g := extGroupInt grid g (fun ν ↦ (1 / (σ_a x ν (T t x) + σ_s x ν (T t x))) *
    dimensionlessPlanckDerivT ν (T t x)) / extGroupPlanckDerivT grid g (T t x)
  have hD_pos_ne : D_g ≠ 0 := div_ne_zero hD_ne (extGroupPlanckDerivT_pos grid g hT).ne'
  let c₀ := (1 / ε) * (σ_a2 g x (T t x) * B_g g (T t x) - σ_a1 g x (T t x) * angRho (I_g g t x))
  let cR := (1 / ε + 1 / ε) * extDecomposedTotalOpacity grid g (1 / ε) (1 / ε)
    (fun ν ↦ σ_a x ν (T t x)) (fun ν ↦ σ_s x ν (T t x)) (T t x)
  let cQ := (1 / ε) * σ_a_g g x (T t x) + (1 / ε) * σ_s_g g x (T t x)
  have hcR : cR = (1 / ε) / D_g := by
    dsimp only [cR, D_g]
    rw [ext_gray_totalOpacity_mul_eq grid g hε, ext_gray_diffCoeff_eq]
    field_simp [hε.ne', hD_pos_ne]
  have hpt : (fun Ω : Sphere3 ↦ (ε * deriv (fun s ↦ I_g g s x Ω) t) • Ω.1 +
        ⟪Ω.1, gradient (fun y ↦ I_g g t y Ω) x⟫_ℝ • Ω.1) =
      fun Ω ↦ (c₀ • Ω.1 - cR • (⟪Ω.1, angR (I_g g t x)⟫_ℝ • Ω.1)) -
        cQ • (angQ (I_g g t x) Ω • Ω.1) := funext fun Ω ↦ by
    have hΩ := hteq Ω; rw [one_div_one_div] at hΩ
    have heq_s : ε * deriv (fun s ↦ I_g g s x Ω) t +
        ⟪Ω.1, gradient (fun y ↦ I_g g t y Ω) x⟫_ℝ =
        (c₀ - cR * ⟪Ω.1, angR (I_g g t x)⟫_ℝ) - cQ * angQ (I_g g t x) Ω := by
      dsimp only [c₀, cR, cQ]; linarith
    calc (ε * deriv (fun s ↦ I_g g s x Ω) t) • Ω.1 +
            ⟪Ω.1, gradient (fun y ↦ I_g g t y Ω) x⟫_ℝ • Ω.1
        = (ε * deriv (fun s ↦ I_g g s x Ω) t +
            ⟪Ω.1, gradient (fun y ↦ I_g g t y Ω) x⟫_ℝ) • Ω.1 := (add_smul _ _ _).symm
      _ = ((c₀ - cR * ⟪Ω.1, angR (I_g g t x)⟫_ℝ) - cQ * angQ (I_g g t x) Ω) • Ω.1 := by
          rw [heq_s]
      _ = _ := by simp only [sub_smul, mul_smul]
  have hL1 : Integrable (fun Ω : Sphere3 ↦ (ε * deriv (fun s ↦ I_g g s x Ω) t) • Ω.1)
      (sphereMeasure 3) :=
    integrable_of_continuous_sphere3 ((continuous_const.mul hdt_cont).smul continuous_subtype_val)
  have hL2 : Integrable (fun Ω : Sphere3 ↦ ⟪Ω.1, gradient (fun y ↦ I_g g t y Ω) x⟫_ℝ • Ω.1)
      (sphereMeasure 3) :=
    integrable_of_continuous_sphere3 (hgr_cont.smul continuous_subtype_val)
  have hR1 : Integrable (fun Ω : Sphere3 ↦ c₀ • Ω.1) (sphereMeasure 3) :=
    integrable_of_continuous_sphere3 (continuous_subtype_val.const_smul c₀)
  have hR2 : Integrable (fun Ω : Sphere3 ↦ cR • (⟪Ω.1, angR (I_g g t x)⟫_ℝ • Ω.1))
      (sphereMeasure 3) :=
    integrable_of_continuous_sphere3 (by fun_prop)
  have hR3 : Integrable (fun Ω : Sphere3 ↦ cQ • (angQ (I_g g t x) Ω • Ω.1)) (sphereMeasure 3) := by
    have hq : Continuous (angQ (I_g g t x)) := by
      rw [show angQ (I_g g t x) = fun Ω ↦ I_g g t x Ω - angRho (I_g g t x) -
          ⟪Ω.1, angR (I_g g t x)⟫_ℝ from funext (angQ_eq _)]
      exact (hcont_x.sub continuous_const).sub (continuous_subtype_val.inner continuous_const)
    exact integrable_of_continuous_sphere3 ((hq.smul continuous_subtype_val).const_smul cQ)
  have hav := congrArg angAvgVec hpt
  rw [angAvgVec_add hL1 hL2,
    angAvgVec_sub (v₁ := fun Ω ↦ c₀ • Ω.1 - cR • (⟪Ω.1, angR (I_g g t x)⟫_ℝ • Ω.1))
      (hR1.sub hR2) hR3,
    angAvgVec_sub hR1 hR2,
    angAvgVec_const_smul_sphere, angAvgVec_const_smul, angAvgVec_inner_smul_self,
    angAvgVec_const_smul, angAvgVec_angQ_smul_sphere (integrable_of_continuous_sphere3 hcont_x),
    smul_zero, sub_zero, zero_sub, angAvgVec_inner_gradient_ang_decomp hx] at hav
  have hdtR : angAvgVec (fun Ω : Sphere3 ↦ (ε * deriv (fun s ↦ I_g g s x Ω) t) • Ω.1) =
      (ε / 3) • deriv (fun s ↦ angR (I_g g s x)) t := by
    have h1 : (fun Ω : Sphere3 ↦ (ε * deriv (fun s ↦ I_g g s x Ω) t) • Ω.1) =
        fun Ω ↦ ε • (deriv (fun s ↦ I_g g s x Ω) t • Ω.1) := funext fun Ω ↦ mul_smul _ _ _
    rw [h1, angAvgVec_const_smul, (hasDerivAt_angR ht).deriv, smul_smul]
    congr 1; ring
  rw [hdtR, hcR, smul_smul] at hav
  have hmul := congrArg (fun v : Space3 ↦ (3 * D_g) • v) hav
  rw [smul_neg, smul_smul, smul_add, smul_add, smul_smul, smul_smul] at hmul
  have hc1 : 3 * D_g * ((1 / ε) / D_g * (1 / 3 : ℝ)) = 1 / ε := by
    field_simp [hε.ne', hD_pos_ne]
  have hc2 : 3 * D_g * (ε / 3) = D_g * ε := by ring
  have hc3 : 3 * D_g * (1 / 3 : ℝ) = D_g := by ring
  rw [hc1, hc2, hc3, ← neg_smul] at hmul
  rw [← hmul, smul_add, smul_add, smul_smul, smul_smul]
  module

private lemma decomposed_gray_flux_tendsto_ext {G : ℕ} (grid : FreqGrid G) {C_v : ℝ}
    {σ_a1_ε σ_a2_ε σ_a_g_ε σ_s_g_ε : ℝ → Fin (G + 1) → Space3 → ℝ → ℝ}
    {σ_a σ_s : Space3 → ℝ → ℝ → ℝ} {B_g : Fin (G + 1) → ℝ → ℝ}
    {I_g_ε : ℝ → Fin (G + 1) → ℝ → Space3 → Sphere3 → ℝ}
    {T_ε : ℝ → ℝ → Space3 → ℝ} {T0 : ℝ → Space3 → ℝ}
    {t : ℝ} {y : Space3} (g : Fin (G + 1)) (hT0 : 0 < T0 t y)
    (hT_lim : Tendsto (fun ε ↦ T_ε ε t y) (𝓝[>] 0) (𝓝 (T0 t y)))
    (hsol : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      SolvesDecomposedMultiGroup (1 / ε) 1 C_v (1 / ε) (1 / ε)
        (σ_a1_ε ε) (σ_a2_ε ε) (σ_a_g_ε ε) (σ_s_g_ε ε)
        (fun g' z τ ↦ extDecomposedTotalOpacity grid g' (1 / ε) (1 / ε)
          (fun ν ↦ σ_a z ν τ) (fun ν ↦ σ_s z ν τ) τ) B_g (I_g_ε ε) (T_ε ε) t y)
    (hreg : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      SphereTimeReg (fun s Ω ↦ I_g_ε ε g s y Ω) t ∧
      SphereSpaceReg (fun z Ω ↦ I_g_ε ε g t z Ω) y)
    (hW_meas : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      AEStronglyMeasurable (fun ν ↦ 1 / (σ_a y ν (T_ε ε t y) + σ_s y ν (T_ε ε t y)))
        (volume.restrict (extGroupDom grid g)))
    (hW_bound : ∃ M : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ ν ∈ extGroupDom grid g,
      ‖1 / (σ_a y ν (T_ε ε t y) + σ_s y ν (T_ε ε t y))‖ ≤ M)
    (hW_lim : ∀ ν ∈ extGroupDom grid g,
      Tendsto (fun ε ↦ 1 / (σ_a y ν (T_ε ε t y) + σ_s y ν (T_ε ε t y))) (𝓝[>] 0)
        (𝓝 (1 / (σ_a y ν (T0 t y) + σ_s y ν (T0 t y)))))
    (hD0_ne : extGroupInt grid g (fun ν ↦ (1 / (σ_a y ν (T0 t y) + σ_s y ν (T0 t y))) *
      dimensionlessPlanckDerivT ν (T0 t y)) ≠ 0)
    (hgrad_lim : Tendsto (fun ε ↦ gradient (fun z ↦ angRho (I_g_ε ε g t z)) y) (𝓝[>] 0)
      (𝓝 (gradient (fun z ↦ extGroupPlanck grid g (T0 t z)) y)))
    (hdivQ_lim : Tendsto (fun ε ↦ divSecondMoment (fun z ↦ angQ (I_g_ε ε g t z)) y)
      (𝓝[>] 0) (𝓝 0))
    (hdtR_lim : Tendsto (fun ε ↦ ε • deriv (fun s ↦ angR (I_g_ε ε g s y)) t)
      (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun ε ↦ (1 / ε) • ((1 / 3 : ℝ) • angR (I_g_ε ε g t y))) (𝓝[>] 0)
      (𝓝 (-((1 / 3 : ℝ) * (extGroupInt grid g (fun ν ↦ (1 / (σ_a y ν (T0 t y) +
          σ_s y ν (T0 t y))) * dimensionlessPlanckDerivT ν (T0 t y)) /
        extGroupPlanckDerivT grid g (T0 t y))) •
        gradient (fun z ↦ extGroupPlanck grid g (T0 t z)) y)) := by
  have hnum_lim : Tendsto (fun ε ↦ extGroupInt grid g (fun ν ↦
      (1 / (σ_a y ν (T_ε ε t y) + σ_s y ν (T_ε ε t y))) *
        dimensionlessPlanckDerivT ν (T_ε ε t y))) (𝓝[>] 0)
      (𝓝 (extGroupInt grid g (fun ν ↦ (1 / (σ_a y ν (T0 t y) + σ_s y ν (T0 t y))) *
        dimensionlessPlanckDerivT ν (T0 t y)))) :=
    tendsto_extGroupInt_mul_dimensionlessPlanckDerivT grid g hT0 hT_lim hW_meas hW_bound hW_lim
  have hden_lim : Tendsto (fun ε ↦ extGroupPlanckDerivT grid g (T_ε ε t y)) (𝓝[>] 0)
      (𝓝 (extGroupPlanckDerivT grid g (T0 t y))) :=
    tendsto_extGroupPlanckDerivT grid g hT0 hT_lim
  have hD_lim := hnum_lim.div hden_lim (extGroupPlanckDerivT_pos grid g hT0).ne'
  have hvec_lim : Tendsto (fun ε ↦ gradient (fun z ↦ angRho (I_g_ε ε g t z)) y +
      (3 : ℝ) • divSecondMoment (fun z ↦ angQ (I_g_ε ε g t z)) y +
      ε • deriv (fun s ↦ angR (I_g_ε ε g s y)) t) (𝓝[>] 0)
      (𝓝 (gradient (fun z ↦ extGroupPlanck grid g (T0 t z)) y)) := by
    simpa using (hgrad_lim.add ((tendsto_const_nhds (x := (3 : ℝ))).smul hdivQ_lim)).add hdtR_lim
  have hlim := ((tendsto_const_nhds (x := (1 / 3 : ℝ)).mul hD_lim).neg).smul hvec_lim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hT_lim.eventually (isOpen_Ioi.mem_nhds hT0),
    hnum_lim.eventually_ne hD0_ne, hsol, hreg] with ε (hε : 0 < ε) hTε hDε hε_sol hε_reg
  have hfm := decomposed_gray_first_moment_eq_ext grid hε g hTε hDε hε_sol hε_reg.1 hε_reg.2
  have hmul := congrArg (fun v : Space3 ↦ (1 / 3 : ℝ) • v) hfm
  simp only [smul_smul] at hmul
  simp only [Pi.div_apply, neg_smul, smul_smul]
  rw [← hmul, ← neg_smul]; congr 1; ring

/-- Gray radiation diffusion limit of the decomposed multi-group system over the full `(0, ∞)`
frequency partition (`Fin (G + 1)` groups via `extGroupPlanck` and `extGroupInt`, eq. 4.17 and
the unnumbered `1/\widehat σ_R` display, `main.tex` L1115–1128). -/
theorem decomposed_gray_limit {G : ℕ} (grid : FreqGrid G)
    (h0 : grid.bounds 0 = 0) {C_v : ℝ}
    {σ_a1_ε σ_a2_ε σ_a_g_ε σ_s_g_ε : ℝ → Fin (G + 1) → Space3 → ℝ → ℝ}
    {σ_a σ_s : Space3 → ℝ → ℝ → ℝ}
    {I_g_ε : ℝ → Fin (G + 1) → ℝ → Space3 → Sphere3 → ℝ}
    {T_ε : ℝ → ℝ → Space3 → ℝ} {T0 : ℝ → Space3 → ℝ}
    {t δ r : ℝ} {x : Space3} (hδ : 0 < δ) (hr : 0 < r)
    (hT0_pos_t : ∀ s ∈ Metric.ball t δ, 0 < T0 s x)
    (hT0_pos_x : ∀ y ∈ Metric.ball x r, 0 < T0 t y)
    (hT0_diff_x : ∀ y ∈ Metric.ball x r, DifferentiableAt ℝ (T0 t) y)
    (hT_lim : ∀ y ∈ Metric.ball x r, Tendsto (fun ε ↦ T_ε ε t y) (𝓝[>] 0) (𝓝 (T0 t y)))
    (hsol : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ y ∈ Metric.ball x r,
      SolvesDecomposedMultiGroup (1 / ε) 1 C_v (1 / ε) (1 / ε)
        (σ_a1_ε ε) (σ_a2_ε ε) (σ_a_g_ε ε) (σ_s_g_ε ε)
        (fun g' z τ ↦ extDecomposedTotalOpacity grid g' (1 / ε) (1 / ε)
          (fun ν ↦ σ_a z ν τ) (fun ν ↦ σ_s z ν τ) τ)
        (extGroupPlanck grid) (I_g_ε ε) (T_ε ε) t y)
    (hreg : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ g : Fin (G + 1), ∀ y ∈ Metric.ball x r,
      SphereTimeReg (fun s Ω ↦ I_g_ε ε g s y Ω) t ∧
      SphereSpaceReg (fun z Ω ↦ I_g_ε ε g t z Ω) y)
    (hW_meas : ∀ g : Fin (G + 1), ∀ y ∈ Metric.ball x r, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      AEStronglyMeasurable (fun ν ↦ 1 / (σ_a y ν (T_ε ε t y) + σ_s y ν (T_ε ε t y)))
        (volume.restrict (extGroupDom grid g)))
    (hW_bound : ∀ g : Fin (G + 1), ∀ y ∈ Metric.ball x r, ∃ M : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∀ ν ∈ extGroupDom grid g,
        ‖1 / (σ_a y ν (T_ε ε t y) + σ_s y ν (T_ε ε t y))‖ ≤ M)
    (hW_lim : ∀ g : Fin (G + 1), ∀ y ∈ Metric.ball x r, ∀ ν ∈ extGroupDom grid g,
      Tendsto (fun ε ↦ 1 / (σ_a y ν (T_ε ε t y) + σ_s y ν (T_ε ε t y))) (𝓝[>] 0)
        (𝓝 (1 / (σ_a y ν (T0 t y) + σ_s y ν (T0 t y)))))
    (hD0_ne : ∀ g : Fin (G + 1), ∀ y ∈ Metric.ball x r,
      extGroupInt grid g (fun ν ↦ (1 / (σ_a y ν (T0 t y) + σ_s y ν (T0 t y))) *
        dimensionlessPlanckDerivT ν (T0 t y)) ≠ 0)
    (hgrad_lim : ∀ g : Fin (G + 1), ∀ y ∈ Metric.ball x r,
      Tendsto (fun ε ↦ gradient (fun z ↦ angRho (I_g_ε ε g t z)) y) (𝓝[>] 0)
        (𝓝 (gradient (fun z ↦ extGroupPlanck grid g (T0 t z)) y)))
    (hdivQ_lim : ∀ g : Fin (G + 1), ∀ y ∈ Metric.ball x r,
      Tendsto (fun ε ↦ divSecondMoment (fun z ↦ angQ (I_g_ε ε g t z)) y) (𝓝[>] 0) (𝓝 0))
    (hdtR_lim : ∀ g : Fin (G + 1), ∀ y ∈ Metric.ball x r,
      Tendsto (fun ε ↦ ε • deriv (fun s ↦ angR (I_g_ε ε g s y)) t) (𝓝[>] 0) (𝓝 0))
    (hflux_unif : ∀ g : Fin (G + 1), ∃ G' : Space3 → Space3 →L[ℝ] Space3,
      (∀ᶠ p : ℝ × Space3 in (𝓝[>] 0) ×ˢ 𝓝 x, HasFDerivAt
        (fun y ↦ (1 / p.1) • ((1 / 3 : ℝ) • angR (I_g_ε p.1 g t y)))
        (fderiv ℝ (fun y ↦ (1 / p.1) • ((1 / 3 : ℝ) • angR (I_g_ε p.1 g t y))) p.2) p.2) ∧
      TendstoUniformlyOnFilter
        (fun ε y ↦ fderiv ℝ (fun z ↦ (1 / ε) • ((1 / 3 : ℝ) • angR (I_g_ε ε g t z))) y)
        G' (𝓝[>] 0) (𝓝 x))
    (hrho_dt_lim : Tendsto
      (fun ε ↦ deriv (fun s ↦ ∑ g : Fin (G + 1), angRho (I_g_ε ε g s x)) t)
      (𝓝[>] 0) (𝓝 (deriv (fun s ↦ ∑ g : Fin (G + 1), extGroupPlanck grid g (T0 s x)) t)))
    (hT_dt_lim : Tendsto (fun ε ↦ deriv (fun s ↦ T_ε ε s x) t) (𝓝[>] 0)
      (𝓝 (deriv (fun s ↦ T0 s x) t))) :
    (deriv (fun s ↦ ∑ g : Fin (G + 1), 4 * Real.pi * extGroupPlanck grid g (T0 s x)) t +
        C_v * deriv (fun s ↦ T0 s x) t =
      ∑ g : Fin (G + 1), pointwiseDiv (fun y ↦
        ((1 / 3 : ℝ) * (extGroupInt grid g (fun ν ↦
          (4 * Real.pi / (σ_a y ν (T0 t y) + σ_s y ν (T0 t y))) *
            dimensionlessPlanckDerivT ν (T0 t y)) /
          extGroupPlanckDerivT grid g (T0 t y))) •
        gradient (fun z ↦ extGroupPlanck grid g (T0 t z)) y) x) ∧
    SolvesGrayDiffusion C_v
      (fun y T_val ↦ (4 * T_val ^ 3)⁻¹ * ∑ g : Fin (G + 1), extGroupInt grid g (fun ν ↦
        (4 * Real.pi / (σ_a y ν T_val + σ_s y ν T_val)) *
          dimensionlessPlanckDerivT ν T_val))
      T0 t x := by
  have hx_mem : x ∈ Metric.ball x r := Metric.mem_ball_self hr
  let D0 : Fin (G + 1) → Space3 → ℝ := fun g y ↦
    extGroupInt grid g (fun ν ↦ (1 / (σ_a y ν (T0 t y) + σ_s y ν (T0 t y))) *
      dimensionlessPlanckDerivT ν (T0 t y)) / extGroupPlanckDerivT grid g (T0 t y)
  let F_lim : Fin (G + 1) → Space3 → Space3 := fun g y ↦
    -((1 / 3 : ℝ) * D0 g y) • gradient (fun z ↦ extGroupPlanck grid g (T0 t z)) y
  have hF_lim : ∀ g : Fin (G + 1), ∀ y ∈ Metric.ball x r,
      Tendsto (fun ε ↦ (1 / ε) • ((1 / 3 : ℝ) • angR (I_g_ε ε g t y))) (𝓝[>] 0)
        (𝓝 (F_lim g y)) := fun g y hy ↦
    decomposed_gray_flux_tendsto_ext grid g (hT0_pos_x y hy) (hT_lim y hy)
      (hsol.mono fun _ h ↦ h y hy) (hreg.mono fun _ h ↦ h g y hy)
      (hW_meas g y hy) (hW_bound g y hy) (hW_lim g y hy) (hD0_ne g y hy)
      (hgrad_lim g y hy) (hdivQ_lim g y hy) (hdtR_lim g y hy)
  have hdiv_lim : ∀ g : Fin (G + 1), (∃ G', HasFDerivAt (F_lim g) G' x) ∧
      Tendsto (fun ε ↦ pointwiseDiv (fun y ↦ (1 / ε) • ((1 / 3 : ℝ) • angR (I_g_ε ε g t y))) x)
        (𝓝[>] 0) (𝓝 (pointwiseDiv (F_lim g) x)) := fun g ↦ by
    obtain ⟨G', hF_ev, hUnif⟩ := hflux_unif g
    have hres := hasFDerivAt_and_tendsto_pointwiseDiv_of_tendstoUniformlyOnFilter
      (F := fun ε y ↦ (1 / ε) • ((1 / 3 : ℝ) • angR (I_g_ε ε g t y)))
      (F' := fun ε y ↦ fderiv ℝ (fun z ↦ (1 / ε) • ((1 / 3 : ℝ) • angR (I_g_ε ε g t z))) y)
      hUnif hF_ev (Filter.Eventually.mono (Metric.ball_mem_nhds x hr) fun y hy ↦ hF_lim g y hy)
    exact ⟨⟨G' x, hres.1⟩, hres.2⟩
  have heq_bal : (fun ε ↦
      4 * Real.pi * deriv (fun s ↦ ∑ g : Fin (G + 1), angRho (I_g_ε ε g s x)) t +
      4 * Real.pi * ∑ g : Fin (G + 1),
        pointwiseDiv (fun y ↦ (1 / ε) • ((1 / 3 : ℝ) • angR (I_g_ε ε g t y))) x +
      C_v * deriv (fun s ↦ T_ε ε s x) t) =ᶠ[𝓝[>] 0] fun _ ↦ 0 := by
    filter_upwards [self_mem_nhdsWithin, hsol, hreg] with ε (hε : 0 < ε) hε_sol hε_reg
    have hbal := decomposed_gray_energy_balance hε.ne' (hε_sol x hx_mem)
      (fun g ↦ (hε_reg g x hx_mem).1) (fun g ↦ (hε_reg g x hx_mem).2)
    have hswap : ∀ g : Fin (G + 1),
        pointwiseDiv (fun y ↦ (1 / ε) • ((1 / 3 : ℝ) • angR (I_g_ε ε g t y))) x =
          (1 / (3 * ε)) * pointwiseDiv (fun y ↦ angR (I_g_ε ε g t y)) x := fun g ↦ by
      have hd := differentiableAt_angR_of_spaceReg (hε_reg g x hx_mem).2
      have hd3 : DifferentiableAt ℝ (fun y ↦ (1 / 3 : ℝ) • angR (I_g_ε ε g t y)) x :=
        hd.const_smul (1 / 3 : ℝ)
      rw [pointwiseDiv_const_smul (1 / ε) hd3, pointwiseDiv_const_smul (1 / 3 : ℝ) hd]; ring
    simp_rw [hswap, ← Finset.mul_sum]
    have hmul_eq : 4 * Real.pi * (1 / (3 * ε) *
          ∑ g : Fin (G + 1), pointwiseDiv (fun y ↦ angR (I_g_ε ε g t y)) x) =
        4 * Real.pi / (3 * ε) *
          ∑ g : Fin (G + 1), pointwiseDiv (fun y ↦ angR (I_g_ε ε g t y)) x := by
      ring
    linarith
  have hlim_zero :
      4 * Real.pi * deriv (fun s ↦ ∑ g : Fin (G + 1), extGroupPlanck grid g (T0 s x)) t +
        4 * Real.pi * ∑ g : Fin (G + 1), pointwiseDiv (F_lim g) x +
        C_v * deriv (fun s ↦ T0 s x) t = 0 :=
    tendsto_nhds_unique (((tendsto_const_nhds.mul hrho_dt_lim).add
      (tendsto_const_nhds.mul (tendsto_finsetSum Finset.univ fun g _ ↦ (hdiv_lim g).2))).add
      (tendsto_const_nhds.mul hT_dt_lim)) (tendsto_const_nhds.congr' heq_bal.symm)
  have h4pi_eq : ∀ g : Fin (G + 1), ∀ y : Space3,
      (-(4 * Real.pi)) • F_lim g y =
        ((1 / 3 : ℝ) * (extGroupInt grid g (fun ν ↦
          (4 * Real.pi / (σ_a y ν (T0 t y) + σ_s y ν (T0 t y))) *
            dimensionlessPlanckDerivT ν (T0 t y)) /
          extGroupPlanckDerivT grid g (T0 t y))) •
        gradient (fun z ↦ extGroupPlanck grid g (T0 t z)) y := fun g y ↦ by
    dsimp only [F_lim, D0]
    rw [smul_smul]; congr 1
    have hpull : extGroupInt grid g (fun ν ↦
          (4 * Real.pi / (σ_a y ν (T0 t y) + σ_s y ν (T0 t y))) *
            dimensionlessPlanckDerivT ν (T0 t y)) =
        4 * Real.pi * extGroupInt grid g (fun ν ↦
          (1 / (σ_a y ν (T0 t y) + σ_s y ν (T0 t y))) *
            dimensionlessPlanckDerivT ν (T0 t y)) := by
      rw [← extGroupInt_const_mul]
      exact extGroupInt_congr grid g fun ν _ ↦ by ring
    rw [hpull]; ring
  have hF_diff : ∀ g : Fin (G + 1), DifferentiableAt ℝ (F_lim g) x := fun g ↦
    let ⟨_, hfd⟩ := (hdiv_lim g).1; hfd.differentiableAt
  have hdiff_4pi : ∀ g : Fin (G + 1), DifferentiableAt ℝ (fun y ↦
      ((1 / 3 : ℝ) * (extGroupInt grid g (fun ν ↦
        (4 * Real.pi / (σ_a y ν (T0 t y) + σ_s y ν (T0 t y))) *
          dimensionlessPlanckDerivT ν (T0 t y)) /
        extGroupPlanckDerivT grid g (T0 t y))) •
      gradient (fun z ↦ extGroupPlanck grid g (T0 t z)) y) x := fun g ↦ by
    have h1 : DifferentiableAt ℝ (fun y ↦ (-(4 * Real.pi)) • F_lim g y) x :=
      (hF_diff g).const_smul (-(4 * Real.pi))
    rwa [show (fun y ↦ (-(4 * Real.pi)) • F_lim g y) = _ from funext (h4pi_eq g)] at h1
  have hF_4pi : ∀ g : Fin (G + 1), -(4 * Real.pi * pointwiseDiv (F_lim g) x) =
      pointwiseDiv (fun y ↦
        ((1 / 3 : ℝ) * (extGroupInt grid g (fun ν ↦
          (4 * Real.pi / (σ_a y ν (T0 t y) + σ_s y ν (T0 t y))) *
            dimensionlessPlanckDerivT ν (T0 t y)) /
          extGroupPlanckDerivT grid g (T0 t y))) •
        gradient (fun z ↦ extGroupPlanck grid g (T0 t z)) y) x := fun g ↦ by
    have h1 := pointwiseDiv_const_smul (-(4 * Real.pi)) (hF_diff g)
    rw [show (fun y ↦ (-(4 * Real.pi)) • F_lim g y) = _ from funext (h4pi_eq g)] at h1
    linarith
  have heq_417 :
      deriv (fun s ↦ ∑ g : Fin (G + 1), 4 * Real.pi * extGroupPlanck grid g (T0 s x)) t +
        C_v * deriv (fun s ↦ T0 s x) t =
      ∑ g : Fin (G + 1), pointwiseDiv (fun y ↦
        ((1 / 3 : ℝ) * (extGroupInt grid g (fun ν ↦
          (4 * Real.pi / (σ_a y ν (T0 t y) + σ_s y ν (T0 t y))) *
            dimensionlessPlanckDerivT ν (T0 t y)) /
          extGroupPlanckDerivT grid g (T0 t y))) •
        gradient (fun z ↦ extGroupPlanck grid g (T0 t z)) y) x := by
    have hpull : (fun s ↦ ∑ g : Fin (G + 1), 4 * Real.pi * extGroupPlanck grid g (T0 s x)) =
        fun s ↦ 4 * Real.pi * ∑ g : Fin (G + 1), extGroupPlanck grid g (T0 s x) :=
      funext fun s ↦ by rw [← Finset.mul_sum]
    rw [hpull, deriv_const_mul_field]
    have hsum_eq : ∑ g : Fin (G + 1), pointwiseDiv (fun y ↦
        ((1 / 3 : ℝ) * (extGroupInt grid g (fun ν ↦
          (4 * Real.pi / (σ_a y ν (T0 t y) + σ_s y ν (T0 t y))) *
            dimensionlessPlanckDerivT ν (T0 t y)) /
          extGroupPlanckDerivT grid g (T0 t y))) •
        gradient (fun z ↦ extGroupPlanck grid g (T0 t z)) y) x =
        -(4 * Real.pi * ∑ g : Fin (G + 1), pointwiseDiv (F_lim g) x) := by
      rw [← Finset.sum_congr rfl fun g _ ↦ hF_4pi g, Finset.sum_neg_distrib, ← Finset.mul_sum]
    linarith
  refine ⟨heq_417, ?_⟩
  rw [solvesGrayDiffusion_iff]
  have hev_t : (fun s ↦ (T0 s x) ^ 4) =ᶠ[𝓝 t]
      fun s ↦ ∑ g : Fin (G + 1), 4 * Real.pi * extGroupPlanck grid g (T0 s x) := by
    filter_upwards [Metric.ball_mem_nhds t hδ] with s hs
    rw [← Finset.mul_sum, four_pi_sum_extGroupPlanck_eq_pow4 grid h0 (hT0_pos_t s hs)]
  have hgrad_Bg : ∀ (g : Fin (G + 1)) (y : Space3), y ∈ Metric.ball x r →
      gradient (fun z ↦ extGroupPlanck grid g (T0 t z)) y =
        extGroupPlanckDerivT grid g (T0 t y) • gradient (T0 t) y := fun g y hy ↦
    ((hasDerivAt_extGroupPlanck grid h0 g (hT0_pos_x y hy)).comp_hasGradientAt
      (hT0_diff_x y hy).hasFDerivAt.hasGradientAt).gradient
  have hsum_flux : (fun y ↦ ∑ g : Fin (G + 1),
      ((1 / 3 : ℝ) * (extGroupInt grid g (fun ν ↦
        (4 * Real.pi / (σ_a y ν (T0 t y) + σ_s y ν (T0 t y))) *
          dimensionlessPlanckDerivT ν (T0 t y)) /
        extGroupPlanckDerivT grid g (T0 t y))) •
      gradient (fun z ↦ extGroupPlanck grid g (T0 t z)) y) =ᶠ[𝓝 x]
      fun y ↦ ((1 / 3 : ℝ) * ((4 * (T0 t y) ^ 3)⁻¹ * ∑ g : Fin (G + 1),
        extGroupInt grid g (fun ν ↦ (4 * Real.pi / (σ_a y ν (T0 t y) + σ_s y ν (T0 t y))) *
          dimensionlessPlanckDerivT ν (T0 t y)))) •
      gradient (fun z ↦ (T0 t z) ^ 4) y := by
    filter_upwards [Metric.ball_mem_nhds x hr] with y hy
    have hT3 : 4 * (T0 t y) ^ 3 ≠ 0 := by have := hT0_pos_x y hy; positivity
    simp_rw [hgrad_Bg _ y hy, smul_smul, ← Finset.sum_smul,
      gradient_pow4_comp (hT0_diff_x y hy), smul_smul]
    congr 1; rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    have hP := (extGroupPlanckDerivT_pos grid g (hT0_pos_x y hy)).ne'
    have hTy := (hT0_pos_x y hy).ne'
    field_simp [hT3, hP, hTy]
  rw [hev_t.deriv_eq, heq_417,
    ← Papers.arxiv_2211_16695.pointwiseDiv_sum Finset.univ (fun g _ ↦ hdiff_4pi g),
    pointwiseDiv_congr_of_eventuallyEq hsum_flux]

/-- Consistency of the limiting decomposed multi-group gray opacity `1 / σ̂_R` over the full
`(0, ∞)` frequency partition (unnumbered display after eq. 4.17, `main.tex` L1125–1128) with the
continuous inverse mean opacity `contMeanOpacityInv`. -/
theorem decomposed_gray_opacity_consistent {G : ℕ} (grid : FreqGrid G)
    (h0 : grid.bounds 0 = 0) (σ_a σ_s : Space3 → ℝ → ℝ → ℝ) (y : Space3) (T_val : ℝ)
    (hint : IntegrableOn (fun ν ↦ (4 * Real.pi / (σ_a y ν T_val + σ_s y ν T_val)) *
      dimensionlessPlanckDerivT ν T_val) (Ioi (0 : ℝ))) :
    (4 * T_val ^ 3)⁻¹ * ∑ g : Fin (G + 1), extGroupInt grid g (fun ν ↦
      (4 * Real.pi / (σ_a y ν T_val + σ_s y ν T_val)) * dimensionlessPlanckDerivT ν T_val) =
      contMeanOpacityInv 1 1 1 (fun ν ↦ σ_a y ν T_val) (fun ν ↦ σ_s y ν T_val) T_val := by
  rw [sum_extGroupInt_eq_integral_Ioi grid h0 hint, contMeanOpacityInv_def, div_eq_inv_mul]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun ν _ ↦ ?_
  ring

end Papers.arxiv_2211_16695

end
