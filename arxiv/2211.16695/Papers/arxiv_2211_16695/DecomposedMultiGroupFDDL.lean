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

import PaperLib.Analysis.ParabolicCauchyRegularity.DivergenceSystem
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.Gradient

/-!
# Decomposed Multi-Group Frequency-Dependent Diffusion Limit (`arXiv:2211.16695v1`, Sec. 4.2.2)

Formalizes Section 4.2.2 of Zhang, Song, Shi, and Tang (`arXiv:2211.16695v1`), the
frequency-dependent diffusion limit (FDDL) regime (`L_a = ε`, `L_s = 1/ε`, eqs. 4.18–4.24):
- Exact scaled FDDL decomposed multi-group system (`decomposed_fddl_system_eq`, eqs. 4.18a–b);
- Exact finite-`ε` zeroth-moment equation (`decomposed_fddl_zeroth_moment`, eq. 4.22);
- Exact finite-`ε` second-moment identity and vanishing `K_{Q_g} → 0`
  (`decomposed_fddl_KQ_id`, `decomposed_fddl_KQ_tendsto`, eqs. 4.19–4.20);
- Exact finite-`ε` first-moment flux identity and `ε → 0⁺` flux limit to
  `-(1 / 3) (1 / σ'_{s,g}) ∇ρ_g` (`decomposed_fddl_first_moment_eq`,
  `decomposed_fddl_flux_tendsto`, eq. 4.21);
- Limiting discrete FDDL system (`decomposed_fddl_limit`, eqs. 4.23–4.24);
- Absorption weight specializations and compatibility with `fddlScatterOpacityInv`
  (`decomposed_fddl_piecewise_coeff`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2211_16695

open MeasureTheory Set Filter KineticTransport TauCeti.PDE
open scoped InnerProductSpace Topology

/-! ### Helper lemmas for FDDL opacity scaling and spherical moments -/

private lemma integrable_angQ_of_cont_fddl {f : Sphere3 → ℝ} (hf : Continuous f) :
    Integrable (angQ f) (sphereMeasure 3) := by
  rw [show angQ f = fun Ω ↦ f Ω - angRho f - ⟪Ω.1, angR f⟫_ℝ from funext (angQ_eq f)]
  exact ((integrable_of_continuous_sphere3 hf).sub (integrable_const _)).sub
    (integrable_sphere_inner _)

private lemma fddl_totalOpacity_mul_eq {G : ℕ} (grid : FreqGrid G) (g : Fin G)
    {ε T : ℝ} (hε : 0 < ε) (σ_a σ_s : ℝ → ℝ) :
    (ε + 1 / ε) * decomposedTotalOpacity grid g ε (1 / ε) σ_a σ_s T =
      1 / (grid.groupInt g (fun ν ↦ (1 / (ε * σ_a ν + σ_s ν / ε)) *
        dimensionlessPlanckDerivT ν T) / grid.groupPlanckDerivT g T) := by
  have hL : (ε + 1 / ε : ℝ) ≠ 0 := by positivity
  rw [decomposedTotalOpacity_def, mul_div_assoc', mul_inv_cancel₀ hL]
  congr 2
  refine grid.groupInt_congr g fun ν _ ↦ ?_
  have h1 : (1 / ε) * σ_s ν = σ_s ν / ε := by ring
  rw [h1]

private lemma fddl_diffCoeff_eq {G : ℕ} (grid : FreqGrid G) (g : Fin G)
    {ε : ℝ} (hε : 0 < ε) (T : ℝ) (σ_a σ_s : ℝ → ℝ) :
    grid.groupInt g (fun ν ↦ (1 / (ε * σ_a ν + σ_s ν / ε)) *
        dimensionlessPlanckDerivT ν T) / grid.groupPlanckDerivT g T =
      ε * (grid.groupInt g (fun ν ↦ (1 / (ε ^ 2 * σ_a ν + σ_s ν)) *
        dimensionlessPlanckDerivT ν T) / grid.groupPlanckDerivT g T) := by
  have hε0 : ε ≠ 0 := hε.ne'
  have hcongr : grid.groupInt g (fun ν ↦ (1 / (ε * σ_a ν + σ_s ν / ε)) *
        dimensionlessPlanckDerivT ν T) =
      ε * grid.groupInt g (fun ν ↦ (1 / (ε ^ 2 * σ_a ν + σ_s ν)) *
        dimensionlessPlanckDerivT ν T) := by
    rw [← grid.groupInt_const_mul]
    refine grid.groupInt_congr g fun ν _ ↦ ?_
    by_cases hσ : ε ^ 2 * σ_a ν + σ_s ν = 0
    · have h0 : ε * σ_a ν + σ_s ν / ε = 0 := by
        have : ε * σ_a ν + σ_s ν / ε = (ε ^ 2 * σ_a ν + σ_s ν) / ε := by field_simp [hε0]
        rw [this, hσ, zero_div]
      rw [hσ, h0, div_zero, zero_mul, mul_zero]
    · have h0 : ε * σ_a ν + σ_s ν / ε ≠ 0 := by
        have : ε * σ_a ν + σ_s ν / ε = (ε ^ 2 * σ_a ν + σ_s ν) / ε := by field_simp [hε0]
        rw [this]
        exact div_ne_zero hσ hε0
      field_simp [hε0, hσ, h0]
  rw [hcongr, mul_div_assoc]

private lemma angAvgVec_add_fddl {v₁ v₂ : Sphere3 → Space3}
    (h₁ : Integrable v₁ (sphereMeasure 3)) (h₂ : Integrable v₂ (sphereMeasure 3)) :
    angAvgVec (fun Ω ↦ v₁ Ω + v₂ Ω) = angAvgVec v₁ + angAvgVec v₂ := by
  rw [angAvgVec_def, angAvgVec_def, angAvgVec_def, integral_add h₁ h₂, smul_add]

private lemma angAvgVec_sub_fddl {v₁ v₂ : Sphere3 → Space3}
    (h₁ : Integrable v₁ (sphereMeasure 3)) (h₂ : Integrable v₂ (sphereMeasure 3)) :
    angAvgVec (fun Ω ↦ v₁ Ω - v₂ Ω) = angAvgVec v₁ - angAvgVec v₂ := by
  rw [angAvgVec_def, angAvgVec_def, angAvgVec_def, integral_sub h₁ h₂, smul_sub]

private lemma angAvgVec_const_smul_fddl (c : ℝ) (v : Sphere3 → Space3) :
    angAvgVec (fun Ω ↦ c • v Ω) = c • angAvgVec v := by
  rw [angAvgVec_def, angAvgVec_def, integral_smul, smul_comm]

private lemma norm_angAvg_le_fddl {f : Sphere3 → ℝ} {M : ℝ} (hM : 0 ≤ M)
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

private lemma angAvg_triple_coord_inner_eq_zero_fddl (i j : Fin 3) (w : Space3) :
    angAvg (fun Ω : Sphere3 ↦ (Ω.1.ofLp i * Ω.1.ofLp j) * ⟪Ω.1, w⟫_ℝ) = 0 := by
  simpa [EuclideanSpace.inner_single_right] using angAvg_triple_inner_eq_zero
    (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) w

/-! ### Section 4.2.2 — Frequency-dependent diffusion (`L_a = ε`, `L_s = 1/ε`, eqs. 4.18–4.24) -/

/-- Exact scaled decomposed multi-group system in the frequency-dependent diffusion regime
`L_a = ε`, `L_s = 1/ε`, `C = 1/ε`, `P_0 = 1` (eqs. 4.18a–b, `main.tex` L1130–1138). -/
theorem decomposed_fddl_system_eq {G : ℕ} (grid : FreqGrid G)
    {ε C_v : ℝ} (hε : 0 < ε)
    {σ_a1 σ_a2 σ_a_g σ_s_g : Fin G → Space3 → ℝ → ℝ}
    {σ_a σ_s : Space3 → ℝ → ℝ → ℝ} {B_g : Fin G → ℝ → ℝ}
    {I_g : Fin G → ℝ → Space3 → Sphere3 → ℝ} {T : ℝ → Space3 → ℝ}
    {t : ℝ} {x : Space3} :
    SolvesDecomposedMultiGroup (1 / ε) 1 C_v ε (1 / ε) σ_a1 σ_a2 σ_a_g σ_s_g
      (fun g y τ ↦ decomposedTotalOpacity grid g ε (1 / ε)
        (fun ν ↦ σ_a y ν τ) (fun ν ↦ σ_s y ν τ) τ) B_g I_g T t x ↔
      (∀ (g : Fin G) (Ω : Sphere3),
        ε * deriv (fun s ↦ I_g g s x Ω) t + ⟪Ω.1, gradient (fun y ↦ I_g g t y Ω) x⟫_ℝ =
        ε * (σ_a2 g x (T t x) * B_g g (T t x) -
            σ_a1 g x (T t x) * angRho (I_g g t x)) -
          ⟪Ω.1, angR (I_g g t x)⟫_ℝ /
            (grid.groupInt g (fun ν ↦ (1 / (ε * σ_a x ν (T t x) + σ_s x ν (T t x) / ε)) *
              dimensionlessPlanckDerivT ν (T t x)) / grid.groupPlanckDerivT g (T t x)) -
          (ε * σ_a_g g x (T t x) + σ_s_g g x (T t x) / ε) * angQ (I_g g t x) Ω) ∧
      ε * C_v * deriv (fun s ↦ T s x) t =
        4 * Real.pi * ∑ g : Fin G,
          ε * (σ_a1 g x (T t x) * angRho (I_g g t x) -
            σ_a2 g x (T t x) * B_g g (T t x)) := by
  rw [solvesDecomposedMultiGroup_iff]
  have hε0 : ε ≠ 0 := hε.ne'
  refine and_congr (forall₂_congr fun g Ω ↦ ?_) ?_
  · rw [one_div_one_div, fddl_totalOpacity_mul_eq grid g hε]
    constructor <;> intro h <;> linarith [show ε * σ_a2 g x (T t x) * B_g g (T t x) -
        ε * σ_a1 g x (T t x) * angRho (I_g g t x) -
        1 / (grid.groupInt g (fun ν ↦ (1 / (ε * σ_a x ν (T t x) + σ_s x ν (T t x) / ε)) *
          dimensionlessPlanckDerivT ν (T t x)) / grid.groupPlanckDerivT g (T t x)) *
          ⟪Ω.1, angR (I_g g t x)⟫_ℝ -
        (ε * σ_a_g g x (T t x) + (1 / ε) * σ_s_g g x (T t x)) * angQ (I_g g t x) Ω =
      ε * (σ_a2 g x (T t x) * B_g g (T t x) - σ_a1 g x (T t x) * angRho (I_g g t x)) -
        ⟪Ω.1, angR (I_g g t x)⟫_ℝ /
          (grid.groupInt g (fun ν ↦ (1 / (ε * σ_a x ν (T t x) + σ_s x ν (T t x) / ε)) *
            dimensionlessPlanckDerivT ν (T t x)) / grid.groupPlanckDerivT g (T t x)) -
        (ε * σ_a_g g x (T t x) + σ_s_g g x (T t x) / ε) * angQ (I_g g t x) Ω by ring]
  · constructor <;> intro h
    · calc ε * C_v * deriv (fun s ↦ T s x) t
          = ε * (C_v * deriv (fun s ↦ T s x) t) := by ring
        _ = ε * (4 * Real.pi * (1 / ε) * 1 * ∑ g : Fin G,
              ε * (σ_a1 g x (T t x) * angRho (I_g g t x) -
                σ_a2 g x (T t x) * B_g g (T t x))) := by rw [h]
        _ = _ := by field_simp [hε0]
    · calc C_v * deriv (fun s ↦ T s x) t
          = (1 / ε) * (ε * C_v * deriv (fun s ↦ T s x) t) := by field_simp [hε0]
        _ = (1 / ε) * (4 * Real.pi * ∑ g : Fin G,
              ε * (σ_a1 g x (T t x) * angRho (I_g g t x) -
                σ_a2 g x (T t x) * B_g g (T t x))) := by rw [h]
        _ = _ := by ring

/-- Exact finite-`ε` zeroth-moment equation in the FDDL regime (eq. 4.22, `main.tex` L1198–1200):
`∂_t ρ_g + (1 / (3ε)) ∇ · R_g = σ^2_{a,g} B_g - σ^1_{a,g} ρ_g`. -/
theorem decomposed_fddl_zeroth_moment {G : ℕ}
    {ε C_v : ℝ} (hε : ε ≠ 0)
    {σ_a1 σ_a2 σ_a_g σ_s_g σ_t : Fin G → Space3 → ℝ → ℝ} {B_g : Fin G → ℝ → ℝ}
    {I_g : Fin G → ℝ → Space3 → Sphere3 → ℝ} {T : ℝ → Space3 → ℝ}
    {t : ℝ} {x : Space3}
    (hsol : SolvesDecomposedMultiGroup (1 / ε) 1 C_v ε (1 / ε)
      σ_a1 σ_a2 σ_a_g σ_s_g σ_t B_g I_g T t x)
    (g : Fin G)
    (ht : SphereTimeReg (fun s Ω ↦ I_g g s x Ω) t)
    (hx : SphereSpaceReg (fun y Ω ↦ I_g g t y Ω) x) :
    deriv (fun s ↦ angRho (I_g g s x)) t +
        (1 / (3 * ε)) * pointwiseDiv (fun y ↦ angR (I_g g t y)) x =
      σ_a2 g x (T t x) * B_g g (T t x) - σ_a1 g x (T t x) * angRho (I_g g t x) := by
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
  have hQ_int : Integrable (angQ (I_g g t x)) (sphereMeasure 3) :=
    integrable_angQ_of_cont_fddl hcont_x
  have hLHS : angAvg (fun Ω ↦ ε * deriv (fun s ↦ I_g g s x Ω) t +
        ⟪Ω.1, gradient (fun y ↦ I_g g t y Ω) x⟫_ℝ) =
      ε * deriv (fun s ↦ angRho (I_g g s x)) t +
        (1 / 3 : ℝ) * pointwiseDiv (fun y ↦ angR (I_g g t y)) x := by
    rw [angAvg_add (hdt_int.const_mul ε) hgrad_int, angAvg_const_mul,
      angAvg_inner_gradient_ang_decomp hx]
    congr 2
    simp_rw [angRho_def]
    exact (hasDerivAt_angAvg ht).deriv.symm
  let c₀ := ε * σ_a2 g x (T t x) * B_g g (T t x) - ε * σ_a1 g x (T t x) * angRho (I_g g t x)
  have hR_int : Integrable (fun Ω : Sphere3 ↦
      (ε + 1 / ε) * σ_t g x (T t x) * ⟪Ω.1, angR (I_g g t x)⟫_ℝ) (sphereMeasure 3) :=
    (integrable_sphere_inner _).const_mul _
  have hQ_int' : Integrable (fun Ω : Sphere3 ↦
      (ε * σ_a_g g x (T t x) + (1 / ε) * σ_s_g g x (T t x)) * angQ (I_g g t x) Ω)
      (sphereMeasure 3) := hQ_int.const_mul _
  have hRHS : angAvg (fun Ω ↦
        (c₀ - (ε + 1 / ε) * σ_t g x (T t x) * ⟪Ω.1, angR (I_g g t x)⟫_ℝ) -
        (ε * σ_a_g g x (T t x) + (1 / ε) * σ_s_g g x (T t x)) * angQ (I_g g t x) Ω) =
      ε * (σ_a2 g x (T t x) * B_g g (T t x) - σ_a1 g x (T t x) * angRho (I_g g t x)) := by
    rw [angAvg_sub (f := fun Ω ↦ c₀ - (ε + 1 / ε) * σ_t g x (T t x) *
          ⟪Ω.1, angR (I_g g t x)⟫_ℝ) ((integrable_const c₀).sub hR_int) hQ_int',
      angAvg_sub (integrable_const c₀) hR_int, angAvg_const,
      angAvg_const_mul, angAvg_inner, mul_zero, sub_zero,
      angAvg_const_mul, angAvg_angQ_eq_zero (integrable_of_continuous_sphere3 hcont_x),
      mul_zero, sub_zero]
    dsimp only [c₀]; ring
  have heq : (fun Ω : Sphere3 ↦ ε * deriv (fun s ↦ I_g g s x Ω) t +
        ⟪Ω.1, gradient (fun y ↦ I_g g t y Ω) x⟫_ℝ) =
      fun Ω ↦ (c₀ - (ε + 1 / ε) * σ_t g x (T t x) * ⟪Ω.1, angR (I_g g t x)⟫_ℝ) -
        (ε * σ_a_g g x (T t x) + (1 / ε) * σ_s_g g x (T t x)) * angQ (I_g g t x) Ω :=
    funext fun Ω ↦ by dsimp only [c₀]; simpa [one_div_one_div] using hteq Ω
  have hav : ε * deriv (fun s ↦ angRho (I_g g s x)) t +
        (1 / 3 : ℝ) * pointwiseDiv (fun y ↦ angR (I_g g t y)) x =
      ε * (σ_a2 g x (T t x) * B_g g (T t x) - σ_a1 g x (T t x) * angRho (I_g g t x)) := by
    rw [← hLHS, heq, hRHS]
  calc deriv (fun s ↦ angRho (I_g g s x)) t +
          (1 / (3 * ε)) * pointwiseDiv (fun y ↦ angR (I_g g t y)) x
      = (1 / ε) * (ε * deriv (fun s ↦ angRho (I_g g s x)) t +
          (1 / 3 : ℝ) * pointwiseDiv (fun y ↦ angR (I_g g t y)) x) := by field_simp [hε]
    _ = (1 / ε) * (ε * (σ_a2 g x (T t x) * B_g g (T t x) -
          σ_a1 g x (T t x) * angRho (I_g g t x))) := by rw [hav]
    _ = _ := by field_simp [hε]

/-- Exact finite-`ε` second-moment identity for `K_{Q_g} = ⟨Ω_i Ω_j Q_g⟩` in the FDDL regime
(eqs. 4.19–4.20, `main.tex` L1176–1188). -/
theorem decomposed_fddl_KQ_id {G : ℕ}
    {ε C_v : ℝ} (hε : ε ≠ 0)
    {σ_a1 σ_a2 σ_a_g σ_s_g σ_t : Fin G → Space3 → ℝ → ℝ} {B_g : Fin G → ℝ → ℝ}
    {I_g : Fin G → ℝ → Space3 → Sphere3 → ℝ} {T : ℝ → Space3 → ℝ}
    {t : ℝ} {x : Space3}
    (hsol : SolvesDecomposedMultiGroup (1 / ε) 1 C_v ε (1 / ε)
      σ_a1 σ_a2 σ_a_g σ_s_g σ_t B_g I_g T t x)
    (g : Fin G)
    (hx : SphereSpaceReg (fun y Ω ↦ I_g g t y Ω) x) (i j : Fin 3) :
    (ε ^ 2 * σ_a_g g x (T t x) + σ_s_g g x (T t x)) * angSecondMoment (angQ (I_g g t x)) i j =
      (if i = j then (1 / 3 : ℝ) else 0) *
          (ε ^ 2 * (σ_a2 g x (T t x) * B_g g (T t x) - σ_a1 g x (T t x) * angRho (I_g g t x))) -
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
  let c₀ := ε ^ 2 * (σ_a2 g x (T t x) * B_g g (T t x) - σ_a1 g x (T t x) * angRho (I_g g t x))
  let cR := (ε ^ 2 + 1) * σ_t g x (T t x)
  let cQ := ε ^ 2 * σ_a_g g x (T t x) + σ_s_g g x (T t x)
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
      _ = (ε * φ Ω) * (ε * σ_a2 g x (T t x) * B_g g (T t x) -
            ε * σ_a1 g x (T t x) * angRho (I_g g t x) -
            (ε + 1 / ε) * σ_t g x (T t x) * ⟪Ω.1, angR (I_g g t x)⟫_ℝ -
            (ε * σ_a_g g x (T t x) + (1 / ε) * σ_s_g g x (T t x)) *
              angQ (I_g g t x) Ω) := hmul
      _ = _ := by field_simp [hε]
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
    angAvg_triple_coord_inner_eq_zero_fddl, mul_zero, sub_zero,
    angAvg_const_mul, ← angSecondMoment_def (angQ (I_g g t x)) i j] at hav
  dsimp only [c₀, cQ] at hav
  linarith

/-- Second-moment vanishing `K_{Q_g} → 0` as `ε → 0⁺` in the FDDL regime
(eqs. 4.19–4.20, `main.tex` L1176–1188), assuming `σ_{s,g}` has a nonzero limit `σs0 ≠ 0`,
`σ_{a,g}` is bounded, and transport and absorption source terms remain bounded. -/
theorem decomposed_fddl_KQ_tendsto {G : ℕ} {C_v : ℝ}
    {σ_a1_ε σ_a2_ε σ_a_g_ε σ_s_g_ε σ_t_ε : ℝ → Fin G → Space3 → ℝ → ℝ}
    {B_g : Fin G → ℝ → ℝ} {I_g_ε : ℝ → Fin G → ℝ → Space3 → Sphere3 → ℝ}
    {T_ε : ℝ → ℝ → Space3 → ℝ} {t : ℝ} {x : Space3} (g : Fin G) (i j : Fin 3)
    {σs0 : ℝ} (hσs0 : σs0 ≠ 0)
    (hσs_lim : Tendsto (fun ε ↦ σ_s_g_ε ε g x (T_ε ε t x)) (𝓝[>] 0) (𝓝 σs0))
    (hσa_bdd : ∃ Ma : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ‖σ_a_g_ε ε g x (T_ε ε t x)‖ ≤ Ma)
    (hsol : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      SolvesDecomposedMultiGroup (1 / ε) 1 C_v ε (1 / ε)
        (σ_a1_ε ε) (σ_a2_ε ε) (σ_a_g_ε ε) (σ_s_g_ε ε) (σ_t_ε ε) B_g (I_g_ε ε) (T_ε ε) t x)
    (hreg : ∀ᶠ ε in 𝓝[>] (0 : ℝ), SphereSpaceReg (fun y Ω ↦ I_g_ε ε g t y Ω) x)
    (hsrc_bdd : ∃ M₁ : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ‖σ_a1_ε ε g x (T_ε ε t x) * angRho (I_g_ε ε g t x) -
        σ_a2_ε ε g x (T_ε ε t x) * B_g g (T_ε ε t x)‖ ≤ M₁)
    (htrans_bdd : ∃ M₂ : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ Ω : Sphere3,
      ‖ε * deriv (fun s ↦ I_g_ε ε g s x Ω) t +
        ⟪Ω.1, gradient (fun y ↦ I_g_ε ε g t y Ω) x⟫_ℝ‖ ≤ M₂) :
    Tendsto (fun ε ↦ angSecondMoment (angQ (I_g_ε ε g t x)) i j) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨Ma, hMa⟩ := hσa_bdd
  obtain ⟨M₁, hM₁⟩ := hsrc_bdd
  obtain ⟨M₂, hM₂⟩ := htrans_bdd
  have hε0 : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 0) :=
    continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds
  have hε2_0 : Tendsto (fun ε : ℝ ↦ ε ^ 2) (𝓝[>] 0) (𝓝 0) := by
    simpa using hε0.pow 2
  have hσa_term : Tendsto (fun ε ↦ ε ^ 2 * σ_a_g_ε ε g x (T_ε ε t x)) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa using hε2_0.mul (tendsto_const_nhds (x := max Ma 0)))
    filter_upwards [hMa] with ε ha
    rw [norm_mul, Real.norm_of_nonneg (sq_nonneg ε)]
    exact mul_le_mul_of_nonneg_left (ha.trans (le_max_left _ _)) (sq_nonneg ε)
  have hden_lim : Tendsto (fun ε ↦ ε ^ 2 * σ_a_g_ε ε g x (T_ε ε t x) + σ_s_g_ε ε g x (T_ε ε t x))
      (𝓝[>] 0) (𝓝 σs0) := by
    simpa using hσa_term.add hσs_lim
  have hsrc : Tendsto (fun ε ↦ ε ^ 2 * (σ_a2_ε ε g x (T_ε ε t x) * B_g g (T_ε ε t x) -
      σ_a1_ε ε g x (T_ε ε t x) * angRho (I_g_ε ε g t x))) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa using hε2_0.mul (tendsto_const_nhds (x := max M₁ 0)))
    filter_upwards [hM₁] with ε h1
    rw [norm_mul, Real.norm_of_nonneg (sq_nonneg ε), norm_sub_rev]
    exact mul_le_mul_of_nonneg_left (h1.trans (le_max_left _ _)) (sq_nonneg ε)
  have hrem : Tendsto (fun ε ↦ ε * angAvg (fun Ω ↦ (Ω.1.ofLp i * Ω.1.ofLp j) *
      (ε * deriv (fun s ↦ I_g_ε ε g s x Ω) t +
        ⟪Ω.1, gradient (fun y ↦ I_g_ε ε g t y Ω) x⟫_ℝ))) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa using hε0.mul (tendsto_const_nhds (x := max M₂ 0)))
    filter_upwards [self_mem_nhdsWithin, hM₂] with ε (hε : 0 < ε) h2
    rw [norm_mul, Real.norm_of_nonneg hε.le]
    refine mul_le_mul_of_nonneg_left (norm_angAvg_le_fddl (le_max_right M₂ 0) fun Ω ↦ ?_) hε.le
    rw [norm_mul, norm_mul]
    have hci : ‖Ω.1.ofLp i‖ ≤ 1 := by
      calc ‖Ω.1.ofLp i‖ ≤ ‖Ω.1‖ := PiLp.norm_apply_le Ω.1 i
        _ = 1 := mem_sphere_zero_iff_norm.mp Ω.2
    have hcj : ‖Ω.1.ofLp j‖ ≤ 1 := by
      calc ‖Ω.1.ofLp j‖ ≤ ‖Ω.1‖ := PiLp.norm_apply_le Ω.1 j
        _ = 1 := mem_sphere_zero_iff_norm.mp Ω.2
    calc ‖Ω.1.ofLp i‖ * ‖Ω.1.ofLp j‖ * ‖ε * deriv (fun s ↦ I_g_ε ε g s x Ω) t +
            ⟪Ω.1, gradient (fun y ↦ I_g_ε ε g t y Ω) x⟫_ℝ‖
        ≤ 1 * 1 * max M₂ 0 := mul_le_mul (mul_le_mul hci hcj (norm_nonneg _) zero_le_one)
            ((h2 Ω).trans (le_max_left _ _)) (norm_nonneg _) (by positivity)
      _ = max M₂ 0 := by ring
  have hnum : Tendsto (fun ε ↦ (ε ^ 2 * σ_a_g_ε ε g x (T_ε ε t x) + σ_s_g_ε ε g x (T_ε ε t x)) *
      angSecondMoment (angQ (I_g_ε ε g t x)) i j) (𝓝[>] 0) (𝓝 0) := by
    have hcomb := ((tendsto_const_nhds (x := if i = j then (1 / 3 : ℝ) else 0)).mul hsrc).sub hrem
    rw [mul_zero, sub_zero] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [self_mem_nhdsWithin, hsol, hreg] with ε (hε : 0 < ε) hε_sol hε_reg
    exact (decomposed_fddl_KQ_id hε.ne' hε_sol g hε_reg i j).symm
  have hdiv := hnum.div hden_lim hσs0
  rw [zero_div] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [hden_lim.eventually_ne hσs0] with ε hne
  exact mul_div_cancel_left₀ _ hne

/-- Exact finite-`ε` first-moment flux identity in the FDDL regime (eq. 4.21,
`main.tex` L1189–1192). -/
theorem decomposed_fddl_first_moment_eq {G : ℕ} (grid : FreqGrid G)
    {ε C_v : ℝ} (hε : 0 < ε)
    {σ_a1 σ_a2 σ_a_g σ_s_g : Fin G → Space3 → ℝ → ℝ}
    {σ_a σ_s : Space3 → ℝ → ℝ → ℝ} {B_g : Fin G → ℝ → ℝ}
    {I_g : Fin G → ℝ → Space3 → Sphere3 → ℝ} {T : ℝ → Space3 → ℝ}
    {t : ℝ} {x : Space3} (g : Fin G) (hT : 0 < T t x)
    (hD_ne : grid.groupInt g (fun ν ↦ (1 / (ε ^ 2 * σ_a x ν (T t x) + σ_s x ν (T t x))) *
      dimensionlessPlanckDerivT ν (T t x)) ≠ 0)
    (hsol : SolvesDecomposedMultiGroup (1 / ε) 1 C_v ε (1 / ε) σ_a1 σ_a2 σ_a_g σ_s_g
      (fun g' y τ ↦ decomposedTotalOpacity grid g' ε (1 / ε)
        (fun ν ↦ σ_a y ν τ) (fun ν ↦ σ_s y ν τ) τ) B_g I_g T t x)
    (ht : SphereTimeReg (fun s Ω ↦ I_g g s x Ω) t)
    (hx : SphereSpaceReg (fun y Ω ↦ I_g g t y Ω) x) :
    -(1 / ε) • angR (I_g g t x) =
      (grid.groupInt g (fun ν ↦ (1 / (ε ^ 2 * σ_a x ν (T t x) + σ_s x ν (T t x))) *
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
  let D_g := grid.groupInt g (fun ν ↦ (1 / (ε ^ 2 * σ_a x ν (T t x) + σ_s x ν (T t x))) *
    dimensionlessPlanckDerivT ν (T t x)) / grid.groupPlanckDerivT g (T t x)
  have hD_pos_ne : D_g ≠ 0 := div_ne_zero hD_ne (grid.groupPlanckDerivT_pos g hT).ne'
  let c₀ := ε * (σ_a2 g x (T t x) * B_g g (T t x) - σ_a1 g x (T t x) * angRho (I_g g t x))
  let cR := (ε + 1 / ε) * decomposedTotalOpacity grid g ε (1 / ε)
    (fun ν ↦ σ_a x ν (T t x)) (fun ν ↦ σ_s x ν (T t x)) (T t x)
  let cQ := ε * σ_a_g g x (T t x) + (1 / ε) * σ_s_g g x (T t x)
  have hcR : cR = (1 / ε) / D_g := by
    dsimp only [cR, D_g]
    rw [fddl_totalOpacity_mul_eq grid g hε, fddl_diffCoeff_eq grid g hε]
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
  rw [angAvgVec_add_fddl hL1 hL2,
    angAvgVec_sub_fddl (v₁ := fun Ω ↦ c₀ • Ω.1 - cR • (⟪Ω.1, angR (I_g g t x)⟫_ℝ • Ω.1))
      (hR1.sub hR2) hR3,
    angAvgVec_sub_fddl hR1 hR2,
    angAvgVec_const_smul_sphere, angAvgVec_const_smul_fddl, angAvgVec_inner_smul_self,
    angAvgVec_const_smul_fddl,
    angAvgVec_angQ_smul_sphere (integrable_of_continuous_sphere3 hcont_x),
    smul_zero, sub_zero, zero_sub, angAvgVec_inner_gradient_ang_decomp hx] at hav
  have hdtR : angAvgVec (fun Ω : Sphere3 ↦ (ε * deriv (fun s ↦ I_g g s x Ω) t) • Ω.1) =
      (ε / 3) • deriv (fun s ↦ angR (I_g g s x)) t := by
    have h1 : (fun Ω : Sphere3 ↦ (ε * deriv (fun s ↦ I_g g s x Ω) t) • Ω.1) =
        fun Ω ↦ ε • (deriv (fun s ↦ I_g g s x Ω) t • Ω.1) := funext fun Ω ↦ mul_smul _ _ _
    rw [h1, angAvgVec_const_smul_fddl, (hasDerivAt_angR ht).deriv, smul_smul]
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

/-- FDDL-regime scaled flux limit (eq. 4.21, `main.tex` L1189–1192):
as `ε → 0⁺`, `(1/ε) ((1/3) R_g) → -(1/3) (1 / σ'_{s,g}(y, T0)) ∇ρ0_g`. -/
theorem decomposed_fddl_flux_tendsto {G : ℕ} (grid : FreqGrid G) {C_v : ℝ}
    {σ_a1_ε σ_a2_ε σ_a_g_ε σ_s_g_ε : ℝ → Fin G → Space3 → ℝ → ℝ}
    {σ_a σ_s : Space3 → ℝ → ℝ → ℝ} {B_g : Fin G → ℝ → ℝ}
    {I_g_ε : ℝ → Fin G → ℝ → Space3 → Sphere3 → ℝ}
    {T_ε : ℝ → ℝ → Space3 → ℝ} {T0 : ℝ → Space3 → ℝ}
    {ρ0 : Fin G → ℝ → Space3 → ℝ}
    {t : ℝ} {y : Space3} (g : Fin G) (hT0 : 0 < T0 t y)
    (hT_lim : Tendsto (fun ε ↦ T_ε ε t y) (𝓝[>] 0) (𝓝 (T0 t y)))
    (hsol : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      SolvesDecomposedMultiGroup (1 / ε) 1 C_v ε (1 / ε)
        (σ_a1_ε ε) (σ_a2_ε ε) (σ_a_g_ε ε) (σ_s_g_ε ε)
        (fun g' z τ ↦ decomposedTotalOpacity grid g' ε (1 / ε)
          (fun ν ↦ σ_a z ν τ) (fun ν ↦ σ_s z ν τ) τ) B_g (I_g_ε ε) (T_ε ε) t y)
    (hreg : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      SphereTimeReg (fun s Ω ↦ I_g_ε ε g s y Ω) t ∧
      SphereSpaceReg (fun z Ω ↦ I_g_ε ε g t z Ω) y)
    (hW_meas : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      AEStronglyMeasurable (fun ν ↦ 1 / (ε ^ 2 * σ_a y ν (T_ε ε t y) + σ_s y ν (T_ε ε t y)))
        (volume.restrict (Ioc (grid.lo g) (grid.hi g))))
    (hW_bound : ∃ M : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ ν ∈ Ioc (grid.lo g) (grid.hi g),
      ‖1 / (ε ^ 2 * σ_a y ν (T_ε ε t y) + σ_s y ν (T_ε ε t y))‖ ≤ M)
    (hW_lim : ∀ ν ∈ Ioc (grid.lo g) (grid.hi g),
      Tendsto (fun ε ↦ 1 / (ε ^ 2 * σ_a y ν (T_ε ε t y) + σ_s y ν (T_ε ε t y))) (𝓝[>] 0)
        (𝓝 (1 / σ_s y ν (T0 t y))))
    (hD0_ne : grid.groupInt g (fun ν ↦ (1 / σ_s y ν (T0 t y)) *
      dimensionlessPlanckDerivT ν (T0 t y)) ≠ 0)
    (hgrad_lim : Tendsto (fun ε ↦ gradient (fun z ↦ angRho (I_g_ε ε g t z)) y) (𝓝[>] 0)
      (𝓝 (gradient (fun z ↦ ρ0 g t z) y)))
    (hdivQ_lim : Tendsto (fun ε ↦ divSecondMoment (fun z ↦ angQ (I_g_ε ε g t z)) y)
      (𝓝[>] 0) (𝓝 0))
    (hdtR_lim : Tendsto (fun ε ↦ ε • deriv (fun s ↦ angR (I_g_ε ε g s y)) t)
      (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun ε ↦ (1 / ε) • ((1 / 3 : ℝ) • angR (I_g_ε ε g t y))) (𝓝[>] 0)
      (𝓝 (-((1 / 3 : ℝ) * fddlScatterOpacityInv grid g (fun ν ↦ σ_s y ν (T0 t y)) (T0 t y)) •
        gradient (fun z ↦ ρ0 g t z) y)) := by
  have hnum_lim : Tendsto (fun ε ↦ grid.groupInt g (fun ν ↦
      (1 / (ε ^ 2 * σ_a y ν (T_ε ε t y) + σ_s y ν (T_ε ε t y))) *
        dimensionlessPlanckDerivT ν (T_ε ε t y))) (𝓝[>] 0)
      (𝓝 (grid.groupInt g (fun ν ↦ (1 / σ_s y ν (T0 t y)) *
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
  have hD_lim : Tendsto (fun ε ↦ grid.groupInt g (fun ν ↦
      (1 / (ε ^ 2 * σ_a y ν (T_ε ε t y) + σ_s y ν (T_ε ε t y))) *
        dimensionlessPlanckDerivT ν (T_ε ε t y)) / grid.groupPlanckDerivT g (T_ε ε t y))
      (𝓝[>] 0) (𝓝 (fddlScatterOpacityInv grid g (fun ν ↦ σ_s y ν (T0 t y)) (T0 t y))) := by
    rw [fddlScatterOpacityInv_def]
    exact hnum_lim.div hden_lim (grid.groupPlanckDerivT_pos g hT0).ne'
  have hvec_lim : Tendsto (fun ε ↦ gradient (fun z ↦ angRho (I_g_ε ε g t z)) y +
      (3 : ℝ) • divSecondMoment (fun z ↦ angQ (I_g_ε ε g t z)) y +
      ε • deriv (fun s ↦ angR (I_g_ε ε g s y)) t) (𝓝[>] 0)
      (𝓝 (gradient (fun z ↦ ρ0 g t z) y)) := by
    simpa using (hgrad_lim.add ((tendsto_const_nhds (x := (3 : ℝ))).smul hdivQ_lim)).add hdtR_lim
  have hlim := ((tendsto_const_nhds (x := (1 / 3 : ℝ)).mul hD_lim).neg).smul hvec_lim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hT_lim.eventually (isOpen_Ioi.mem_nhds hT0),
    hnum_lim.eventually_ne hD0_ne, hsol, hreg] with ε (hε : 0 < ε) hTε hDε hε_sol hε_reg
  have hfm := decomposed_fddl_first_moment_eq grid hε g hTε hDε hε_sol hε_reg.1 hε_reg.2
  have hmul := congrArg (fun v : Space3 ↦ (1 / 3 : ℝ) • v) hfm
  simp only [smul_smul] at hmul
  simp only [neg_smul, smul_smul]
  rw [← hmul, ← neg_smul]; congr 1; ring

/-- Frequency-dependent diffusion limit (FDDL) of the decomposed multi-group system
(eqs. 4.23–4.24, `main.tex` L1202–1222). -/
theorem decomposed_fddl_limit {G : ℕ} (grid : FreqGrid G) {C_v : ℝ}
    {σ_a1_ε σ_a2_ε σ_a_g_ε σ_s_g_ε : ℝ → Fin G → Space3 → ℝ → ℝ}
    {σ_a1_lim σ_a2_lim : Fin G → Space3 → ℝ → ℝ}
    {σ_a σ_s : Space3 → ℝ → ℝ → ℝ} {B_g : Fin G → ℝ → ℝ}
    {I_g_ε : ℝ → Fin G → ℝ → Space3 → Sphere3 → ℝ}
    {T_ε : ℝ → ℝ → Space3 → ℝ} {T0 : ℝ → Space3 → ℝ}
    {ρ0 : Fin G → ℝ → Space3 → ℝ}
    {t r : ℝ} {x : Space3} (hr : 0 < r)
    (hT0_pos_x : ∀ y ∈ Metric.ball x r, 0 < T0 t y)
    (hT_lim : ∀ y ∈ Metric.ball x r, Tendsto (fun ε ↦ T_ε ε t y) (𝓝[>] 0) (𝓝 (T0 t y)))
    (hsol : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ y ∈ Metric.ball x r,
      SolvesDecomposedMultiGroup (1 / ε) 1 C_v ε (1 / ε)
        (σ_a1_ε ε) (σ_a2_ε ε) (σ_a_g_ε ε) (σ_s_g_ε ε)
        (fun g' z τ ↦ decomposedTotalOpacity grid g' ε (1 / ε)
          (fun ν ↦ σ_a z ν τ) (fun ν ↦ σ_s z ν τ) τ)
        B_g (I_g_ε ε) (T_ε ε) t y)
    (hreg : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ g : Fin G, ∀ y ∈ Metric.ball x r,
      SphereTimeReg (fun s Ω ↦ I_g_ε ε g s y Ω) t ∧
      SphereSpaceReg (fun z Ω ↦ I_g_ε ε g t z Ω) y)
    (hW_meas : ∀ g : Fin G, ∀ y ∈ Metric.ball x r, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      AEStronglyMeasurable (fun ν ↦ 1 / (ε ^ 2 * σ_a y ν (T_ε ε t y) + σ_s y ν (T_ε ε t y)))
        (volume.restrict (Ioc (grid.lo g) (grid.hi g))))
    (hW_bound : ∀ g : Fin G, ∀ y ∈ Metric.ball x r, ∃ M : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∀ ν ∈ Ioc (grid.lo g) (grid.hi g),
        ‖1 / (ε ^ 2 * σ_a y ν (T_ε ε t y) + σ_s y ν (T_ε ε t y))‖ ≤ M)
    (hW_lim : ∀ g : Fin G, ∀ y ∈ Metric.ball x r, ∀ ν ∈ Ioc (grid.lo g) (grid.hi g),
      Tendsto (fun ε ↦ 1 / (ε ^ 2 * σ_a y ν (T_ε ε t y) + σ_s y ν (T_ε ε t y))) (𝓝[>] 0)
        (𝓝 (1 / σ_s y ν (T0 t y))))
    (hD0_ne : ∀ g : Fin G, ∀ y ∈ Metric.ball x r,
      grid.groupInt g (fun ν ↦ (1 / σ_s y ν (T0 t y)) *
        dimensionlessPlanckDerivT ν (T0 t y)) ≠ 0)
    (hgrad_lim : ∀ g : Fin G, ∀ y ∈ Metric.ball x r,
      Tendsto (fun ε ↦ gradient (fun z ↦ angRho (I_g_ε ε g t z)) y) (𝓝[>] 0)
        (𝓝 (gradient (fun z ↦ ρ0 g t z) y)))
    (hdivQ_lim : ∀ g : Fin G, ∀ y ∈ Metric.ball x r,
      Tendsto (fun ε ↦ divSecondMoment (fun z ↦ angQ (I_g_ε ε g t z)) y) (𝓝[>] 0) (𝓝 0))
    (hdtR_lim : ∀ g : Fin G, ∀ y ∈ Metric.ball x r,
      Tendsto (fun ε ↦ ε • deriv (fun s ↦ angR (I_g_ε ε g s y)) t) (𝓝[>] 0) (𝓝 0))
    (hflux_unif : ∀ g : Fin G, ∃ G' : Space3 → Space3 →L[ℝ] Space3,
      (∀ᶠ p : ℝ × Space3 in (𝓝[>] 0) ×ˢ 𝓝 x, HasFDerivAt
        (fun y ↦ (1 / p.1) • ((1 / 3 : ℝ) • angR (I_g_ε p.1 g t y)))
        (fderiv ℝ (fun y ↦ (1 / p.1) • ((1 / 3 : ℝ) • angR (I_g_ε p.1 g t y))) p.2) p.2) ∧
      TendstoUniformlyOnFilter
        (fun ε y ↦ fderiv ℝ (fun z ↦ (1 / ε) • ((1 / 3 : ℝ) • angR (I_g_ε ε g t z))) y)
        G' (𝓝[>] 0) (𝓝 x))
    (hrho_lim : ∀ g : Fin G,
      Tendsto (fun ε ↦ angRho (I_g_ε ε g t x)) (𝓝[>] 0) (𝓝 (ρ0 g t x)))
    (hrho_dt_lim : ∀ g : Fin G,
      Tendsto (fun ε ↦ deriv (fun s ↦ angRho (I_g_ε ε g s x)) t)
        (𝓝[>] 0) (𝓝 (deriv (fun s ↦ ρ0 g s x) t)))
    (hσa1_lim : ∀ g : Fin G,
      Tendsto (fun ε ↦ σ_a1_ε ε g x (T_ε ε t x)) (𝓝[>] 0) (𝓝 (σ_a1_lim g x (T0 t x))))
    (hσa2_lim : ∀ g : Fin G,
      Tendsto (fun ε ↦ σ_a2_ε ε g x (T_ε ε t x)) (𝓝[>] 0) (𝓝 (σ_a2_lim g x (T0 t x))))
    (hBg_lim : ∀ g : Fin G,
      Tendsto (fun ε ↦ B_g g (T_ε ε t x)) (𝓝[>] 0) (𝓝 (B_g g (T0 t x))))
    (hT_dt_lim : Tendsto (fun ε ↦ deriv (fun s ↦ T_ε ε s x) t) (𝓝[>] 0)
      (𝓝 (deriv (fun s ↦ T0 s x) t))) :
    (∀ g : Fin G,
      deriv (fun s ↦ ρ0 g s x) t -
        pointwiseDiv (fun y ↦
          ((1 / 3 : ℝ) * fddlScatterOpacityInv grid g (fun ν ↦ σ_s y ν (T0 t y)) (T0 t y)) •
          gradient (fun z ↦ ρ0 g t z) y) x =
      σ_a2_lim g x (T0 t x) * B_g g (T0 t x) - σ_a1_lim g x (T0 t x) * ρ0 g t x) ∧
    C_v * deriv (fun s ↦ T0 s x) t =
      ∑ g : Fin G, 4 * Real.pi *
        (σ_a1_lim g x (T0 t x) * ρ0 g t x - σ_a2_lim g x (T0 t x) * B_g g (T0 t x)) := by
  have hx_mem : x ∈ Metric.ball x r := Metric.mem_ball_self hr
  constructor
  · intro g
    let P_lim : Space3 → Space3 := fun y ↦
      ((1 / 3 : ℝ) * fddlScatterOpacityInv grid g (fun ν ↦ σ_s y ν (T0 t y)) (T0 t y)) •
        gradient (fun z ↦ ρ0 g t z) y
    let F_lim : Space3 → Space3 := fun y ↦
      -((1 / 3 : ℝ) * fddlScatterOpacityInv grid g (fun ν ↦ σ_s y ν (T0 t y)) (T0 t y)) •
        gradient (fun z ↦ ρ0 g t z) y
    have hF_lim : ∀ y ∈ Metric.ball x r,
        Tendsto (fun ε ↦ (1 / ε) • ((1 / 3 : ℝ) • angR (I_g_ε ε g t y))) (𝓝[>] 0)
          (𝓝 (F_lim y)) := fun y hy ↦
      decomposed_fddl_flux_tendsto grid g (hT0_pos_x y hy) (hT_lim y hy)
        (hsol.mono fun _ h ↦ h y hy) (hreg.mono fun _ h ↦ h g y hy)
        (hW_meas g y hy) (hW_bound g y hy) (hW_lim g y hy) (hD0_ne g y hy)
        (hgrad_lim g y hy) (hdivQ_lim g y hy) (hdtR_lim g y hy)
    obtain ⟨G', hF_ev, hUnif⟩ := hflux_unif g
    have hdiv_res := hasFDerivAt_and_tendsto_pointwiseDiv_of_tendstoUniformlyOnFilter
      (F := fun ε y ↦ (1 / ε) • ((1 / 3 : ℝ) • angR (I_g_ε ε g t y)))
      (F' := fun ε y ↦ fderiv ℝ (fun z ↦ (1 / ε) • ((1 / 3 : ℝ) • angR (I_g_ε ε g t z))) y)
      hUnif hF_ev (Filter.Eventually.mono (Metric.ball_mem_nhds x hr) fun y hy ↦ hF_lim y hy)
    have hzm_ev : (fun ε ↦ deriv (fun s ↦ angRho (I_g_ε ε g s x)) t +
          pointwiseDiv (fun y ↦ (1 / ε) • ((1 / 3 : ℝ) • angR (I_g_ε ε g t y))) x) =ᶠ[𝓝[>] 0]
        fun ε ↦ σ_a2_ε ε g x (T_ε ε t x) * B_g g (T_ε ε t x) -
          σ_a1_ε ε g x (T_ε ε t x) * angRho (I_g_ε ε g t x) := by
      filter_upwards [self_mem_nhdsWithin, hsol, hreg] with ε (hε : 0 < ε) hε_sol hε_reg
      have hzm := decomposed_fddl_zeroth_moment hε.ne' (hε_sol x hx_mem) g
        (hε_reg g x hx_mem).1 (hε_reg g x hx_mem).2
      have hd := differentiableAt_angR_of_spaceReg (hε_reg g x hx_mem).2
      have hd3 : DifferentiableAt ℝ (fun y ↦ (1 / 3 : ℝ) • angR (I_g_ε ε g t y)) x :=
        hd.const_smul (1 / 3 : ℝ)
      rw [pointwiseDiv_const_smul (1 / ε) hd3, pointwiseDiv_const_smul (1 / 3 : ℝ) hd]
      have hcoef : (1 / ε) * ((1 / 3 : ℝ) * pointwiseDiv (fun y ↦ angR (I_g_ε ε g t y)) x) =
          (1 / (3 * ε)) * pointwiseDiv (fun y ↦ angR (I_g_ε ε g t y)) x := by ring
      linarith
    have hLHS_lim : Tendsto (fun ε ↦ deriv (fun s ↦ angRho (I_g_ε ε g s x)) t +
          pointwiseDiv (fun y ↦ (1 / ε) • ((1 / 3 : ℝ) • angR (I_g_ε ε g t y))) x)
        (𝓝[>] 0) (𝓝 (deriv (fun s ↦ ρ0 g s x) t + pointwiseDiv F_lim x)) :=
      (hrho_dt_lim g).add hdiv_res.2
    have hRHS_lim : Tendsto (fun ε ↦ σ_a2_ε ε g x (T_ε ε t x) * B_g g (T_ε ε t x) -
          σ_a1_ε ε g x (T_ε ε t x) * angRho (I_g_ε ε g t x))
        (𝓝[>] 0) (𝓝 (σ_a2_lim g x (T0 t x) * B_g g (T0 t x) -
          σ_a1_lim g x (T0 t x) * ρ0 g t x)) :=
      ((hσa2_lim g).mul (hBg_lim g)).sub ((hσa1_lim g).mul (hrho_lim g))
    have hbal := tendsto_nhds_unique hLHS_lim (hRHS_lim.congr' hzm_ev.symm)
    have hP_eq : P_lim = fun y ↦ (-1 : ℝ) • F_lim y := funext fun y ↦ by
      dsimp only [P_lim, F_lim]
      simp only [neg_smul, smul_neg, one_smul, neg_neg]
    have hdiv_neg : pointwiseDiv P_lim x = -pointwiseDiv F_lim x := by
      rw [hP_eq, pointwiseDiv_const_smul (-1 : ℝ) hdiv_res.1.differentiableAt]; ring
    change deriv (fun s ↦ ρ0 g s x) t - pointwiseDiv P_lim x = _
    linarith
  · have hT_ev : (fun ε ↦ C_v * deriv (fun s ↦ T_ε ε s x) t) =ᶠ[𝓝[>] 0]
        fun ε ↦ ∑ g : Fin G, 4 * Real.pi *
          (σ_a1_ε ε g x (T_ε ε t x) * angRho (I_g_ε ε g t x) -
            σ_a2_ε ε g x (T_ε ε t x) * B_g g (T_ε ε t x)) := by
      filter_upwards [self_mem_nhdsWithin, hsol] with ε (hε : 0 < ε) hε_sol
      have hTeq := (solvesDecomposedMultiGroup_iff.mp (hε_sol x hx_mem)).2
      rw [hTeq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun g _ ↦ ?_
      have hε0 : ε ≠ 0 := hε.ne'
      field_simp [hε0]
    have hLHS_T : Tendsto (fun ε ↦ C_v * deriv (fun s ↦ T_ε ε s x) t) (𝓝[>] 0)
        (𝓝 (C_v * deriv (fun s ↦ T0 s x) t)) :=
      tendsto_const_nhds.mul hT_dt_lim
    have hRHS_T : Tendsto (fun ε ↦ ∑ g : Fin G, 4 * Real.pi *
          (σ_a1_ε ε g x (T_ε ε t x) * angRho (I_g_ε ε g t x) -
            σ_a2_ε ε g x (T_ε ε t x) * B_g g (T_ε ε t x))) (𝓝[>] 0)
        (𝓝 (∑ g : Fin G, 4 * Real.pi *
          (σ_a1_lim g x (T0 t x) * ρ0 g t x - σ_a2_lim g x (T0 t x) * B_g g (T0 t x)))) :=
      tendsto_finsetSum Finset.univ fun g _ ↦
        tendsto_const_nhds.mul (((hσa1_lim g).mul (hrho_lim g)).sub ((hσa2_lim g).mul (hBg_lim g)))
    exact tendsto_nhds_unique hLHS_T (hRHS_T.congr' hT_ev.symm)

/-- Absorption-coefficient weight specializations in the limiting discrete FDDL system
(`main.tex` L1223–1227 and §4.1): piecewise-constant weights `ω = 1` yield `piecewiseMean`,
temperature-derivative Planck weights yield the Rosseland-weighted absorption mean, Planck weights
yield `planckMeanAbsorb`, and the limiting inverse scattering opacity `fddlScatterOpacityInv`
coincides with the temperature-derivative Planck weighted mean of `1 / σ_s` (and recovers `1 / c`
for group-constant scattering opacity `σ_s = c ≠ 0`). -/
theorem decomposed_fddl_piecewise_coeff {G : ℕ} (grid : FreqGrid G) (g : Fin G)
    (σ_a σ_s : ℝ → ℝ) {T : ℝ} (hT : 0 < T) :
    weightedAbsorb grid g (fun _ ↦ (1 : ℝ)) σ_a = piecewiseMean grid g σ_a ∧
    weightedAbsorb grid g (fun ν ↦ dimensionlessPlanckDerivT ν T /
        ((grid.width g)⁻¹ * grid.groupPlanckDerivT g T)) σ_a =
      grid.groupInt g (fun ν ↦ σ_a ν * dimensionlessPlanckDerivT ν T) /
        grid.groupPlanckDerivT g T ∧
    weightedAbsorb grid g (fun ν ↦ dimensionlessPlanck ν T /
        ((grid.width g)⁻¹ * grid.groupPlanck g T)) σ_a =
      planckMeanAbsorb grid g σ_a T ∧
    fddlScatterOpacityInv grid g σ_s T =
      weightedAbsorb grid g (fun ν ↦ dimensionlessPlanckDerivT ν T /
        ((grid.width g)⁻¹ * grid.groupPlanckDerivT g T)) (fun ν ↦ 1 / σ_s ν) ∧
    (∀ c : ℝ, c ≠ 0 → fddlScatterOpacityInv grid g (fun _ ↦ c) T = 1 / c) := by
  refine ⟨weightedAbsorb_one grid g σ_a, weightedAbsorb_rosseland grid g σ_a hT,
    weightedAbsorb_planck grid g σ_a hT, ?_, ?_⟩
  · rw [weightedAbsorb_rosseland grid g (fun ν ↦ 1 / σ_s ν) hT, fddlScatterOpacityInv_def]
  · intro c _
    rw [fddlScatterOpacityInv_def, grid.groupInt_const_mul, ← FreqGrid.groupPlanckDerivT_def]
    exact mul_div_cancel_right₀ (1 / c) (grid.groupPlanckDerivT_pos g hT).ne'

end Papers.arxiv_2211_16695

end
