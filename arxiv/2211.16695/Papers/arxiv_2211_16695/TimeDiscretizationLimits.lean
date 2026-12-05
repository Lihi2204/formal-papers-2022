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

public import Papers.arxiv_2211_16695.TimeDiscretization

import PaperLib.Analysis.ParabolicCauchyRegularity.DivergenceSystem
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.Gradient

/-!
# Semi-Discrete Asymptotic-Preserving Diffusion Limits (`arXiv:2211.16695v1`, Secs. 5.2–5.3)

Formalization of Sections 5.2 and 5.3 of Zhang, Song, Shi, and Tang, *A fully asymptotic preserving
decomposed multi-group method for the frequency-dependent radiative transfer equations*
(`arXiv:2211.16695v1`), on canonical `Space3` / `Sphere3` carriers:

- **Section 5.2** (gray radiation diffusion regime of `(5.2)`, `L_a = L_s = 1/ε`, eqs. 5.4–5.12):
  leading-order balance (`semiDiscrete_gray_eq5_4_id`, `semiDiscrete_gray_eq5_4`), valid
  equilibrium closures (`semiDiscrete_gray_rho_tendsto_equalWeights`,
  `semiDiscrete_gray_planckWeights_unique`), repaired energy conservation
  (`semiDiscrete_gray_energy_conservation`), second-moment vanishing of the updated `Q`-part
  (`semiDiscrete_gray_KQ_next_tendsto`), scaled first-moment flux limit
  (`semiDiscrete_gray_flux_tendsto`), and the limiting semi-discrete gray diffusion equations
  (5.11)–(5.12) (`semiDiscrete_gray_ap_limit`).
- **Section 5.3** (frequency-dependent diffusion regime of `(5.2)`, `L_a = ε`, `L_s = 1/ε`,
  eqs. 5.13–5.17): second-moment vanishing (`semiDiscrete_fddl_KQ_next_tendsto`), scaled
  first-moment flux limit (`semiDiscrete_fddl_flux_tendsto`), and the limiting semi-discrete FDDL
  system (`semiDiscrete_fddl_ap_limit`), parameterized by `T_arg` to encompass both `T^{n+1}`
  (eq. 5.15) and `T_r^{n+1}` (eqs. 5.16–5.17).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2211_16695

open MeasureTheory Set Filter KineticTransport TauCeti.PDE
open scoped InnerProductSpace Topology

/-! ### Helper lemmas -/

private lemma norm_angAvg_le {f : Sphere3 → ℝ} {M : ℝ}
    (hf_int : Integrable f (sphereMeasure 3)) (hM : ∀ Ω : Sphere3, ‖f Ω‖ ≤ M) :
    ‖angAvg f‖ ≤ M := by
  rw [angAvg_def, norm_mul, Real.norm_of_nonneg (by positivity)]
  have hpi : 4 * Real.pi ≠ 0 := by positivity
  calc (4 * Real.pi)⁻¹ * ‖∫ Ω, f Ω ∂sphereMeasure 3‖
      ≤ (4 * Real.pi)⁻¹ * ∫ Ω, ‖f Ω‖ ∂sphereMeasure 3 :=
        mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)
    _ ≤ (4 * Real.pi)⁻¹ * ∫ _ : Sphere3, M ∂sphereMeasure 3 :=
        mul_le_mul_of_nonneg_left
          (integral_mono_ae hf_int.norm (integrable_const M) (ae_of_all _ hM)) (by positivity)
    _ = M := by
        rw [integral_const, smul_eq_mul, ← sphereArea_def, sphereArea_three]; field_simp [hpi]

private lemma angAvg_triple_coord_inner_eq_zero (i j : Fin 3) (w : Space3) :
    angAvg (fun Ω : Sphere3 ↦ (Ω.1.ofLp i * Ω.1.ofLp j) * ⟪Ω.1, w⟫_ℝ) = 0 := by
  simpa [EuclideanSpace.inner_single_right] using angAvg_triple_inner_eq_zero
    (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) w

private lemma totalOpacity_mul_eq {G : ℕ} (grid : FreqGrid G) (g : Fin G)
    {ε L_a T : ℝ} (hε : 0 < ε) (hL : 0 < L_a) (σ_a σ_s : ℝ → ℝ) :
    (L_a + 1 / ε) * decomposedTotalOpacity grid g L_a (1 / ε) σ_a σ_s T =
      1 / (ε * (grid.groupInt g (fun ν ↦ (1 / (ε * L_a * σ_a ν + σ_s ν)) *
        dimensionlessPlanckDerivT ν T) / grid.groupPlanckDerivT g T)) := by
  have hsum : (L_a + 1 / ε : ℝ) ≠ 0 := by positivity
  rw [decomposedTotalOpacity_def, mul_div_assoc', mul_inv_cancel₀ hsum]
  congr 1
  have hcongr : grid.groupInt g (fun ν ↦ (1 / (L_a * σ_a ν + (1 / ε) * σ_s ν)) *
        dimensionlessPlanckDerivT ν T) =
      ε * grid.groupInt g (fun ν ↦ (1 / (ε * L_a * σ_a ν + σ_s ν)) *
        dimensionlessPlanckDerivT ν T) := by
    rw [← grid.groupInt_const_mul]
    refine grid.groupInt_congr g fun ν _ ↦ ?_
    have hε0 : ε ≠ 0 := hε.ne'
    by_cases hσ : ε * L_a * σ_a ν + σ_s ν = 0
    · have h0 : L_a * σ_a ν + (1 / ε) * σ_s ν = 0 :=
        mul_left_cancel₀ hε0 (by
          have : ε * (L_a * σ_a ν + (1 / ε) * σ_s ν) = ε * L_a * σ_a ν + σ_s ν := by
            field_simp [hε0]
          rw [this, hσ, mul_zero])
      rw [hσ, h0, div_zero, zero_mul, mul_zero]
    · field_simp [hε0, hσ]
  rw [hcongr, mul_div_assoc]

private lemma angAvgVec_grad_rho_add_Q {ρ : Space3 → ℝ} {Q : Space3 → Sphere3 → ℝ} {y : Space3}
    (hρ : DifferentiableAt ℝ ρ y) (hQ_reg : SphereSpaceReg Q y)
    (hQ_avg : ∀ᶠ z in 𝓝 y, angAvg (Q z) = 0) :
    angAvgVec (fun Ω ↦ ⟪Ω.1, gradient (fun z ↦ ρ z + Q z Ω) y⟫_ℝ • Ω.1) =
      (1 / 3 : ℝ) • gradient ρ y + divSecondMoment Q y :=
  (semiDiscreteMacro_simplified_moments (G := 1)
    (ρ_next := fun _ ↦ ρ) (R_next := fun _ _ ↦ 0) (Q_prev := fun _ ↦ Q)
    (fun _ ↦ hρ) (fun _ ↦ differentiableAt_const 0) (fun _ ↦ hQ_reg) (fun _ ↦ hQ_avg)).2 0

private lemma tendsto_groupPlanckDerivT {G : ℕ} (grid : FreqGrid G) (g : Fin G)
    {T_ε : ℝ → ℝ} {T0 : ℝ} (hT0 : 0 < T0) (hT : Tendsto T_ε (𝓝[>] 0) (𝓝 T0)) :
    Tendsto (fun ε ↦ grid.groupPlanckDerivT g (T_ε ε)) (𝓝[>] 0)
      (𝓝 (grid.groupPlanckDerivT g T0)) := by
  simp_rw [FreqGrid.groupPlanckDerivT_def]
  simpa using tendsto_groupInt_mul_dimensionlessPlanckDerivT grid g (W := fun _ _ ↦ (1 : ℝ))
    (w := fun _ ↦ (1 : ℝ)) hT0 hT (Eventually.of_forall fun _ ↦ aestronglyMeasurable_const)
    ⟨1, Eventually.of_forall fun _ _ _ ↦ by norm_num⟩ (fun _ _ ↦ tendsto_const_nhds)

private lemma tendsto_id_nhdsWithin_zero : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 0) :=
  continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds

private lemma norm_coord_mul_coord_le_one (Ω : Sphere3) (i j : Fin 3) :
    ‖Ω.1.ofLp i * Ω.1.ofLp j‖ ≤ 1 := by
  rw [norm_mul]
  have hi : ‖Ω.1.ofLp i‖ ≤ 1 :=
    (PiLp.norm_apply_le Ω.1 i).trans_eq (mem_sphere_zero_iff_norm.mp Ω.2)
  have hj : ‖Ω.1.ofLp j‖ ≤ 1 :=
    (PiLp.norm_apply_le Ω.1 j).trans_eq (mem_sphere_zero_iff_norm.mp Ω.2)
  simpa using mul_le_mul hi hj (norm_nonneg _) zero_le_one

private lemma norm_inner_sphere_le (Ω : Sphere3) (v : Space3) : ‖⟪Ω.1, v⟫_ℝ‖ ≤ ‖v‖ :=
  (norm_inner_le_norm Ω.1 v).trans_eq (by rw [mem_sphere_zero_iff_norm.mp Ω.2, one_mul])

private lemma diffAt_of_smul_hasFDerivAt {c : ℝ} (hc : c ≠ 0) {R : Space3 → Space3} {x : Space3}
    {L : Space3 →L[ℝ] Space3} (hfd : HasFDerivAt (fun y ↦ c • R y) L x) :
    DifferentiableAt ℝ R x := by
  refine (hfd.differentiableAt.const_smul c⁻¹).congr_of_eventuallyEq
    (Eventually.of_forall fun y ↦ ?_)
  change R y = c⁻¹ • (c • R y)
  rw [smul_smul, inv_mul_cancel₀ hc, one_smul]

/-- Unified second-moment identity for `SolvesSemiDiscreteQUpdate (1 / ε) L_a L_s Δt`. -/
private lemma semiDiscrete_KQ_next_id {G : ℕ} {ε L_a L_s Δt : ℝ} (hε : ε ≠ 0)
    {σ_a1 σ_a2 σ_a σ_s σ_t B_next ρ_prev ρ_next : Fin G → Space3 → ℝ}
    {R_prev R_next : Fin G → Space3 → Space3}
    {Q_prev Q_next : Fin G → Space3 → Sphere3 → ℝ} {x : Space3}
    (hsol : SolvesSemiDiscreteQUpdate (1 / ε) L_a L_s Δt
      σ_a1 σ_a2 σ_a σ_s σ_t B_next ρ_prev ρ_next R_prev R_next Q_prev Q_next x)
    (g : Fin G) (hQ_cont : Continuous (Q_next g x)) (i j : Fin 3) :
    Integrable (fun Ω : Sphere3 ↦ (Ω.1.ofLp i * Ω.1.ofLp j) *
        (ε * (ρ_next g x - ρ_prev g x) / Δt + ε * (Q_next g x Ω - Q_prev g x Ω) / Δt +
          ⟪Ω.1, gradient (fun y ↦ ρ_next g y + ⟪Ω.1, R_next g y⟫_ℝ + Q_next g y Ω) x⟫_ℝ))
      (sphereMeasure 3) ∧
    (ε * (L_a * σ_a g x + L_s * σ_s g x)) * angSecondMoment (Q_next g x) i j =
      (ε * L_a) * (if i = j then (1 / 3 : ℝ) else 0) *
          (σ_a2 g x * B_next g x - σ_a1 g x * ρ_next g x) -
      ε * angAvg (fun Ω ↦ (Ω.1.ofLp i * Ω.1.ofLp j) *
        (ε * (ρ_next g x - ρ_prev g x) / Δt + ε * (Q_next g x Ω - Q_prev g x Ω) / Δt +
          ⟪Ω.1, gradient (fun y ↦ ρ_next g y + ⟪Ω.1, R_next g y⟫_ℝ + Q_next g y Ω) x⟫_ℝ)) := by
  have hq := (solvesSemiDiscreteQUpdate_iff.mp hsol) g
  let φ : Sphere3 → ℝ := fun Ω ↦ Ω.1.ofLp i * Ω.1.ofLp j
  have hφ : Continuous φ :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_subtype_val).mul
      ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp continuous_subtype_val)
  let c₀ := ε * L_a * (σ_a2 g x * B_next g x - σ_a1 g x * ρ_next g x)
  let cR := ε * (L_a + L_s) * σ_t g x
  let cRdt := ε ^ 2 / Δt
  let cQ := ε * (L_a * σ_a g x + L_s * σ_s g x)
  let rhs : Sphere3 → ℝ := fun Ω ↦
    ((c₀ * φ Ω - cR * (φ Ω * ⟪Ω.1, R_next g x⟫_ℝ)) -
      cRdt * (φ Ω * ⟪Ω.1, R_next g x - R_prev g x⟫_ℝ)) - cQ * (φ Ω * Q_next g x Ω)
  have hpt : (fun Ω : Sphere3 ↦ ε * (φ Ω *
        (ε * (ρ_next g x - ρ_prev g x) / Δt + ε * (Q_next g x Ω - Q_prev g x Ω) / Δt +
          ⟪Ω.1, gradient (fun y ↦ ρ_next g y + ⟪Ω.1, R_next g y⟫_ℝ + Q_next g y Ω) x⟫_ℝ))) =
      rhs := funext fun Ω ↦ by
    have hΩ := hq Ω; rw [one_div_one_div] at hΩ
    have hmul := congrArg (fun v ↦ (ε * φ Ω) * v) hΩ
    dsimp only [rhs, c₀, cR, cRdt, cQ]
    linarith [show (ε * φ Ω) * (ε * (ρ_next g x - ρ_prev g x) / Δt +
          ε * ⟪Ω.1, R_next g x - R_prev g x⟫_ℝ / Δt +
          ε * (Q_next g x Ω - Q_prev g x Ω) / Δt +
          ⟪Ω.1, gradient (fun y ↦ ρ_next g y + ⟪Ω.1, R_next g y⟫_ℝ + Q_next g y Ω) x⟫_ℝ) =
        ε * (φ Ω * (ε * (ρ_next g x - ρ_prev g x) / Δt +
            ε * (Q_next g x Ω - Q_prev g x Ω) / Δt +
            ⟪Ω.1, gradient (fun y ↦ ρ_next g y + ⟪Ω.1, R_next g y⟫_ℝ + Q_next g y Ω) x⟫_ℝ)) +
          (ε ^ 2 / Δt) * (φ Ω * ⟪Ω.1, R_next g x - R_prev g x⟫_ℝ) by ring,
      show (ε * φ Ω) * (L_a * (σ_a2 g x * B_next g x - σ_a1 g x * ρ_next g x) -
          (L_a + L_s) * σ_t g x * ⟪Ω.1, R_next g x⟫_ℝ -
          (L_a * σ_a g x + L_s * σ_s g x) * Q_next g x Ω) =
        ((ε * L_a * (σ_a2 g x * B_next g x - σ_a1 g x * ρ_next g x)) * φ Ω -
          (ε * (L_a + L_s) * σ_t g x) * (φ Ω * ⟪Ω.1, R_next g x⟫_ℝ)) -
          (ε * (L_a * σ_a g x + L_s * σ_s g x)) * (φ Ω * Q_next g x Ω) by ring]
  have h1 : Integrable (fun Ω : Sphere3 ↦ c₀ * φ Ω) (sphereMeasure 3) :=
    integrable_of_continuous_sphere3 (continuous_const.mul hφ)
  have h2 : Integrable (fun Ω : Sphere3 ↦ cR * (φ Ω * ⟪Ω.1, R_next g x⟫_ℝ)) (sphereMeasure 3) :=
    integrable_of_continuous_sphere3
      (continuous_const.mul (hφ.mul (continuous_subtype_val.inner continuous_const)))
  have h3 : Integrable (fun Ω : Sphere3 ↦ cRdt * (φ Ω * ⟪Ω.1, R_next g x - R_prev g x⟫_ℝ))
      (sphereMeasure 3) := integrable_of_continuous_sphere3
    (continuous_const.mul (hφ.mul (continuous_subtype_val.inner continuous_const)))
  have h4 : Integrable (fun Ω : Sphere3 ↦ cQ * (φ Ω * Q_next g x Ω)) (sphereMeasure 3) :=
    integrable_of_continuous_sphere3 (continuous_const.mul (hφ.mul hQ_cont))
  have h12 : Integrable (fun Ω : Sphere3 ↦ c₀ * φ Ω - cR * (φ Ω * ⟪Ω.1, R_next g x⟫_ℝ))
      (sphereMeasure 3) := h1.sub h2
  have h123 : Integrable (fun Ω : Sphere3 ↦ (c₀ * φ Ω - cR * (φ Ω * ⟪Ω.1, R_next g x⟫_ℝ)) -
      cRdt * (φ Ω * ⟪Ω.1, R_next g x - R_prev g x⟫_ℝ)) (sphereMeasure 3) := h12.sub h3
  have hrhs_int : Integrable rhs (sphereMeasure 3) := h123.sub h4
  refine ⟨?_, ?_⟩
  · have hfun : (fun Ω : Sphere3 ↦ φ Ω * (ε * (ρ_next g x - ρ_prev g x) / Δt +
        ε * (Q_next g x Ω - Q_prev g x Ω) / Δt +
        ⟪Ω.1, gradient (fun y ↦ ρ_next g y + ⟪Ω.1, R_next g y⟫_ℝ + Q_next g y Ω) x⟫_ℝ)) =
        fun Ω ↦ ε⁻¹ * rhs Ω := funext fun Ω ↦ by
      rw [← congrFun hpt Ω, inv_mul_cancel_left₀ hε]
    rw [show (fun Ω : Sphere3 ↦ (Ω.1.ofLp i * Ω.1.ofLp j) * _) = fun Ω ↦ ε⁻¹ * rhs Ω from hfun]
    exact hrhs_int.const_mul ε⁻¹
  · have hav := congrArg angAvg hpt
    change angAvg (fun Ω ↦ ε * _) = angAvg (fun Ω ↦
      ((c₀ * φ Ω - cR * (φ Ω * ⟪Ω.1, R_next g x⟫_ℝ)) -
        cRdt * (φ Ω * ⟪Ω.1, R_next g x - R_prev g x⟫_ℝ)) - cQ * (φ Ω * Q_next g x Ω)) at hav
    rw [angAvg_const_mul, angAvg_sub h123 h4, angAvg_sub h12 h3, angAvg_sub h1 h2,
      angAvg_const_mul, angAvg_coord_mul_coord,
      angAvg_const_mul, angAvg_triple_coord_inner_eq_zero, mul_zero, sub_zero,
      angAvg_const_mul, angAvg_triple_coord_inner_eq_zero, mul_zero, sub_zero,
      angAvg_const_mul] at hav
    dsimp only [c₀, cQ, φ] at hav; rw [angSecondMoment_def]
    linarith [show ε * L_a * (σ_a2 g x * B_next g x - σ_a1 g x * ρ_next g x) *
        (if i = j then (1 / 3 : ℝ) else 0) =
        ε * L_a * (if i = j then (1 / 3 : ℝ) else 0) *
        (σ_a2 g x * B_next g x - σ_a1 g x * ρ_next g x) by ring]

private lemma semiDiscrete_KQ_next_tendsto_of_scales {G : ℕ} {Δt c₀ : ℝ} (hc₀ : c₀ ≠ 0)
    {L_a_ε L_s_ε : ℝ → ℝ}
    {σ_a1_ε σ_a2_ε σ_a_ε σ_s_ε σ_t_ε B_next_ε ρ_prev_ε ρ_next_ε : ℝ → Fin G → Space3 → ℝ}
    {R_prev_ε R_next_ε : ℝ → Fin G → Space3 → Space3}
    {Q_prev_ε Q_next_ε : ℝ → Fin G → Space3 → Sphere3 → ℝ} {x : Space3} (g : Fin G) (i j : Fin 3)
    (hden : Tendsto (fun ε ↦ ε * (L_a_ε ε * σ_a_ε ε g x + L_s_ε ε * σ_s_ε ε g x))
      (𝓝[>] 0) (𝓝 c₀))
    (hsrc : Tendsto (fun ε ↦ (ε * L_a_ε ε) * (if i = j then (1 / 3 : ℝ) else 0) *
      (σ_a2_ε ε g x * B_next_ε ε g x - σ_a1_ε ε g x * ρ_next_ε ε g x)) (𝓝[>] 0) (𝓝 0))
    (hsol : ∀ᶠ ε in 𝓝[>] (0 : ℝ), SolvesSemiDiscreteQUpdate (1 / ε) (L_a_ε ε) (L_s_ε ε) Δt
      (σ_a1_ε ε) (σ_a2_ε ε) (σ_a_ε ε) (σ_s_ε ε) (σ_t_ε ε) (B_next_ε ε)
      (ρ_prev_ε ε) (ρ_next_ε ε) (R_prev_ε ε) (R_next_ε ε) (Q_prev_ε ε) (Q_next_ε ε) x)
    (hQ_cont : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Continuous (Q_next_ε ε g x))
    (hdt_ρ_bdd : ∃ M₁ : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ‖(ρ_next_ε ε g x - ρ_prev_ε ε g x) / Δt‖ ≤ M₁)
    (hdt_Q_bdd : ∃ M₂ : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ Ω : Sphere3,
      ‖(Q_next_ε ε g x Ω - Q_prev_ε ε g x Ω) / Δt‖ ≤ M₂)
    (hgrad_bdd : ∃ M₃ : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ Ω : Sphere3,
      ‖gradient (fun y ↦ ρ_next_ε ε g y + ⟪Ω.1, R_next_ε ε g y⟫_ℝ + Q_next_ε ε g y Ω) x‖ ≤
        M₃) :
    Tendsto (fun ε ↦ angSecondMoment (Q_next_ε ε g x) i j) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨M₁, hM₁⟩ := hdt_ρ_bdd; obtain ⟨M₂, hM₂⟩ := hdt_Q_bdd; obtain ⟨M₃, hM₃⟩ := hgrad_bdd
  have hε0 := tendsto_id_nhdsWithin_zero
  have hrem : Tendsto (fun ε ↦ ε * angAvg (fun Ω ↦ (Ω.1.ofLp i * Ω.1.ofLp j) *
      (ε * (ρ_next_ε ε g x - ρ_prev_ε ε g x) / Δt +
        ε * (Q_next_ε ε g x Ω - Q_prev_ε ε g x Ω) / Δt +
        ⟪Ω.1, gradient (fun y ↦ ρ_next_ε ε g y + ⟪Ω.1, R_next_ε ε g y⟫_ℝ +
          Q_next_ε ε g y Ω) x⟫_ℝ))) (𝓝[>] 0) (𝓝 0) := by
    have hbd : Tendsto (fun ε : ℝ ↦ ε * (ε * max M₁ 0 + ε * max M₂ 0 + max M₃ 0))
        (𝓝[>] 0) (𝓝 0) := by
      simpa using hε0.mul (((hε0.mul tendsto_const_nhds).add (hε0.mul tendsto_const_nhds)).add
        tendsto_const_nhds)
    refine squeeze_zero_norm' ?_ hbd
    filter_upwards [self_mem_nhdsWithin, hsol, hQ_cont, hM₁, hM₂, hM₃]
      with ε (hε : 0 < ε) hε_sol hε_cont h1 h2 h3
    rw [norm_mul, Real.norm_of_nonneg hε.le]
    refine mul_le_mul_of_nonneg_left
      (norm_angAvg_le (semiDiscrete_KQ_next_id hε.ne' hε_sol g hε_cont i j).1 fun Ω ↦ ?_) hε.le
    rw [norm_mul]
    refine (mul_le_mul (norm_coord_mul_coord_le_one Ω i j) ?_ (norm_nonneg _)
      zero_le_one).trans_eq (one_mul _)
    simp_rw [mul_div_assoc]
    refine ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans ?_
    rw [norm_mul, norm_mul, Real.norm_of_nonneg hε.le]
    exact add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left (h1.trans (le_max_left _ _)) hε.le)
      (mul_le_mul_of_nonneg_left ((h2 Ω).trans (le_max_left _ _)) hε.le))
      ((norm_inner_sphere_le Ω _).trans ((h3 Ω).trans (le_max_left _ _)))
  have hnum : Tendsto (fun ε ↦ (ε * (L_a_ε ε * σ_a_ε ε g x + L_s_ε ε * σ_s_ε ε g x)) *
      angSecondMoment (Q_next_ε ε g x) i j) (𝓝[>] 0) (𝓝 0) := by
    have hcomb := hsrc.sub hrem; rw [sub_zero] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [self_mem_nhdsWithin, hsol, hQ_cont] with ε (hε : 0 < ε) hε_sol hε_cont
    exact (semiDiscrete_KQ_next_id hε.ne' hε_sol g hε_cont i j).2.symm
  have hdiv := hnum.div hden hc₀; rw [zero_div] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [hden.eventually_ne hc₀] with ε hne
  dsimp only [Pi.div_apply]; exact mul_div_cancel_left₀ _ hne

/-- Unified first-moment algebraic inversion from `(5.2b)` when `(L_a + L_s) * σ_t = 1 / (ε * D)`.
-/
private lemma semiDiscrete_first_moment_eq {G : ℕ} {ε C_v L_a L_s Δt D : ℝ}
    (hε : ε ≠ 0) (hD : D ≠ 0)
    {σ_a1 σ_a2 σ_t B_next ρ_prev ρ_next : Fin G → Space3 → ℝ}
    {R_prev R_next : Fin G → Space3 → Space3}
    {Q_prev : Fin G → Space3 → Sphere3 → ℝ} {T_prev T_next : Space3 → ℝ}
    {y : Space3} (g : Fin G)
    (hσt : (L_a + L_s) * σ_t g y = 1 / (ε * D))
    (hsol : SolvesSemiDiscreteMacro (1 / ε) 1 C_v L_a L_s Δt σ_a1 σ_a2 σ_t
      B_next ρ_prev ρ_next R_prev R_next Q_prev T_prev T_next y)
    (hρ : DifferentiableAt ℝ (ρ_next g) y)
    (hQ_reg : SphereSpaceReg (Q_prev g) y)
    (hQ_avg : ∀ᶠ z in 𝓝 y, angAvg (Q_prev g z) = 0) :
    -(1 / ε) • R_next g y =
      D • (gradient (ρ_next g) y + (3 : ℝ) • divSecondMoment (Q_prev g) y +
        (ε / Δt) • (R_next g y - R_prev g y)) := by
  have h2 := (solvesSemiDiscreteMacro_iff.mp hsol).2.1 g
  rw [angAvgVec_grad_rho_add_Q hρ hQ_reg hQ_avg, hσt] at h2
  have hmul := congrArg (fun v : Space3 ↦ (3 * D) • v) h2
  rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul,
    show 3 * D * (1 / (3 * (1 / ε) * Δt)) = D * (ε / Δt) by field_simp [hε],
    show 3 * D * (1 / 3 : ℝ) = D by ring,
    show 3 * D * -(1 / (ε * D) / 3) = -(1 / ε) by field_simp [hε, hD]] at hmul
  rw [← hmul, smul_add, smul_add, smul_smul, smul_smul]; module

/-! ### Part 1: Section 5.2 — Gray radiation diffusion regime of `(5.2)` (eqs. 5.4–5.12) -/

/-- Exact finite-`ε` leading-order identity for eq. (5.4) in the gray diffusion regime
`C = L_a = L_s = 1/ε`, `P_0 = 1`. -/
theorem semiDiscrete_gray_eq5_4_id {G : ℕ} {ε C_v Δt : ℝ} (hε : ε ≠ 0)
    {σ_a1 σ_a2 σ_t B_next ρ_prev ρ_next : Fin G → Space3 → ℝ}
    {R_prev R_next : Fin G → Space3 → Space3}
    {Q_prev : Fin G → Space3 → Sphere3 → ℝ} {T_prev T_next : Space3 → ℝ} {x : Space3}
    (hsol : SolvesSemiDiscreteMacro (1 / ε) 1 C_v (1 / ε) (1 / ε) Δt
      σ_a1 σ_a2 σ_t B_next ρ_prev ρ_next R_prev R_next Q_prev T_prev T_next x)
    (g : Fin G) (hR : DifferentiableAt ℝ (R_next g) x) :
    σ_a2 g x * B_next g x - σ_a1 g x * ρ_next g x =
      ε * (ε * (ρ_next g x - ρ_prev g x) / Δt + (1 / 3 : ℝ) * pointwiseDiv (R_next g) x) := by
  have h1 := (solvesSemiDiscreteMacro_iff.mp hsol).1 g
  rw [one_div_one_div, angAvg_directional_grad_inner_eq_div hR] at h1
  calc σ_a2 g x * B_next g x - σ_a1 g x * ρ_next g x
      = ε * ((1 / ε) * (σ_a2 g x * B_next g x - σ_a1 g x * ρ_next g x)) := by field_simp [hε]
    _ = _ := by rw [← h1]

/-- **Section 5.2 (eq. 5.4)**: as `ε → 0⁺`, `σ^1_{a,g} ρ^{n+1}_g - σ^2_{a,g} B^{n+1}_g → 0`
under uniform bounds on `(ρ^{n+1}_g - ρ^n_g) / Δt` and `∇ · R^{n+1}_g`. -/
theorem semiDiscrete_gray_eq5_4 {G : ℕ} {C_v Δt : ℝ}
    {σ_a1_ε σ_a2_ε σ_t_ε B_next_ε ρ_prev_ε ρ_next_ε : ℝ → Fin G → Space3 → ℝ}
    {R_prev_ε R_next_ε : ℝ → Fin G → Space3 → Space3}
    {Q_prev_ε : ℝ → Fin G → Space3 → Sphere3 → ℝ} {T_prev_ε T_next_ε : ℝ → Space3 → ℝ}
    {x : Space3} (g : Fin G)
    (hsol : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      SolvesSemiDiscreteMacro (1 / ε) 1 C_v (1 / ε) (1 / ε) Δt
        (σ_a1_ε ε) (σ_a2_ε ε) (σ_t_ε ε) (B_next_ε ε) (ρ_prev_ε ε) (ρ_next_ε ε)
        (R_prev_ε ε) (R_next_ε ε) (Q_prev_ε ε) (T_prev_ε ε) (T_next_ε ε) x)
    (hR : ∀ᶠ ε in 𝓝[>] (0 : ℝ), DifferentiableAt ℝ (R_next_ε ε g) x)
    (hdt_bdd : ∃ M₁ : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ‖(ρ_next_ε ε g x - ρ_prev_ε ε g x) / Δt‖ ≤ M₁)
    (hdiv_bdd : ∃ M₂ : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ‖pointwiseDiv (R_next_ε ε g) x‖ ≤ M₂) :
    Tendsto (fun ε ↦ σ_a1_ε ε g x * ρ_next_ε ε g x - σ_a2_ε ε g x * B_next_ε ε g x)
      (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨M₁, hM₁⟩ := hdt_bdd; obtain ⟨M₂, hM₂⟩ := hdiv_bdd
  have hε0 := tendsto_id_nhdsWithin_zero
  have hbd : Tendsto (fun ε : ℝ ↦ ε * (ε * max M₁ 0 + (1 / 3 : ℝ) * max M₂ 0)) (𝓝[>] 0) (𝓝 0) := by
    simpa using hε0.mul ((hε0.mul tendsto_const_nhds).add tendsto_const_nhds)
  refine squeeze_zero_norm' ?_ hbd
  filter_upwards [self_mem_nhdsWithin, hsol, hR, hM₁, hM₂]
    with ε (hε : 0 < ε) hε_sol hε_R h1 h2
  have hid := semiDiscrete_gray_eq5_4_id hε.ne' hε_sol g hε_R
  rw [show σ_a1_ε ε g x * ρ_next_ε ε g x - σ_a2_ε ε g x * B_next_ε ε g x =
      -(ε * (ε * ((ρ_next_ε ε g x - ρ_prev_ε ε g x) / Δt) +
        (1 / 3 : ℝ) * pointwiseDiv (R_next_ε ε g) x)) by rw [← mul_div_assoc]; linarith,
    norm_neg, norm_mul, Real.norm_of_nonneg hε.le]
  refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) hε.le
  rw [norm_mul, norm_mul, Real.norm_of_nonneg hε.le,
    Real.norm_of_nonneg (show (0 : ℝ) ≤ 1 / 3 by norm_num)]
  exact add_le_add (mul_le_mul_of_nonneg_left (h1.trans (le_max_left _ _)) hε.le)
    (mul_le_mul_of_nonneg_left (h2.trans (le_max_left _ _)) (by positivity))

/-- **Section 5.2 (eq. 5.6, equal-weight closure)**: when `σ^1_{a,g} = σ^2_{a,g}` with nonzero
limit `σa0 ≠ 0`, `ρ^{n+1}_g - B^{n+1}_g → 0` as `ε → 0⁺`. -/
theorem semiDiscrete_gray_rho_tendsto_equalWeights {G : ℕ} {C_v Δt : ℝ}
    {σ_a1_ε σ_a2_ε σ_t_ε B_next_ε ρ_prev_ε ρ_next_ε : ℝ → Fin G → Space3 → ℝ}
    {R_prev_ε R_next_ε : ℝ → Fin G → Space3 → Space3}
    {Q_prev_ε : ℝ → Fin G → Space3 → Sphere3 → ℝ} {T_prev_ε T_next_ε : ℝ → Space3 → ℝ}
    {x : Space3} (g : Fin G) {σa0 : ℝ} (hσa0 : σa0 ≠ 0)
    (heq_w : ∀ᶠ ε in 𝓝[>] (0 : ℝ), σ_a1_ε ε g x = σ_a2_ε ε g x)
    (hσ_lim : Tendsto (fun ε ↦ σ_a1_ε ε g x) (𝓝[>] 0) (𝓝 σa0))
    (hsol : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      SolvesSemiDiscreteMacro (1 / ε) 1 C_v (1 / ε) (1 / ε) Δt
        (σ_a1_ε ε) (σ_a2_ε ε) (σ_t_ε ε) (B_next_ε ε) (ρ_prev_ε ε) (ρ_next_ε ε)
        (R_prev_ε ε) (R_next_ε ε) (Q_prev_ε ε) (T_prev_ε ε) (T_next_ε ε) x)
    (hR : ∀ᶠ ε in 𝓝[>] (0 : ℝ), DifferentiableAt ℝ (R_next_ε ε g) x)
    (hdt_bdd : ∃ M₁ : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ‖(ρ_next_ε ε g x - ρ_prev_ε ε g x) / Δt‖ ≤ M₁)
    (hdiv_bdd : ∃ M₂ : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ‖pointwiseDiv (R_next_ε ε g) x‖ ≤ M₂) :
    Tendsto (fun ε ↦ ρ_next_ε ε g x - B_next_ε ε g x) (𝓝[>] 0) (𝓝 0) := by
  have hdiv := (semiDiscrete_gray_eq5_4 g hsol hR hdt_bdd hdiv_bdd).div hσ_lim hσa0
  rw [zero_div] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [heq_w, hσ_lim.eventually_ne hσa0] with ε hw hne
  dsimp only [Pi.div_apply]; rw [hw, ← mul_sub, mul_div_cancel_left₀ _ (hw ▸ hne)]

/-- **Section 5.2 (eq. 5.6, Planck-weight closure)**: under limiting Planck-weighted absorption
balance with total radiation-energy matching `∑_g ρ_g = ∑_g B_g(T_r)`, global uniqueness
(`planckWeights_equilibrium_unique`) forces `T_r = T^{n+1}` and `ρ_g = B_g(T^{n+1})` for all `g`.
-/
theorem semiDiscrete_gray_planckWeights_unique {G : ℕ} [NeZero G] (grid : FreqGrid G)
    {σ_a : Space3 → ℝ → ℝ} {T_next_lim T_r : Space3 → ℝ} {ρ_lim : Fin G → Space3 → ℝ}
    {x : Space3} (hT : 0 < T_next_lim x) (hTr : 0 < T_r x)
    (hσ_pos : ∀ g : Fin G, ∀ ν ∈ Ioo (grid.lo g) (grid.hi g), 0 < σ_a x ν)
    (hσ_int_T : ∀ g : Fin G, IntervalIntegrable
      (fun ν ↦ σ_a x ν * dimensionlessPlanck ν (T_next_lim x)) volume (grid.lo g) (grid.hi g))
    (hσ_int_Tr : ∀ g : Fin G, IntervalIntegrable
      (fun ν ↦ σ_a x ν * dimensionlessPlanck ν (T_r x)) volume (grid.lo g) (grid.hi g))
    (hbal : ∀ g : Fin G,
      planckMeanAbsorb grid g (σ_a x) (T_r x) * ρ_lim g x =
        planckMeanAbsorb grid g (σ_a x) (T_next_lim x) * grid.groupPlanck g (T_next_lim x))
    (hsum : ∑ g : Fin G, ρ_lim g x = ∑ g : Fin G, grid.groupPlanck g (T_r x)) :
    T_r x = T_next_lim x ∧ ∀ g : Fin G, ρ_lim g x = grid.groupPlanck g (T_next_lim x) :=
  planckWeights_equilibrium_unique grid hT hTr hσ_pos hσ_int_T hσ_int_Tr hbal hsum

/-- **Section 5.2 (repaired eq. 5.7)**: summing the macroscopic zeroth-moment equation (5.2a) over
all groups and combining with the material temperature equation (5.2c) yields the semi-discrete
total energy conservation identity with the repaired minus sign on the flux divergence. -/
theorem semiDiscrete_gray_energy_conservation {G : ℕ} {ε C_v Δt : ℝ} (hε : ε ≠ 0)
    {σ_a1 σ_a2 σ_t B_next ρ_prev ρ_next : Fin G → Space3 → ℝ}
    {R_prev R_next : Fin G → Space3 → Space3}
    {Q_prev : Fin G → Space3 → Sphere3 → ℝ} {T_prev T_next : Space3 → ℝ} {x : Space3}
    (hsol : SolvesSemiDiscreteMacro (1 / ε) 1 C_v (1 / ε) (1 / ε) Δt
      σ_a1 σ_a2 σ_t B_next ρ_prev ρ_next R_prev R_next Q_prev T_prev T_next x)
    (hR : ∀ g, DifferentiableAt ℝ (R_next g) x) :
    4 * Real.pi * (∑ g : Fin G, ρ_next g x - ∑ g : Fin G, ρ_prev g x) / Δt +
        C_v * (T_next x - T_prev x) / Δt =
      -(4 * Real.pi / (3 * ε)) * ∑ g : Fin G, pointwiseDiv (R_next g) x := by
  obtain ⟨h1, _, h3⟩ := solvesSemiDiscreteMacro_iff.mp hsol
  refine erratum_eq5_7_sign_theorem (σ_a1 := fun g ↦ σ_a1 g x) (σ_a2 := fun g ↦ σ_a2 g x)
    (B_next := fun g ↦ B_next g x) hε hR (fun g ↦ by simpa [one_div_one_div] using h1 g) ?_
  rwa [show C_v * ε * (T_next x - T_prev x) / Δt =
    (C_v / (1 / ε * 1)) * (T_next x - T_prev x) / Δt by field_simp [hε]]

/-- **Section 5.2 (eqs. 5.8–5.9)**: taking the second angular moment of the implicit `Q`-update
equation (5.3) in the gray diffusion regime yields `K^{n+1}_{Q_g} → 0` as `ε → 0⁺`. -/
theorem semiDiscrete_gray_KQ_next_tendsto {G : ℕ} {Δt : ℝ}
    {σ_a1_ε σ_a2_ε σ_a_ε σ_s_ε σ_t_ε B_next_ε ρ_prev_ε ρ_next_ε : ℝ → Fin G → Space3 → ℝ}
    {R_prev_ε R_next_ε : ℝ → Fin G → Space3 → Space3}
    {Q_prev_ε Q_next_ε : ℝ → Fin G → Space3 → Sphere3 → ℝ}
    {x : Space3} (g : Fin G) (i j : Fin 3) {σt0 : ℝ} (hσt0 : σt0 ≠ 0)
    (hσ_lim : Tendsto (fun ε ↦ σ_a_ε ε g x + σ_s_ε ε g x) (𝓝[>] 0) (𝓝 σt0))
    (hbal : Tendsto (fun ε ↦ σ_a2_ε ε g x * B_next_ε ε g x - σ_a1_ε ε g x * ρ_next_ε ε g x)
      (𝓝[>] 0) (𝓝 0))
    (hsol : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      SolvesSemiDiscreteQUpdate (1 / ε) (1 / ε) (1 / ε) Δt
        (σ_a1_ε ε) (σ_a2_ε ε) (σ_a_ε ε) (σ_s_ε ε) (σ_t_ε ε) (B_next_ε ε)
        (ρ_prev_ε ε) (ρ_next_ε ε) (R_prev_ε ε) (R_next_ε ε) (Q_prev_ε ε) (Q_next_ε ε) x)
    (hQ_cont : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Continuous (Q_next_ε ε g x))
    (hdt_ρ_bdd : ∃ M₁ : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ‖(ρ_next_ε ε g x - ρ_prev_ε ε g x) / Δt‖ ≤ M₁)
    (hdt_Q_bdd : ∃ M₂ : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ Ω : Sphere3,
      ‖(Q_next_ε ε g x Ω - Q_prev_ε ε g x Ω) / Δt‖ ≤ M₂)
    (hgrad_bdd : ∃ M₃ : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ Ω : Sphere3,
      ‖gradient (fun y ↦ ρ_next_ε ε g y + ⟪Ω.1, R_next_ε ε g y⟫_ℝ + Q_next_ε ε g y Ω) x‖ ≤
        M₃) :
    Tendsto (fun ε ↦ angSecondMoment (Q_next_ε ε g x) i j) (𝓝[>] 0) (𝓝 0) := by
  have hden : Tendsto (fun ε ↦ ε * (1 / ε * σ_a_ε ε g x + 1 / ε * σ_s_ε ε g x))
      (𝓝[>] 0) (𝓝 σt0) := hσ_lim.congr'
    (by filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε); field_simp [hε.ne'])
  have hsrc : Tendsto (fun ε ↦ ε * (1 / ε) * (if i = j then (1 / 3 : ℝ) else 0) *
      (σ_a2_ε ε g x * B_next_ε ε g x - σ_a1_ε ε g x * ρ_next_ε ε g x)) (𝓝[>] 0) (𝓝 0) := by
    have h0 := (tendsto_const_nhds (x := if i = j then (1 / 3 : ℝ) else 0)).mul hbal
    rw [mul_zero] at h0
    refine h0.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε); field_simp [hε.ne']
  exact semiDiscrete_KQ_next_tendsto_of_scales (L_a_ε := fun ε ↦ 1 / ε) (L_s_ε := fun ε ↦ 1 / ε)
    hσt0 g i j hden hsrc hsol hQ_cont hdt_ρ_bdd hdt_Q_bdd hgrad_bdd

/-- **Section 5.2 (eq. 5.10)**: scaled first-moment flux limit in the gray diffusion regime:
as `ε → 0⁺`, `(1 / (3 * ε)) • R^{n+1}_g → -(1/3) D_g(y, T^{n+1}) ∇ B_g(T^{n+1})`. -/
theorem semiDiscrete_gray_flux_tendsto {G : ℕ} (grid : FreqGrid G) {C_v Δt : ℝ}
    {σ_a1_ε σ_a2_ε B_next_ε ρ_prev_ε ρ_next_ε : ℝ → Fin G → Space3 → ℝ}
    {σ_a σ_s : Space3 → ℝ → ℝ → ℝ}
    {R_prev_ε R_next_ε : ℝ → Fin G → Space3 → Space3}
    {Q_prev_ε : ℝ → Fin G → Space3 → Sphere3 → ℝ}
    {T_prev_ε T_next_ε : ℝ → Space3 → ℝ} {T_next_lim : Space3 → ℝ}
    {y : Space3} (g : Fin G) (hT0 : 0 < T_next_lim y)
    (hT_lim : Tendsto (fun ε ↦ T_next_ε ε y) (𝓝[>] 0) (𝓝 (T_next_lim y)))
    (hsol : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      SolvesSemiDiscreteMacro (1 / ε) 1 C_v (1 / ε) (1 / ε) Δt (σ_a1_ε ε) (σ_a2_ε ε)
        (fun g' z ↦ decomposedTotalOpacity grid g' (1 / ε) (1 / ε)
          (fun ν ↦ σ_a z ν (T_next_ε ε z)) (fun ν ↦ σ_s z ν (T_next_ε ε z)) (T_next_ε ε z))
        (B_next_ε ε) (ρ_prev_ε ε) (ρ_next_ε ε) (R_prev_ε ε) (R_next_ε ε) (Q_prev_ε ε)
        (T_prev_ε ε) (T_next_ε ε) y)
    (hρ_diff : ∀ᶠ ε in 𝓝[>] (0 : ℝ), DifferentiableAt ℝ (ρ_next_ε ε g) y)
    (hQ_reg : ∀ᶠ ε in 𝓝[>] (0 : ℝ), SphereSpaceReg (Q_prev_ε ε g) y)
    (hQ_avg : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᶠ z in 𝓝 y, angAvg (Q_prev_ε ε g z) = 0)
    (hW_meas : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      AEStronglyMeasurable (fun ν ↦ 1 / (σ_a y ν (T_next_ε ε y) + σ_s y ν (T_next_ε ε y)))
        (volume.restrict (Ioc (grid.lo g) (grid.hi g))))
    (hW_bound : ∃ M : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ ν ∈ Ioc (grid.lo g) (grid.hi g),
      ‖1 / (σ_a y ν (T_next_ε ε y) + σ_s y ν (T_next_ε ε y))‖ ≤ M)
    (hW_lim : ∀ ν ∈ Ioc (grid.lo g) (grid.hi g),
      Tendsto (fun ε ↦ 1 / (σ_a y ν (T_next_ε ε y) + σ_s y ν (T_next_ε ε y))) (𝓝[>] 0)
        (𝓝 (1 / (σ_a y ν (T_next_lim y) + σ_s y ν (T_next_lim y)))))
    (hD0_ne : grid.groupInt g (fun ν ↦ (1 / (σ_a y ν (T_next_lim y) + σ_s y ν (T_next_lim y))) *
      dimensionlessPlanckDerivT ν (T_next_lim y)) ≠ 0)
    (hgrad_lim : Tendsto (fun ε ↦ gradient (ρ_next_ε ε g) y) (𝓝[>] 0)
      (𝓝 (gradient (fun z ↦ grid.groupPlanck g (T_next_lim z)) y)))
    (hdivQ_lim : Tendsto (fun ε ↦ divSecondMoment (Q_prev_ε ε g) y) (𝓝[>] 0) (𝓝 0))
    (hdtR_lim : Tendsto (fun ε ↦ (ε / Δt) • (R_next_ε ε g y - R_prev_ε ε g y)) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun ε ↦ (1 / (3 * ε)) • R_next_ε ε g y) (𝓝[>] 0)
      (𝓝 (-((1 / 3 : ℝ) * (grid.groupInt g (fun ν ↦ (1 / (σ_a y ν (T_next_lim y) +
          σ_s y ν (T_next_lim y))) * dimensionlessPlanckDerivT ν (T_next_lim y)) /
        grid.groupPlanckDerivT g (T_next_lim y))) •
        gradient (fun z ↦ grid.groupPlanck g (T_next_lim z)) y)) := by
  have hnum_lim := tendsto_groupInt_mul_dimensionlessPlanckDerivT grid g hT0 hT_lim
    hW_meas hW_bound hW_lim
  have hD_lim := hnum_lim.div (tendsto_groupPlanckDerivT grid g hT0 hT_lim)
    (grid.groupPlanckDerivT_pos g hT0).ne'
  have hvec_lim : Tendsto (fun ε ↦ gradient (ρ_next_ε ε g) y +
      (3 : ℝ) • divSecondMoment (Q_prev_ε ε g) y +
      (ε / Δt) • (R_next_ε ε g y - R_prev_ε ε g y)) (𝓝[>] 0)
      (𝓝 (gradient (fun z ↦ grid.groupPlanck g (T_next_lim z)) y)) := by
    simpa using (hgrad_lim.add ((tendsto_const_nhds (x := (3 : ℝ))).smul hdivQ_lim)).add hdtR_lim
  refine (((tendsto_const_nhds (x := (1 / 3 : ℝ)).mul hD_lim).neg).smul hvec_lim).congr' ?_
  filter_upwards [self_mem_nhdsWithin, hT_lim.eventually (isOpen_Ioi.mem_nhds hT0),
    hnum_lim.eventually_ne hD0_ne, hsol, hρ_diff, hQ_reg, hQ_avg]
    with ε (hε : 0 < ε) hTε hDε hε_sol hε_ρ hε_Q hε_avg
  have hσt := totalOpacity_mul_eq grid g (T := T_next_ε ε y) hε (one_div_pos.mpr hε)
    (fun ν ↦ σ_a y ν (T_next_ε ε y)) (fun ν ↦ σ_s y ν (T_next_ε ε y))
  simp_rw [mul_one_div_cancel hε.ne', one_mul] at hσt
  have hfm := semiDiscrete_first_moment_eq hε.ne'
    (div_ne_zero hDε (grid.groupPlanckDerivT_pos g hTε).ne') g hσt hε_sol hε_ρ hε_Q hε_avg
  have hmul := congrArg (fun v : Space3 ↦ (-(1 / 3 : ℝ)) • v) hfm
  rw [smul_smul, smul_smul, show -(1 / 3 : ℝ) * -(1 / ε) = 1 / (3 * ε) by ring, neg_mul] at hmul
  exact hmul.symm

private lemma semiDiscrete_gray_flux_tendsto_ext {G : ℕ} (grid : FreqGrid G) {C_v Δt : ℝ}
    {σ_a1_ε σ_a2_ε B_next_ε ρ_prev_ε ρ_next_ε : ℝ → Fin (G + 1) → Space3 → ℝ}
    {σ_a σ_s : Space3 → ℝ → ℝ → ℝ}
    {R_prev_ε R_next_ε : ℝ → Fin (G + 1) → Space3 → Space3}
    {Q_prev_ε : ℝ → Fin (G + 1) → Space3 → Sphere3 → ℝ}
    {T_prev_ε T_next_ε : ℝ → Space3 → ℝ} {T_next_lim : Space3 → ℝ}
    {y : Space3} (g : Fin (G + 1)) (hT0 : 0 < T_next_lim y)
    (hT_lim : Tendsto (fun ε ↦ T_next_ε ε y) (𝓝[>] 0) (𝓝 (T_next_lim y)))
    (hsol : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      SolvesSemiDiscreteMacro (1 / ε) 1 C_v (1 / ε) (1 / ε) Δt (σ_a1_ε ε) (σ_a2_ε ε)
        (fun g' z ↦ extDecomposedTotalOpacity grid g' (1 / ε) (1 / ε)
          (fun ν ↦ σ_a z ν (T_next_ε ε z)) (fun ν ↦ σ_s z ν (T_next_ε ε z)) (T_next_ε ε z))
        (B_next_ε ε) (ρ_prev_ε ε) (ρ_next_ε ε) (R_prev_ε ε) (R_next_ε ε) (Q_prev_ε ε)
        (T_prev_ε ε) (T_next_ε ε) y)
    (hρ_diff : ∀ᶠ ε in 𝓝[>] (0 : ℝ), DifferentiableAt ℝ (ρ_next_ε ε g) y)
    (hQ_reg : ∀ᶠ ε in 𝓝[>] (0 : ℝ), SphereSpaceReg (Q_prev_ε ε g) y)
    (hQ_avg : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᶠ z in 𝓝 y, angAvg (Q_prev_ε ε g z) = 0)
    (hW_meas : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      AEStronglyMeasurable (fun ν ↦ 1 / (σ_a y ν (T_next_ε ε y) + σ_s y ν (T_next_ε ε y)))
        (volume.restrict (extGroupDom grid g)))
    (hW_bound : ∃ M : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ ν ∈ extGroupDom grid g,
      ‖1 / (σ_a y ν (T_next_ε ε y) + σ_s y ν (T_next_ε ε y))‖ ≤ M)
    (hW_lim : ∀ ν ∈ extGroupDom grid g,
      Tendsto (fun ε ↦ 1 / (σ_a y ν (T_next_ε ε y) + σ_s y ν (T_next_ε ε y))) (𝓝[>] 0)
        (𝓝 (1 / (σ_a y ν (T_next_lim y) + σ_s y ν (T_next_lim y)))))
    (hD0_ne : extGroupInt grid g (fun ν ↦ (1 / (σ_a y ν (T_next_lim y) + σ_s y ν (T_next_lim y))) *
      dimensionlessPlanckDerivT ν (T_next_lim y)) ≠ 0)
    (hgrad_lim : Tendsto (fun ε ↦ gradient (ρ_next_ε ε g) y) (𝓝[>] 0)
      (𝓝 (gradient (fun z ↦ extGroupPlanck grid g (T_next_lim z)) y)))
    (hdivQ_lim : Tendsto (fun ε ↦ divSecondMoment (Q_prev_ε ε g) y) (𝓝[>] 0) (𝓝 0))
    (hdtR_lim : Tendsto (fun ε ↦ (ε / Δt) • (R_next_ε ε g y - R_prev_ε ε g y)) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun ε ↦ (1 / (3 * ε)) • R_next_ε ε g y) (𝓝[>] 0)
      (𝓝 (-((1 / 3 : ℝ) * (extGroupInt grid g (fun ν ↦ (1 / (σ_a y ν (T_next_lim y) +
          σ_s y ν (T_next_lim y))) * dimensionlessPlanckDerivT ν (T_next_lim y)) /
        extGroupPlanckDerivT grid g (T_next_lim y))) •
        gradient (fun z ↦ extGroupPlanck grid g (T_next_lim z)) y)) := by
  have hnum_lim := tendsto_extGroupInt_mul_dimensionlessPlanckDerivT grid g hT0 hT_lim
    hW_meas hW_bound hW_lim
  have hD_lim := hnum_lim.div (tendsto_extGroupPlanckDerivT grid g hT0 hT_lim)
    (extGroupPlanckDerivT_pos grid g hT0).ne'
  have hvec_lim : Tendsto (fun ε ↦ gradient (ρ_next_ε ε g) y +
      (3 : ℝ) • divSecondMoment (Q_prev_ε ε g) y +
      (ε / Δt) • (R_next_ε ε g y - R_prev_ε ε g y)) (𝓝[>] 0)
      (𝓝 (gradient (fun z ↦ extGroupPlanck grid g (T_next_lim z)) y)) := by
    simpa using (hgrad_lim.add ((tendsto_const_nhds (x := (3 : ℝ))).smul hdivQ_lim)).add hdtR_lim
  refine (((tendsto_const_nhds (x := (1 / 3 : ℝ)).mul hD_lim).neg).smul hvec_lim).congr' ?_
  filter_upwards [self_mem_nhdsWithin, hT_lim.eventually (isOpen_Ioi.mem_nhds hT0),
    hnum_lim.eventually_ne hD0_ne, hsol, hρ_diff, hQ_reg, hQ_avg]
    with ε (hε : 0 < ε) hTε hDε hε_sol hε_ρ hε_Q hε_avg
  have hσt := ext_totalOpacity_mul_eq grid g (T := T_next_ε ε y) hε (one_div_pos.mpr hε)
    (fun ν ↦ σ_a y ν (T_next_ε ε y)) (fun ν ↦ σ_s y ν (T_next_ε ε y))
  simp_rw [mul_one_div_cancel hε.ne', one_mul] at hσt
  have hfm := semiDiscrete_first_moment_eq hε.ne'
    (div_ne_zero hDε (extGroupPlanckDerivT_pos grid g hTε).ne') g hσt hε_sol hε_ρ hε_Q hε_avg
  have hmul := congrArg (fun v : Space3 ↦ (-(1 / 3 : ℝ)) • v) hfm
  rw [smul_smul, smul_smul, show -(1 / 3 : ℝ) * -(1 / ε) = 1 / (3 * ε) by ring, neg_mul] at hmul
  exact hmul.symm

/-- **Section 5.2 (eqs. 5.11–5.12)**: asymptotic-preserving gray radiation diffusion limit of the
semi-discrete scheme (5.2) over the full `(0, ∞)` frequency partition (`Fin (G + 1)` groups via
`extGroupPlanck` and `extGroupInt`), yielding both the multi-group form (5.11) and the gray
Rosseland diffusion form (5.12) unconditionally via `four_pi_sum_extGroupPlanck_eq_pow4`. -/
theorem semiDiscrete_gray_ap_limit {G : ℕ} (grid : FreqGrid G)
    (h0 : grid.bounds 0 = 0) {C_v Δt r : ℝ} (hr : 0 < r)
    {σ_a1_ε σ_a2_ε B_next_ε ρ_prev_ε ρ_next_ε : ℝ → Fin (G + 1) → Space3 → ℝ}
    {σ_a σ_s : Space3 → ℝ → ℝ → ℝ}
    {R_prev_ε R_next_ε : ℝ → Fin (G + 1) → Space3 → Space3}
    {Q_prev_ε : ℝ → Fin (G + 1) → Space3 → Sphere3 → ℝ}
    {T_prev_ε T_next_ε : ℝ → Space3 → ℝ} {T_prev_lim T_next_lim : Space3 → ℝ} {x : Space3}
    (hT_prev_pos : 0 < T_prev_lim x)
    (hT_next_pos : ∀ y ∈ Metric.ball x r, 0 < T_next_lim y)
    (hT_next_diff : ∀ y ∈ Metric.ball x r, DifferentiableAt ℝ T_next_lim y)
    (hT_prev_lim : Tendsto (fun ε ↦ T_prev_ε ε x) (𝓝[>] 0) (𝓝 (T_prev_lim x)))
    (hT_next_lim : ∀ y ∈ Metric.ball x r,
      Tendsto (fun ε ↦ T_next_ε ε y) (𝓝[>] 0) (𝓝 (T_next_lim y)))
    (hρ_prev_lim : ∀ g : Fin (G + 1),
      Tendsto (fun ε ↦ ρ_prev_ε ε g x) (𝓝[>] 0) (𝓝 (extGroupPlanck grid g (T_prev_lim x))))
    (hρ_next_lim : ∀ g : Fin (G + 1),
      Tendsto (fun ε ↦ ρ_next_ε ε g x) (𝓝[>] 0) (𝓝 (extGroupPlanck grid g (T_next_lim x))))
    (hsol : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ y ∈ Metric.ball x r,
      SolvesSemiDiscreteMacro (1 / ε) 1 C_v (1 / ε) (1 / ε) Δt (σ_a1_ε ε) (σ_a2_ε ε)
        (fun g' z ↦ extDecomposedTotalOpacity grid g' (1 / ε) (1 / ε)
          (fun ν ↦ σ_a z ν (T_next_ε ε z)) (fun ν ↦ σ_s z ν (T_next_ε ε z)) (T_next_ε ε z))
        (B_next_ε ε) (ρ_prev_ε ε) (ρ_next_ε ε) (R_prev_ε ε) (R_next_ε ε) (Q_prev_ε ε)
        (T_prev_ε ε) (T_next_ε ε) y)
    (hρ_diff : ∀ g : Fin (G + 1), ∀ y ∈ Metric.ball x r,
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), DifferentiableAt ℝ (ρ_next_ε ε g) y)
    (hQ_reg : ∀ g : Fin (G + 1), ∀ y ∈ Metric.ball x r,
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), SphereSpaceReg (Q_prev_ε ε g) y)
    (hQ_avg : ∀ g : Fin (G + 1), ∀ y ∈ Metric.ball x r,
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᶠ z in 𝓝 y, angAvg (Q_prev_ε ε g z) = 0)
    (hW_meas : ∀ g : Fin (G + 1), ∀ y ∈ Metric.ball x r, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      AEStronglyMeasurable (fun ν ↦ 1 / (σ_a y ν (T_next_ε ε y) + σ_s y ν (T_next_ε ε y)))
        (volume.restrict (extGroupDom grid g)))
    (hW_bound : ∀ g : Fin (G + 1), ∀ y ∈ Metric.ball x r, ∃ M : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∀ ν ∈ extGroupDom grid g,
        ‖1 / (σ_a y ν (T_next_ε ε y) + σ_s y ν (T_next_ε ε y))‖ ≤ M)
    (hW_lim : ∀ g : Fin (G + 1), ∀ y ∈ Metric.ball x r, ∀ ν ∈ extGroupDom grid g,
      Tendsto (fun ε ↦ 1 / (σ_a y ν (T_next_ε ε y) + σ_s y ν (T_next_ε ε y))) (𝓝[>] 0)
        (𝓝 (1 / (σ_a y ν (T_next_lim y) + σ_s y ν (T_next_lim y)))))
    (hD0_ne : ∀ g : Fin (G + 1), ∀ y ∈ Metric.ball x r,
      extGroupInt grid g (fun ν ↦ (1 / (σ_a y ν (T_next_lim y) + σ_s y ν (T_next_lim y))) *
        dimensionlessPlanckDerivT ν (T_next_lim y)) ≠ 0)
    (hgrad_lim : ∀ g : Fin (G + 1), ∀ y ∈ Metric.ball x r,
      Tendsto (fun ε ↦ gradient (ρ_next_ε ε g) y) (𝓝[>] 0)
        (𝓝 (gradient (fun z ↦ extGroupPlanck grid g (T_next_lim z)) y)))
    (hdivQ_lim : ∀ g : Fin (G + 1), ∀ y ∈ Metric.ball x r,
      Tendsto (fun ε ↦ divSecondMoment (Q_prev_ε ε g) y) (𝓝[>] 0) (𝓝 0))
    (hdtR_lim : ∀ g : Fin (G + 1), ∀ y ∈ Metric.ball x r,
      Tendsto (fun ε ↦ (ε / Δt) • (R_next_ε ε g y - R_prev_ε ε g y)) (𝓝[>] 0) (𝓝 0))
    (hflux_unif : ∀ g : Fin (G + 1), ∃ G' : Space3 → Space3 →L[ℝ] Space3,
      (∀ᶠ p : ℝ × Space3 in (𝓝[>] 0) ×ˢ 𝓝 x, HasFDerivAt
        (fun y ↦ (1 / (3 * p.1)) • R_next_ε p.1 g y)
        (fderiv ℝ (fun y ↦ (1 / (3 * p.1)) • R_next_ε p.1 g y) p.2) p.2) ∧
      TendstoUniformlyOnFilter
        (fun ε y ↦ fderiv ℝ (fun z ↦ (1 / (3 * ε)) • R_next_ε ε g z) y)
        G' (𝓝[>] 0) (𝓝 x)) :
    (4 * Real.pi * (∑ g : Fin (G + 1), extGroupPlanck grid g (T_next_lim x) -
        ∑ g : Fin (G + 1), extGroupPlanck grid g (T_prev_lim x)) / Δt +
        C_v * (T_next_lim x - T_prev_lim x) / Δt =
      ∑ g : Fin (G + 1), pointwiseDiv (fun y ↦
        ((1 / 3 : ℝ) * (extGroupInt grid g (fun ν ↦
          (4 * Real.pi / (σ_a y ν (T_next_lim y) + σ_s y ν (T_next_lim y))) *
            dimensionlessPlanckDerivT ν (T_next_lim y)) /
          extGroupPlanckDerivT grid g (T_next_lim y))) •
        gradient (fun z ↦ extGroupPlanck grid g (T_next_lim z)) y) x) ∧
    (((T_next_lim x) ^ 4 - (T_prev_lim x) ^ 4) / Δt +
        C_v * (T_next_lim x - T_prev_lim x) / Δt =
      pointwiseDiv (fun y ↦
        ((1 / 3 : ℝ) * ((4 * (T_next_lim y) ^ 3)⁻¹ * ∑ g : Fin (G + 1),
          extGroupInt grid g (fun ν ↦
            (4 * Real.pi / (σ_a y ν (T_next_lim y) + σ_s y ν (T_next_lim y))) *
              dimensionlessPlanckDerivT ν (T_next_lim y)))) •
        gradient (fun z ↦ (T_next_lim z) ^ 4) y) x) := by
  have hx_mem : x ∈ Metric.ball x r := Metric.mem_ball_self hr
  let D0 : Fin (G + 1) → Space3 → ℝ := fun g y ↦
    extGroupInt grid g (fun ν ↦ (1 / (σ_a y ν (T_next_lim y) + σ_s y ν (T_next_lim y))) *
      dimensionlessPlanckDerivT ν (T_next_lim y)) / extGroupPlanckDerivT grid g (T_next_lim y)
  let F_lim : Fin (G + 1) → Space3 → Space3 := fun g y ↦
    -((1 / 3 : ℝ) * D0 g y) • gradient (fun z ↦ extGroupPlanck grid g (T_next_lim z)) y
  let J_lim : Fin (G + 1) → Space3 → Space3 := fun g y ↦
    ((1 / 3 : ℝ) * (extGroupInt grid g (fun ν ↦
      (4 * Real.pi / (σ_a y ν (T_next_lim y) + σ_s y ν (T_next_lim y))) *
        dimensionlessPlanckDerivT ν (T_next_lim y)) /
      extGroupPlanckDerivT grid g (T_next_lim y))) •
    gradient (fun z ↦ extGroupPlanck grid g (T_next_lim z)) y
  have hF_lim : ∀ g : Fin (G + 1), ∀ y ∈ Metric.ball x r,
      Tendsto (fun ε ↦ (1 / (3 * ε)) • R_next_ε ε g y) (𝓝[>] 0) (𝓝 (F_lim g y)) := fun g y hy ↦
    semiDiscrete_gray_flux_tendsto_ext grid g (hT_next_pos y hy) (hT_next_lim y hy)
      (hsol.mono fun _ h ↦ h y hy) (hρ_diff g y hy) (hQ_reg g y hy) (hQ_avg g y hy)
      (hW_meas g y hy) (hW_bound g y hy) (hW_lim g y hy) (hD0_ne g y hy)
      (hgrad_lim g y hy) (hdivQ_lim g y hy) (hdtR_lim g y hy)
  have hdiv_lim : ∀ g : Fin (G + 1), (∃ G' : Space3 →L[ℝ] Space3, HasFDerivAt (F_lim g) G' x) ∧
      Tendsto (fun ε ↦ pointwiseDiv (fun y ↦ (1 / (3 * ε)) • R_next_ε ε g y) x)
        (𝓝[>] 0) (𝓝 (pointwiseDiv (F_lim g) x)) := fun g ↦ by
    obtain ⟨G', hF_ev, hUnif⟩ := hflux_unif g
    obtain ⟨hG, hlim⟩ := hasFDerivAt_and_tendsto_pointwiseDiv_of_tendstoUniformlyOnFilter
      (F' := fun ε y ↦ fderiv ℝ (fun z ↦ (1 / (3 * ε)) • R_next_ε ε g z) y)
      hUnif hF_ev (Filter.Eventually.mono (Metric.ball_mem_nhds x hr) fun y hy ↦ hF_lim g y hy)
    exact ⟨⟨G' x, hG⟩, hlim⟩
  have hR_diff_ev :
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ g : Fin (G + 1), DifferentiableAt ℝ (R_next_ε ε g) x :=
    eventually_all.mpr fun g ↦ by
      obtain ⟨_, hF_ev, _⟩ := hflux_unif g
      filter_upwards [self_mem_nhdsWithin, hF_ev.curry.mono fun _ h ↦ h.self_of_nhds]
        with ε (hε : 0 < ε) hfd
      exact diffAt_of_smul_hasFDerivAt (by positivity : (1 / (3 * ε) : ℝ) ≠ 0) hfd
  have heq_bal : (fun ε ↦
      4 * Real.pi * (∑ g : Fin (G + 1), ρ_next_ε ε g x - ∑ g : Fin (G + 1), ρ_prev_ε ε g x) / Δt +
      C_v * (T_next_ε ε x - T_prev_ε ε x) / Δt) =ᶠ[𝓝[>] 0]
      fun ε ↦ -(4 * Real.pi) *
        ∑ g : Fin (G + 1), pointwiseDiv (fun y ↦ (1 / (3 * ε)) • R_next_ε ε g y) x := by
    filter_upwards [self_mem_nhdsWithin, hsol, hR_diff_ev] with ε (hε : 0 < ε) hε_sol hε_R
    rw [semiDiscrete_gray_energy_conservation hε.ne' (hε_sol x hx_mem) hε_R]
    simp_rw [fun g ↦ pointwiseDiv_const_smul (1 / (3 * ε)) (hε_R g), ← Finset.mul_sum]; ring
  have hLHS_lim :=
    (((tendsto_const_nhds (x := 4 * Real.pi)).mul
      ((tendsto_finsetSum Finset.univ fun g _ ↦ hρ_next_lim g).sub
        (tendsto_finsetSum Finset.univ fun g _ ↦ hρ_prev_lim g))).div_const Δt).add
      (((tendsto_const_nhds (x := C_v)).mul ((hT_next_lim x hx_mem).sub hT_prev_lim)).div_const Δt)
  have hRHS_lim : Tendsto (fun ε ↦ -(4 * Real.pi) *
      ∑ g : Fin (G + 1), pointwiseDiv (fun y ↦ (1 / (3 * ε)) • R_next_ε ε g y) x) (𝓝[>] 0)
      (𝓝 (-(4 * Real.pi) * ∑ g : Fin (G + 1), pointwiseDiv (F_lim g) x)) :=
    tendsto_const_nhds.mul (tendsto_finsetSum Finset.univ fun g _ ↦ (hdiv_lim g).2)
  have hlim_eq := tendsto_nhds_unique hLHS_lim (hRHS_lim.congr' heq_bal.symm)
  have h4pi_eq : ∀ g : Fin (G + 1), (fun y ↦ (-(4 * Real.pi)) • F_lim g y) = J_lim g := fun g ↦
    funext fun y ↦ by
      dsimp only [F_lim, D0, J_lim]; rw [smul_smul]; congr 1
      have hpull : extGroupInt grid g (fun ν ↦
            (4 * Real.pi / (σ_a y ν (T_next_lim y) + σ_s y ν (T_next_lim y))) *
              dimensionlessPlanckDerivT ν (T_next_lim y)) =
          4 * Real.pi * extGroupInt grid g (fun ν ↦
            (1 / (σ_a y ν (T_next_lim y) + σ_s y ν (T_next_lim y))) *
              dimensionlessPlanckDerivT ν (T_next_lim y)) := by
        rw [← extGroupInt_const_mul]; exact extGroupInt_congr grid g fun ν _ ↦ by ring
      rw [hpull]; ring
  have hF_diff : ∀ g : Fin (G + 1), DifferentiableAt ℝ (F_lim g) x := fun g ↦ by
    obtain ⟨_, hG⟩ := (hdiv_lim g).1; exact hG.differentiableAt
  have hdiff_J : ∀ g : Fin (G + 1), DifferentiableAt ℝ (J_lim g) x := fun g ↦ by
    rw [← h4pi_eq g]; exact (hF_diff g).const_smul (-(4 * Real.pi))
  have heq5_11 :
      4 * Real.pi * (∑ g : Fin (G + 1), extGroupPlanck grid g (T_next_lim x) -
        ∑ g : Fin (G + 1), extGroupPlanck grid g (T_prev_lim x)) / Δt +
        C_v * (T_next_lim x - T_prev_lim x) / Δt =
      ∑ g : Fin (G + 1), pointwiseDiv (J_lim g) x := by
    rw [hlim_eq, Finset.mul_sum]
    exact Finset.sum_congr rfl fun g _ ↦ by
      rw [← h4pi_eq g, pointwiseDiv_const_smul (-(4 * Real.pi)) (hF_diff g)]
  refine ⟨heq5_11, ?_⟩
  have hT4_eq :
      4 * Real.pi * (∑ g : Fin (G + 1), extGroupPlanck grid g (T_next_lim x) -
        ∑ g : Fin (G + 1), extGroupPlanck grid g (T_prev_lim x)) =
      (T_next_lim x) ^ 4 - (T_prev_lim x) ^ 4 := by
    rw [mul_sub, four_pi_sum_extGroupPlanck_eq_pow4 grid h0 (hT_next_pos x hx_mem),
      four_pi_sum_extGroupPlanck_eq_pow4 grid h0 hT_prev_pos]
  have hsum_flux : (fun y ↦ ∑ g : Fin (G + 1), J_lim g y) =ᶠ[𝓝 x]
      fun y ↦ ((1 / 3 : ℝ) * ((4 * (T_next_lim y) ^ 3)⁻¹ * ∑ g : Fin (G + 1),
        extGroupInt grid g (fun ν ↦
          (4 * Real.pi / (σ_a y ν (T_next_lim y) + σ_s y ν (T_next_lim y))) *
            dimensionlessPlanckDerivT ν (T_next_lim y)))) •
      gradient (fun z ↦ (T_next_lim z) ^ 4) y := by
    filter_upwards [Metric.ball_mem_nhds x hr] with y hy
    have hTpos := hT_next_pos y hy; have hTne : T_next_lim y ≠ 0 := hTpos.ne'
    have hgrad_Bg : ∀ g : Fin (G + 1),
        gradient (fun z ↦ extGroupPlanck grid g (T_next_lim z)) y =
          extGroupPlanckDerivT grid g (T_next_lim y) • gradient T_next_lim y := fun g ↦
      ((hasDerivAt_extGroupPlanck grid h0 g hTpos).comp_hasGradientAt
        (hT_next_diff y hy).hasFDerivAt.hasGradientAt).gradient
    dsimp only [J_lim]
    simp_rw [hgrad_Bg, smul_smul, ← Finset.sum_smul,
      gradient_pow4_comp (hT_next_diff y hy), smul_smul]
    congr 1; rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    have hP := (extGroupPlanckDerivT_pos grid g hTpos).ne'; field_simp [hTne, hP]
  rw [← hT4_eq, heq5_11,
    ← Papers.arxiv_2211_16695.pointwiseDiv_sum Finset.univ (fun g _ ↦ hdiff_J g),
    pointwiseDiv_congr_of_eventuallyEq hsum_flux]

/-! ### Part 2: Section 5.3 — Frequency-dependent diffusion regime of `(5.2)` (eqs. 5.13–5.17) -/

/-- **Section 5.3 (eqs. 5.13–5.14)**: taking the second angular moment of the implicit `Q`-update
equation (5.3) in the FDDL regime (`C = 1/ε`, `L_a = ε`, `L_s = 1/ε`) yields
`K^{n+1}_{Q_g} → 0` as `ε → 0⁺`. -/
theorem semiDiscrete_fddl_KQ_next_tendsto {G : ℕ} {Δt : ℝ}
    {σ_a1_ε σ_a2_ε σ_a_ε σ_s_ε σ_t_ε B_next_ε ρ_prev_ε ρ_next_ε : ℝ → Fin G → Space3 → ℝ}
    {R_prev_ε R_next_ε : ℝ → Fin G → Space3 → Space3}
    {Q_prev_ε Q_next_ε : ℝ → Fin G → Space3 → Sphere3 → ℝ}
    {x : Space3} (g : Fin G) (i j : Fin 3) {σs0 : ℝ} (hσs0 : σs0 ≠ 0)
    (hσs_lim : Tendsto (fun ε ↦ σ_s_ε ε g x) (𝓝[>] 0) (𝓝 σs0))
    (hσa_bdd : ∃ M_a : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ‖σ_a_ε ε g x‖ ≤ M_a)
    (hsrc_bdd : ∃ M_0 : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ‖σ_a2_ε ε g x * B_next_ε ε g x - σ_a1_ε ε g x * ρ_next_ε ε g x‖ ≤ M_0)
    (hsol : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      SolvesSemiDiscreteQUpdate (1 / ε) ε (1 / ε) Δt
        (σ_a1_ε ε) (σ_a2_ε ε) (σ_a_ε ε) (σ_s_ε ε) (σ_t_ε ε) (B_next_ε ε)
        (ρ_prev_ε ε) (ρ_next_ε ε) (R_prev_ε ε) (R_next_ε ε) (Q_prev_ε ε) (Q_next_ε ε) x)
    (hQ_cont : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Continuous (Q_next_ε ε g x))
    (hdt_ρ_bdd : ∃ M₁ : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ‖(ρ_next_ε ε g x - ρ_prev_ε ε g x) / Δt‖ ≤ M₁)
    (hdt_Q_bdd : ∃ M₂ : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ Ω : Sphere3,
      ‖(Q_next_ε ε g x Ω - Q_prev_ε ε g x Ω) / Δt‖ ≤ M₂)
    (hgrad_bdd : ∃ M₃ : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ Ω : Sphere3,
      ‖gradient (fun y ↦ ρ_next_ε ε g y + ⟪Ω.1, R_next_ε ε g y⟫_ℝ + Q_next_ε ε g y Ω) x‖ ≤
        M₃) :
    Tendsto (fun ε ↦ angSecondMoment (Q_next_ε ε g x) i j) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨M_a, hMa⟩ := hσa_bdd; obtain ⟨M_0, hM0⟩ := hsrc_bdd
  have hε0 := tendsto_id_nhdsWithin_zero
  have hε2_a : Tendsto (fun ε ↦ ε ^ 2 * σ_a_ε ε g x) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' ?_
      (by simpa using (hε0.pow 2).mul (tendsto_const_nhds (x := max M_a 0)))
    filter_upwards [hMa] with ε ha
    rw [norm_mul, Real.norm_of_nonneg (sq_nonneg ε)]
    exact mul_le_mul_of_nonneg_left (ha.trans (le_max_left _ _)) (sq_nonneg ε)
  have hden : Tendsto (fun ε ↦ ε * (ε * σ_a_ε ε g x + 1 / ε * σ_s_ε ε g x)) (𝓝[>] 0) (𝓝 σs0) := by
    have hadd : Tendsto (fun ε ↦ ε ^ 2 * σ_a_ε ε g x + σ_s_ε ε g x) (𝓝[>] 0) (𝓝 σs0) := by
      simpa using hε2_a.add hσs_lim
    refine hadd.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε); field_simp [hε.ne']
  have hsrc : Tendsto (fun ε ↦ ε * ε * (if i = j then (1 / 3 : ℝ) else 0) *
      (σ_a2_ε ε g x * B_next_ε ε g x - σ_a1_ε ε g x * ρ_next_ε ε g x)) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' ?_
      (by simpa using (hε0.pow 2).mul (tendsto_const_nhds (x := max M_0 0)))
    filter_upwards [hM0] with ε h0
    rw [show ε * ε = ε ^ 2 by ring, norm_mul, norm_mul, Real.norm_of_nonneg (sq_nonneg ε)]
    have hδ : ‖(if i = j then (1 / 3 : ℝ) else 0)‖ ≤ 1 := by split_ifs <;> norm_num
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hδ (sq_nonneg ε))
      (h0.trans (le_max_left _ _)) (norm_nonneg _) (by positivity)).trans_eq (by ring)
  exact semiDiscrete_KQ_next_tendsto_of_scales (L_a_ε := fun ε ↦ ε) (L_s_ε := fun ε ↦ 1 / ε)
    hσs0 g i j hden hsrc hsol hQ_cont hdt_ρ_bdd hdt_Q_bdd hgrad_bdd

/-- **Section 5.3 (eq. 5.15)**: scaled first-moment flux limit in the FDDL regime:
`-(1 / ε) • R^{n+1}_g → (1 / σ'_{s,g}) • ∇ ρ^{n+1}_g` as `ε → 0⁺`.
Parameterized by `T_arg : ℝ → Space3 → ℝ` (with positive limit `T_arg_lim`) to encompass both
the `T^{n+1}` argument printed in eq. (5.15) and the `T_r^{n+1}` argument printed in eq. (5.16). -/
theorem semiDiscrete_fddl_flux_tendsto {G : ℕ} (grid : FreqGrid G) {C_v Δt : ℝ}
    {σ_a1_ε σ_a2_ε B_next_ε ρ_prev_ε ρ_next_ε : ℝ → Fin G → Space3 → ℝ}
    {σ_a σ_s : Space3 → ℝ → ℝ → ℝ}
    {R_prev_ε R_next_ε : ℝ → Fin G → Space3 → Space3}
    {Q_prev_ε : ℝ → Fin G → Space3 → Sphere3 → ℝ}
    {T_prev_ε T_next_ε T_arg : ℝ → Space3 → ℝ}
    {ρ_next_lim : Fin G → Space3 → ℝ} {T_arg_lim : Space3 → ℝ}
    {y : Space3} (g : Fin G) (hT0 : 0 < T_arg_lim y)
    (hT_arg_lim : Tendsto (fun ε ↦ T_arg ε y) (𝓝[>] 0) (𝓝 (T_arg_lim y)))
    (hsol : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      SolvesSemiDiscreteMacro (1 / ε) 1 C_v ε (1 / ε) Δt (σ_a1_ε ε) (σ_a2_ε ε)
        (fun g' z ↦ decomposedTotalOpacity grid g' ε (1 / ε)
          (fun ν ↦ σ_a z ν (T_arg ε z)) (fun ν ↦ σ_s z ν (T_arg ε z)) (T_arg ε z))
        (B_next_ε ε) (ρ_prev_ε ε) (ρ_next_ε ε) (R_prev_ε ε) (R_next_ε ε) (Q_prev_ε ε)
        (T_prev_ε ε) (T_next_ε ε) y)
    (hρ_diff : ∀ᶠ ε in 𝓝[>] (0 : ℝ), DifferentiableAt ℝ (ρ_next_ε ε g) y)
    (hQ_reg : ∀ᶠ ε in 𝓝[>] (0 : ℝ), SphereSpaceReg (Q_prev_ε ε g) y)
    (hQ_avg : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᶠ z in 𝓝 y, angAvg (Q_prev_ε ε g z) = 0)
    (hW_meas : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      AEStronglyMeasurable
        (fun ν ↦ 1 / (ε ^ 2 * σ_a y ν (T_arg ε y) + σ_s y ν (T_arg ε y)))
        (volume.restrict (Ioc (grid.lo g) (grid.hi g))))
    (hW_bound : ∃ M : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ ν ∈ Ioc (grid.lo g) (grid.hi g),
      ‖1 / (ε ^ 2 * σ_a y ν (T_arg ε y) + σ_s y ν (T_arg ε y))‖ ≤ M)
    (hW_lim : ∀ ν ∈ Ioc (grid.lo g) (grid.hi g),
      Tendsto (fun ε ↦ 1 / (ε ^ 2 * σ_a y ν (T_arg ε y) + σ_s y ν (T_arg ε y))) (𝓝[>] 0)
        (𝓝 (1 / σ_s y ν (T_arg_lim y))))
    (hD0_ne : grid.groupInt g (fun ν ↦ (1 / σ_s y ν (T_arg_lim y)) *
      dimensionlessPlanckDerivT ν (T_arg_lim y)) ≠ 0)
    (hgrad_lim : Tendsto (fun ε ↦ gradient (ρ_next_ε ε g) y) (𝓝[>] 0)
      (𝓝 (gradient (ρ_next_lim g) y)))
    (hdivQ_lim : Tendsto (fun ε ↦ divSecondMoment (Q_prev_ε ε g) y) (𝓝[>] 0) (𝓝 0))
    (hdtR_lim : Tendsto (fun ε ↦ (ε / Δt) • (R_next_ε ε g y - R_prev_ε ε g y)) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun ε ↦ -(1 / ε) • R_next_ε ε g y) (𝓝[>] 0)
      (𝓝 (fddlScatterOpacityInv grid g (fun ν ↦ σ_s y ν (T_arg_lim y)) (T_arg_lim y) •
        gradient (ρ_next_lim g) y)) := by
  have hnum_lim := tendsto_groupInt_mul_dimensionlessPlanckDerivT grid g hT0 hT_arg_lim
    hW_meas hW_bound hW_lim
  have hD_lim : Tendsto (fun ε ↦
      grid.groupInt g (fun ν ↦ (1 / (ε ^ 2 * σ_a y ν (T_arg ε y) + σ_s y ν (T_arg ε y))) *
        dimensionlessPlanckDerivT ν (T_arg ε y)) / grid.groupPlanckDerivT g (T_arg ε y))
      (𝓝[>] 0)
      (𝓝 (fddlScatterOpacityInv grid g (fun ν ↦ σ_s y ν (T_arg_lim y)) (T_arg_lim y))) := by
    rw [fddlScatterOpacityInv_def]
    exact hnum_lim.div (tendsto_groupPlanckDerivT grid g hT0 hT_arg_lim)
      (grid.groupPlanckDerivT_pos g hT0).ne'
  have hvec_lim : Tendsto (fun ε ↦ gradient (ρ_next_ε ε g) y +
      (3 : ℝ) • divSecondMoment (Q_prev_ε ε g) y +
      (ε / Δt) • (R_next_ε ε g y - R_prev_ε ε g y)) (𝓝[>] 0) (𝓝 (gradient (ρ_next_lim g) y)) := by
    simpa using (hgrad_lim.add ((tendsto_const_nhds (x := (3 : ℝ))).smul hdivQ_lim)).add hdtR_lim
  refine (hD_lim.smul hvec_lim).congr' ?_
  filter_upwards [self_mem_nhdsWithin, hT_arg_lim.eventually (isOpen_Ioi.mem_nhds hT0),
    hnum_lim.eventually_ne hD0_ne, hsol, hρ_diff, hQ_reg, hQ_avg]
    with ε (hε : 0 < ε) hTε hDε hε_sol hε_ρ hε_Q hε_avg
  have hσt := totalOpacity_mul_eq grid g (T := T_arg ε y) hε hε
    (fun ν ↦ σ_a y ν (T_arg ε y)) (fun ν ↦ σ_s y ν (T_arg ε y))
  simp_rw [← sq] at hσt
  exact (semiDiscrete_first_moment_eq hε.ne'
    (div_ne_zero hDε (grid.groupPlanckDerivT_pos g hTε).ne') g hσt hε_sol hε_ρ hε_Q hε_avg).symm

/-- **Section 5.3 (eqs. 5.16–5.17)**: asymptotic-preserving frequency-dependent diffusion limit
of the semi-discrete scheme (5.2), yielding both the multi-group radiation diffusion equation
(5.16) and the material temperature equation (5.17). Parameterized by `T_arg` (with positive
limit `T_arg_lim`) to accommodate both the `T^{n+1}` argument of eq. (5.15) and the `T_r^{n+1}`
argument of eq. (5.16). -/
theorem semiDiscrete_fddl_ap_limit {G : ℕ} (grid : FreqGrid G) {C_v Δt r : ℝ} (hr : 0 < r)
    {σ_a1_ε σ_a2_ε B_next_ε ρ_prev_ε ρ_next_ε : ℝ → Fin G → Space3 → ℝ}
    {σ_a σ_s : Space3 → ℝ → ℝ → ℝ}
    {R_prev_ε R_next_ε : ℝ → Fin G → Space3 → Space3}
    {Q_prev_ε : ℝ → Fin G → Space3 → Sphere3 → ℝ}
    {T_prev_ε T_next_ε T_arg : ℝ → Space3 → ℝ}
    {σ_a1_lim σ_a2_lim B_next_lim ρ_prev_lim ρ_next_lim : Fin G → Space3 → ℝ}
    {T_prev_lim T_next_lim T_arg_lim : Space3 → ℝ} {x : Space3}
    (hT_arg_pos : ∀ y ∈ Metric.ball x r, 0 < T_arg_lim y)
    (hT_arg_lim : ∀ y ∈ Metric.ball x r,
      Tendsto (fun ε ↦ T_arg ε y) (𝓝[>] 0) (𝓝 (T_arg_lim y)))
    (hT_prev_lim : Tendsto (fun ε ↦ T_prev_ε ε x) (𝓝[>] 0) (𝓝 (T_prev_lim x)))
    (hT_next_lim : Tendsto (fun ε ↦ T_next_ε ε x) (𝓝[>] 0) (𝓝 (T_next_lim x)))
    (hρ_prev_lim : ∀ g : Fin G, Tendsto (fun ε ↦ ρ_prev_ε ε g x) (𝓝[>] 0) (𝓝 (ρ_prev_lim g x)))
    (hρ_next_lim : ∀ g : Fin G, Tendsto (fun ε ↦ ρ_next_ε ε g x) (𝓝[>] 0) (𝓝 (ρ_next_lim g x)))
    (hσ1_lim : ∀ g : Fin G, Tendsto (fun ε ↦ σ_a1_ε ε g x) (𝓝[>] 0) (𝓝 (σ_a1_lim g x)))
    (hσ2_lim : ∀ g : Fin G, Tendsto (fun ε ↦ σ_a2_ε ε g x) (𝓝[>] 0) (𝓝 (σ_a2_lim g x)))
    (hB_lim : ∀ g : Fin G, Tendsto (fun ε ↦ B_next_ε ε g x) (𝓝[>] 0) (𝓝 (B_next_lim g x)))
    (hsol : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ y ∈ Metric.ball x r,
      SolvesSemiDiscreteMacro (1 / ε) 1 C_v ε (1 / ε) Δt (σ_a1_ε ε) (σ_a2_ε ε)
        (fun g' z ↦ decomposedTotalOpacity grid g' ε (1 / ε)
          (fun ν ↦ σ_a z ν (T_arg ε z)) (fun ν ↦ σ_s z ν (T_arg ε z)) (T_arg ε z))
        (B_next_ε ε) (ρ_prev_ε ε) (ρ_next_ε ε) (R_prev_ε ε) (R_next_ε ε) (Q_prev_ε ε)
        (T_prev_ε ε) (T_next_ε ε) y)
    (hρ_diff : ∀ g : Fin G, ∀ y ∈ Metric.ball x r,
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), DifferentiableAt ℝ (ρ_next_ε ε g) y)
    (hQ_reg : ∀ g : Fin G, ∀ y ∈ Metric.ball x r,
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), SphereSpaceReg (Q_prev_ε ε g) y)
    (hQ_avg : ∀ g : Fin G, ∀ y ∈ Metric.ball x r,
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᶠ z in 𝓝 y, angAvg (Q_prev_ε ε g z) = 0)
    (hW_meas : ∀ g : Fin G, ∀ y ∈ Metric.ball x r, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      AEStronglyMeasurable
        (fun ν ↦ 1 / (ε ^ 2 * σ_a y ν (T_arg ε y) + σ_s y ν (T_arg ε y)))
        (volume.restrict (Ioc (grid.lo g) (grid.hi g))))
    (hW_bound : ∀ g : Fin G, ∀ y ∈ Metric.ball x r, ∃ M : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∀ ν ∈ Ioc (grid.lo g) (grid.hi g),
        ‖1 / (ε ^ 2 * σ_a y ν (T_arg ε y) + σ_s y ν (T_arg ε y))‖ ≤ M)
    (hW_lim : ∀ g : Fin G, ∀ y ∈ Metric.ball x r, ∀ ν ∈ Ioc (grid.lo g) (grid.hi g),
      Tendsto (fun ε ↦ 1 / (ε ^ 2 * σ_a y ν (T_arg ε y) + σ_s y ν (T_arg ε y))) (𝓝[>] 0)
        (𝓝 (1 / σ_s y ν (T_arg_lim y))))
    (hD0_ne : ∀ g : Fin G, ∀ y ∈ Metric.ball x r,
      grid.groupInt g (fun ν ↦ (1 / σ_s y ν (T_arg_lim y)) *
        dimensionlessPlanckDerivT ν (T_arg_lim y)) ≠ 0)
    (hgrad_lim : ∀ g : Fin G, ∀ y ∈ Metric.ball x r,
      Tendsto (fun ε ↦ gradient (ρ_next_ε ε g) y) (𝓝[>] 0) (𝓝 (gradient (ρ_next_lim g) y)))
    (hdivQ_lim : ∀ g : Fin G, ∀ y ∈ Metric.ball x r,
      Tendsto (fun ε ↦ divSecondMoment (Q_prev_ε ε g) y) (𝓝[>] 0) (𝓝 0))
    (hdtR_lim : ∀ g : Fin G, ∀ y ∈ Metric.ball x r,
      Tendsto (fun ε ↦ (ε / Δt) • (R_next_ε ε g y - R_prev_ε ε g y)) (𝓝[>] 0) (𝓝 0))
    (hflux_unif : ∀ g : Fin G, ∃ G' : Space3 → Space3 →L[ℝ] Space3,
      (∀ᶠ p : ℝ × Space3 in (𝓝[>] 0) ×ˢ 𝓝 x, HasFDerivAt
        (fun y ↦ -(1 / (3 * p.1)) • R_next_ε p.1 g y)
        (fderiv ℝ (fun y ↦ -(1 / (3 * p.1)) • R_next_ε p.1 g y) p.2) p.2) ∧
      TendstoUniformlyOnFilter
        (fun ε y ↦ fderiv ℝ (fun z ↦ -(1 / (3 * ε)) • R_next_ε ε g z) y)
        G' (𝓝[>] 0) (𝓝 x)) :
    (∀ g : Fin G,
      (ρ_next_lim g x - ρ_prev_lim g x) / Δt -
        pointwiseDiv (fun y ↦ ((1 / 3 : ℝ) *
          fddlScatterOpacityInv grid g (fun ν ↦ σ_s y ν (T_arg_lim y)) (T_arg_lim y)) •
          gradient (ρ_next_lim g) y) x =
      σ_a2_lim g x * B_next_lim g x - σ_a1_lim g x * ρ_next_lim g x) ∧
    C_v * (T_next_lim x - T_prev_lim x) / Δt =
      ∑ g : Fin G, 4 * Real.pi *
        (σ_a1_lim g x * ρ_next_lim g x - σ_a2_lim g x * B_next_lim g x) := by
  have hx_mem : x ∈ Metric.ball x r := Metric.mem_ball_self hr
  refine ⟨fun g ↦ ?_, ?_⟩
  · let F_lim : Space3 → Space3 := fun y ↦
      ((1 / 3 : ℝ) * fddlScatterOpacityInv grid g (fun ν ↦ σ_s y ν (T_arg_lim y)) (T_arg_lim y)) •
        gradient (ρ_next_lim g) y
    have hF_lim : ∀ y ∈ Metric.ball x r,
        Tendsto (fun ε ↦ -(1 / (3 * ε)) • R_next_ε ε g y) (𝓝[>] 0) (𝓝 (F_lim y)) := fun y hy ↦ by
      have hfl := (tendsto_const_nhds (x := (1 / 3 : ℝ))).smul
        (semiDiscrete_fddl_flux_tendsto grid g (hT_arg_pos y hy) (hT_arg_lim y hy)
          (hsol.mono fun _ h ↦ h y hy) (hρ_diff g y hy) (hQ_reg g y hy) (hQ_avg g y hy)
          (hW_meas g y hy) (hW_bound g y hy) (hW_lim g y hy) (hD0_ne g y hy)
          (hgrad_lim g y hy) (hdivQ_lim g y hy) (hdtR_lim g y hy))
      rw [smul_smul] at hfl
      exact hfl.congr fun ε ↦ by rw [smul_smul]; congr 1; ring
    obtain ⟨G', hF_ev, hUnif⟩ := hflux_unif g
    have hdiv_lim : Tendsto (fun ε ↦ pointwiseDiv (fun y ↦ -(1 / (3 * ε)) • R_next_ε ε g y) x)
        (𝓝[>] 0) (𝓝 (pointwiseDiv F_lim x)) :=
      (hasFDerivAt_and_tendsto_pointwiseDiv_of_tendstoUniformlyOnFilter
        (F' := fun ε y ↦ fderiv ℝ (fun z ↦ -(1 / (3 * ε)) • R_next_ε ε g z) y)
        hUnif hF_ev (Filter.Eventually.mono (Metric.ball_mem_nhds x hr) hF_lim)).2
    have hR_diff_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), DifferentiableAt ℝ (R_next_ε ε g) x := by
      filter_upwards [self_mem_nhdsWithin, hF_ev.curry.mono fun _ h ↦ h.self_of_nhds]
        with ε (hε : 0 < ε) hfd
      exact diffAt_of_smul_hasFDerivAt (neg_ne_zero.mpr (by positivity : (1 / (3 * ε) : ℝ) ≠ 0)) hfd
    have heq_g : (fun ε ↦ (ρ_next_ε ε g x - ρ_prev_ε ε g x) / Δt -
        pointwiseDiv (fun y ↦ -(1 / (3 * ε)) • R_next_ε ε g y) x) =ᶠ[𝓝[>] 0]
        fun ε ↦ σ_a2_ε ε g x * B_next_ε ε g x - σ_a1_ε ε g x * ρ_next_ε ε g x := by
      filter_upwards [self_mem_nhdsWithin, hsol, hR_diff_ev] with ε (hε : 0 < ε) hε_sol hε_R
      have h1 := (solvesSemiDiscreteMacro_iff.mp (hε_sol x hx_mem)).1 g
      rw [one_div_one_div, angAvg_directional_grad_inner_eq_div hε_R] at h1
      rw [pointwiseDiv_const_smul (-(1 / (3 * ε))) hε_R]
      have hε0 := hε.ne'; have hmul := congrArg (fun v ↦ (1 / ε) * v) h1
      linarith [show (1 / ε) * (ε * (ρ_next_ε ε g x - ρ_prev_ε ε g x) / Δt +
            (1 / 3 : ℝ) * pointwiseDiv (R_next_ε ε g) x) =
          (ρ_next_ε ε g x - ρ_prev_ε ε g x) / Δt -
            -(1 / (3 * ε)) * pointwiseDiv (R_next_ε ε g) x by field_simp [hε0]; ring,
        show (1 / ε) * (ε * (σ_a2_ε ε g x * B_next_ε ε g x - σ_a1_ε ε g x * ρ_next_ε ε g x)) =
          σ_a2_ε ε g x * B_next_ε ε g x - σ_a1_ε ε g x * ρ_next_ε ε g x by field_simp [hε0]]
    exact tendsto_nhds_unique ((((hρ_next_lim g).sub (hρ_prev_lim g)).div_const Δt).sub hdiv_lim)
      ((((hσ2_lim g).mul (hB_lim g)).sub ((hσ1_lim g).mul (hρ_next_lim g))).congr' heq_g.symm)
  · have heq_T : (fun ε ↦ C_v * (T_next_ε ε x - T_prev_ε ε x) / Δt) =ᶠ[𝓝[>] 0]
        fun ε ↦ ∑ g : Fin G, 4 * Real.pi *
          (σ_a1_ε ε g x * ρ_next_ε ε g x - σ_a2_ε ε g x * B_next_ε ε g x) := by
      filter_upwards [self_mem_nhdsWithin, hsol] with ε (hε : 0 < ε) hε_sol
      have hε0 := hε.ne'
      have h3 := (solvesSemiDiscreteMacro_iff.mp (hε_sol x hx_mem)).2.2
      have hmul := congrArg (fun v ↦ (1 / ε) * v) h3
      rw [Finset.mul_sum,
        show (1 / ε) * ((C_v / (1 / ε * 1)) * (T_next_ε ε x - T_prev_ε ε x) / Δt) =
          C_v * (T_next_ε ε x - T_prev_ε ε x) / Δt by field_simp [hε0]] at hmul
      exact hmul.trans (Finset.sum_congr rfl fun g _ ↦ by field_simp [hε0])
    have hRHS : Tendsto (fun ε ↦ ∑ g : Fin G, 4 * Real.pi *
        (σ_a1_ε ε g x * ρ_next_ε ε g x - σ_a2_ε ε g x * B_next_ε ε g x)) (𝓝[>] 0)
        (𝓝 (∑ g : Fin G, 4 * Real.pi *
          (σ_a1_lim g x * ρ_next_lim g x - σ_a2_lim g x * B_next_lim g x))) :=
      tendsto_finsetSum Finset.univ fun g _ ↦
        tendsto_const_nhds.mul (((hσ1_lim g).mul (hρ_next_lim g)).sub ((hσ2_lim g).mul (hB_lim g)))
    exact tendsto_nhds_unique
      (((tendsto_const_nhds (x := C_v)).mul (hT_next_lim.sub hT_prev_lim)).div_const Δt)
      (hRHS.congr' heq_T.symm)

end Papers.arxiv_2211_16695

end
