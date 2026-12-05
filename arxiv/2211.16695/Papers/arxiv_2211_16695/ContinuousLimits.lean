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

import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.Gradient

/-!
# Continuous FRTE Nondimensionalization and Leading-Order Expansions (`arXiv:2211.16695v1`)

Formalization of Section 2.1 and leading-order Hilbert-expansion derivations in Appendix A of
Zhang, Song, Shi, and Tang (`arXiv:2211.16695v1`):
- Nondimensionalization of the dimensional FRTE (eq. 2.1) to the dimensionless form (eq. 2.2)
  and the scaled regime `P_0 = 1, C = 1 / ε` (eq. 2.4 under eq. 2.3);
- Exact continuous energy conservation law for `SolvesScaledFRTE`;
- Leading-order Hilbert-expansion identities for scalings (2.5a), (2.5b), and (2.5c).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2211_16695

open MeasureTheory Set Filter Topology KineticTransport
open scoped InnerProductSpace

/-! ### 1. Asymptotic expansion helpers for `SolvesScaledFRTE` -/

/-- Convergence of temperature, Planck distribution, first-order Planck difference quotient,
and opacities along an asymptotic expansion `(T_ε - T0) / ε → T1` as `ε → 0⁺`. -/
theorem tendsto_planck_opacity_expansion {σ_a σ_s : Space3 → ℝ → ℝ → ℝ} {x : Space3}
    {ν T0 T1 : ℝ} {T_ε : ℝ → ℝ} (hν : 0 < ν) (hT0 : 0 < T0)
    (hσa : ContinuousAt (σ_a x ν) T0) (hσs : ContinuousAt (σ_s x ν) T0)
    (hT : Tendsto (fun ε ↦ (T_ε ε - T0) / ε) (𝓝[>] 0) (𝓝 T1)) :
    Tendsto T_ε (𝓝[>] 0) (𝓝 T0) ∧
      Tendsto (fun ε ↦ dimensionlessPlanck ν (T_ε ε)) (𝓝[>] 0)
        (𝓝 (dimensionlessPlanck ν T0)) ∧
      Tendsto (fun ε ↦ (dimensionlessPlanck ν (T_ε ε) - dimensionlessPlanck ν T0) / ε)
        (𝓝[>] 0) (𝓝 (dimensionlessPlanckDerivT ν T0 * T1)) ∧
      Tendsto (fun ε ↦ σ_a x ν (T_ε ε)) (𝓝[>] 0) (𝓝 (σ_a x ν T0)) ∧
      Tendsto (fun ε ↦ σ_s x ν (T_ε ε)) (𝓝[>] 0) (𝓝 (σ_s x ν T0)) := by
  have hT_lim := tendsto_of_expansion hT
  have hd := hasDerivAt_dimensionlessPlanck_temp hν hT0
  have hdslope : Tendsto (fun s ↦ dslope (fun r ↦ dimensionlessPlanck ν r) T0 s)
      (𝓝 T0) (𝓝 (dimensionlessPlanckDerivT ν T0)) := by
    have hc := continuousAt_dslope_same.mpr hd.differentiableAt
    simpa [dslope_same, hd.deriv] using hc.tendsto
  have hB1_lim : Tendsto (fun ε ↦ (dimensionlessPlanck ν (T_ε ε) - dimensionlessPlanck ν T0) / ε)
      (𝓝[>] 0) (𝓝 (dimensionlessPlanckDerivT ν T0 * T1)) := by
    refine ((hdslope.comp hT_lim).mul hT).congr'
      (Filter.Eventually.mono self_mem_nhdsWithin fun ε _ ↦ ?_)
    have hsub := sub_smul_dslope (fun r ↦ dimensionlessPlanck ν r) T0 (T_ε ε)
    rw [smul_eq_mul] at hsub; dsimp only [Function.comp_def]; rw [← hsub]; ring
  exact ⟨hT_lim, hd.continuousAt.tendsto.comp hT_lim, hB1_lim, hσa.tendsto.comp hT_lim,
    hσs.tendsto.comp hT_lim⟩

private lemma scaledFRTE_tendsto_eq {C_v : ℝ} {L_a L_s : ℝ → ℝ}
    {σ_a σ_s : Space3 → ℝ → ℝ → ℝ} {I_ε : ℝ → ℝ → Space3 → Sphere3 → ℝ → ℝ}
    {T_ε : ℝ → ℝ → Space3 → ℝ} {I0 : ℝ → Space3 → Sphere3 → ℝ → ℝ}
    {t : ℝ} {x : Space3} {Ω : Sphere3} {ν : ℝ} (hν : 0 < ν)
    (hsol : ∀ᶠ ε in 𝓝[>] 0, SolvesScaledFRTE ε C_v (L_a ε) (L_s ε) σ_a σ_s (I_ε ε) (T_ε ε) t x)
    (hI_dt : Tendsto (fun ε ↦ deriv (fun s ↦ I_ε ε s x Ω ν) t) (𝓝[>] 0)
      (𝓝 (deriv (fun s ↦ I0 s x Ω ν) t)))
    (hI_grad : Tendsto (fun ε ↦ gradient (fun y ↦ I_ε ε t y Ω ν) x) (𝓝[>] 0)
      (𝓝 (gradient (fun y ↦ I0 t y Ω ν) x)))
    {c rhs : ℝ → ℝ} {c0 L_rhs : ℝ} (hc : Tendsto c (𝓝[>] 0) (𝓝 c0))
    (hrhs : Tendsto rhs (𝓝[>] 0) (𝓝 L_rhs))
    (heq : ∀ᶠ ε in 𝓝[>] 0, 0 < ε →
      c ε * (L_a ε * σ_a x ν (T_ε ε t x) * (dimensionlessPlanck ν (T_ε ε t x) - I_ε ε t x Ω ν) +
        L_s ε * σ_s x ν (T_ε ε t x) * (angAvg (fun Ω' ↦ I_ε ε t x Ω' ν) - I_ε ε t x Ω ν)) =
        rhs ε) : c0 * ⟪Ω.1, gradient (fun y ↦ I0 t y Ω ν) x⟫_ℝ = L_rhs := by
  have hlhs : Tendsto (fun ε ↦ c ε * (ε * deriv (fun s ↦ I_ε ε s x Ω ν) t +
      ⟪Ω.1, gradient (fun y ↦ I_ε ε t y Ω ν) x⟫_ℝ)) (𝓝[>] 0)
      (𝓝 (c0 * ⟪Ω.1, gradient (fun y ↦ I0 t y Ω ν) x⟫_ℝ)) := by
    have h1 : Tendsto (fun ε ↦ ε * deriv (fun s ↦ I_ε ε s x Ω ν) t +
        ⟪Ω.1, gradient (fun y ↦ I_ε ε t y Ω ν) x⟫_ℝ) (𝓝[>] 0)
        (𝓝 (0 * deriv (fun s ↦ I0 s x Ω ν) t + ⟪Ω.1, gradient (fun y ↦ I0 t y Ω ν) x⟫_ℝ)) :=
      ((continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds).mul hI_dt).add
        (tendsto_const_nhds.inner hI_grad)
    simp only [zero_mul, zero_add] at h1
    exact hc.mul h1
  have hcongr : (fun ε ↦ c ε * (ε * deriv (fun s ↦ I_ε ε s x Ω ν) t +
      ⟪Ω.1, gradient (fun y ↦ I_ε ε t y Ω ν) x⟫_ℝ)) =ᶠ[𝓝[>] 0] rhs := by
    filter_upwards [self_mem_nhdsWithin, hsol, heq] with ε (hε : 0 < ε) hε_sol hε_eq
    rw [(solvesScaledFRTE_iff.mp hε_sol).1 Ω ν hν, hε_eq hε]
  exact tendsto_nhds_unique hlhs (hrhs.congr' hcongr.symm)

/-- Extracting the `O(1/ε)` leading-order identity `L = 0` from `SolvesScaledFRTE` by multiplying
by `ε` and taking `ε → 0⁺`. -/
theorem scaledFRTE_inv_eps_eq_zero {C_v : ℝ} {L_a L_s : ℝ → ℝ}
    {σ_a σ_s : Space3 → ℝ → ℝ → ℝ} {I_ε : ℝ → ℝ → Space3 → Sphere3 → ℝ → ℝ}
    {T_ε : ℝ → ℝ → Space3 → ℝ} {I0 : ℝ → Space3 → Sphere3 → ℝ → ℝ}
    {t : ℝ} {x : Space3} {Ω : Sphere3} {ν L : ℝ} (hν : 0 < ν)
    (hsol : ∀ᶠ ε in 𝓝[>] 0, SolvesScaledFRTE ε C_v (L_a ε) (L_s ε) σ_a σ_s (I_ε ε) (T_ε ε) t x)
    (hI_dt : Tendsto (fun ε ↦ deriv (fun s ↦ I_ε ε s x Ω ν) t) (𝓝[>] 0)
      (𝓝 (deriv (fun s ↦ I0 s x Ω ν) t)))
    (hI_grad : Tendsto (fun ε ↦ gradient (fun y ↦ I_ε ε t y Ω ν) x) (𝓝[>] 0)
      (𝓝 (gradient (fun y ↦ I0 t y Ω ν) x)))
    {rhs : ℝ → ℝ} (hrhs : Tendsto rhs (𝓝[>] 0) (𝓝 L))
    (heq : ∀ᶠ ε in 𝓝[>] 0, 0 < ε →
      ε * (L_a ε * σ_a x ν (T_ε ε t x) * (dimensionlessPlanck ν (T_ε ε t x) - I_ε ε t x Ω ν) +
        L_s ε * σ_s x ν (T_ε ε t x) * (angAvg (fun Ω' ↦ I_ε ε t x Ω' ν) - I_ε ε t x Ω ν)) =
        rhs ε) : L = 0 := by
  have h := scaledFRTE_tendsto_eq hν hsol hI_dt hI_grad
    (c := fun ε : ℝ ↦ ε) (continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds) hrhs heq
  rw [id_eq, zero_mul] at h; exact h.symm

/-- Extracting the `O(1)` identity `Ω · ∇ I^(0) = L` from `SolvesScaledFRTE` as `ε → 0⁺`. -/
theorem scaledFRTE_order_one_eq {C_v : ℝ} {L_a L_s : ℝ → ℝ}
    {σ_a σ_s : Space3 → ℝ → ℝ → ℝ} {I_ε : ℝ → ℝ → Space3 → Sphere3 → ℝ → ℝ}
    {T_ε : ℝ → ℝ → Space3 → ℝ} {I0 : ℝ → Space3 → Sphere3 → ℝ → ℝ}
    {t : ℝ} {x : Space3} {Ω : Sphere3} {ν L : ℝ} (hν : 0 < ν)
    (hsol : ∀ᶠ ε in 𝓝[>] 0, SolvesScaledFRTE ε C_v (L_a ε) (L_s ε) σ_a σ_s (I_ε ε) (T_ε ε) t x)
    (hI_dt : Tendsto (fun ε ↦ deriv (fun s ↦ I_ε ε s x Ω ν) t) (𝓝[>] 0)
      (𝓝 (deriv (fun s ↦ I0 s x Ω ν) t)))
    (hI_grad : Tendsto (fun ε ↦ gradient (fun y ↦ I_ε ε t y Ω ν) x) (𝓝[>] 0)
      (𝓝 (gradient (fun y ↦ I0 t y Ω ν) x)))
    {rhs : ℝ → ℝ} (hrhs : Tendsto rhs (𝓝[>] 0) (𝓝 L))
    (heq : ∀ᶠ ε in 𝓝[>] 0, 0 < ε →
      L_a ε * σ_a x ν (T_ε ε t x) * (dimensionlessPlanck ν (T_ε ε t x) - I_ε ε t x Ω ν) +
        L_s ε * σ_s x ν (T_ε ε t x) * (angAvg (fun Ω' ↦ I_ε ε t x Ω' ν) - I_ε ε t x Ω ν) =
        rhs ε) : ⟪Ω.1, gradient (fun y ↦ I0 t y Ω ν) x⟫_ℝ = L := by
  have h := scaledFRTE_tendsto_eq hν hsol hI_dt hI_grad (c := fun _ ↦ (1 : ℝ)) tendsto_const_nhds
    hrhs (heq.mono fun ε h hε ↦ by simpa using h hε)
  rwa [one_mul] at h

/-! ### 2. Nondimensionalization (Section 2.1, eqs. 2.1 -> 2.2 -> 2.4 (via 2.3)) -/

/-- Rescaling from the dimensional FRTE (eq. 2.1) to the dimensionless FRTE (eq. 2.2). -/
theorem nondimensionalize_frte {h k c C_v l_inf t_inf T_inf L_a L_s : ℝ}
    (hh : 0 < h) (hk : 0 < k) (hc : 0 < c) (hl : 0 < l_inf) (ht : 0 < t_inf) (hT : 0 < T_inf)
    {σ_a σ_s σ_a_hat σ_s_hat : Space3 → ℝ → ℝ → ℝ}
    {I I_hat : ℝ → Space3 → Sphere3 → ℝ → ℝ} {T T_hat : ℝ → Space3 → ℝ}
    {t_hat : ℝ} {x_hat : Space3}
    (hI : ∀ s y Ω ν_hat, I (s * t_inf) (l_inf • y) Ω (ν_hat * (k * T_inf / h)) =
      I_hat s y Ω ν_hat * (radiationConstant h k c * c * h * T_inf ^ 3 / k))
    (hT_eq : ∀ s y, T (s * t_inf) (l_inf • y) = T_hat s y * T_inf)
    (hσa : ∀ ν_hat, 0 < ν_hat →
      σ_a (l_inf • x_hat) (ν_hat * (k * T_inf / h)) (T_hat t_hat x_hat * T_inf) =
        L_a * σ_a_hat x_hat ν_hat (T_hat t_hat x_hat) / l_inf)
    (hσs : ∀ ν_hat, 0 < ν_hat →
      σ_s (l_inf • x_hat) (ν_hat * (k * T_inf / h)) (T_hat t_hat x_hat * T_inf) =
        L_s * σ_s_hat x_hat ν_hat (T_hat t_hat x_hat) / l_inf)
    (hsol : SolvesDimensionalFRTE h k c C_v σ_a σ_s I T (t_hat * t_inf) (l_inf • x_hat)) :
    SolvesDimensionlessFRTE (c * t_inf / l_inf)
      (radiationConstant h k c * t_inf ^ 2 * T_inf ^ 4 / l_inf ^ 2)
      (C_v * T_inf * t_inf ^ 2 / l_inf ^ 2)
      L_a L_s σ_a_hat σ_s_hat I_hat T_hat t_hat x_hat := by
  have ha_r : 0 < radiationConstant h k c := radiationConstant_pos hh hk hc
  let I_scale := radiationConstant h k c * c * h * T_inf ^ 3 / k
  let ν_scale := k * T_inf / h
  have hI_scale : 0 < I_scale := by positivity
  have hν_scale : 0 < ν_scale := by positivity
  rw [solvesDimensionalFRTE_iff] at hsol; rw [solvesDimensionlessFRTE_iff]
  refine ⟨fun Ω ν_hat hν_hat ↦ ?_, ?_⟩
  · have h1 := hsol.1 Ω (ν_hat * ν_scale) (mul_pos hν_hat hν_scale)
    have hdt := deriv_rescaled_time
      (f := fun s ↦ I s (l_inf • x_hat) Ω (ν_hat * ν_scale))
      (g := fun s ↦ I_hat s x_hat Ω ν_hat)
      I_scale t_inf hI_scale.ne' (fun s ↦ hI s x_hat Ω ν_hat) t_hat
    have hgrad : gradient (fun y ↦ I_hat t_hat y Ω ν_hat) x_hat = (I_scale⁻¹ * l_inf) •
        gradient (fun y ↦ I (t_hat * t_inf) y Ω (ν_hat * ν_scale)) (l_inf • x_hat) := by
      have hfun : (fun y ↦ I_hat t_hat y Ω ν_hat) =
          I_scale⁻¹ • fun y ↦ I (t_hat * t_inf) (l_inf • y) Ω (ν_hat * ν_scale) :=
        funext fun y ↦ by
          simp only [Pi.smul_apply, smul_eq_mul]; rw [hI]
          change I_hat t_hat y Ω ν_hat = I_scale⁻¹ * (I_hat t_hat y Ω ν_hat * I_scale)
          field_simp [hI_scale.ne']
      rw [hfun, TauCeti.gradient_const_smul, starRingEnd_apply, star_trivial,
        gradient_comp_smul_apply (fun z ↦ I (t_hat * t_inf) z Ω (ν_hat * ν_scale)), smul_smul]
    have hang : angAvg (fun Ω' ↦ I (t_hat * t_inf) (l_inf • x_hat) Ω' (ν_hat * ν_scale)) =
        I_scale * angAvg (fun Ω' ↦ I_hat t_hat x_hat Ω' ν_hat) := by
      rw [← angAvg_const_mul]; congr 1; funext Ω'; rw [hI]; dsimp only [I_scale]; ring
    rw [hT_eq t_hat x_hat, hang, planckDistribution_eq_scale_mul_dimensionlessPlanck hh hk hc hT
      (ν_hat := ν_hat) (T_hat := T_hat t_hat x_hat), hσa ν_hat hν_hat, hσs ν_hat hν_hat,
      hI t_hat x_hat Ω ν_hat] at h1
    have h2 := congrArg (fun z ↦ l_inf / I_scale * z) h1
    rw [hdt, hgrad, inner_smul_right]
    have hlhs : 1 / (c * t_inf / l_inf) * (I_scale⁻¹ * (t_inf *
          deriv (fun s ↦ I s (l_inf • x_hat) Ω (ν_hat * ν_scale)) (t_hat * t_inf))) +
        (I_scale⁻¹ * l_inf) * ⟪Ω.1, gradient (fun y ↦ I (t_hat * t_inf) y Ω (ν_hat * ν_scale))
          (l_inf • x_hat)⟫_ℝ =
        l_inf / I_scale * ((1 / c) * deriv (fun s ↦ I s (l_inf • x_hat) Ω (ν_hat * ν_scale))
          (t_hat * t_inf) + ⟪Ω.1, gradient (fun y ↦ I (t_hat * t_inf) y Ω (ν_hat * ν_scale))
          (l_inf • x_hat)⟫_ℝ) := by field_simp [hc.ne', hl.ne', ht.ne', hI_scale.ne']
    rw [hlhs, h2]; dsimp only [I_scale]
    field_simp [hl.ne', ha_r.ne', hc.ne', hh.ne', hT.ne', hk.ne']
  · have hdt_T := deriv_rescaled_time
      (f := fun s ↦ T s (l_inf • x_hat))
      (g := fun s ↦ T_hat s x_hat)
      T_inf t_inf hT.ne' (fun s ↦ hT_eq s x_hat) t_hat
    have hint_Ω : ∀ Ω : Sphere3,
        (∫ ν in Ioi (0 : ℝ), σ_a (l_inf • x_hat) ν (T (t_hat * t_inf) (l_inf • x_hat)) *
          (I (t_hat * t_inf) (l_inf • x_hat) Ω ν -
            planckDistribution h k c ν (T (t_hat * t_inf) (l_inf • x_hat)))) =
        (ν_scale * I_scale / l_inf) * ∫ ν_hat in Ioi (0 : ℝ),
          L_a * σ_a_hat x_hat ν_hat (T_hat t_hat x_hat) *
            (I_hat t_hat x_hat Ω ν_hat - dimensionlessPlanck ν_hat (T_hat t_hat x_hat)) := by
      intro Ω
      let g : ℝ → ℝ := fun ν ↦ σ_a (l_inf • x_hat) ν (T (t_hat * t_inf) (l_inf • x_hat)) *
        (I (t_hat * t_inf) (l_inf • x_hat) Ω ν -
          planckDistribution h k c ν (T (t_hat * t_inf) (l_inf • x_hat)))
      have hcomp := MeasureTheory.integral_comp_mul_left_Ioi g 0 hν_scale
      rw [mul_zero, smul_eq_mul] at hcomp
      have hcov : ∫ ν in Ioi (0 : ℝ), g ν =
          ν_scale * ∫ ν_hat in Ioi (0 : ℝ), g (ν_scale * ν_hat) := by
        rw [hcomp]; field_simp [hν_scale.ne']
      have hcong : ∫ ν_hat in Ioi (0 : ℝ), g (ν_scale * ν_hat) =
          ∫ ν_hat in Ioi (0 : ℝ), (I_scale / l_inf) *
            (L_a * σ_a_hat x_hat ν_hat (T_hat t_hat x_hat) *
              (I_hat t_hat x_hat Ω ν_hat - dimensionlessPlanck ν_hat (T_hat t_hat x_hat))) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun ν_hat hν_hat ↦ ?_
        dsimp only [g, ν_scale]
        rw [mul_comm (k * T_inf / h) ν_hat, hT_eq t_hat x_hat, hσa ν_hat hν_hat,
          hI t_hat x_hat Ω ν_hat, planckDistribution_eq_scale_mul_dimensionlessPlanck hh hk hc hT]
        dsimp only [I_scale]; field_simp [hl.ne', hk.ne']
      rw [hcov, hcong, integral_const_mul]; ring
    simp_rw [hint_Ω, integral_const_mul] at hsol
    have h2 := congrArg (fun z ↦ (T_inf * t_inf ^ 3 / l_inf ^ 2) * (T_inf⁻¹ * z)) hsol.2
    rw [hdt_T]
    have hlhs : (C_v * T_inf * t_inf ^ 2 / l_inf ^ 2) *
          (T_inf⁻¹ * (t_inf * deriv (fun s ↦ T s (l_inf • x_hat)) (t_hat * t_inf))) =
        (T_inf * t_inf ^ 3 / l_inf ^ 2) *
          (T_inf⁻¹ * (C_v * deriv (fun s ↦ T s (l_inf • x_hat)) (t_hat * t_inf))) := by
      field_simp [hT.ne', hl.ne']
    rw [hlhs, h2]; dsimp only [ν_scale, I_scale]
    field_simp [hh.ne', hk.ne', hc.ne', hl.ne', hT.ne']

/-- Specialization `P_0 = 1, C = 1 / ε` (`ε ≠ 0`) equates eq. (2.2) with eq. (2.4)
under eq. (2.3). -/
theorem solvesDimensionlessFRTE_iff_solvesScaledFRTE {ε C_v L_a L_s : ℝ} (hε : ε ≠ 0)
    {σ_a σ_s : Space3 → ℝ → ℝ → ℝ}
    {I : ℝ → Space3 → Sphere3 → ℝ → ℝ} {T : ℝ → Space3 → ℝ} {t : ℝ} {x : Space3} :
    SolvesDimensionlessFRTE (1 / ε) 1 C_v L_a L_s σ_a σ_s I T t x ↔
      SolvesScaledFRTE ε C_v L_a L_s σ_a σ_s I T t x := by
  rw [solvesDimensionlessFRTE_iff, solvesScaledFRTE_iff]; simp only [mul_one, one_div, inv_inv]
  constructor
  · rintro ⟨h1, h2⟩; refine ⟨h1, ?_⟩
    have h2' := congrArg (fun z ↦ ε * z) h2
    rwa [← mul_assoc ε C_v, ← mul_assoc ε ε⁻¹, mul_inv_cancel₀ hε, one_mul] at h2'
  · rintro ⟨h1, h2⟩; refine ⟨h1, ?_⟩
    have h2' := congrArg (fun z ↦ ε⁻¹ * z) h2
    rwa [← mul_assoc ε⁻¹ (ε * C_v), ← mul_assoc ε⁻¹ ε C_v, inv_mul_cancel₀ hε, one_mul] at h2'

/-! ### 3. Continuous energy conservation law (Appendix A, L1784) -/

/-- Exact continuous energy conservation law derived from `SolvesScaledFRTE`:
`4π ∂_t ∫_0^∞ ρ dν + (1/ε) ∫_{S²} ∫_0^∞ (Ω · ∇ I) dν dΩ + C_v ∂_t T = 0`. -/
theorem scaledFRTE_energy_conservation {ε C_v L_a L_s : ℝ} (hε : ε ≠ 0)
    {σ_a σ_s : Space3 → ℝ → ℝ → ℝ}
    {I : ℝ → Space3 → Sphere3 → ℝ → ℝ} {T : ℝ → Space3 → ℝ} {t : ℝ} {x : Space3} {δ : ℝ}
    (hδ : 0 < δ) (hsol : SolvesScaledFRTE ε C_v L_a L_s σ_a σ_s I T t x)
    (h_int : (∀ s ∈ Metric.ball t δ, Integrable (fun p : Sphere3 × ℝ ↦ I s x p.1 p.2)
        ((sphereMeasure 3).prod (volume.restrict (Ioi 0)))) ∧
      AEStronglyMeasurable (fun p : Sphere3 × ℝ ↦ deriv (fun s ↦ I s x p.1 p.2) t)
        ((sphereMeasure 3).prod (volume.restrict (Ioi 0))) ∧
      Integrable (fun p : Sphere3 × ℝ ↦ deriv (fun s ↦ I s x p.1 p.2) t)
        ((sphereMeasure 3).prod (volume.restrict (Ioi 0))) ∧
      Integrable (fun p : Sphere3 × ℝ ↦ ⟪p.1.1, gradient (fun y ↦ I t y p.1 p.2) x⟫_ℝ)
        ((sphereMeasure 3).prod (volume.restrict (Ioi 0))) ∧
      Integrable (fun p : Sphere3 × ℝ ↦ L_a * σ_a x p.2 (T t x) *
        (dimensionlessPlanck p.2 (T t x) - I t x p.1 p.2))
        ((sphereMeasure 3).prod (volume.restrict (Ioi 0))) ∧
      Integrable (fun p : Sphere3 × ℝ ↦ L_s * σ_s x p.2 (T t x) *
        (angAvg (fun Ω' ↦ I t x Ω' p.2) - I t x p.1 p.2))
        ((sphereMeasure 3).prod (volume.restrict (Ioi 0))))
    (h_dom : ∃ bound : Sphere3 × ℝ → ℝ,
      Integrable bound ((sphereMeasure 3).prod (volume.restrict (Ioi 0))) ∧
      (∀ᵐ p ∂((sphereMeasure 3).prod (volume.restrict (Ioi 0))), ∀ s ∈ Metric.ball t δ,
        ‖deriv (fun r ↦ I r x p.1 p.2) s‖ ≤ bound p) ∧
      ∀ᵐ p ∂((sphereMeasure 3).prod (volume.restrict (Ioi 0))), ∀ s ∈ Metric.ball t δ,
        HasDerivAt (fun r ↦ I r x p.1 p.2) (deriv (fun r ↦ I r x p.1 p.2) s) s) :
    4 * Real.pi * deriv (fun s ↦ ∫ ν in Ioi (0 : ℝ), angAvg (fun Ω ↦ I s x Ω ν)) t +
      (1 / ε) * ∫ Ω, (∫ ν in Ioi (0 : ℝ), ⟪Ω.1, gradient (fun y ↦ I t y Ω ν) x⟫_ℝ)
        ∂sphereMeasure 3 +
      C_v * deriv (fun s ↦ T s x) t = 0 := by
  rw [solvesScaledFRTE_iff] at hsol
  obtain ⟨hI_ball_int, hdt_meas, hdt_int, hgrad_int, habs_int, hscat_int⟩ := h_int
  obtain ⟨bound, hbound_int, hbound, hI_deriv⟩ := h_dom
  set μ := (sphereMeasure 3).prod (volume.restrict (Ioi (0 : ℝ)))
  have hball : Metric.ball t δ ∈ 𝓝 t := Metric.ball_mem_nhds t hδ
  have hI_int := hI_ball_int t (Metric.mem_ball_self hδ)
  have hderiv_int := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hball
    (Filter.mem_of_superset hball fun s hs ↦ (hI_ball_int s hs).aestronglyMeasurable)
    hI_int hdt_meas hbound hbound_int hI_deriv).2
  have hev : (fun s ↦ ∫ p : Sphere3 × ℝ, I s x p.1 p.2 ∂μ) =ᶠ[𝓝 t]
      fun s ↦ 4 * Real.pi * ∫ ν in Ioi (0 : ℝ), angAvg (fun Ω ↦ I s x Ω ν) := by
    filter_upwards [hball] with s hs
    rw [integral_prod_symm _ (hI_ball_int s hs)]
    simp_rw [← four_pi_mul_angAvg (fun Ω ↦ I s x Ω _), integral_const_mul]
  have hdt_swap : ∫ p : Sphere3 × ℝ, deriv (fun s ↦ I s x p.1 p.2) t ∂μ =
      4 * Real.pi * deriv (fun s ↦ ∫ ν in Ioi (0 : ℝ), angAvg (fun Ω ↦ I s x Ω ν)) t := by
    rw [← hderiv_int.deriv, hev.deriv_eq, deriv_const_mul_field]
  have hscat_zero : ∫ p : Sphere3 × ℝ,
      L_s * σ_s x p.2 (T t x) * (angAvg (fun Ω' ↦ I t x Ω' p.2) - I t x p.1 p.2) ∂μ = 0 := by
    rw [integral_prod_symm _ hscat_int]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hI_int.prod_left_ae] with ν hIν
    simp [integral_const_mul, integral_sphere_angAvg_sub_eq_zero hIν]
  have habs_neg : ∫ p : Sphere3 × ℝ,
      L_a * σ_a x p.2 (T t x) * (dimensionlessPlanck p.2 (T t x) - I t x p.1 p.2) ∂μ =
      -(ε * C_v * deriv (fun s ↦ T s x) t) := by
    have hneg_eq : (fun p : Sphere3 × ℝ ↦
        L_a * σ_a x p.2 (T t x) * (dimensionlessPlanck p.2 (T t x) - I t x p.1 p.2)) =
        fun p ↦ -(L_a * σ_a x p.2 (T t x) *
          (I t x p.1 p.2 - dimensionlessPlanck p.2 (T t x))) := funext fun _ ↦ by ring
    have habs_neg_int : Integrable (fun p : Sphere3 × ℝ ↦
        L_a * σ_a x p.2 (T t x) * (I t x p.1 p.2 - dimensionlessPlanck p.2 (T t x))) μ := by
      have h1 : (fun p : Sphere3 × ℝ ↦ L_a * σ_a x p.2 (T t x) *
          (I t x p.1 p.2 - dimensionlessPlanck p.2 (T t x))) = fun p ↦ -(L_a * σ_a x p.2 (T t x) *
          (dimensionlessPlanck p.2 (T t x) - I t x p.1 p.2)) := funext fun _ ↦ by ring
      rw [h1]; exact habs_int.neg
    rw [hneg_eq, integral_neg, integral_prod _ habs_neg_int, hsol.2]
  have hint_eq := integral_congr_ae (ae_snd_mem_Ioi.mono fun p hp ↦ hsol.1 p.1 p.2 hp)
  rw [integral_add (hdt_int.const_mul ε) hgrad_int, integral_const_mul,
    integral_add habs_int hscat_int, hdt_swap, habs_neg, hscat_zero, add_zero,
    integral_prod _ hgrad_int] at hint_eq
  have hdiv := congrArg (fun z ↦ ε⁻¹ * z) hint_eq
  have hlhs : 4 * Real.pi * deriv (fun s ↦ ∫ ν in Ioi (0 : ℝ), angAvg (fun Ω ↦ I s x Ω ν)) t +
        (1 / ε) * ∫ Ω, (∫ ν in Ioi (0 : ℝ), ⟪Ω.1, gradient (fun y ↦ I t y Ω ν) x⟫_ℝ)
          ∂sphereMeasure 3 =
      ε⁻¹ * (ε * (4 * Real.pi *
          deriv (fun s ↦ ∫ ν in Ioi (0 : ℝ), angAvg (fun Ω ↦ I s x Ω ν)) t) +
        ∫ Ω, (∫ ν in Ioi (0 : ℝ), ⟪Ω.1, gradient (fun y ↦ I t y Ω ν) x⟫_ℝ)
          ∂sphereMeasure 3) := by field_simp [hε]
  rw [hlhs, hdiv]; field_simp [hε]; ring

/-! ### 4. Leading orders of Hilbert expansions (Appendix A, L1756--1870) -/

/-- Scaling (2.5a) (`L_a = 1/ε, L_s = ε`): leading orders `I^(0) = B^(0)` (eq. A.3a) and
`Ω · ∇ I^(0) = σ_a (B^(1) - I^(1))` (eq. A.3b). -/
theorem scaling25a_leading_orders {C_v : ℝ} {σ_a σ_s : Space3 → ℝ → ℝ → ℝ}
    {I_ε : ℝ → ℝ → Space3 → Sphere3 → ℝ → ℝ} {T_ε : ℝ → ℝ → Space3 → ℝ}
    {I0 I1 : ℝ → Space3 → Sphere3 → ℝ → ℝ} {T0 T1 : ℝ → Space3 → ℝ}
    {t : ℝ} {x : Space3} {Ω : Sphere3} {ν : ℝ}
    (hν : 0 < ν) (hT0 : 0 < T0 t x) (hσa_ne : σ_a x ν (T0 t x) ≠ 0)
    (hσ_cont : ContinuousAt (σ_a x ν) (T0 t x) ∧ ContinuousAt (σ_s x ν) (T0 t x))
    (hsol : ∀ᶠ ε in 𝓝[>] 0, SolvesScaledFRTE ε C_v (1 / ε) ε σ_a σ_s (I_ε ε) (T_ε ε) t x)
    (hI_exp : Tendsto (fun ε ↦ (I_ε ε t x Ω ν - I0 t x Ω ν) / ε) (𝓝[>] 0) (𝓝 (I1 t x Ω ν)))
    (hT_exp : Tendsto (fun ε ↦ (T_ε ε t x - T0 t x) / ε) (𝓝[>] 0) (𝓝 (T1 t x)))
    (hI_dt_grad : Tendsto (fun ε ↦ deriv (fun s ↦ I_ε ε s x Ω ν) t) (𝓝[>] 0)
        (𝓝 (deriv (fun s ↦ I0 s x Ω ν) t)) ∧
      Tendsto (fun ε ↦ gradient (fun y ↦ I_ε ε t y Ω ν) x) (𝓝[>] 0)
        (𝓝 (gradient (fun y ↦ I0 t y Ω ν) x)))
    (hrho_lim : Tendsto (fun ε ↦ angAvg (fun Ω' ↦ I_ε ε t x Ω' ν)) (𝓝[>] 0)
      (𝓝 (angAvg (fun Ω' ↦ I0 t x Ω' ν)))) :
    I0 t x Ω ν = dimensionlessPlanck ν (T0 t x) ∧
      ⟪Ω.1, gradient (fun y ↦ I0 t y Ω ν) x⟫_ℝ =
        σ_a x ν (T0 t x) * (dimensionlessPlanckDerivT ν (T0 t x) * T1 t x - I1 t x Ω ν) := by
  have hI_lim := tendsto_of_expansion hI_exp
  obtain ⟨_, hB_lim, hB1_lim, hσa_lim, hσs_lim⟩ :=
    tendsto_planck_opacity_expansion hν hT0 hσ_cont.1 hσ_cont.2 hT_exp
  have hzero := scaledFRTE_inv_eps_eq_zero hν hsol hI_dt_grad.1 hI_dt_grad.2
    (by
      have htail := (((continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds).pow 2).mul
        hσs_lim).mul (hrho_lim.sub hI_lim)
      simpa using (hσa_lim.mul (hB_lim.sub hI_lim)).add htail)
    (Eventually.of_forall fun ε hε ↦ by field_simp [hε.ne'])
  have hI0 : I0 t x Ω ν = dimensionlessPlanck ν (T0 t x) := by
    rcases mul_eq_zero.mp hzero with h0 | h0
    · exact absurd h0 hσa_ne
    · linarith
  have h1_rhs : Tendsto (fun ε ↦ σ_a x ν (T_ε ε t x) *
      ((dimensionlessPlanck ν (T_ε ε t x) - dimensionlessPlanck ν (T0 t x)) / ε -
        (I_ε ε t x Ω ν - I0 t x Ω ν) / ε) +
      ε * σ_s x ν (T_ε ε t x) * (angAvg (fun Ω' ↦ I_ε ε t x Ω' ν) - I_ε ε t x Ω ν)) (𝓝[>] 0)
      (𝓝 (σ_a x ν (T0 t x) * (dimensionlessPlanckDerivT ν (T0 t x) * T1 t x - I1 t x Ω ν))) := by
    have htail := ((continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds).mul hσs_lim).mul
      (hrho_lim.sub hI_lim)
    simpa using (hσa_lim.mul (hB1_lim.sub hI_exp)).add htail
  exact ⟨hI0, scaledFRTE_order_one_eq hν hsol hI_dt_grad.1 hI_dt_grad.2 h1_rhs
    (Eventually.of_forall fun ε hε ↦ by rw [hI0]; field_simp [hε.ne']; ring)⟩

/-- Scaling (2.5b) (`L_a = 1, L_s = 1/ε`): leading orders `I^(0) = ρ^(0)` (eq. A.6a) and
`Ω · ∇ I^(0) = σ_a (B^(0) - I^(0)) + σ_s (ρ^(1) - I^(1))` (eq. A.6b). -/
theorem scaling25b_leading_orders {C_v : ℝ} {σ_a σ_s : Space3 → ℝ → ℝ → ℝ}
    {I_ε : ℝ → ℝ → Space3 → Sphere3 → ℝ → ℝ} {T_ε : ℝ → ℝ → Space3 → ℝ}
    {I0 I1 : ℝ → Space3 → Sphere3 → ℝ → ℝ} {T0 T1 : ℝ → Space3 → ℝ}
    {t : ℝ} {x : Space3} {Ω : Sphere3} {ν : ℝ}
    (hν : 0 < ν) (hT0 : 0 < T0 t x) (hσs_ne : σ_s x ν (T0 t x) ≠ 0)
    (hσ_cont : ContinuousAt (σ_a x ν) (T0 t x) ∧ ContinuousAt (σ_s x ν) (T0 t x))
    (hsol : ∀ᶠ ε in 𝓝[>] 0, SolvesScaledFRTE ε C_v 1 (1 / ε) σ_a σ_s (I_ε ε) (T_ε ε) t x)
    (hI_exp : Tendsto (fun ε ↦ (I_ε ε t x Ω ν - I0 t x Ω ν) / ε) (𝓝[>] 0) (𝓝 (I1 t x Ω ν)))
    (hT_exp : Tendsto (fun ε ↦ (T_ε ε t x - T0 t x) / ε) (𝓝[>] 0) (𝓝 (T1 t x)))
    (hI_dt_grad : Tendsto (fun ε ↦ deriv (fun s ↦ I_ε ε s x Ω ν) t) (𝓝[>] 0)
        (𝓝 (deriv (fun s ↦ I0 s x Ω ν) t)) ∧
      Tendsto (fun ε ↦ gradient (fun y ↦ I_ε ε t y Ω ν) x) (𝓝[>] 0)
        (𝓝 (gradient (fun y ↦ I0 t y Ω ν) x)))
    (hrho_exp : Tendsto (fun ε ↦
        (angAvg (fun Ω' ↦ I_ε ε t x Ω' ν) - angAvg (fun Ω' ↦ I0 t x Ω' ν)) / ε)
      (𝓝[>] 0) (𝓝 (angAvg (fun Ω' ↦ I1 t x Ω' ν)))) :
    I0 t x Ω ν = angAvg (fun Ω' ↦ I0 t x Ω' ν) ∧
      ⟪Ω.1, gradient (fun y ↦ I0 t y Ω ν) x⟫_ℝ =
        σ_a x ν (T0 t x) * (dimensionlessPlanck ν (T0 t x) - I0 t x Ω ν) +
          σ_s x ν (T0 t x) * (angAvg (fun Ω' ↦ I1 t x Ω' ν) - I1 t x Ω ν) := by
  have hI_lim := tendsto_of_expansion hI_exp
  have hrho_lim := tendsto_of_expansion hrho_exp
  obtain ⟨_, hB_lim, _, hσa_lim, hσs_lim⟩ :=
    tendsto_planck_opacity_expansion hν hT0 hσ_cont.1 hσ_cont.2 hT_exp
  have hzero := scaledFRTE_inv_eps_eq_zero hν hsol hI_dt_grad.1 hI_dt_grad.2
    (by simpa using ((continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds).mul
        (hσa_lim.mul (hB_lim.sub hI_lim))).add (hσs_lim.mul (hrho_lim.sub hI_lim)))
    (Eventually.of_forall fun ε hε ↦ by field_simp [hε.ne'])
  have hI0 : I0 t x Ω ν = angAvg (fun Ω' ↦ I0 t x Ω' ν) := by
    rcases mul_eq_zero.mp hzero with h0 | h0
    · exact absurd h0 hσs_ne
    · linarith
  refine ⟨hI0, scaledFRTE_order_one_eq hν hsol hI_dt_grad.1 hI_dt_grad.2
    ((hσa_lim.mul (hB_lim.sub hI_lim)).add (hσs_lim.mul (hrho_exp.sub hI_exp)))
    (Eventually.of_forall fun ε hε ↦ by rw [← hI0]; field_simp [hε.ne']; ring)⟩

private lemma angAvg_ord1_const_elim {r a s b c : ℝ} {x : Space3} {g : Space3 → Sphere3 → ℝ}
    {h : Space3 → ℝ} {I1 : Sphere3 → ℝ} (hr : 0 < r) (ha : a ≠ 0)
    (hg_indep : ∀ y ∈ Metric.ball x r, ∀ Ω : Sphere3, g y Ω = h y)
    (hord : ∀ Ω : Sphere3,
      ⟪Ω.1, gradient (fun y ↦ g y Ω) x⟫_ℝ = a * (b - c) + s * (angAvg I1 - I1 Ω))
    (hI1_int : Integrable I1 (sphereMeasure 3)) : b = c := by
  have havg : angAvg (fun Ω ↦ a * (b - c) + s * (angAvg I1 - I1 Ω)) = 0 := by
    rw [← angAvg_grad_indep_eq_zero hr hg_indep]; congr 1; funext Ω; exact (hord Ω).symm
  rw [angAvg_add (f := fun _ ↦ a * (b - c)) (g := fun Ω ↦ s * (angAvg I1 - I1 Ω))
      (integrable_const _) (((integrable_const _).sub hI1_int).const_mul _),
    angAvg_const, angAvg_const_mul_sub s (angAvg I1) hI1_int, sub_self, mul_zero, add_zero] at havg
  rcases mul_eq_zero.mp havg with h0 | h0
  · exact absurd h0 ha
  · linarith

/-- Integrating eq. (A.6b) over `S²` in scaling (2.5b) yields `B^(0) = ρ^(0)` and
`Ω · ∇ I^(0) = σ_s (ρ^(1) - I^(1))`. -/
theorem scaling25b_angAvg_reduction {σ_a σ_s : Space3 → ℝ → ℝ → ℝ}
    {I0 I1 : ℝ → Space3 → Sphere3 → ℝ → ℝ} {T0 : ℝ → Space3 → ℝ}
    {t : ℝ} {x : Space3} {ν r : ℝ} (hr : 0 < r) (hσa_ne : σ_a x ν (T0 t x) ≠ 0)
    (hI0_eq : ∀ y ∈ Metric.ball x r, ∀ Ω : Sphere3, I0 t y Ω ν = angAvg (fun Ω' ↦ I0 t y Ω' ν))
    (hord : ∀ Ω : Sphere3, ⟪Ω.1, gradient (fun y ↦ I0 t y Ω ν) x⟫_ℝ =
      σ_a x ν (T0 t x) * (dimensionlessPlanck ν (T0 t x) - I0 t x Ω ν) +
        σ_s x ν (T0 t x) * (angAvg (fun Ω' ↦ I1 t x Ω' ν) - I1 t x Ω ν))
    (hI1_int : Integrable (fun Ω : Sphere3 ↦ I1 t x Ω ν) (sphereMeasure 3)) :
    (∀ Ω : Sphere3, I0 t x Ω ν = dimensionlessPlanck ν (T0 t x)) ∧
      ∀ Ω : Sphere3, ⟪Ω.1, gradient (fun y ↦ I0 t y Ω ν) x⟫_ℝ =
        σ_s x ν (T0 t x) * (angAvg (fun Ω' ↦ I1 t x Ω' ν) - I1 t x Ω ν) := by
  have hx_mem : x ∈ Metric.ball x r := Metric.mem_ball_self hr
  have hB0_rho0 : dimensionlessPlanck ν (T0 t x) = angAvg (fun Ω' ↦ I0 t x Ω' ν) :=
    angAvg_ord1_const_elim hr hσa_ne hI0_eq
      (fun Ω ↦ by rw [hord Ω, hI0_eq x hx_mem Ω]) hI1_int
  have hI0_B0 : ∀ Ω : Sphere3, I0 t x Ω ν = dimensionlessPlanck ν (T0 t x) := fun Ω ↦
    (hI0_eq x hx_mem Ω).trans hB0_rho0.symm
  exact ⟨hI0_B0, fun Ω ↦ by rw [hord Ω, hI0_B0 Ω, sub_self, mul_zero, zero_add]⟩

/-- Scaling (2.5c) (`L_a = 1/ε, L_s = 1/ε`): leading order `O(1/ε)` gives
`(σ_a + σ_s) I^(0) = σ_a B^(0) + σ_s ρ^(0)` (eq. A.8a). -/
theorem scaling25c_leading_order_zero {C_v : ℝ} {σ_a σ_s : Space3 → ℝ → ℝ → ℝ}
    {I_ε : ℝ → ℝ → Space3 → Sphere3 → ℝ → ℝ} {T_ε : ℝ → ℝ → Space3 → ℝ}
    {I0 I1 : ℝ → Space3 → Sphere3 → ℝ → ℝ} {T0 T1 : ℝ → Space3 → ℝ}
    {t : ℝ} {x : Space3} {Ω : Sphere3} {ν : ℝ}
    (hν : 0 < ν) (hT0 : 0 < T0 t x)
    (hσ_cont : ContinuousAt (σ_a x ν) (T0 t x) ∧ ContinuousAt (σ_s x ν) (T0 t x))
    (hsol : ∀ᶠ ε in 𝓝[>] 0, SolvesScaledFRTE ε C_v (1 / ε) (1 / ε) σ_a σ_s (I_ε ε) (T_ε ε) t x)
    (hI_exp : Tendsto (fun ε ↦ (I_ε ε t x Ω ν - I0 t x Ω ν) / ε) (𝓝[>] 0) (𝓝 (I1 t x Ω ν)))
    (hT_exp : Tendsto (fun ε ↦ (T_ε ε t x - T0 t x) / ε) (𝓝[>] 0) (𝓝 (T1 t x)))
    (hI_dt_grad : Tendsto (fun ε ↦ deriv (fun s ↦ I_ε ε s x Ω ν) t) (𝓝[>] 0)
        (𝓝 (deriv (fun s ↦ I0 s x Ω ν) t)) ∧
      Tendsto (fun ε ↦ gradient (fun y ↦ I_ε ε t y Ω ν) x) (𝓝[>] 0)
        (𝓝 (gradient (fun y ↦ I0 t y Ω ν) x)))
    (hrho_lim : Tendsto (fun ε ↦ angAvg (fun Ω' ↦ I_ε ε t x Ω' ν)) (𝓝[>] 0)
      (𝓝 (angAvg (fun Ω' ↦ I0 t x Ω' ν)))) :
    (σ_a x ν (T0 t x) + σ_s x ν (T0 t x)) * I0 t x Ω ν =
      σ_a x ν (T0 t x) * dimensionlessPlanck ν (T0 t x) +
        σ_s x ν (T0 t x) * angAvg (fun Ω' ↦ I0 t x Ω' ν) := by
  have hI_lim := tendsto_of_expansion hI_exp
  obtain ⟨_, hB_lim, _, hσa_lim, hσs_lim⟩ :=
    tendsto_planck_opacity_expansion hν hT0 hσ_cont.1 hσ_cont.2 hT_exp
  have hzero := scaledFRTE_inv_eps_eq_zero hν hsol hI_dt_grad.1 hI_dt_grad.2
    ((hσa_lim.mul (hB_lim.sub hI_lim)).add (hσs_lim.mul (hrho_lim.sub hI_lim)))
    (Eventually.of_forall fun ε hε ↦ by field_simp [hε.ne'])
  linarith

/-- Integrating eq. (A.8a) over `S²` gives `B^(0) = ρ^(0)` and `I^(0) = B^(0)`. -/
theorem scaling25c_angAvg_zero_reduction
    {σ_a σ_s : Space3 → ℝ → ℝ → ℝ} {I0 : ℝ → Space3 → Sphere3 → ℝ → ℝ} {T0 : ℝ → Space3 → ℝ}
    {t : ℝ} {x : Space3} {ν : ℝ}
    (hσa_ne : σ_a x ν (T0 t x) ≠ 0) (hσt_ne : σ_a x ν (T0 t x) + σ_s x ν (T0 t x) ≠ 0)
    (hord0 : ∀ Ω : Sphere3, (σ_a x ν (T0 t x) + σ_s x ν (T0 t x)) * I0 t x Ω ν =
      σ_a x ν (T0 t x) * dimensionlessPlanck ν (T0 t x) +
        σ_s x ν (T0 t x) * angAvg (fun Ω' ↦ I0 t x Ω' ν)) :
    angAvg (fun Ω' ↦ I0 t x Ω' ν) = dimensionlessPlanck ν (T0 t x) ∧
      ∀ Ω : Sphere3, I0 t x Ω ν = dimensionlessPlanck ν (T0 t x) := by
  have havg_eq : (σ_a x ν (T0 t x) + σ_s x ν (T0 t x)) * angAvg (fun Ω ↦ I0 t x Ω ν) =
      σ_a x ν (T0 t x) * dimensionlessPlanck ν (T0 t x) +
        σ_s x ν (T0 t x) * angAvg (fun Ω' ↦ I0 t x Ω' ν) := by
    rw [← angAvg_const_mul, ← angAvg_const (σ_a x ν (T0 t x) * dimensionlessPlanck ν (T0 t x) +
      σ_s x ν (T0 t x) * angAvg (fun Ω' ↦ I0 t x Ω' ν))]
    congr 1; funext Ω; exact hord0 Ω
  have hrho0 : angAvg (fun Ω' ↦ I0 t x Ω' ν) = dimensionlessPlanck ν (T0 t x) := by
    have hmul : σ_a x ν (T0 t x) *
        (angAvg (fun Ω' ↦ I0 t x Ω' ν) - dimensionlessPlanck ν (T0 t x)) = 0 := by linarith
    rcases mul_eq_zero.mp hmul with h0 | h0
    · exact absurd h0 hσa_ne
    · linarith
  refine ⟨hrho0, fun Ω ↦ ?_⟩
  have h1 := hord0 Ω; rw [hrho0] at h1
  have hmul : (σ_a x ν (T0 t x) + σ_s x ν (T0 t x)) *
      (I0 t x Ω ν - dimensionlessPlanck ν (T0 t x)) = 0 := by linarith
  rcases mul_eq_zero.mp hmul with h0 | h0
  · exact absurd h0 hσt_ne
  · linarith

/-- Scaling (2.5c) (`L_a = 1/ε, L_s = 1/ε`): order `O(1)` gives
`Ω · ∇ I^(0) = σ_a (B^(1) - I^(1)) + σ_s (ρ^(1) - I^(1))` (eq. A.8b). -/
theorem scaling25c_leading_order_one {C_v : ℝ} {σ_a σ_s : Space3 → ℝ → ℝ → ℝ}
    {I_ε : ℝ → ℝ → Space3 → Sphere3 → ℝ → ℝ} {T_ε : ℝ → ℝ → Space3 → ℝ}
    {I0 I1 : ℝ → Space3 → Sphere3 → ℝ → ℝ} {T0 T1 : ℝ → Space3 → ℝ}
    {t : ℝ} {x : Space3} {Ω : Sphere3} {ν : ℝ}
    (hν : 0 < ν) (hT0 : 0 < T0 t x)
    (hσ_cont : ContinuousAt (σ_a x ν) (T0 t x) ∧ ContinuousAt (σ_s x ν) (T0 t x))
    (hI0_eq : ∀ Ω' : Sphere3, I0 t x Ω' ν = dimensionlessPlanck ν (T0 t x))
    (hsol : ∀ᶠ ε in 𝓝[>] 0, SolvesScaledFRTE ε C_v (1 / ε) (1 / ε) σ_a σ_s (I_ε ε) (T_ε ε) t x)
    (hI_exp : Tendsto (fun ε ↦ (I_ε ε t x Ω ν - I0 t x Ω ν) / ε) (𝓝[>] 0) (𝓝 (I1 t x Ω ν)))
    (hT_exp : Tendsto (fun ε ↦ (T_ε ε t x - T0 t x) / ε) (𝓝[>] 0) (𝓝 (T1 t x)))
    (hI_dt_grad : Tendsto (fun ε ↦ deriv (fun s ↦ I_ε ε s x Ω ν) t) (𝓝[>] 0)
        (𝓝 (deriv (fun s ↦ I0 s x Ω ν) t)) ∧
      Tendsto (fun ε ↦ gradient (fun y ↦ I_ε ε t y Ω ν) x) (𝓝[>] 0)
        (𝓝 (gradient (fun y ↦ I0 t y Ω ν) x)))
    (hrho_exp : Tendsto (fun ε ↦
        (angAvg (fun Ω' ↦ I_ε ε t x Ω' ν) - angAvg (fun Ω' ↦ I0 t x Ω' ν)) / ε)
      (𝓝[>] 0) (𝓝 (angAvg (fun Ω' ↦ I1 t x Ω' ν)))) :
    ⟪Ω.1, gradient (fun y ↦ I0 t y Ω ν) x⟫_ℝ =
      σ_a x ν (T0 t x) * (dimensionlessPlanckDerivT ν (T0 t x) * T1 t x - I1 t x Ω ν) +
        σ_s x ν (T0 t x) * (angAvg (fun Ω' ↦ I1 t x Ω' ν) - I1 t x Ω ν) := by
  obtain ⟨_, _, hB1_lim, hσa_lim, hσs_lim⟩ :=
    tendsto_planck_opacity_expansion hν hT0 hσ_cont.1 hσ_cont.2 hT_exp
  have hrho0_eq : angAvg (fun Ω' ↦ I0 t x Ω' ν) = dimensionlessPlanck ν (T0 t x) := by
    rw [show (fun Ω' ↦ I0 t x Ω' ν) = fun _ ↦ dimensionlessPlanck ν (T0 t x) from funext hI0_eq,
      angAvg_const]
  exact scaledFRTE_order_one_eq hν hsol hI_dt_grad.1 hI_dt_grad.2
    ((hσa_lim.mul (hB1_lim.sub hI_exp)).add (hσs_lim.mul (hrho_exp.sub hI_exp)))
    (Eventually.of_forall fun ε hε ↦ by rw [hI0_eq Ω, hrho0_eq]; field_simp [hε.ne']; ring)

/-- Integrating eq. (A.8b) over `S²` yields `B^(1) = ρ^(1)` and
`Ω · ∇ I^(0) = (σ_a + σ_s) (B^(1) - I^(1))`. -/
theorem scaling25c_angAvg_one_reduction {σ_a σ_s : Space3 → ℝ → ℝ → ℝ}
    {I0 I1 : ℝ → Space3 → Sphere3 → ℝ → ℝ} {T0 T1 : ℝ → Space3 → ℝ}
    {t : ℝ} {x : Space3} {ν r : ℝ} (hr : 0 < r) (hσa_ne : σ_a x ν (T0 t x) ≠ 0)
    (hI0_x : ∀ y ∈ Metric.ball x r, ∀ Ω : Sphere3, I0 t y Ω ν = dimensionlessPlanck ν (T0 t y))
    (hord1 : ∀ Ω : Sphere3, ⟪Ω.1, gradient (fun y ↦ I0 t y Ω ν) x⟫_ℝ =
      σ_a x ν (T0 t x) * (dimensionlessPlanckDerivT ν (T0 t x) * T1 t x - I1 t x Ω ν) +
        σ_s x ν (T0 t x) * (angAvg (fun Ω' ↦ I1 t x Ω' ν) - I1 t x Ω ν))
    (hI1_int : Integrable (fun Ω : Sphere3 ↦ I1 t x Ω ν) (sphereMeasure 3)) :
    angAvg (fun Ω' ↦ I1 t x Ω' ν) = dimensionlessPlanckDerivT ν (T0 t x) * T1 t x ∧
      ∀ Ω : Sphere3, ⟪Ω.1, gradient (fun y ↦ I0 t y Ω ν) x⟫_ℝ =
        (σ_a x ν (T0 t x) + σ_s x ν (T0 t x)) *
          (dimensionlessPlanckDerivT ν (T0 t x) * T1 t x - I1 t x Ω ν) := by
  have hrho1 : angAvg (fun Ω' ↦ I1 t x Ω' ν) = dimensionlessPlanckDerivT ν (T0 t x) * T1 t x :=
    (angAvg_ord1_const_elim (s := σ_a x ν (T0 t x) + σ_s x ν (T0 t x)) hr hσa_ne hI0_x
      (fun Ω ↦ by rw [hord1 Ω]; ring) hI1_int).symm
  exact ⟨hrho1, fun Ω ↦ by rw [hord1 Ω, hrho1]; ring⟩

end Papers.arxiv_2211_16695

end
