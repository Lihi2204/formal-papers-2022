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
# Unified Mean Opacity, Intensity Approximation, and FDDL (`arXiv:2211.16695v1`)

Formalization of Section 2.2 (eqs. 2.7--2.10) and Appendix A (eqs. A.10--A.11) of Zhang, Song,
Shi, and Tang (`arXiv:2211.16695v1`):
- Specializations and asymptotic recovery of the unified mean opacity `contMeanOpacityInv`
  (eq. 2.7) in the Rosseland (2.5a), scattering (2.5b), and total (2.5c) regimes;
- Unified intensity approximation `unifiedIntensityApprox` (eq. 2.8), its angular moments,
  and its agreement with scalings (2.5a)--(2.5c);
- Leading-order Hilbert expansion and derivation of the frequency-dependent diffusion limit
  (FDDL, eq. 2.10) for `L_a = ε, L_s = 1 / ε`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2211_16695

open MeasureTheory Set Filter Topology KineticTransport TauCeti.PDE
open scoped InnerProductSpace

/-! ### 1. Unified mean opacity (eq. 2.7) and unified intensity approximation (eq. 2.8) -/

/-- Rosseland specialization of `contMeanOpacityInv` (`1/σ_R`). -/
theorem contMeanOpacityInv_rosseland (σ_a σ_s : ℝ → ℝ) (T : ℝ) :
    contMeanOpacityInv 1 0 1 σ_a σ_s T =
      (∫ ν in Ioi (0 : ℝ), (4 * Real.pi / σ_a ν) * dimensionlessPlanckDerivT ν T) /
        (4 * T ^ 3) := by simp [contMeanOpacityInv_def]

/-- Scattering specialization of `contMeanOpacityInv` (`1/σ_S`). -/
theorem contMeanOpacityInv_scattering (σ_a σ_s : ℝ → ℝ) (T : ℝ) :
    contMeanOpacityInv 0 1 1 σ_a σ_s T =
      (∫ ν in Ioi (0 : ℝ), (4 * Real.pi / σ_s ν) * dimensionlessPlanckDerivT ν T) /
        (4 * T ^ 3) := by simp [contMeanOpacityInv_def]

/-- Total opacity specialization of `contMeanOpacityInv` (`1/σ_T`). -/
theorem contMeanOpacityInv_total (σ_a σ_s : ℝ → ℝ) (T : ℝ) :
    contMeanOpacityInv 1 1 1 σ_a σ_s T =
      (∫ ν in Ioi (0 : ℝ), (4 * Real.pi / (σ_a ν + σ_s ν)) * dimensionlessPlanckDerivT ν T) /
        (4 * T ^ 3) := by simp [contMeanOpacityInv_def]

/-- Unified asymptotic intensity approximation (eq. 2.8):
`B(ν, T) - (1 / (L_a σ_a + L_s σ_s)) ∂_T B(ν, T) (Ω · ∇ T)`. -/
noncomputable def unifiedIntensityApprox (L_a L_s : ℝ) (σ_a σ_s : Space3 → ℝ → ℝ → ℝ)
    (T : Space3 → ℝ) (x : Space3) (Ω : Sphere3) (ν : ℝ) : ℝ :=
  dimensionlessPlanck ν (T x) -
    (1 / (L_a * σ_a x ν (T x) + L_s * σ_s x ν (T x))) *
      dimensionlessPlanckDerivT ν (T x) * ⟪Ω.1, gradient T x⟫_ℝ

/-- Unfolding lemma for `unifiedIntensityApprox`. -/
theorem unifiedIntensityApprox_def (L_a L_s : ℝ) (σ_a σ_s : Space3 → ℝ → ℝ → ℝ)
    (T : Space3 → ℝ) (x : Space3) (Ω : Sphere3) (ν : ℝ) :
    unifiedIntensityApprox L_a L_s σ_a σ_s T x Ω ν = dimensionlessPlanck ν (T x) -
      (1 / (L_a * σ_a x ν (T x) + L_s * σ_s x ν (T x))) *
        dimensionlessPlanckDerivT ν (T x) * ⟪Ω.1, gradient T x⟫_ℝ := by
  rw [unifiedIntensityApprox]

private lemma unifiedIntensityApprox_integrable (L_a L_s : ℝ) (σ_a σ_s : Space3 → ℝ → ℝ → ℝ)
    (T : Space3 → ℝ) (x : Space3) (ν : ℝ) :
    Integrable (fun Ω : Sphere3 ↦ unifiedIntensityApprox L_a L_s σ_a σ_s T x Ω ν)
      (sphereMeasure 3) := by
  have heq : (fun Ω : Sphere3 ↦ unifiedIntensityApprox L_a L_s σ_a σ_s T x Ω ν) =
      fun Ω ↦ dimensionlessPlanck ν (T x) -
        ((1 / (L_a * σ_a x ν (T x) + L_s * σ_s x ν (T x))) *
          dimensionlessPlanckDerivT ν (T x)) * ⟪Ω.1, gradient T x⟫_ℝ :=
    funext fun Ω ↦ unifiedIntensityApprox_def L_a L_s σ_a σ_s T x Ω ν
  rw [heq]; exact (integrable_const _).sub ((integrable_sphere_inner (gradient T x)).const_mul _)

/-- Zeroth angular moment of the unified intensity approximation equals `B(ν, T)`. -/
@[simp] theorem unifiedIntensityApprox_angAvg (L_a L_s : ℝ) (σ_a σ_s : Space3 → ℝ → ℝ → ℝ)
    (T : Space3 → ℝ) (x : Space3) (ν : ℝ) :
    angAvg (fun Ω ↦ unifiedIntensityApprox L_a L_s σ_a σ_s T x Ω ν) =
      dimensionlessPlanck ν (T x) := by
  have heq : (fun Ω : Sphere3 ↦ unifiedIntensityApprox L_a L_s σ_a σ_s T x Ω ν) =
      fun Ω ↦ dimensionlessPlanck ν (T x) -
        ((1 / (L_a * σ_a x ν (T x) + L_s * σ_s x ν (T x))) *
          dimensionlessPlanckDerivT ν (T x)) * ⟪Ω.1, gradient T x⟫_ℝ :=
    funext fun Ω ↦ unifiedIntensityApprox_def L_a L_s σ_a σ_s T x Ω ν
  rw [heq, angAvg_sub (integrable_const _) ((integrable_sphere_inner (gradient T x)).const_mul _),
    angAvg_const, angAvg_const_mul, angAvg_inner, mul_zero, sub_zero]

/-- First angular moment `R = 3 ⟨Ω I⟩` of `unifiedIntensityApprox`. -/
theorem unifiedIntensityApprox_angR (L_a L_s : ℝ) (σ_a σ_s : Space3 → ℝ → ℝ → ℝ)
    (T : Space3 → ℝ) (x : Space3) (ν : ℝ) :
    angR (fun Ω ↦ unifiedIntensityApprox L_a L_s σ_a σ_s T x Ω ν) =
      -((1 / (L_a * σ_a x ν (T x) + L_s * σ_s x ν (T x))) *
        dimensionlessPlanckDerivT ν (T x)) • gradient T x := by
  let c := (1 / (L_a * σ_a x ν (T x) + L_s * σ_s x ν (T x))) * dimensionlessPlanckDerivT ν (T x)
  have hint := unifiedIntensityApprox_integrable L_a L_s σ_a σ_s T x ν
  apply ext_inner_right ℝ; intro ξ
  rw [inner_angR hint ξ, inner_smul_left, starRingEnd_apply, star_trivial]
  have heq : (fun Ω : Sphere3 ↦ unifiedIntensityApprox L_a L_s σ_a σ_s T x Ω ν * ⟪Ω.1, ξ⟫_ℝ) =
      fun Ω ↦ dimensionlessPlanck ν (T x) * ⟪Ω.1, ξ⟫_ℝ -
        c * (⟪Ω.1, gradient T x⟫_ℝ * ⟪Ω.1, ξ⟫_ℝ) :=
    funext fun Ω ↦ by rw [unifiedIntensityApprox_def]; dsimp only [c]; ring
  have h2_int : Integrable (fun Ω : Sphere3 ↦ c * (⟪Ω.1, gradient T x⟫_ℝ * ⟪Ω.1, ξ⟫_ℝ))
      (sphereMeasure 3) :=
    (continuous_const.mul ((continuous_subtype_val.inner continuous_const).mul
      (continuous_subtype_val.inner continuous_const))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [heq, angAvg_sub ((integrable_sphere_inner ξ).const_mul _) h2_int, angAvg_const_mul,
    angAvg_inner, mul_zero, zero_sub, angAvg_const_mul, angAvg_inner_mul_inner]
  dsimp only [c]; ring

private lemma unifiedMeanOpacityInv_tendsto_core {La_lim Ls_lim : ℝ} {La Ls : ℝ → ℝ}
    {σ_a σ_s : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hσa_meas : AEStronglyMeasurable σ_a (volume.restrict (Ioi 0)))
    (hσs_meas : AEStronglyMeasurable σ_s (volume.restrict (Ioi 0)))
    {dom : ℝ → ℝ} (hdom_int : IntegrableOn dom (Ioi 0))
    (hbound : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᵐ ν ∂volume.restrict (Ioi 0),
      0 ≤ (4 * Real.pi * (1 / ε) / (La ε * σ_a ν + Ls ε * σ_s ν)) *
          dimensionlessPlanckDerivT ν T ∧
        (4 * Real.pi * (1 / ε) / (La ε * σ_a ν + Ls ε * σ_s ν)) *
          dimensionlessPlanckDerivT ν T ≤ dom ν)
    (hlim : ∀ᵐ ν ∂volume.restrict (Ioi 0), Tendsto (fun ε ↦
      (4 * Real.pi * (1 / ε) / (La ε * σ_a ν + Ls ε * σ_s ν)) * dimensionlessPlanckDerivT ν T)
      (𝓝[>] 0) (𝓝 ((4 * Real.pi * 1 / (La_lim * σ_a ν + Ls_lim * σ_s ν)) *
        dimensionlessPlanckDerivT ν T))) :
    Tendsto (fun ε ↦ contMeanOpacityInv (La ε) (Ls ε) (1 / ε) σ_a σ_s T) (𝓝[>] 0)
      (𝓝 (contMeanOpacityInv La_lim Ls_lim 1 σ_a σ_s T)) := by
  simp_rw [contMeanOpacityInv_def]; refine Tendsto.div_const ?_ (4 * T ^ 3)
  have hdB := (integrableOn_dimensionlessPlanckDerivT hT).aestronglyMeasurable
  exact tendsto_integral_filter_of_dominated_convergence dom
    (Eventually.of_forall fun ε ↦
      (aestronglyMeasurable_const.div₀ ((hσa_meas.const_mul _).add (hσs_meas.const_mul _))).mul hdB)
    (hbound.mono fun ε h ↦ h.mono fun ν hν ↦ by rw [Real.norm_of_nonneg hν.1]; exact hν.2)
    hdom_int hlim

/-- Unified mean opacity (eq. 2.7) recovers the Rosseland mean opacity `1/σ_R` under (2.5a). -/
theorem unifiedMeanOpacityInv_tendsto_rosseland {σ_a σ_s : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hσa_pos : ∀ ν, 0 < ν → 0 < σ_a ν) (hσs_nonneg : ∀ ν, 0 < ν → 0 ≤ σ_s ν)
    (hσa_meas : AEStronglyMeasurable σ_a (volume.restrict (Ioi 0)))
    (hσs_meas : AEStronglyMeasurable σ_s (volume.restrict (Ioi 0)))
    (hint : IntegrableOn (fun ν ↦ (4 * Real.pi / σ_a ν) * dimensionlessPlanckDerivT ν T) (Ioi 0)) :
    Tendsto (fun ε ↦ contMeanOpacityInv (1 / ε) ε (1 / ε) σ_a σ_s T) (𝓝[>] 0)
      (𝓝 (contMeanOpacityInv 1 0 1 σ_a σ_s T)) := by
  refine unifiedMeanOpacityInv_tendsto_core hT hσa_meas hσs_meas hint ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with ν (hν : 0 < ν)
    have ha := hσa_pos ν hν; have hs := hσs_nonneg ν hν
    have hdB := (dimensionlessPlanckDerivT_pos hν hT).le
    refine ⟨by positivity, mul_le_mul_of_nonneg_right ?_ hdB⟩
    rw [show 4 * Real.pi * (1 / ε) / ((1 / ε) * σ_a ν + ε * σ_s ν) =
        4 * Real.pi / (σ_a ν + ε ^ 2 * σ_s ν) by field_simp [hε.ne']]
    exact div_le_div_of_nonneg_left (by positivity) ha (by linarith [mul_nonneg (sq_nonneg ε) hs])
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with ν (hν : 0 < ν)
    simp only [mul_one, one_mul, zero_mul, add_zero]
    refine ((tendsto_inv_add_sq (σ_a ν) (σ_s ν) (4 * Real.pi)
      (hσa_pos ν hν).ne').mul tendsto_const_nhds).congr'
      (Filter.Eventually.mono self_mem_nhdsWithin fun ε (hε : 0 < ε) ↦ ?_)
    have h1 : σ_a ν + ε ^ 2 * σ_s ν ≠ 0 := by
      have := hσa_pos ν hν; have := hσs_nonneg ν hν; positivity
    have h2 : (1 / ε) * σ_a ν + ε * σ_s ν ≠ 0 := by
      have := hσa_pos ν hν; have := hσs_nonneg ν hν; positivity
    dsimp only; field_simp [hε.ne', h1, h2]

/-- Unified mean opacity (eq. 2.7) recovers the scattering mean opacity `1/σ_S` under (2.5b). -/
theorem unifiedMeanOpacityInv_tendsto_scattering {σ_a σ_s : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hσa_nonneg : ∀ ν, 0 < ν → 0 ≤ σ_a ν) (hσs_pos : ∀ ν, 0 < ν → 0 < σ_s ν)
    (hσa_meas : AEStronglyMeasurable σ_a (volume.restrict (Ioi 0)))
    (hσs_meas : AEStronglyMeasurable σ_s (volume.restrict (Ioi 0)))
    (hint : IntegrableOn (fun ν ↦ (4 * Real.pi / σ_s ν) * dimensionlessPlanckDerivT ν T) (Ioi 0)) :
    Tendsto (fun ε ↦ contMeanOpacityInv 1 (1 / ε) (1 / ε) σ_a σ_s T) (𝓝[>] 0)
      (𝓝 (contMeanOpacityInv 0 1 1 σ_a σ_s T)) := by
  refine unifiedMeanOpacityInv_tendsto_core hT hσa_meas hσs_meas hint ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with ν (hν : 0 < ν)
    have ha := hσa_nonneg ν hν; have hs := hσs_pos ν hν
    have hdB := (dimensionlessPlanckDerivT_pos hν hT).le
    refine ⟨by positivity, mul_le_mul_of_nonneg_right ?_ hdB⟩
    rw [show 4 * Real.pi * (1 / ε) / (1 * σ_a ν + (1 / ε) * σ_s ν) =
        4 * Real.pi / (ε * σ_a ν + σ_s ν) by field_simp [hε.ne']]
    exact div_le_div_of_nonneg_left (by positivity) hs (by linarith [mul_nonneg hε.le ha])
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with ν (hν : 0 < ν)
    simp only [mul_one, zero_mul, zero_add, one_mul]
    refine ((tendsto_inv_mul_add (σ_a ν) (σ_s ν) (4 * Real.pi)
      (hσs_pos ν hν).ne').mul tendsto_const_nhds).congr'
      (Filter.Eventually.mono self_mem_nhdsWithin fun ε (hε : 0 < ε) ↦ ?_)
    have h1 : ε * σ_a ν + σ_s ν ≠ 0 := by
      have := hσa_nonneg ν hν; have := hσs_pos ν hν; positivity
    have h2 : 1 * σ_a ν + (1 / ε) * σ_s ν ≠ 0 := by
      have := hσa_nonneg ν hν; have := hσs_pos ν hν; positivity
    dsimp only; field_simp [hε.ne', h1, h2]

/-- Unified mean opacity (eq. 2.7) equals the total mean opacity `1/σ_T` for all `ε ≠ 0`
under scaling (2.5c). -/
theorem unifiedMeanOpacityInv_eq_total {ε : ℝ} (hε : ε ≠ 0) (σ_a σ_s : ℝ → ℝ) (T : ℝ) :
    contMeanOpacityInv (1 / ε) (1 / ε) (1 / ε) σ_a σ_s T =
      contMeanOpacityInv 1 1 1 σ_a σ_s T := by
  rw [contMeanOpacityInv_def, contMeanOpacityInv_def]; congr 1
  exact setIntegral_congr_fun measurableSet_Ioi fun ν _ ↦ by congr 1; field_simp [hε]

/-- Unified intensity approximation (eq. 2.8) matches scaling (2.5a) at `O(1)` and `O(ε)`. -/
theorem unifiedIntensityApprox_tendsto_25a {σ_a σ_s : Space3 → ℝ → ℝ → ℝ} {T : Space3 → ℝ}
    {x : Space3} {Ω : Sphere3} {ν : ℝ} (hσa : σ_a x ν (T x) ≠ 0) :
    Tendsto (fun ε ↦ unifiedIntensityApprox (1 / ε) ε σ_a σ_s T x Ω ν) (𝓝[>] 0)
        (𝓝 (dimensionlessPlanck ν (T x))) ∧
      Tendsto (fun ε ↦
        (unifiedIntensityApprox (1 / ε) ε σ_a σ_s T x Ω ν - dimensionlessPlanck ν (T x)) / ε)
        (𝓝[>] 0)
        (𝓝 (-((1 / σ_a x ν (T x)) * dimensionlessPlanckDerivT ν (T x) *
          ⟪Ω.1, gradient T x⟫_ℝ))) := by
  have hden : ∀ᶠ ε in 𝓝[>] (0 : ℝ), σ_a x ν (T x) + ε ^ 2 * σ_s x ν (T x) ≠ 0 :=
    ((continuousAt_const.add ((continuousAt_id.pow 2).mul continuousAt_const)).tendsto.mono_left
      nhdsWithin_le_nhds).eventually_ne (by simpa using hσa)
  have h_slope : Tendsto (fun ε ↦
      (unifiedIntensityApprox (1 / ε) ε σ_a σ_s T x Ω ν - dimensionlessPlanck ν (T x)) / ε)
      (𝓝[>] 0)
      (𝓝 (-((1 / σ_a x ν (T x)) * dimensionlessPlanckDerivT ν (T x) * ⟪Ω.1, gradient T x⟫_ℝ))) := by
    refine (((((tendsto_inv_add_sq (σ_a x ν (T x)) (σ_s x ν (T x)) 1 hσa).mul
      tendsto_const_nhds).mul tendsto_const_nhds).neg)).congr' ?_
    filter_upwards [self_mem_nhdsWithin, hden] with ε (hε : 0 < ε) h1
    have h2 : (1 / ε) * σ_a x ν (T x) + ε * σ_s x ν (T x) ≠ 0 := fun h ↦ h1 (by
      calc σ_a x ν (T x) + ε ^ 2 * σ_s x ν (T x)
          = ε * ((1 / ε) * σ_a x ν (T x) + ε * σ_s x ν (T x)) := by field_simp [hε.ne']
        _ = 0 := by rw [h, mul_zero])
    rw [unifiedIntensityApprox_def]; field_simp [hε.ne', h1, h2]; ring
  exact ⟨tendsto_of_expansion h_slope, h_slope⟩

/-- Unified intensity approximation (eq. 2.8) matches scaling (2.5b) at `O(1)` and `O(ε)`. -/
theorem unifiedIntensityApprox_tendsto_25b {σ_a σ_s : Space3 → ℝ → ℝ → ℝ} {T : Space3 → ℝ}
    {x : Space3} {Ω : Sphere3} {ν : ℝ} (hσs : σ_s x ν (T x) ≠ 0) :
    Tendsto (fun ε ↦ unifiedIntensityApprox 1 (1 / ε) σ_a σ_s T x Ω ν) (𝓝[>] 0)
        (𝓝 (dimensionlessPlanck ν (T x))) ∧
      Tendsto (fun ε ↦
        (unifiedIntensityApprox 1 (1 / ε) σ_a σ_s T x Ω ν - dimensionlessPlanck ν (T x)) / ε)
        (𝓝[>] 0)
        (𝓝 (-((1 / σ_s x ν (T x)) * dimensionlessPlanckDerivT ν (T x) *
          ⟪Ω.1, gradient T x⟫_ℝ))) := by
  have hden : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε * σ_a x ν (T x) + σ_s x ν (T x) ≠ 0 :=
    (((continuousAt_id.mul continuousAt_const).add continuousAt_const).tendsto.mono_left
      nhdsWithin_le_nhds).eventually_ne (by simpa using hσs)
  have h_slope : Tendsto (fun ε ↦
      (unifiedIntensityApprox 1 (1 / ε) σ_a σ_s T x Ω ν - dimensionlessPlanck ν (T x)) / ε)
      (𝓝[>] 0)
      (𝓝 (-((1 / σ_s x ν (T x)) * dimensionlessPlanckDerivT ν (T x) * ⟪Ω.1, gradient T x⟫_ℝ))) := by
    refine (((((tendsto_inv_mul_add (σ_a x ν (T x)) (σ_s x ν (T x)) 1 hσs).mul
      tendsto_const_nhds).mul tendsto_const_nhds).neg)).congr' ?_
    filter_upwards [self_mem_nhdsWithin, hden] with ε (hε : 0 < ε) h1
    have h2 : 1 * σ_a x ν (T x) + (1 / ε) * σ_s x ν (T x) ≠ 0 := fun h ↦ h1 (by
      calc ε * σ_a x ν (T x) + σ_s x ν (T x)
          = ε * (1 * σ_a x ν (T x) + (1 / ε) * σ_s x ν (T x)) := by field_simp [hε.ne']
        _ = 0 := by rw [h, mul_zero])
    rw [unifiedIntensityApprox_def]; field_simp [hε.ne', h1, h2]; ring
  exact ⟨tendsto_of_expansion h_slope, h_slope⟩

/-- Unified intensity approximation (eq. 2.8) matches scaling (2.5c) for all `ε ≠ 0`. -/
theorem unifiedIntensityApprox_eq_25c {ε : ℝ} (hε : ε ≠ 0)
    (σ_a σ_s : Space3 → ℝ → ℝ → ℝ) (T : Space3 → ℝ) (x : Space3) (Ω : Sphere3) (ν : ℝ) :
    (unifiedIntensityApprox (1 / ε) (1 / ε) σ_a σ_s T x Ω ν -
      dimensionlessPlanck ν (T x)) / ε =
      -((1 / (σ_a x ν (T x) + σ_s x ν (T x))) * dimensionlessPlanckDerivT ν (T x) *
        ⟪Ω.1, gradient T x⟫_ℝ) := by
  rw [unifiedIntensityApprox_def]; field_simp [hε]; ring

/-! ### 2. Frequency-dependent diffusion limit (FDDL, Sec. 2.2 L508--529, App. A L1851--1870) -/

/-- FDDL scaling (`L_a = ε, L_s = 1/ε`): leading orders `I^(0) = ρ^(0)` (eq. A.10a) and
`Ω · ∇ I^(0) = σ_s (ρ^(1) - I^(1))` (eq. A.10b). -/
theorem fddl_leading_orders {C_v : ℝ} {σ_a σ_s : Space3 → ℝ → ℝ → ℝ}
    {I_ε : ℝ → ℝ → Space3 → Sphere3 → ℝ → ℝ} {T_ε : ℝ → ℝ → Space3 → ℝ}
    {I0 I1 : ℝ → Space3 → Sphere3 → ℝ → ℝ} {T0 T1 : ℝ → Space3 → ℝ}
    {t : ℝ} {x : Space3} {Ω : Sphere3} {ν : ℝ}
    (hν : 0 < ν) (hT0 : 0 < T0 t x) (hσs_ne : σ_s x ν (T0 t x) ≠ 0)
    (hσ_cont : ContinuousAt (σ_a x ν) (T0 t x) ∧ ContinuousAt (σ_s x ν) (T0 t x))
    (hsol : ∀ᶠ ε in 𝓝[>] 0, SolvesScaledFRTE ε C_v ε (1 / ε) σ_a σ_s (I_ε ε) (T_ε ε) t x)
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
        σ_s x ν (T0 t x) * (angAvg (fun Ω' ↦ I1 t x Ω' ν) - I1 t x Ω ν) := by
  have hI_lim := tendsto_of_expansion hI_exp
  have hrho_lim := tendsto_of_expansion hrho_exp
  obtain ⟨_, hB_lim, _, hσa_lim, hσs_lim⟩ :=
    tendsto_planck_opacity_expansion hν hT0 hσ_cont.1 hσ_cont.2 hT_exp
  have hzero := scaledFRTE_inv_eps_eq_zero hν hsol hI_dt_grad.1 hI_dt_grad.2
    (by simpa using ((((continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds).pow 2).mul
        hσa_lim).mul (hB_lim.sub hI_lim)).add (hσs_lim.mul (hrho_lim.sub hI_lim)))
    (Eventually.of_forall fun ε hε ↦ by field_simp [hε.ne'])
  have hI0 : I0 t x Ω ν = angAvg (fun Ω' ↦ I0 t x Ω' ν) := by
    rcases mul_eq_zero.mp hzero with h0 | h0
    · exact absurd h0 hσs_ne
    · linarith
  have h1_rhs : Tendsto (fun ε ↦ ε * σ_a x ν (T_ε ε t x) *
      (dimensionlessPlanck ν (T_ε ε t x) - I_ε ε t x Ω ν) +
      σ_s x ν (T_ε ε t x) *
        ((angAvg (fun Ω' ↦ I_ε ε t x Ω' ν) - angAvg (fun Ω' ↦ I0 t x Ω' ν)) / ε -
          (I_ε ε t x Ω ν - I0 t x Ω ν) / ε)) (𝓝[>] 0)
      (𝓝 (σ_s x ν (T0 t x) * (angAvg (fun Ω' ↦ I1 t x Ω' ν) - I1 t x Ω ν))) := by
    have h1 := ((continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds).mul hσa_lim).mul
      (hB_lim.sub hI_lim)
    simpa using h1.add (hσs_lim.mul (hrho_exp.sub hI_exp))
  exact ⟨hI0, scaledFRTE_order_one_eq hν hsol hI_dt_grad.1 hI_dt_grad.2 h1_rhs
    (Eventually.of_forall fun ε hε ↦ by rw [← hI0]; field_simp [hε.ne']; ring)⟩

/-- Frequency-dependent diffusion limit (FDDL, eq. 2.10): `L_a = ε, L_s = 1/ε` yields
`SolvesFDDL C_v σ_a σ_s ρ^(0) T^(0)` where `ρ^(0) = ⟨I^(0)⟩`. -/
theorem fddl_limit {C_v : ℝ} {σ_a σ_s : Space3 → ℝ → ℝ → ℝ}
    {I_ε : ℝ → ℝ → Space3 → Sphere3 → ℝ → ℝ} {T_ε : ℝ → ℝ → Space3 → ℝ}
    {I0 I1 : ℝ → Space3 → Sphere3 → ℝ → ℝ} {T0 T1 : ℝ → Space3 → ℝ}
    {t : ℝ} {x : Space3} {r : ℝ} (hr : 0 < r)
    (hT0_pos : ∀ y ∈ Metric.ball x r, 0 < T0 t y)
    (hσ_reg : ∀ y ∈ Metric.ball x r, ∀ ν, 0 < ν →
      σ_s y ν (T0 t y) ≠ 0 ∧ ContinuousAt (σ_a y ν) (T0 t y) ∧ ContinuousAt (σ_s y ν) (T0 t y))
    (hsol : ∀ᶠ ε in 𝓝[>] 0, ∀ y ∈ Metric.ball x r,
      SolvesScaledFRTE ε C_v ε (1 / ε) σ_a σ_s (I_ε ε) (T_ε ε) t y)
    (h_exp : (∀ y ∈ Metric.ball x r, ∀ Ω ν, 0 < ν →
        Tendsto (fun ε ↦ (I_ε ε t y Ω ν - I0 t y Ω ν) / ε) (𝓝[>] 0) (𝓝 (I1 t y Ω ν)) ∧
        Tendsto (fun ε ↦ deriv (fun s ↦ I_ε ε s y Ω ν) t) (𝓝[>] 0)
          (𝓝 (deriv (fun s ↦ I0 s y Ω ν) t)) ∧
        Tendsto (fun ε ↦ gradient (fun z ↦ I_ε ε t z Ω ν) y) (𝓝[>] 0)
          (𝓝 (gradient (fun z ↦ I0 t z Ω ν) y))) ∧
      (∀ y ∈ Metric.ball x r,
        Tendsto (fun ε ↦ (T_ε ε t y - T0 t y) / ε) (𝓝[>] 0) (𝓝 (T1 t y))) ∧
      ∀ y ∈ Metric.ball x r, ∀ ν, 0 < ν →
        Tendsto (fun ε ↦ (angAvg (fun Ω' ↦ I_ε ε t y Ω' ν) - angAvg (fun Ω' ↦ I0 t y Ω' ν)) / ε)
          (𝓝[>] 0) (𝓝 (angAvg (fun Ω' ↦ I1 t y Ω' ν))))
    (hIε_ang_ops : ∀ᶠ ε in 𝓝[>] 0, ∀ ν, 0 < ν →
      Integrable (fun Ω : Sphere3 ↦ I_ε ε t x Ω ν) (sphereMeasure 3) ∧
      Integrable (fun Ω : Sphere3 ↦ deriv (fun s ↦ I_ε ε s x Ω ν) t) (sphereMeasure 3) ∧
      Integrable (fun Ω : Sphere3 ↦ ⟪Ω.1, gradient (fun y ↦ I_ε ε t y Ω ν) x⟫_ℝ)
        (sphereMeasure 3) ∧
      angAvg (fun Ω ↦ deriv (fun s ↦ I_ε ε s x Ω ν) t) =
        deriv (fun s ↦ angAvg (fun Ω ↦ I_ε ε s x Ω ν)) t)
    (hlim : (∀ ν, 0 < ν → Tendsto (fun ε ↦ deriv (fun s ↦ angAvg (fun Ω ↦ I_ε ε s x Ω ν)) t)
        (𝓝[>] 0) (𝓝 (deriv (fun s ↦ angAvg (fun Ω ↦ I0 s x Ω ν)) t))) ∧
      Tendsto (fun ε ↦ deriv (fun s ↦ T_ε ε s x) t) (𝓝[>] 0) (𝓝 (deriv (fun s ↦ T0 s x) t)))
    (h_dom_Ω : ∃ bdΩ : ℝ → Sphere3 → ℝ, (∀ ν, 0 < ν → Integrable (bdΩ ν) (sphereMeasure 3)) ∧
      (∀ᶠ ε in 𝓝[>] 0,
        (∀ Ω ν, 0 < ν → DifferentiableAt ℝ (fun y ↦ I_ε ε t y Ω ν) x ∧
          DifferentiableAt ℝ (fun y ↦ I0 t y Ω ν) x) ∧
        (∀ ν, 0 < ν → AEStronglyMeasurable (fun Ω : Sphere3 ↦
          ⟪Ω.1, gradient (fun y ↦ (I_ε ε t y Ω ν - I0 t y Ω ν) / ε) x⟫_ℝ) (sphereMeasure 3)) ∧
        ∀ ν, 0 < ν → ∀ᵐ Ω ∂sphereMeasure 3,
          ‖⟪Ω.1, gradient (fun y ↦ (I_ε ε t y Ω ν - I0 t y Ω ν) / ε) x⟫_ℝ‖ ≤ bdΩ ν Ω) ∧
      ∀ ν, 0 < ν → ∀ Ω : Sphere3,
        Tendsto (fun ε ↦ ⟪Ω.1, gradient (fun y ↦ (I_ε ε t y Ω ν - I0 t y Ω ν) / ε) x⟫_ℝ)
          (𝓝[>] 0) (𝓝 ⟪Ω.1, gradient (fun y ↦ I1 t y Ω ν) x⟫_ℝ))
    (hflux_diff : (∀ ν, 0 < ν → DifferentiableAt ℝ (fun y ↦ angAvg (fun Ω' ↦ I1 t y Ω' ν)) x) ∧
      ∀ ν, 0 < ν → DifferentiableAt ℝ (fun y ↦
        (1 / σ_s y ν (T0 t y)) • gradient (fun z ↦ angAvg (fun Ω' ↦ I0 t z Ω' ν)) y) x)
    (h_dom_T : ∃ bdT : Sphere3 × ℝ → ℝ,
      Integrable bdT ((sphereMeasure 3).prod (volume.restrict (Ioi 0))) ∧
      (∀ᶠ ε in 𝓝[>] 0,
        AEStronglyMeasurable (fun p : Sphere3 × ℝ ↦
          σ_a x p.2 (T_ε ε t x) * (I_ε ε t x p.1 p.2 - dimensionlessPlanck p.2 (T_ε ε t x)))
          ((sphereMeasure 3).prod (volume.restrict (Ioi 0))) ∧
        ∀ᵐ p ∂((sphereMeasure 3).prod (volume.restrict (Ioi 0))),
          ‖σ_a x p.2 (T_ε ε t x) * (I_ε ε t x p.1 p.2 - dimensionlessPlanck p.2 (T_ε ε t x))‖ ≤
            bdT p) ∧
      Integrable (fun p : Sphere3 × ℝ ↦ σ_a x p.2 (T0 t x) *
          (angAvg (fun Ω' ↦ I0 t x Ω' p.2) - dimensionlessPlanck p.2 (T0 t x)))
        ((sphereMeasure 3).prod (volume.restrict (Ioi 0)))) :
    SolvesFDDL C_v σ_a σ_s (fun s y ν ↦ angAvg (fun Ω ↦ I0 s y Ω ν)) T0 t x := by
  have hx_mem : x ∈ Metric.ball x r := Metric.mem_ball_self hr
  obtain ⟨hrho_dt_lim, hT_dt_lim⟩ := hlim
  obtain ⟨bdΩ, hbdΩ_int, hΩ_ev, hgrad_diff_lim_Ω⟩ := h_dom_Ω
  obtain ⟨hrho1_diff, hR_diff⟩ := hflux_diff
  obtain ⟨bdT, hbdT_int, hT_ev, hTemp_lim_int⟩ := h_dom_T
  have hord_x : ∀ y ∈ Metric.ball x r, ∀ Ω ν, 0 < ν →
      I0 t y Ω ν = angAvg (fun Ω' ↦ I0 t y Ω' ν) ∧ ⟪Ω.1, gradient (fun z ↦ I0 t z Ω ν) y⟫_ℝ =
        σ_s y ν (T0 t y) * (angAvg (fun Ω' ↦ I1 t y Ω' ν) - I1 t y Ω ν) :=
    fun y hy Ω ν hν ↦ fddl_leading_orders hν (hT0_pos y hy) (hσ_reg y hy ν hν).1
      ⟨(hσ_reg y hy ν hν).2.1, (hσ_reg y hy ν hν).2.2⟩ (hsol.mono fun ε h ↦ h y hy)
      (h_exp.1 y hy Ω ν hν).1 (h_exp.2.1 y hy)
      ⟨(h_exp.1 y hy Ω ν hν).2.1, (h_exp.1 y hy Ω ν hν).2.2⟩ (h_exp.2.2 y hy ν hν)
  rw [solvesFDDL_iff]; refine ⟨?_, ?_⟩
  · intro ν hν
    have hcons_ν : (fun ε ↦ deriv (fun s ↦ angAvg (fun Ω ↦ I_ε ε s x Ω ν)) t +
        (1 / ε) * angAvg (fun Ω ↦ ⟪Ω.1, gradient (fun y ↦ I_ε ε t y Ω ν) x⟫_ℝ)) =ᶠ[𝓝[>] 0]
        fun ε ↦ σ_a x ν (T_ε ε t x) *
          (dimensionlessPlanck ν (T_ε ε t x) - angAvg (fun Ω ↦ I_ε ε t x Ω ν)) := by
      filter_upwards [self_mem_nhdsWithin, hsol, hIε_ang_ops]
        with ε (hε : 0 < ε) hε_sol hε_ops
      obtain ⟨hI_int_ν, hdt_int, hgrad_int, hswap⟩ := hε_ops ν hν
      have havg_eq : angAvg (fun Ω ↦ ε * deriv (fun s ↦ I_ε ε s x Ω ν) t +
          ⟪Ω.1, gradient (fun y ↦ I_ε ε t y Ω ν) x⟫_ℝ) =
          angAvg (fun Ω ↦ ε * σ_a x ν (T_ε ε t x) *
            (dimensionlessPlanck ν (T_ε ε t x) - I_ε ε t x Ω ν) +
            (1 / ε) * σ_s x ν (T_ε ε t x) *
              (angAvg (fun Ω' ↦ I_ε ε t x Ω' ν) - I_ε ε t x Ω ν)) := by
        congr 1; funext Ω; exact (solvesScaledFRTE_iff.mp (hε_sol x hx_mem)).1 Ω ν hν
      rw [angAvg_add (hdt_int.const_mul ε) hgrad_int, angAvg_const_mul, hswap,
        angAvg_add (f := fun Ω ↦ ε * σ_a x ν (T_ε ε t x) *
            (dimensionlessPlanck ν (T_ε ε t x) - I_ε ε t x Ω ν))
          (g := fun Ω ↦ (1 / ε) * σ_s x ν (T_ε ε t x) *
            (angAvg (fun Ω' ↦ I_ε ε t x Ω' ν) - I_ε ε t x Ω ν))
          (((integrable_const _).sub hI_int_ν).const_mul _)
          (((integrable_const _).sub hI_int_ν).const_mul _),
        angAvg_const_mul_sub _ _ hI_int_ν, angAvg_const_mul_sub _ _ hI_int_ν,
        sub_self, mul_zero, add_zero] at havg_eq
      have hdiv := congrArg (fun z ↦ ε⁻¹ * z) havg_eq
      rw [show deriv (fun s ↦ angAvg (fun Ω ↦ I_ε ε s x Ω ν)) t +
            1 / ε * angAvg (fun Ω ↦ ⟪Ω.1, gradient (fun y ↦ I_ε ε t y Ω ν) x⟫_ℝ) =
          ε⁻¹ * (ε * deriv (fun s ↦ angAvg (fun Ω ↦ I_ε ε s x Ω ν)) t +
            angAvg (fun Ω ↦ ⟪Ω.1, gradient (fun y ↦ I_ε ε t y Ω ν) x⟫_ℝ)) by field_simp [hε.ne'],
        hdiv]; field_simp [hε.ne']
    have hI0_grad_int_Ω : Integrable (fun Ω : Sphere3 ↦ ⟪Ω.1, gradient (fun y ↦ I0 t y Ω ν) x⟫_ℝ)
        (sphereMeasure 3) := by
      have heq : (fun Ω : Sphere3 ↦ ⟪Ω.1, gradient (fun y ↦ I0 t y Ω ν) x⟫_ℝ) =
          fun Ω ↦ ⟪Ω.1, gradient (fun y ↦ angAvg (fun Ω' ↦ I0 t y Ω' ν)) x⟫_ℝ :=
        funext fun Ω ↦ by rw [Filter.EventuallyEq.gradient_eq
          (Filter.Eventually.mono (Metric.ball_mem_nhds x hr) fun y hy ↦ (hord_x y hy Ω ν hν).1)]
      rw [heq]; exact integrable_sphere_inner _
    have hI0_grad_zero : angAvg (fun Ω ↦ ⟪Ω.1, gradient (fun y ↦ I0 t y Ω ν) x⟫_ℝ) = 0 :=
      angAvg_grad_indep_eq_zero hr fun y hy Ω ↦ (hord_x y hy Ω ν hν).1
    have hgrad_eq : (fun ε ↦ (1 / ε) *
        angAvg (fun Ω ↦ ⟪Ω.1, gradient (fun y ↦ I_ε ε t y Ω ν) x⟫_ℝ)) =ᶠ[𝓝[>] 0]
        fun ε ↦ angAvg (fun Ω ↦
          ⟪Ω.1, gradient (fun y ↦ (I_ε ε t y Ω ν - I0 t y Ω ν) / ε) x⟫_ℝ) := by
      filter_upwards [self_mem_nhdsWithin, hIε_ang_ops, hΩ_ev]
        with ε _ hε_ops ⟨hdiff, _, _⟩
      have hpt : (fun Ω : Sphere3 ↦
            ⟪Ω.1, gradient (fun y ↦ (I_ε ε t y Ω ν - I0 t y Ω ν) / ε) x⟫_ℝ) =
          fun Ω ↦ ε⁻¹ * ⟪Ω.1, gradient (fun y ↦ I_ε ε t y Ω ν) x⟫_ℝ -
            ε⁻¹ * ⟪Ω.1, gradient (fun y ↦ I0 t y Ω ν) x⟫_ℝ := funext fun Ω ↦
        gradient_sub_div_const ε (hdiff Ω ν hν).1 (hdiff Ω ν hν).2 Ω
      rw [hpt, angAvg_sub ((hε_ops ν hν).2.2.1.const_mul ε⁻¹) (hI0_grad_int_Ω.const_mul ε⁻¹),
        angAvg_const_mul, angAvg_const_mul, hI0_grad_zero, mul_zero, sub_zero, one_div]
    have hgrad_lim : Tendsto (fun ε ↦ (1 / ε) *
        angAvg (fun Ω ↦ ⟪Ω.1, gradient (fun y ↦ I_ε ε t y Ω ν) x⟫_ℝ)) (𝓝[>] 0)
        (𝓝 (angAvg (fun Ω ↦ ⟪Ω.1, gradient (fun y ↦ I1 t y Ω ν) x⟫_ℝ))) := by
      have hdom : Tendsto (fun ε ↦ angAvg (fun Ω ↦
          ⟪Ω.1, gradient (fun y ↦ (I_ε ε t y Ω ν - I0 t y Ω ν) / ε) x⟫_ℝ)) (𝓝[>] 0)
          (𝓝 (angAvg (fun Ω ↦ ⟪Ω.1, gradient (fun y ↦ I1 t y Ω ν) x⟫_ℝ))) := by
        simp_rw [angAvg_def]
        exact tendsto_const_nhds.mul (tendsto_integral_filter_of_dominated_convergence (bdΩ ν)
          (hΩ_ev.mono fun _ h ↦ h.2.1 ν hν) (hΩ_ev.mono fun _ h ↦ h.2.2 ν hν)
          (hbdΩ_int ν hν) (ae_of_all _ (hgrad_diff_lim_Ω ν hν)))
      exact hdom.congr' hgrad_eq.symm
    have hrhs_lim : Tendsto (fun ε ↦ σ_a x ν (T_ε ε t x) *
        (dimensionlessPlanck ν (T_ε ε t x) - angAvg (fun Ω ↦ I_ε ε t x Ω ν))) (𝓝[>] 0)
        (𝓝 (σ_a x ν (T0 t x) *
          (dimensionlessPlanck ν (T0 t x) - angAvg (fun Ω ↦ I0 t x Ω ν)))) := by
      obtain ⟨_, hB_lim, _, hσa_lim, _⟩ := tendsto_planck_opacity_expansion hν (hT0_pos x hx_mem)
        (hσ_reg x hx_mem ν hν).2.1 (hσ_reg x hx_mem ν hν).2.2 (h_exp.2.1 x hx_mem)
      exact hσa_lim.mul (hB_lim.sub (tendsto_of_expansion (h_exp.2.2 x hx_mem ν hν)))
    have hlim_eq := tendsto_nhds_unique ((hrho_dt_lim ν hν).add hgrad_lim)
      (hrhs_lim.congr' hcons_ν.symm)
    let R_ν : Space3 → Space3 := fun y ↦
      (1 / σ_s y ν (T0 t y)) • gradient (fun z ↦ angAvg (fun Ω' ↦ I0 t z Ω' ν)) y
    rw [angAvg_grad_sub_inner_eq_neg_third_div hr (hrho1_diff ν hν) (hR_diff ν hν) (fun y hy Ω ↦ by
      have h2 := (hord_x y hy Ω ν hν).2
      rw [Filter.EventuallyEq.gradient_eq (Filter.Eventually.mono
        (Metric.isOpen_ball.mem_nhds hy) fun z hz ↦ (hord_x z hz Ω ν hν).1)] at h2
      have hσ := (hσ_reg y hy ν hν).1
      rw [inner_smul_right]; field_simp [hσ] at h2 ⊢; linarith)] at hlim_eq
    have heq_R : (fun y ↦ (1 / (3 * σ_s y ν (T0 t y))) •
        gradient (fun z ↦ angAvg (fun Ω' ↦ I0 t z Ω' ν)) y) = fun y ↦ (1 / 3 : ℝ) • R_ν y :=
      funext fun y ↦ by dsimp only [R_ν]; rw [smul_smul]; congr 1; ring
    rw [heq_R, pointwiseDiv_const_smul (1 / 3 : ℝ) (hR_diff ν hν)]; linarith
  · let μ := (sphereMeasure 3).prod (volume.restrict (Ioi (0 : ℝ)))
    have hT_eq_ε : (fun ε ↦ C_v * deriv (fun s ↦ T_ε ε s x) t) =ᶠ[𝓝[>] 0]
        fun ε ↦ ∫ p : Sphere3 × ℝ,
          σ_a x p.2 (T_ε ε t x) * (I_ε ε t x p.1 p.2 - dimensionlessPlanck p.2 (T_ε ε t x)) ∂μ := by
      filter_upwards [self_mem_nhdsWithin, hsol, hT_ev] with ε (hε : 0 < ε) hε_sol ⟨hmeas, hbd⟩
      have h2 := (solvesScaledFRTE_iff.mp (hε_sol x hx_mem)).2
      have hpt : (fun p : Sphere3 × ℝ ↦ ε * σ_a x p.2 (T_ε ε t x) *
          (I_ε ε t x p.1 p.2 - dimensionlessPlanck p.2 (T_ε ε t x))) =
          fun p ↦ ε * (σ_a x p.2 (T_ε ε t x) *
            (I_ε ε t x p.1 p.2 - dimensionlessPlanck p.2 (T_ε ε t x))) := funext fun _ ↦ by ring
      have hint_prod : Integrable (fun p : Sphere3 × ℝ ↦ ε * σ_a x p.2 (T_ε ε t x) *
          (I_ε ε t x p.1 p.2 - dimensionlessPlanck p.2 (T_ε ε t x)))
          ((sphereMeasure 3).prod (volume.restrict (Ioi 0))) := by
        rw [hpt]; exact (hbdT_int.mono' hmeas hbd).const_mul ε
      rw [← integral_prod _ hint_prod, hpt, integral_const_mul] at h2
      have hcancel := congrArg (fun z ↦ ε⁻¹ * z) h2
      change C_v * deriv (fun s ↦ T_ε ε s x) t =
        ∫ p : Sphere3 × ℝ, σ_a x p.2 (T_ε ε t x) *
          (I_ε ε t x p.1 p.2 - dimensionlessPlanck p.2 (T_ε ε t x)) ∂μ
      rw [show C_v * deriv (fun s ↦ T_ε ε s x) t = ε⁻¹ * (ε * C_v * deriv (fun s ↦ T_ε ε s x) t) by
          field_simp [hε.ne'], hcancel]; dsimp only [μ]; field_simp [hε.ne']
    have hrhs_lim : Tendsto (fun ε ↦ ∫ p : Sphere3 × ℝ,
        σ_a x p.2 (T_ε ε t x) * (I_ε ε t x p.1 p.2 - dimensionlessPlanck p.2 (T_ε ε t x)) ∂μ)
        (𝓝[>] 0) (𝓝 (∫ p : Sphere3 × ℝ, σ_a x p.2 (T0 t x) *
          (angAvg (fun Ω' ↦ I0 t x Ω' p.2) - dimensionlessPlanck p.2 (T0 t x)) ∂μ)) := by
      refine tendsto_integral_filter_of_dominated_convergence bdT (hT_ev.mono fun _ h ↦ h.1)
        (hT_ev.mono fun _ h ↦ h.2) hbdT_int ?_
      filter_upwards [ae_snd_mem_Ioi] with p (hp : 0 < p.2)
      obtain ⟨_, hB_lim, _, hσa_lim, _⟩ := tendsto_planck_opacity_expansion hp (hT0_pos x hx_mem)
        (hσ_reg x hx_mem p.2 hp).2.1 (hσ_reg x hx_mem p.2 hp).2.2 (h_exp.2.1 x hx_mem)
      rw [← (hord_x x hx_mem p.1 p.2 hp).1]
      exact hσa_lim.mul ((tendsto_of_expansion (h_exp.1 x hx_mem p.1 p.2 hp).1).sub hB_lim)
    have hlim_eq := tendsto_nhds_unique (tendsto_const_nhds.mul hT_dt_lim)
      (hrhs_lim.congr' hT_eq_ε.symm)
    rw [integral_prod_symm _ hTemp_lim_int] at hlim_eq; rw [hlim_eq]
    refine setIntegral_congr_fun measurableSet_Ioi fun ν _ ↦ ?_
    dsimp only; rw [integral_const, smul_eq_mul, ← sphereArea_def, sphereArea_three]; ring

end Papers.arxiv_2211_16695

end
