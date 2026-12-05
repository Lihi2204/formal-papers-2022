module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Koondanibha Mitra, Jack M. Hughes, Stefanie
   Sonner, Hermann J. Eberl, Jack D. Dockery, "Travelling waves in a PDE-ODE coupled system with
   nonlinear diffusion", arXiv:2202.07748, https://arxiv.org/abs/2202.07748. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_07748.OrbitComparison

import PaperLib.Analysis.PlanarHamiltonian.Quadrature
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Uniqueness of the Orbit Connecting to `(0, 1)` at Finite Coordinate

Formalization of Section 3.3 of Mitra, Hughes, Sonner, Eberl, and Dockery (`arXiv:2202.07748`):

1. Near-$s = 1$ asymptotics `(3.20)`--`(3.21)` for `limitMMap`
   (`limitMMap_tendsto_ratio_one_sub`), endpoint limits of `connectingS` and `connectingM`,
   blow-up of the sharp-front slope `M'(ξ) → -∞` as `ξ ↗ 0`
   (`tendsto_deriv_connectingM_nhdsLT_zero`), and non-differentiability of `connectingM` at `0`
   (`not_differentiableAt_zero_connectingM`).
2. `IsReducedTW` realization for `connectingOrbit` whenever `orbitExitS = sMinusInf` and
   `limitMMap (sMinusInf) = 0` (`connectingOrbit_isReducedTW_of_exitS_eq`).
3. Uniqueness up to shift of finite-arrival orbits connecting to `(0, 1)` (`pros_unique_shift`
   and Proposition 3.4  `pros_unique`), together with the characterization
   of `IsReducedTW` solutions (`isReducedTW_eq_connectingOrbit`).

## Main declarations

* `Papers.arxiv_2202_07748.limitMMap_tendsto_ratio_one_sub`
* `Papers.arxiv_2202_07748.connectingS_tendsto_nhdsLT_zero`
* `Papers.arxiv_2202_07748.connectingM_tendsto_nhdsLT_zero`
* `Papers.arxiv_2202_07748.tendsto_deriv_connectingM_nhdsLT_zero`
* `Papers.arxiv_2202_07748.not_differentiableAt_zero_connectingM`
* `Papers.arxiv_2202_07748.connectingOrbit_isReducedTW_of_exitS_eq`
* `Papers.arxiv_2202_07748.pros_unique_shift`
* `Papers.arxiv_2202_07748.pros_unique`
* `Papers.arxiv_2202_07748.isReducedTW_eq_connectingOrbit`

## Source correspondence

- `ms.tex`:
  - Section 3.3 (--, ,
    `ms.tex:788-858`).

## Formalization Notes

See `README.md#formalization-notes` for : `M̃ ∈ C^1(ℝ)` fails at the
finite arrival coordinate `ξ̃` because `M̃'(ξ) → -∞` as `ξ ↗ ξ̃`; the connecting orbit is `C^1` on
`{M̃ > 0}`, with `S̃ ∈ C^1(ℝ)` and `D(M̃) M̃' ∈ C(ℝ)`.
-/

public section

open Filter MeasureTheory Set
open scoped Interval Topology

namespace Papers.arxiv_2202_07748

/-! ## 1. Front Asymptotics, Sharp Front, and `IsReducedTW` Realization -/

section FrontAsymptotics

/-- Equations `(3.20)` and `(3.21)` for `limitMMap`: `(1 - r) / limitMMap r → 0`,
`(limitMMap r - limitMMap 1) / (r - 1) → -∞`, and `ell r / limitMMap r → 0` as `r ↗ 1`. -/
theorem limitMMap_tendsto_ratio_one_sub {D f : ℝ → ℝ} {a b κ lam γ v : ℝ}
    (hD : DiffusionAssump D a b) (hf : SourceAssump f κ lam) (hreg : ParameterRegime f lam γ)
    (hv : 0 < v) :
    Tendsto (fun r ↦ (1 - r) / limitMMap D f lam γ v r) (𝓝[<] 1) (𝓝 0) ∧
      Tendsto (fun r ↦ (limitMMap D f lam γ v r - limitMMap D f lam γ v 1) / (r - 1))
        (𝓝[<] 1) atBot ∧
      Tendsto (fun r ↦ ell f lam γ r / limitMMap D f lam γ v r) (𝓝[<] 1) (𝓝 0) := by
  have hγ := (parameterRegime_iff.mp hreg).2.2.1
  obtain ⟨s_lo, hs_lo, hlb⟩ := limitMMap_lower_bound hD hf hreg hv
  have hs_lo_pos : 0 < limitMMap D f lam γ v s_lo :=
    (lowerMMap_mem_Ioo hD hf.base hγ hv
      ⟨hf.sMinusInf_mem_Ioo.1.trans hs_lo.1, hs_lo.2⟩).1.trans_le (hlb s_lo ⟨le_rfl, hs_lo.2⟩).2
  have hpos : ∀ r ∈ Ioo s_lo 1, 0 < limitMMap D f lam γ v r := fun r hr ↦
    limitMMap_pos_upward hD hf hreg hv hs_lo.1.le hr.1.le hr.2 hs_lo_pos
  exact sub_ode_tendsto_ratio_one_sub hD hf hreg ⟨hs_lo.1.le, hs_lo.2⟩
    ((limitMMap_continuousOn hD hf hreg hv).mono (Icc_subset_Icc_left hs_lo.1.le))
    (fun _ _ ↦ limitMMap_mem_Ico) hpos (limitMMap_one hD hf hreg hv)
    (fun r hr ↦ limitMMap_phi_hasDerivAt hD hf hreg hv ⟨hs_lo.1.trans hr.1, hr.2⟩ (hpos r hr))
    (limitMMap_inv_integrableOn_Ioo_of_pos hD hf hreg hv hs_lo hs_lo_pos)

private lemma exists_connectingXiBot_lt_neg {D f : ℝ → ℝ} {a b κ lam γ v : ℝ}
    (hD : DiffusionAssump D a b) (hf : SourceAssump f κ lam) (hreg : ParameterRegime f lam γ)
    (hv : 0 < v) : ∃ ξ₁ : ℝ, connectingXiBot D f lam γ v < (ξ₁ : WithBot ℝ) ∧ ξ₁ < 0 := by
  have hbot := connectingXiBot_lt_zero hD hf hreg hv
  rcases eq_bot_or_bot_lt (connectingXiBot D f lam γ v) with heq | hcoe
  · exact ⟨-1, heq ▸ WithBot.bot_lt_coe (-1), by norm_num⟩
  · obtain ⟨b₀, hb₀⟩ := WithBot.ne_bot_iff_exists.mp hcoe.ne'
    have hb₀_lt : b₀ < 0 := WithBot.coe_lt_coe.mp (hb₀.symm ▸ hbot)
    exact ⟨b₀ / 2, hb₀ ▸ WithBot.coe_lt_coe.mpr (by linarith), by linarith⟩

/-- Left limit of the substrate component at the front: `connectingS ξ → 1` within `Iio 1` as
`ξ ↗ 0`. -/
theorem connectingS_tendsto_nhdsLT_zero {D f : ℝ → ℝ} {a b κ lam γ v : ℝ}
    (hD : DiffusionAssump D a b) (hf : SourceAssump f κ lam) (hreg : ParameterRegime f lam γ)
    (hv : 0 < v) : Tendsto (connectingS D f lam γ v) (𝓝[<] 0) (𝓝[<] 1) := by
  rw [tendsto_nhdsWithin_iff]
  have hlt1 : ∀ᶠ ξ in 𝓝[<] (0 : ℝ), connectingS D f lam γ v ξ < 1 := by
    obtain ⟨ξ₁, hξ₁_gt, hξ₁_lt⟩ := exists_connectingXiBot_lt_neg hD hf hreg hv
    filter_upwards [inter_mem_nhdsWithin (Iio 0) (Ioi_mem_nhds hξ₁_lt)] with ξ hξ
    exact (connectingS_mem_Ioo_and_zeta hD hf hreg hv (hξ₁_gt.trans (WithBot.coe_lt_coe.mpr hξ.2))
      hξ.1).1.2
  refine ⟨tendsto_order.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ hlt1.mono fun _ h ↦ h.trans hb⟩, hlt1⟩
  rcases lt_or_ge a 1 with ha1 | ha1
  · let s₁ := max a ((orbitExitS D f lam γ v + 1) / 2)
    have hexit := orbitExitS_mem_Ico hD hf hreg hv
    have hs₁_oo : s₁ ∈ Ioo (orbitExitS D f lam γ v) 1 :=
      ⟨lt_max_of_lt_right (by linarith [hexit.2]), max_lt ha1 (by linarith [hexit.2])⟩
    have hz₁_neg : zetaMap D f lam γ v s₁ < 0 := by
      rw [← zetaMap_one D f lam γ v]
      exact zetaMap_strictMonoOn hD hf hreg hv (Ioo_subset_Ioc_self hs₁_oo) ⟨hexit.2, le_rfl⟩
        hs₁_oo.2
    have hbot_lt_z₁ : connectingXiBot D f lam γ v < (zetaMap D f lam γ v s₁ : WithBot ℝ) := by
      by_cases hcase : orbitExitS D f lam γ v = sMinusInf f lam ∧
          limitMMap D f lam γ v (sMinusInf f lam) = 0
      · rw [connectingXiBot_eq_bot hcase.1 hcase.2]
        exact WithBot.bot_lt_coe _
      · rw [connectingXiBot_eq_coe hcase]
        refine WithBot.coe_lt_coe.mpr ?_
        have hnot : 0 < limitMMap D f lam γ v (sMinusInf f lam) ∨
            sMinusInf f lam < orbitExitS D f lam γ v := by
          by_contra hneg; push Not at hneg
          exact hcase ⟨le_antisymm hneg.2 hexit.1, le_antisymm hneg.1 limitMMap_mem_Ico.1⟩
        let sₘ := (orbitExitS D f lam γ v + s₁) / 2
        have hsₘ_gt : orbitExitS D f lam γ v < sₘ := by dsimp [sₘ]; linarith [hs₁_oo.1]
        have hsₘ_lt : sₘ < s₁ := by dsimp [sₘ]; linarith [hs₁_oo.1]
        have hsₘ_lt1 : sₘ < 1 := hsₘ_lt.trans hs₁_oo.2
        have h_le := le_of_tendsto (zetaMap_tendsto_exitS hD hf hreg hv hnot)
          (Filter.mem_of_superset (inter_mem_nhdsWithin (Ioi (orbitExitS D f lam γ v))
            (Iio_mem_nhds hsₘ_gt)) fun r hr ↦ (zetaMap_strictMonoOn hD hf hreg hv
              ⟨hr.1, (hr.2.trans hsₘ_lt1).le⟩ ⟨hsₘ_gt, hsₘ_lt1.le⟩ hr.2).le)
        exact h_le.trans_lt (zetaMap_strictMonoOn hD hf hreg hv ⟨hsₘ_gt, hsₘ_lt1.le⟩
          (Ioo_subset_Ioc_self hs₁_oo) hsₘ_lt)
    filter_upwards [inter_mem_nhdsWithin (Iio 0) (Ioi_mem_nhds hz₁_neg)] with ξ hξ
    have hS := connectingS_mem_Ioo_and_zeta hD hf hreg hv
      (hbot_lt_z₁.trans (WithBot.coe_lt_coe.mpr hξ.2)) hξ.1
    have hs₁_lt_S : s₁ < connectingS D f lam γ v ξ :=
      (zetaMap_strictMonoOn hD hf hreg hv).lt_iff_lt (Ioo_subset_Ioc_self hs₁_oo)
        (Ioo_subset_Ioc_self hS.1) |>.mp (hS.2.symm ▸ hξ.2)
    exact (le_max_left a _).trans_lt hs₁_lt_S
  · exact absurd ha (not_lt.mpr ha1)

/-- Continuity of `connectingM` from the left at the front: `connectingM ξ → 0` as `ξ ↗ 0`. -/
theorem connectingM_tendsto_nhdsLT_zero {D f : ℝ → ℝ} {a b κ lam γ v : ℝ}
    (hD : DiffusionAssump D a b) (hf : SourceAssump f κ lam) (hreg : ParameterRegime f lam γ)
    (hv : 0 < v) : Tendsto (connectingM D f lam γ v) (𝓝[<] 0) (𝓝 0) := by
  rw [connectingM_def]
  exact ((limitMMap_tendsto_one hD hf hreg hv).mono_left
    (nhdsWithin_mono 1 fun _ h ↦ le_of_lt h)).comp (connectingS_tendsto_nhdsLT_zero hD hf hreg hv)

/-- Front slope blow-up in `ξ`: `deriv connectingM ξ → -∞` as `ξ ↗ 0`. -/
theorem tendsto_deriv_connectingM_nhdsLT_zero {D f : ℝ → ℝ} {a b κ lam γ v : ℝ}
    (hD : DiffusionAssump D a b) (hf : SourceAssump f κ lam) (hreg : ParameterRegime f lam γ)
    (hv : 0 < v) : Tendsto (deriv (connectingM D f lam γ v)) (𝓝[<] 0) atBot := by
  have hγ := (parameterRegime_iff.mp hreg).2.2.1
  have hS_lim := connectingS_tendsto_nhdsLT_zero hD hf hreg hv
  have hM_lim := connectingM_tendsto_nhdsLT_zero hD hf hreg hv
  have h_ell_ratio :
      Tendsto (fun ξ ↦ ell f lam γ (connectingS D f lam γ v ξ) / connectingM D f lam γ v ξ)
        (𝓝[<] 0) (𝓝 0) := by
    simp only [connectingM_apply]
    exact (limitMMap_tendsto_ratio_one_sub hD hf hreg hv).2.2.comp hS_lim
  obtain ⟨ξ₁, hξ₁_gt, hξ₁_lt⟩ := exists_connectingXiBot_lt_neg hD hf hreg hv
  have hM_pos_ev : ∀ᶠ ξ in 𝓝[<] (0 : ℝ), 0 < connectingM D f lam γ v ξ := by
    filter_upwards [inter_mem_nhdsWithin (Iio 0) (Ioi_mem_nhds hξ₁_lt)] with ξ hξ
    have hS_oo := (connectingS_mem_Ioo_and_zeta hD hf hreg hv
      (hξ₁_gt.trans (WithBot.coe_lt_coe.mpr hξ.2)) hξ.1).1
    rw [connectingM_apply]
    exact limitMMap_pos_of_orbitExitS_lt hD hf hreg hv hS_oo
  have hM_gt_nhds : Tendsto (connectingM D f lam γ v) (𝓝[<] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hM_lim, hM_pos_ev⟩
  obtain ⟨L₀, hL₀_pos, hL₀⟩ := hD.tendsto_zero_ratio
  have hD_ratio : Tendsto (fun ξ ↦ D (connectingM D f lam γ v ξ) /
      (connectingM D f lam γ v ξ) ^ a) (𝓝[<] 0) (𝓝 L₀) := hL₀.comp hM_gt_nhds
  have ha1 : 0 < a - 1 := sub_pos.mpr hD.one_lt_a
  have hpow_lim : Tendsto (fun ξ ↦ (connectingM D f lam γ v ξ) ^ (a - 1)) (𝓝[<] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨(Real.zero_rpow ha1.ne' ▸ (Real.continuousAt_rpow_const 0
      (a - 1) (Or.inr ha1.le)).tendsto).comp hM_lim,
      hM_pos_ev.mono fun _ h ↦ Real.rpow_pos_of_pos h (a - 1)⟩
  have h_inv_pow : Tendsto (fun ξ ↦ ((connectingM D f lam γ v ξ) ^ (a - 1))⁻¹) (𝓝[<] 0) atTop :=
    tendsto_inv_nhdsGT_zero.comp hpow_lim
  have h_mD_top : Tendsto (fun ξ ↦ connectingM D f lam γ v ξ / D (connectingM D f lam γ v ξ))
      (𝓝[<] 0) atTop := by
    refine ((hD_ratio.inv₀ hL₀_pos.ne').pos_mul_atTop (inv_pos.mpr hL₀_pos)
      h_inv_pow).congr' ?_
    filter_upwards [hM_pos_ev, hD_ratio.eventually (Ioi_mem_nhds (half_lt_self hL₀_pos))] with
      ξ hm hd
    have hpow_a := Real.rpow_pos_of_pos hm a
    have hmul : 0 < (L₀ / 2) * (connectingM D f lam γ v ξ) ^ a :=
      mul_pos (half_pos hL₀_pos) hpow_a
    have hD_pos : 0 < D (connectingM D f lam γ v ξ) :=
      lt_trans hmul (by rwa [lt_div_iff₀ hpow_a] at hd)
    rw [Real.rpow_sub hm a 1, Real.rpow_one]
    field_simp [hm.ne', hpow_a.ne', hD_pos.ne']
  have h_pre : Tendsto (fun ξ ↦ v * (1 - ell f lam γ (connectingS D f lam γ v ξ) /
      connectingM D f lam γ v ξ)) (𝓝[<] 0) (𝓝 v) := by
    simpa only [sub_zero, mul_one] using
      (tendsto_const_nhds (x := v)).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub h_ell_ratio)
  have h_prod : Tendsto (fun ξ ↦ (v * (1 - ell f lam γ (connectingS D f lam γ v ξ) /
      connectingM D f lam γ v ξ)) * (connectingM D f lam γ v ξ / D (connectingM D f lam γ v ξ)))
      (𝓝[<] 0) atTop :=
    h_pre.pos_mul_atTop hv h_mD_top
  refine (tendsto_neg_atBot_iff.mpr h_prod).congr' ?_
  filter_upwards [inter_mem_nhdsWithin (Iio 0) (Ioi_mem_nhds hξ₁_lt)] with ξ hξ
  have hlo := hξ₁_gt.trans (WithBot.coe_lt_coe.mpr hξ.2)
  have hM_der := (connectingOrbit_hasDerivAt hD hf hreg hv hlo hξ.1).2
  have hS_oo := (connectingS_mem_Ioo_and_zeta hD hf hreg hv hlo hξ.1).1
  have hm_pos : 0 < connectingM D f lam γ v ξ := by
    rw [connectingM_apply]; exact limitMMap_pos_of_orbitExitS_lt hD hf hreg hv hS_oo
  have hm_lt1 : connectingM D f lam γ v ξ < 1 := by
    rw [connectingM_apply]; exact limitMMap_mem_Ico.2
  have hm_oo : connectingM D f lam γ v ξ ∈ Ioo 0 1 := ⟨hm_pos, hm_lt1⟩
  have hD_ne := (hD.pos _ hm_oo).ne'
  rw [hM_der.deriv]
  change -((v * (1 - ell f lam γ (connectingS D f lam γ v ξ) / connectingM D f lam γ v ξ)) *
      (connectingM D f lam γ v ξ / D (connectingM D f lam γ v ξ))) =
    (v / (γ * D (connectingM D f lam γ v ξ))) *
      (1 - connectingS D f lam γ v ξ - lam * cumulRecip f (connectingS D f lam γ v ξ) -
        γ * connectingM D f lam γ v ξ)
  rw [ell_apply]
  field_simp [hγ.ne', hD_ne, hm_pos.ne']
  ring

/-- Sharp-front non-differentiability: `connectingM` is not differentiable at `ξ = 0`. -/
theorem not_differentiableAt_zero_connectingM {D f : ℝ → ℝ} {a b κ lam γ v : ℝ}
    (hD : DiffusionAssump D a b) (hf : SourceAssump f κ lam) (hreg : ParameterRegime f lam γ)
    (hv : 0 < v) : ¬ DifferentiableAt ℝ (connectingM D f lam γ v) 0 := by
  intro hdiff
  let L : ℝ := deriv (connectingM D f lam γ v) 0
  have hslope_lim : Tendsto (slope (connectingM D f lam γ v) 0) (𝓝[<] 0) (𝓝 L) :=
    (hasDerivAt_iff_tendsto_slope.mp hdiff.hasDerivAt).mono_left
      (nhdsWithin_mono 0 fun _ hx ↦ ne_of_lt hx)
  obtain ⟨ξ₁, hξ₁_gt, hξ₁_lt⟩ := exists_connectingXiBot_lt_neg hD hf hreg hv
  have hder_bot := tendsto_deriv_connectingM_nhdsLT_zero hD hf hreg hv
  let ξ := ξ₁ / 2
  have hξ_gt : ξ₁ < ξ := by dsimp [ξ]; linarith
  have hξ_lt : ξ < 0 := by dsimp [ξ]; linarith
  have hcont_seg : ContinuousOn (connectingM D f lam γ v) (Icc ξ 0) := fun t ht ↦ by
    rcases eq_or_lt_of_le ht.2 with rfl | ht_lt
    · have hc_iic : ContinuousWithinAt (connectingM D f lam γ v) (Iic 0) 0 := by
        rw [← insert_Iio, continuousWithinAt_insert_self, ContinuousWithinAt,
          connectingM_of_nonneg hD hf hreg hv le_rfl]
        exact connectingM_tendsto_nhdsLT_zero hD hf hreg hv
      exact hc_iic.mono fun _ hx ↦ hx.2
    · have hlo := hξ₁_gt.trans (WithBot.coe_lt_coe.mpr (hξ_gt.trans_le ht.1))
      exact (connectingOrbit_hasDerivAt hD hf hreg hv hlo ht_lt).2.continuousAt.continuousWithinAt
  have hder_seg : ∀ t ∈ Ioo ξ 0, HasDerivAt (connectingM D f lam γ v)
      (deriv (connectingM D f lam γ v) t) t := fun t ht ↦ by
    have hd := (connectingOrbit_hasDerivAt hD hf hreg hv
      (hξ₁_gt.trans (WithBot.coe_lt_coe.mpr (hξ_gt.trans ht.1))) ht.2).2
    exact hd.deriv ▸ hd
  have hslope_bound : Tendsto (slope (connectingM D f lam γ v) 0) (𝓝[<] 0) atBot := by
    rw [tendsto_atBot]
    intro B
    obtain ⟨δ₂, hδ₂_pos, hball₂⟩ := Metric.mem_nhdsWithin_iff.mp
      ((hder_bot.eventually (Iio_mem_atBot B)).and (Ioo_mem_nhdsLT hξ_lt))
    refine eventually_nhdsWithin_iff.mpr (Metric.mem_nhds_iff.mpr ⟨δ₂, hδ₂_pos, fun u hu hu0 ↦ ?_⟩)
    have hu_lt : u < 0 := hu0
    have hu_gt : ξ < u := (hball₂ ⟨hu, hu_lt⟩).2.1
    obtain ⟨c, hc_oo, hc_eq⟩ := exists_hasDerivAt_eq_slope (connectingM D f lam γ v)
      (deriv (connectingM D f lam γ v)) hu_lt
      (hcont_seg.mono (Icc_subset_Icc_left hu_gt.le))
      (fun t ht ↦ hder_seg t ⟨hu_gt.trans ht.1, ht.2⟩)
    have hc_ball : c ∈ Metric.ball 0 δ₂ := Metric.mem_ball.mpr (by
      rw [Real.dist_eq, sub_zero, abs_of_neg hc_oo.2]
      have hub := Metric.mem_ball.mp hu
      rw [Real.dist_eq, sub_zero, abs_of_neg hu_lt] at hub
      linarith [hc_oo.1])
    have hc_deriv : deriv (connectingM D f lam γ v) c < B :=
      (hball₂ ⟨hc_ball, hc_oo.2⟩).1
    have hslope_eq : slope (connectingM D f lam γ v) 0 u =
        (connectingM D f lam γ v 0 - connectingM D f lam γ v u) / (0 - u) := by
      rw [slope_def_field, sub_zero, zero_sub]
      field_simp [hu_lt.ne]
      ring
    linarith [hslope_eq, hc_eq]
  exact not_tendsto_atBot_of_tendsto_nhds hslope_lim hslope_bound

private lemma connectingS_tendsto_atBot_of_exitS_eq {D f : ℝ → ℝ} {a b κ lam γ v : ℝ}
    (hD : DiffusionAssump D a b) (hf : SourceAssump f κ lam) (hreg : ParameterRegime f lam γ)
    (hv : 0 < v) (hex : orbitExitS D f lam γ v = sMinusInf f lam)
    (h0 : limitMMap D f lam γ v (sMinusInf f lam) = 0) :
    Tendsto (connectingS D f lam γ v) atBot (𝓝 (sMinusInf f lam)) := by
  have hbot : connectingXiBot D f lam γ v = ⊥ := connectingXiBot_eq_bot hex h0
  rw [tendsto_order]
  refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · filter_upwards [eventually_lt_atBot (0 : ℝ)] with ξ hξ
    have hS_oo := (connectingS_mem_Ioo_and_zeta hD hf hreg hv
      (hbot ▸ WithBot.bot_lt_coe ξ) hξ).1
    exact ha.trans (hex ▸ hS_oo.1)
  · rcases lt_or_ge b 1 with hb1 | hb1
    · have hmin : sMinusInf f lam < min b 1 := lt_min hb hf.sMinusInf_mem_Ioo_one.2
      let s := (sMinusInf f lam + min b 1) / 2
      have hs_lt_min : s < min b 1 := by dsimp [s]; linarith
      have hs_oo : s ∈ Ioo (sMinusInf f lam) 1 :=
        ⟨by dsimp [s]; linarith, hs_lt_min.trans_le (min_le_right _ _)⟩
      have hs_lt_b : s < b := hs_lt_min.trans_le (min_le_left _ _)
      filter_upwards [eventually_lt_atBot (min (zetaMap D f lam γ v s) (-1))] with ξ hξ
      have hξ_neg : ξ < 0 := (hξ.trans_le (min_le_right _ _)).trans (by norm_num)
      have hξ_lt_zs : ξ < zetaMap D f lam γ v s := hξ.trans_le (min_le_left _ _)
      have hS := connectingS_mem_Ioo_and_zeta hD hf hreg hv
        (hbot ▸ WithBot.bot_lt_coe ξ) hξ_neg
      have hS_lt_s : connectingS D f lam γ v ξ < s :=
        (zetaMap_strictMonoOn hD hf hreg hv).lt_iff_lt (Ioo_subset_Ioc_self hS.1)
          (Ioo_subset_Ioc_self (hex ▸ hs_oo)) |>.mp (hS.2.symm ▸ hξ_lt_zs)
      exact hS_lt_s.trans hs_lt_b
    · filter_upwards [eventually_lt_atBot (0 : ℝ)] with ξ hξ
      have hS_oo := (connectingS_mem_Ioo_and_zeta hD hf hreg hv
        (hbot ▸ WithBot.bot_lt_coe ξ) hξ).1
      exact hS_oo.2.trans_le hb1

private lemma contDiff_glue_zero {g g' : ℝ → ℝ} (h_right : ∀ ξ ≥ 0, g ξ = 0)
    (h_left_cont : ContinuousOn g (Iic 0)) (h_left_der : ∀ ξ < 0, HasDerivAt g (g' ξ) ξ)
    (h_der_cont : ContinuousOn g' (Iio 0)) (h_der_tend : Tendsto g' (𝓝[<] 0) (𝓝 0)) :
    ContDiff ℝ 1 g := by
  let d : ℝ → ℝ := fun ξ ↦ if ξ < 0 then g' ξ else 0
  have hd_lt {ξ} (h : ξ < 0) : d ξ = g' ξ := ite_eq_left_iff.mpr fun hn ↦ absurd h hn
  have hd_ge {ξ} (h : 0 ≤ ξ) : d ξ = 0 := ite_eq_right_iff.mpr fun hn ↦ absurd hn h.not_gt
  have h_zero_der : HasDerivAt g 0 0 := by
    have h_l : HasDerivWithinAt g 0 (Iic 0) 0 := by
      rw [hasDerivWithinAt_iff_tendsto_slope]
      refine Metric.tendsto_nhdsWithin_nhds.mpr fun ε hε ↦ ?_
      obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhdsWithin_iff.mp
        (h_der_tend.eventually (Metric.ball_mem_nhds 0 hε))
      refine ⟨δ, hδ_pos, fun ξ hξ hdist ↦ ?_⟩
      have hξ_lt : ξ < 0 := lt_of_le_of_ne hξ.1 (by simpa using hξ.2)
      obtain ⟨c, hc_oo, hc_eq⟩ := exists_hasDerivAt_eq_slope g g' hξ_lt
        (h_left_cont.mono Icc_subset_Iic_self) fun t ht ↦ h_left_der t ht.2
      have hc_ball : c ∈ Metric.ball 0 δ := Metric.mem_ball.mpr (by
        rw [Real.dist_eq, sub_zero, abs_of_neg hc_oo.2]
        rw [Real.dist_eq, sub_zero, abs_of_neg hξ_lt] at hdist
        linarith [hc_oo.1])
      have hc_ε := hball ⟨hc_ball, hc_oo.2⟩
      have hslope_eq : slope g 0 ξ = g' c := by
        rw [h_right 0 le_rfl, zero_sub, zero_sub] at hc_eq
        rw [slope_def_field, h_right 0 le_rfl, sub_zero, sub_zero, hc_eq]
        field_simp [hξ_lt.ne]
      simpa only [Real.dist_eq, sub_zero, hslope_eq] using
        show dist (g' c) 0 < ε from hc_ε
    have h_r : HasDerivWithinAt g 0 (Ici 0) 0 :=
      (hasDerivWithinAt_const 0 (Ici 0) 0).congr (fun ξ hξ ↦ h_right ξ hξ) (h_right 0 le_rfl)
    exact hasDerivWithinAt_univ.mp (Iic_union_Ici (a := (0 : ℝ)) ▸ h_l.union h_r)
  have hd_eq : ∀ ξ : ℝ, HasDerivAt g (d ξ) ξ := fun ξ ↦ by
    rcases lt_trichotomy ξ 0 with h | rfl | h
    · exact (h_left_der ξ h).congr_deriv (hd_lt h).symm
    · exact h_zero_der.congr_deriv (hd_ge le_rfl).symm
    · exact ((hasDerivAt_const ξ (0 : ℝ)).congr_of_eventuallyEq
        (eventually_of_mem (Ioi_mem_nhds h) fun ζ hζ ↦ h_right ζ hζ.le)).congr_deriv
        (hd_ge h.le).symm
  have hd_cont : Continuous d := continuous_iff_continuousAt.mpr fun ξ ↦ by
    rcases lt_trichotomy ξ 0 with h | rfl | h
    · exact (h_der_cont.continuousAt (isOpen_Iio.mem_nhds h)).congr
        (eventually_of_mem (Iio_mem_nhds h) fun _ hy ↦ (hd_lt hy).symm)
    · refine continuousAt_iff_continuous_left'_right'.mpr ⟨?_, ?_⟩
      · exact h_der_tend.congr' (eventually_nhdsWithin_of_forall fun _ hy ↦ (hd_lt hy).symm)
          |>.trans (by rw [hd_ge le_rfl])
      · exact (tendsto_const_nhds : Tendsto (fun _ : ℝ ↦ (0 : ℝ)) (𝓝[>] 0) (𝓝 0)).congr'
          (eventually_nhdsWithin_of_forall fun _ (hy : _ ∈ Ioi (0 : ℝ)) ↦ (hd_ge hy.le).symm)
          |>.trans (by rw [hd_ge le_rfl])
    · exact continuousAt_const.congr (eventually_of_mem (Ioi_mem_nhds h) fun _ hy ↦
        (hd_ge hy.le).symm)
  exact contDiff_one_iff_deriv.mpr
    ⟨fun ξ ↦ (hd_eq ξ).differentiableAt, hd_cont.congr fun ξ ↦ (hd_eq ξ).deriv.symm⟩

/-- Realization of `IsReducedTW`: whenever `orbitExitS = sMinusInf` and `limitMMap (sMinusInf) = 0`,
the connecting orbit `(connectingM, connectingS)` is a genuine reduced travelling wave satisfying
`(2.11)`--`(2.12)` and `D(M) M' ∈ C(ℝ)`, `S ∈ C^1(ℝ)`. -/
theorem connectingOrbit_isReducedTW_of_exitS_eq {D f : ℝ → ℝ} {a b κ lam γ v : ℝ}
    (hD : DiffusionAssump D a b) (hf : SourceAssump f κ lam) (hreg : ParameterRegime f lam γ)
    (hv : 0 < v) (hex : orbitExitS D f lam γ v = sMinusInf f lam)
    (h0 : limitMMap D f lam γ v (sMinusInf f lam) = 0) :
    IsReducedTW D f lam γ v (sMinusInf f lam)
      (connectingM D f lam γ v) (connectingS D f lam γ v) := by
  have hγ := (parameterRegime_iff.mp hreg).2.2.1
  have hbot : connectingXiBot D f lam γ v = ⊥ := connectingXiBot_eq_bot hex h0
  have h_mem_all : ∀ ξ : ℝ, connectingM D f lam γ v ξ ∈ Ico (0 : ℝ) 1 ∧
      connectingS D f lam γ v ξ ∈ Icc (sMinusInf f lam) 1 := fun ξ ↦
    mem_phaseRect_iff.mp (connectingOrbit_mem_phaseRect hD hf hreg hv (hbot ▸ bot_le))
  have h_neg_spec : ∀ ξ < 0, connectingM D f lam γ v ξ ∈ Ioo (0 : ℝ) 1 ∧
      connectingS D f lam γ v ξ ∈ Ioo (sMinusInf f lam) 1 ∧
      HasDerivAt (connectingM D f lam γ v)
        ((v / (γ * D (connectingM D f lam γ v ξ))) *
          ((1 - connectingS D f lam γ v ξ - lam * cumulRecip f (connectingS D f lam γ v ξ)) -
            γ * connectingM D f lam γ v ξ)) ξ := fun ξ hξ ↦ by
    have hS := (connectingS_mem_Ioo_and_zeta hD hf hreg hv (hbot ▸ WithBot.bot_lt_coe ξ) hξ).1
    have hM_pos : 0 < connectingM D f lam γ v ξ := by
      rw [connectingM_apply]; exact limitMMap_pos_of_orbitExitS_lt hD hf hreg hv hS
    have hM_lt1 : connectingM D f lam γ v ξ < 1 := by
      rw [connectingM_apply]; exact limitMMap_mem_Ico.2
    exact ⟨⟨hM_pos, hM_lt1⟩, ⟨hex ▸ hS.1, hS.2⟩,
      (connectingOrbit_hasDerivAt hD hf hreg hv (hbot ▸ WithBot.bot_lt_coe ξ) hξ).2⟩
  have hS_lim_bot := connectingS_tendsto_atBot_of_exitS_eq hD hf hreg hv hex h0
  have hM_lim_bot : Tendsto (connectingM D f lam γ v) atBot (𝓝 0) := by
    rw [connectingM_def]
    exact (h0 ▸ ((limitMMap_continuousOn hD hf hreg hv (sMinusInf f lam)
      ⟨le_rfl, hf.sMinusInf_mem_Ioo_one.2.le⟩).tendsto)).comp
      (tendsto_nhdsWithin_iff.mpr ⟨hS_lim_bot, Eventually.of_forall fun ξ ↦ (h_mem_all ξ).2⟩)
  have hS_lim_zero := connectingS_tendsto_nhdsLT_zero hD hf hreg hv
  have hM_lim_zero := connectingM_tendsto_nhdsLT_zero hD hf hreg hv
  have hM_cont : Continuous (connectingM D f lam γ v) := by
    refine continuous_iff_continuousAt.mpr fun ξ ↦ ?_
    rcases lt_trichotomy ξ 0 with h | rfl | h
    · exact (h_neg_spec ξ h).2.2.continuousAt
    · refine continuousAt_iff_continuous_left'_right'.mpr ⟨?_, ?_⟩
      · rw [ContinuousWithinAt, connectingM_of_nonneg hD hf hreg hv le_rfl]
        exact hM_lim_zero
      · rw [ContinuousWithinAt, connectingM_of_nonneg hD hf hreg hv le_rfl]
        exact (tendsto_const_nhds : Tendsto (fun _ : ℝ ↦ (0 : ℝ)) (𝓝[>] 0) (𝓝 0)).congr'
          (eventually_nhdsWithin_of_forall fun _ (hy : _ ∈ Ioi (0 : ℝ)) ↦
            (connectingM_of_nonneg hD hf hreg hv hy.le).symm)
    · exact continuousAt_const.congr (eventually_of_mem (Ioi_mem_nhds h) fun _ hy ↦
        (connectingM_of_nonneg hD hf hreg hv hy.le).symm)
  have hS_cont : Continuous (connectingS D f lam γ v) := by
    refine continuous_iff_continuousAt.mpr fun ξ ↦ ?_
    rcases lt_trichotomy ξ 0 with h | rfl | h
    · exact (connectingOrbit_hasDerivAt hD hf hreg hv
        (hbot ▸ WithBot.bot_lt_coe ξ) h).1.continuousAt
    · refine continuousAt_iff_continuous_left'_right'.mpr ⟨?_, ?_⟩
      · rw [ContinuousWithinAt, connectingS_of_nonneg D f lam γ v le_rfl]
        exact hS_lim_zero.mono_right nhdsWithin_le_nhds
      · rw [ContinuousWithinAt, connectingS_of_nonneg D f lam γ v le_rfl]
        exact tendsto_const_nhds.congr'
          (eventually_nhdsWithin_of_forall fun _ (hy : _ ∈ Ioi (0 : ℝ)) ↦
            (connectingS_of_nonneg D f lam γ v hy.le).symm)
    · exact continuousAt_const.congr (eventually_of_mem (Ioi_mem_nhds h) fun _ hy ↦
        (connectingS_of_nonneg D f lam γ v hy.le).symm)
  have hψ_c1 : ContDiff ℝ 1 (fun ξ ↦ kirchhoff D (connectingM D f lam γ v ξ)) := by
    let q : ℝ → ℝ := fun ξ ↦ v * (ell f lam γ (connectingS D f lam γ v ξ) -
      connectingM D f lam γ v ξ)
    refine contDiff_glue_zero (g := fun ξ ↦ kirchhoff D (connectingM D f lam γ v ξ)) (g' := q)
      (fun ξ hξ ↦ by rw [connectingM_of_nonneg hD hf hreg hv hξ, kirchhoff_zero])
      (hD.continuousOn_kirchhoff.comp hM_cont.continuousOn fun ξ _ ↦ (h_mem_all ξ).1)
      (fun ξ hξ ↦ by
        have hM := h_neg_spec ξ hξ
        have hc := (hD.hasDerivAt_kirchhoff hM.1).comp ξ hM.2.2
        refine hc.congr_deriv ?_
        have hD_ne := (hD.pos _ hM.1).ne'
        dsimp only [q]; rw [ell_apply]; field_simp [hγ.ne', hD_ne])
      (continuousOn_const.mul ((((hf.base.continuousOn_ell lam γ).comp hS_cont.continuousOn
        fun ξ hξ ↦ ⟨hf.sMinusInf_mem_Ioo.1.trans (h_neg_spec ξ hξ).2.1.1,
          (h_neg_spec ξ hξ).2.1.2.le⟩)).sub hM_cont.continuousOn)) ?_
    have hell1 : Tendsto (fun ξ ↦ ell f lam γ (connectingS D f lam γ v ξ)) (𝓝[<] 0) (𝓝 0) := by
      have h1 := (hf.base.continuousOn_ell lam γ 1 ⟨zero_lt_one, le_rfl⟩).tendsto
      rw [ell_one] at h1
      exact h1.comp (tendsto_nhdsWithin_iff.mpr ⟨hS_lim_zero.mono_right nhdsWithin_le_nhds,
        (hS_lim_zero.eventually (Ioo_mem_nhdsLT zero_lt_one)).mono fun _ h ↦ ⟨h.1, h.2.le⟩⟩)
    simpa only [q, sub_zero, mul_zero] using tendsto_const_nhds.mul (hell1.sub hM_lim_zero)
  have hS_c1 : ContDiff ℝ 1 (connectingS D f lam γ v) := by
    let gS : ℝ → ℝ := fun ξ ↦ connectingS D f lam γ v ξ - 1
    let gS' : ℝ → ℝ := fun ξ ↦ (γ / v) * f (connectingS D f lam γ v ξ) *
      connectingM D f lam γ v ξ
    have hgS_c1 : ContDiff ℝ 1 gS := by
      refine contDiff_glue_zero (g := gS) (g' := gS')
        (fun ξ hξ ↦ by dsimp [gS]; rw [connectingS_of_nonneg D f lam γ v hξ, sub_self])
        (hS_cont.continuousOn.sub continuousOn_const)
        (fun ξ hξ ↦ ((connectingOrbit_hasDerivAt hD hf hreg hv
          (hbot ▸ WithBot.bot_lt_coe ξ) hξ).1.sub_const 1))
        ((continuousOn_const.mul (hf.base.continuousOn.comp hS_cont.continuousOn fun ξ _ ↦
          ⟨(hf.sMinusInf_mem_Ioo.1.trans_le (h_mem_all ξ).2.1).le, (h_mem_all ξ).2.2⟩)).mul
          hM_cont.continuousOn) ?_
      have hf1 : Tendsto (fun ξ ↦ f (connectingS D f lam γ v ξ)) (𝓝[<] 0) (𝓝 (f 1)) :=
        ((hf.base.continuousOn 1 ⟨zero_le_one, le_rfl⟩).tendsto).comp
          (tendsto_nhdsWithin_iff.mpr ⟨hS_lim_zero.mono_right nhdsWithin_le_nhds,
            (hS_lim_zero.eventually (Ioo_mem_nhdsLT zero_lt_one)).mono fun _ h ↦
              ⟨h.1.le, h.2.le⟩⟩)
      simpa only [gS', mul_zero] using (tendsto_const_nhds.mul hf1).mul hM_lim_zero
    simpa only [gS, sub_add_cancel] using hgS_c1.add (contDiff_const (c := (1 : ℝ)))
  have hS_ode : ∀ ξ : ℝ, v * deriv (connectingS D f lam γ v) ξ =
      γ * f (connectingS D f lam γ v ξ) * connectingM D f lam γ v ξ := fun ξ ↦ by
    rcases lt_or_ge ξ 0 with hξ | hξ
    · rw [(connectingOrbit_hasDerivAt hD hf hreg hv (hbot ▸ WithBot.bot_lt_coe ξ) hξ).1.deriv]
      field_simp [hv.ne']
    · have hc_zero : deriv (connectingS D f lam γ v) ξ = 0 := by
        rcases eq_or_lt_of_le hξ with rfl | hgt
        · refine tendsto_nhds_unique ((hS_c1.continuous_deriv le_rfl).continuousAt.tendsto.mono_left
            (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)) (tendsto_const_nhds.congr' ?_)
          filter_upwards [self_mem_nhdsWithin] with ζ (hζ : 0 < ζ)
          exact ((hasDerivAt_const ζ (1 : ℝ)).congr_of_eventuallyEq (Eventually.mono
            (Ioi_mem_nhds hζ) fun w hw ↦ connectingS_of_nonneg D f lam γ v hw.le)).deriv.symm
        · exact ((hasDerivAt_const ξ (1 : ℝ)).congr_of_eventuallyEq (Eventually.mono
            (Ioi_mem_nhds hgt) fun w hw ↦ connectingS_of_nonneg D f lam γ v hw.le)).deriv
      rw [hc_zero, connectingM_of_nonneg hD hf hreg hv hξ, mul_zero, mul_zero]
  exact Eq.mpr (isReducedTW_def D f lam γ v (sMinusInf f lam) _ _)
    ⟨hv, h_mem_all, hM_cont, hψ_c1, hS_c1, h_neg_spec, hS_ode, hM_lim_bot, hS_lim_bot,
      fun ξ hξ ↦ ⟨connectingM_of_nonneg hD hf hreg hv hξ, connectingS_of_nonneg D f lam γ v hξ⟩⟩

end FrontAsymptotics

/-! ## 2. Uniqueness of the Finite-Arrival Connecting Orbit -/

section Uniqueness

/-- Core uniqueness theorem: any orbit `(Mtilde, Stilde)` solving `(2.11)`
in the interior of `phaseRect` on `(ξ_lo, ξ̃)` (`ξ̃ ∈ ℝ`) and approaching `(0, 1)` as `ξ ↗ ξ̃`
coincides identically with the shifted connecting orbit
`(connectingM (· - ξ̃), connectingS (· - ξ̃))` on `(ξ_lo, ξ̃)`. -/
theorem pros_unique_shift {D f : ℝ → ℝ} {a b κ lam γ v : ℝ}
    (hD : DiffusionAssump D a b) (hf : SourceAssump f κ lam) (hreg : ParameterRegime f lam γ)
    (hv : 0 < v) {ξ_lo : WithBot ℝ} {ξtilde : ℝ} {Mtilde Stilde : ℝ → ℝ}
    (hode : ∀ ξ : ℝ, ξ_lo < (ξ : WithBot ℝ) → ξ < ξtilde →
      Mtilde ξ ∈ Ioo 0 1 ∧ Stilde ξ ∈ Ioo (sMinusInf f lam) 1 ∧
      HasDerivAt Stilde ((γ / v) * f (Stilde ξ) * Mtilde ξ) ξ ∧
      HasDerivAt Mtilde ((v / (γ * D (Mtilde ξ))) *
        ((1 - Stilde ξ - lam * cumulRecip f (Stilde ξ)) - γ * Mtilde ξ)) ξ)
    (hM_lim : Tendsto Mtilde (𝓝[<] ξtilde) (𝓝 0))
    (hS_lim : Tendsto Stilde (𝓝[<] ξtilde) (𝓝 1)) :
    ∀ ξ : ℝ, ξ_lo < (ξ : WithBot ℝ) → ξ < ξtilde →
      connectingXiBot D f lam γ v < ((ξ - ξtilde : ℝ) : WithBot ℝ) ∧
        Mtilde ξ = connectingM D f lam γ v (ξ - ξtilde) ∧
        Stilde ξ = connectingS D f lam γ v (ξ - ξtilde) := by
  classical
  have hγ := (parameterRegime_iff.mp hreg).2.2.1
  intro ξ₀ hξ₀_lo hξ₀_hi
  have hS₀_oo : Stilde ξ₀ ∈ Ioo (sMinusInf f lam) 1 := (hode ξ₀ hξ₀_lo hξ₀_hi).2.1
  have hM₀_oo : Mtilde ξ₀ ∈ Ioo 0 1 := (hode ξ₀ hξ₀_lo hξ₀_hi).1
  let s₀ := Stilde ξ₀
  have hS_cont_Ico : ContinuousOn Stilde (Ico ξ₀ ξtilde) := fun ξ hξ ↦
    (hode ξ (hξ₀_lo.trans_le (WithBot.coe_le_coe.mpr hξ.1)) hξ.2).2.2.1.continuousAt
      |>.continuousWithinAt
  have hM_cont_Ico : ContinuousOn Mtilde (Ico ξ₀ ξtilde) := fun ξ hξ ↦
    (hode ξ (hξ₀_lo.trans_le (WithBot.coe_le_coe.mpr hξ.1)) hξ.2).2.2.2.continuousAt
      |>.continuousWithinAt
  have hS_strict : StrictMonoOn Stilde (Ico ξ₀ ξtilde) := by
    refine strictMonoOn_of_deriv_pos (convex_Ico ξ₀ ξtilde) hS_cont_Ico fun ξ hξ ↦ ?_
    rw [interior_Ico] at hξ
    have hsp := hode ξ (hξ₀_lo.trans (WithBot.coe_lt_coe.mpr hξ.1)) hξ.2
    rw [hsp.2.2.1.deriv]
    exact mul_pos (mul_pos (div_pos hγ hv) (hf.base.pos _
      ⟨hf.sMinusInf_mem_Ioo.1.trans hsp.2.1.1, hsp.2.1.2.le⟩)) hsp.1.1
  have h_cov : ∀ r ∈ Ico s₀ 1, ∃ ξ ∈ Ico ξ₀ ξtilde, Stilde ξ = r := fun r hr ↦ by
    obtain ⟨ξ_hi, hξ_hi_gt, hξ_hi⟩ :=
      ((hS_lim.eventually (Ioi_mem_nhds hr.2)).and (Ioo_mem_nhdsLT hξ₀_hi)).exists
    obtain ⟨ξ, hξ_cc, hSr⟩ := intermediate_value_Icc (hξ_hi.1.le)
      (hS_cont_Ico.mono fun t ht ↦ ⟨ht.1, ht.2.trans_lt hξ_hi.2⟩) ⟨hr.1, hξ_hi_gt.le⟩
    exact ⟨ξ, ⟨hξ_cc.1, hξ_cc.2.trans_lt hξ_hi.2⟩, hSr⟩
  let ξInv : ℝ → ℝ :=
    fun r ↦ if h : ∃ ξ ∈ Ico ξ₀ ξtilde, Stilde ξ = r then Classical.choose h else ξ₀
  have hξInv_mem : ∀ r ∈ Ico s₀ 1, ξInv r ∈ Ico ξ₀ ξtilde ∧ Stilde (ξInv r) = r := fun r hr ↦ by
    have hex := h_cov r hr
    simpa only [ξInv, hex, ↓reduceDIte] using Classical.choose_spec hex
  have hξInv_strict : StrictMonoOn ξInv (Ico s₀ 1) := fun r₁ hr₁ r₂ hr₂ hlt ↦ by
    by_contra hle; push Not at hle
    exact hlt.not_ge ((hξInv_mem r₂ hr₂).2 ▸ (hξInv_mem r₁ hr₁).2 ▸
      hS_strict.monotoneOn (hξInv_mem r₂ hr₂).1 (hξInv_mem r₁ hr₁).1 hle)
  have hξInv_cont : ContinuousOn ξInv (Ico s₀ 1) := fun r hr ↦ by
    obtain ⟨ξ_hi, hξ_hi_gt, hξ_hi_lt⟩ : ∃ ξ_hi ∈ Ioo ξ₀ ξtilde, ξInv r < ξ_hi :=
      ⟨(ξInv r + ξtilde) / 2, ⟨by linarith [(hξInv_mem r hr).1.1, (hξInv_mem r hr).1.2],
        by linarith [(hξInv_mem r hr).1.2]⟩, by linarith [(hξInv_mem r hr).1.2]⟩
    let s_hi := Stilde ξ_hi
    have hs_hi_gt : r < s_hi := by
      rw [← (hξInv_mem r hr).2]
      exact hS_strict (hξInv_mem r hr).1 ⟨hξ_hi_gt.1.le, hξ_hi_gt.2⟩ hξ_hi_lt
    have hs_hi_lt1 : s_hi < 1 := (hode ξ_hi (hξ₀_lo.trans (WithBot.coe_lt_coe.mpr hξ_hi_gt.1))
      hξ_hi_gt.2).2.1.2
    have h_iv_sub : ContinuousOn ξInv (Icc s₀ s_hi) := ODE.strictMono_inv_continuousOn hS_strict
      (fun u hu ↦ (hξInv_mem u ⟨hu.1, hu.2.trans_lt hs_hi_lt1⟩).1)
      (fun u hu ↦ (hξInv_mem u ⟨hu.1, hu.2.trans_lt hs_hi_lt1⟩).2)
      (convex_Ico ξ₀ ξtilde)
    exact (h_iv_sub r ⟨hr.1, hs_hi_gt.le⟩).mono_of_mem_nhdsWithin
      (Filter.mem_of_superset (inter_mem_nhdsWithin (Ico s₀ 1) (Iio_mem_nhds hs_hi_gt))
        fun u hu ↦ ⟨hu.1.1, hu.2.le⟩)
  have hξInv_lim : Tendsto ξInv (𝓝[<] 1) (𝓝[<] ξtilde) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨tendsto_order.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩, ?_⟩
    · let ξ_a := max ξ₀ ((a + ξtilde) / 2)
      have hξ_a_oo : ξ_a ∈ Ico ξ₀ ξtilde := ⟨le_max_left _ _, max_lt hξ₀_hi (by linarith)⟩
      have ha_lt_ξa : a < ξ_a := lt_max_of_lt_right (by linarith)
      have hsa_oo := (hode ξ_a (hξ₀_lo.trans_le (WithBot.coe_le_coe.mpr hξ_a_oo.1))
        hξ_a_oo.2).2.1
      filter_upwards [Ioo_mem_nhdsLT hsa_oo.2] with r hr
      have hsa_mem : Stilde ξ_a ∈ Ico s₀ 1 :=
        ⟨hS_strict.monotoneOn ⟨le_rfl, hξ₀_hi⟩ hξ_a_oo hξ_a_oo.1, hsa_oo.2⟩
      have h_eq : ξInv (Stilde ξ_a) = ξ_a := hS_strict.injOn
        (hξInv_mem (Stilde ξ_a) hsa_mem).1 hξ_a_oo (hξInv_mem _ hsa_mem).2
      have h_lt := hξInv_strict hsa_mem
        ⟨hsa_mem.1.trans hr.1.le, hr.2⟩ hr.1
      exact ha_lt_ξa.trans (h_eq ▸ h_lt)
    · filter_upwards [Ioo_mem_nhdsLT hS₀_oo.2] with r hr
      exact (hξInv_mem r ⟨hr.1.le, hr.2⟩).1.2.trans hb
    · filter_upwards [Ioo_mem_nhdsLT hS₀_oo.2] with r hr
      exact (hξInv_mem r ⟨hr.1.le, hr.2⟩).1.2
  have hξInv_der : ∀ r ∈ Ioo s₀ 1,
      HasDerivAt ξInv ((γ / v * f r * Mtilde (ξInv r))⁻¹) r := fun r hr ↦ by
    have hr_co : r ∈ Ico s₀ 1 := Ioo_subset_Ico_self hr
    have hξ_mem := hξInv_mem r hr_co
    have hξ_gt : ξ₀ < ξInv r := lt_of_le_of_ne hξ_mem.1.1 fun h ↦
      hr.1.ne (by rw [← hξ_mem.2, ← h])
    have hsp := hode (ξInv r) (hξ₀_lo.trans (WithBot.coe_lt_coe.mpr hξ_gt)) hξ_mem.1.2
    have hf_pos := hf.base.pos r ⟨hf.sMinusInf_mem_Ioo.1.trans (hS₀_oo.1.trans hr.1), hr.2.le⟩
    have hder_S : HasDerivAt Stilde ((γ / v) * f r * Mtilde (ξInv r)) (ξInv r) := by
      simpa only [hξ_mem.2] using hsp.2.2.1
    exact HasDerivAt.of_local_left_inverse
      ((hξInv_cont r hr_co).continuousAt (Ico_mem_nhds hr.1 hr.2)) hder_S
      (mul_pos (mul_pos (div_pos hγ hv) hf_pos) hsp.1.1).ne'
      (Filter.eventually_of_mem (Ioo_mem_nhds hr.1 hr.2) fun u hu ↦
        (hξInv_mem u (Ioo_subset_Ico_self hu)).2)
  let M_sub : ℝ → ℝ := fun r ↦ if r = 1 then 0 else Mtilde (ξInv r)
  have hM_sub_cont : ContinuousOn M_sub (Icc s₀ 1) := fun r hr ↦ by
    rcases eq_or_lt_of_le hr.2 with rfl | hr_lt
    · have hc_iic : ContinuousWithinAt M_sub (Iic 1) 1 := by
        have hm1 : M_sub 1 = 0 := by simp [M_sub]
        rw [← insert_Iio, continuousWithinAt_insert_self, ContinuousWithinAt, hm1]
        exact (hM_lim.comp hξInv_lim).congr'
          (eventually_nhdsWithin_of_forall fun u (hu : u < 1) ↦ by simp [M_sub, hu.ne])
      exact hc_iic.mono fun _ hx ↦ hx.2
    · have hc := (hM_cont_Ico.comp hξInv_cont fun u hu ↦ (hξInv_mem u hu).1) r ⟨hr.1, hr_lt⟩
      refine (hc.congr_of_eventuallyEq ?_ (by simp [M_sub, hr_lt.ne])).mono_of_mem_nhdsWithin
        (Filter.mem_of_superset (inter_mem_nhdsWithin (Icc s₀ 1) (Iio_mem_nhds hr_lt))
          fun u (hu : u ∈ Icc s₀ 1 ∩ Iio 1) ↦ ⟨hu.1.1, hu.2⟩)
      exact eventually_nhdsWithin_of_forall fun u hu ↦ by simp [M_sub, hu.2.ne]
  have hM_sub_mem : ∀ r ∈ Icc s₀ 1, M_sub r ∈ Ico (0 : ℝ) 1 := fun r hr ↦ by
    rcases eq_or_lt_of_le hr.2 with rfl | hr_lt
    · simp [M_sub]
    · simp only [M_sub, hr_lt.ne, ↓reduceIte]
      have hξ_m := hξInv_mem r ⟨hr.1, hr_lt⟩
      exact Ioo_subset_Ico_self (hode _ (hξ₀_lo.trans_le (WithBot.coe_le_coe.mpr hξ_m.1.1))
        hξ_m.1.2).1
  have hM_sub_pos : ∀ r ∈ Ioo s₀ 1, 0 < M_sub r := fun r hr ↦ by
    simp only [M_sub, hr.2.ne, ↓reduceIte]
    have hξ_m := hξInv_mem r (Ioo_subset_Ico_self hr)
    exact (hode _ (hξ₀_lo.trans_le (WithBot.coe_le_coe.mpr hξ_m.1.1)) hξ_m.1.2).1.1
  have hM_sub_one : M_sub 1 = 0 := by simp [M_sub]
  have hM_sub_ode : ∀ r ∈ Ioo s₀ 1, HasDerivAt (fun s ↦ phiFunc D (M_sub s))
      ((v ^ 2 / (γ * f r)) * (ell f lam γ r - M_sub r)) r := fun r hr ↦ by
    have hr_co := Ioo_subset_Ico_self hr
    have hξ_m := hξInv_mem r hr_co
    have hsp := hode _ (hξ₀_lo.trans_le (WithBot.coe_le_coe.mpr hξ_m.1.1)) hξ_m.1.2
    have hM_comp : HasDerivAt (fun s ↦ Mtilde (ξInv s))
        (((v / (γ * D (Mtilde (ξInv r)))) *
          ((1 - r - lam * cumulRecip f r) - γ * Mtilde (ξInv r))) *
          ((γ / v * f r * Mtilde (ξInv r))⁻¹)) r := by
      have h1 := hsp.2.2.2
      rw [hξ_m.2] at h1
      exact h1.comp r (hξInv_der r hr)
    have hΦ_comp := (hD.hasDerivAt_phiFunc hsp.1).comp r hM_comp
    have h_ev : (fun s ↦ phiFunc D (Mtilde (ξInv s))) =ᶠ[𝓝 r] fun s ↦ phiFunc D (M_sub s) :=
      Filter.eventually_of_mem (Ioo_mem_nhds hr.1 hr.2) fun u hu ↦ by
        simp only [M_sub, hu.2.ne, ↓reduceIte]
    refine (hΦ_comp.congr_of_eventuallyEq h_ev.symm).congr_deriv ?_
    simp only [M_sub, hr.2.ne, ↓reduceIte]
    have hf_pos := hf.base.pos r ⟨hf.sMinusInf_mem_Ioo.1.trans (hS₀_oo.1.trans hr.1), hr.2.le⟩
    have hD_pos := hD.pos _ hsp.1
    rw [ell_apply]
    field_simp [hv.ne', hγ.ne', hf_pos.ne', hsp.1.1.ne', hD_pos.ne']
  let φ : ℝ → ℝ := fun ρ ↦ (f ρ * M_sub ρ)⁻¹
  have hφ_int : IntegrableOn φ (Ioo s₀ 1) := by
    have hφ_cont : ∀ r ∈ Ico s₀ 1, ContinuousOn φ (Icc s₀ r) := fun r hr ↦ ContinuousOn.inv₀
      ((hf.base.continuousOn.mono fun ρ (hρ : ρ ∈ Icc s₀ r) ↦
        ⟨(hf.sMinusInf_mem_Ioo.1.trans (hS₀_oo.1.trans_le hρ.1)).le,
          (hρ.2.trans_lt hr.2).le⟩).mul (hM_sub_cont.mono (Icc_subset_Icc_right hr.2.le)))
      fun ρ hρ ↦ by
        have hm_pos : 0 < M_sub ρ := by
          rcases eq_or_lt_of_le hρ.1 with rfl | hgt
          · have h_eq_ξ : ξInv s₀ = ξ₀ :=
              hS_strict.injOn (hξInv_mem s₀ ⟨le_rfl, hS₀_oo.2⟩).1 ⟨le_rfl, hξ₀_hi⟩
                (hξInv_mem s₀ ⟨le_rfl, hS₀_oo.2⟩).2
            dsimp only [M_sub]
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h hS₀_oo.2.ne, h_eq_ξ]
            exact hM₀_oo.1
          · exact hM_sub_pos ρ ⟨hgt, hρ.2.trans_lt hr.2⟩
        exact (mul_pos (hf.base.pos ρ ⟨hf.sMinusInf_mem_Ioo.1.trans (hS₀_oo.1.trans_le hρ.1),
          (hρ.2.trans_lt hr.2).le⟩) hm_pos).ne'
    have hφ_int_loc : ∀ r ∈ Ico s₀ 1, IntegrableOn φ (Ioc s₀ r) := fun r hr ↦
      (hφ_cont r hr).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hbound : ∀ r ∈ Ico s₀ 1, ∫ ρ in Ioc s₀ r, ‖φ ρ‖ ≤ (γ / v) * (ξtilde - ξ₀) := fun r hr ↦ by
      have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr.1
        (hξInv_cont.mono (fun _ hρ ↦ ⟨hρ.1, hρ.2.trans_lt hr.2⟩))
        (fun ρ hρ ↦ ((hξInv_der ρ ⟨hρ.1, hρ.2.trans hr.2⟩).congr_deriv (by
          simp only [M_sub, (hρ.2.trans hr.2).ne, ↓reduceIte, φ]
          field_simp [hv.ne', hγ.ne'])))
        (((uIcc_of_le hr.1).symm ▸ (hφ_cont r hr).const_mul (v / γ)).intervalIntegrable)
      rw [intervalIntegral.integral_const_mul] at hFTC
      have h_eq_ξ : ξInv s₀ = ξ₀ :=
        hS_strict.injOn (hξInv_mem s₀ ⟨le_rfl, hS₀_oo.2⟩).1 ⟨le_rfl, hξ₀_hi⟩
          (hξInv_mem s₀ ⟨le_rfl, hS₀_oo.2⟩).2
      rw [h_eq_ξ] at hFTC
      have hξr_lt : ξInv r < ξtilde := (hξInv_mem r hr).1.2
      have h_int_le : ∫ ρ in s₀..r, φ ρ ≤ (γ / v) * (ξtilde - ξ₀) := by
        have h1 : (v / γ) * ∫ ρ in s₀..r, φ ρ ≤ ξtilde - ξ₀ := by linarith
        calc ∫ ρ in s₀..r, φ ρ = (γ / v) * ((v / γ) * ∫ ρ in s₀..r, φ ρ) := by
              field_simp [hv.ne', hγ.ne']
          _ ≤ (γ / v) * (ξtilde - ξ₀) := mul_le_mul_of_nonneg_left h1 (div_pos hγ hv).le
      have heq_norm : ∫ ρ in Ioc s₀ r, ‖φ ρ‖ = ∫ ρ in s₀..r, φ ρ := by
        rw [intervalIntegral.integral_of_le hr.1]
        refine setIntegral_congr_fun measurableSet_Ioc fun ρ hρ ↦ ?_
        have hρ_oo : ρ ∈ Ioo s₀ 1 := ⟨hρ.1, hρ.2.trans_lt hr.2⟩
        rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (mul_nonneg
          (hf.base.pos ρ ⟨hf.sMinusInf_mem_Ioo.1.trans (hS₀_oo.1.trans hρ.1),
            hρ_oo.2.le⟩).le (hM_sub_pos ρ hρ_oo).le))]
      exact heq_norm ▸ h_int_le
    let rSeq : ℕ → ℝ := fun n ↦ 1 - (1 - s₀) / ((n : ℝ) + 2)
    have hr_mem (n : ℕ) : rSeq n ∈ Ico s₀ 1 := by
      have hn : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [show (0 : ℝ) ≤ n by positivity]
      have hle : (1 - s₀) / ((n : ℝ) + 2) ≤ (1 - s₀) / 2 :=
        div_le_div_of_nonneg_left (sub_nonneg.mpr hS₀_oo.2.le) zero_lt_two hn
      exact ⟨by dsimp [rSeq]; linarith [hS₀_oo.2], sub_lt_self 1 (div_pos (sub_pos.mpr hS₀_oo.2)
        (by linarith))⟩
    have hr_lim : Tendsto rSeq atTop (𝓝 1) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_const_nhds (x := 1 - s₀)).div_atTop
          (tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop))
    exact (integrableOn_Ioc_of_intervalIntegral_norm_bounded_right (I := (γ / v) * (ξtilde - ξ₀))
      (fun n ↦ hφ_int_loc (rSeq n) (hr_mem n)) hr_lim
      (Eventually.of_forall fun n ↦ hbound (rSeq n) (hr_mem n))).mono_set Ioo_subset_Ioc_self
  have hM_eq := limitMMap_eq_of_sub_ode_integrable hD hf hreg hv ⟨hS₀_oo.1.le, hS₀_oo.2⟩
    hM_sub_cont hM_sub_mem hM_sub_pos hM_sub_one hM_sub_ode hφ_int
  have h_eq_ξ₀ : ξInv s₀ = ξ₀ :=
    hS_strict.injOn (hξInv_mem s₀ ⟨le_rfl, hS₀_oo.2⟩).1 ⟨le_rfl, hξ₀_hi⟩
      (hξInv_mem s₀ ⟨le_rfl, hS₀_oo.2⟩).2
  have hm_eq₀ : limitMMap D f lam γ v s₀ = Mtilde ξ₀ := by
    rw [← hM_eq ⟨le_rfl, hS₀_oo.2.le⟩]
    dsimp only [M_sub]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hS₀_oo.2.ne, h_eq_ξ₀]
  have hs₀_oo_exit : s₀ ∈ Ioo (orbitExitS D f lam γ v) 1 :=
    (mem_Ioo_orbitExitS_iff hD hf hreg hv).mpr ⟨hS₀_oo, hm_eq₀ ▸ hM₀_oo.1⟩
  have hzeta_eq : zetaMap D f lam γ v s₀ = ξ₀ - ξtilde := by
    have hev : (fun r ↦ zetaMap D f lam γ v r - zetaMap D f lam γ v s₀) =ᶠ[𝓝[<] 1]
        fun r ↦ ξInv r - ξ₀ := by
      filter_upwards [Ioo_mem_nhdsLT hS₀_oo.2] with r hr
      have hr_oo : r ∈ Ioo (sMinusInf f lam) 1 := ⟨hS₀_oo.1.trans hr.1, hr.2⟩
      rw [zetaMap_sub_eq hD hf hreg hv hS₀_oo hr_oo hr.1.le (hm_eq₀ ▸ hM₀_oo.1)]
      have h_int_eq : ∫ ρ in s₀..r, (f ρ * limitMMap D f lam γ v ρ)⁻¹ =
          ∫ ρ in s₀..r, φ ρ := intervalIntegral.integral_congr fun ρ hρ ↦ by
        have hρ_cc : ρ ∈ Icc s₀ 1 := by
          rw [uIcc_of_le hr.1.le] at hρ; exact ⟨hρ.1, hρ.2.trans hr.2.le⟩
        simp only [φ, hM_eq hρ_cc]
      have hφ_cont : ContinuousOn φ (Icc s₀ r) := ContinuousOn.inv₀
        ((hf.base.continuousOn.mono fun ρ (hρ : ρ ∈ Icc s₀ r) ↦
          ⟨(hf.sMinusInf_mem_Ioo.1.trans (hS₀_oo.1.trans_le hρ.1)).le,
            (hρ.2.trans_lt hr.2).le⟩).mul (hM_sub_cont.mono (Icc_subset_Icc_right hr.2.le)))
        fun ρ hρ ↦ by
          have hm_pos : 0 < M_sub ρ := by
            rcases eq_or_lt_of_le hρ.1 with rfl | hgt
            · dsimp only [M_sub]
              rw [ite_eq_right_iff.mpr fun h ↦ absurd h hS₀_oo.2.ne, h_eq_ξ₀]
              exact hM₀_oo.1
            · exact hM_sub_pos ρ ⟨hgt, hρ.2.trans_lt hr.2⟩
          exact (mul_pos (hf.base.pos ρ ⟨hf.sMinusInf_mem_Ioo.1.trans (hS₀_oo.1.trans_le hρ.1),
            (hρ.2.trans_lt hr.2).le⟩) hm_pos).ne'
      have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr.1.le
        (hξInv_cont.mono fun _ hρ ↦ ⟨hρ.1, hρ.2.trans_lt hr.2⟩)
        (fun ρ hρ ↦ (hξInv_der ρ ⟨hρ.1, hρ.2.trans hr.2⟩).congr_deriv (by
          simp only [M_sub, (hρ.2.trans hr.2).ne, ↓reduceIte, φ]
          field_simp [hv.ne', hγ.ne']))
        (((uIcc_of_le hr.1.le).symm ▸ (hφ_cont.const_mul (v / γ))).intervalIntegrable)
      rw [intervalIntegral.integral_const_mul, h_eq_ξ₀] at hFTC
      rw [h_int_eq, hFTC]
    have hL : Tendsto (fun r ↦ zetaMap D f lam γ v r - zetaMap D f lam γ v s₀)
        (𝓝[<] 1) (𝓝 (0 - zetaMap D f lam γ v s₀)) :=
      ((zetaMap_tendsto_one hD hf hreg hv).mono_left
        (nhdsWithin_mono 1 fun _ h ↦ le_of_lt h)).sub_const _
    have hR : Tendsto (fun r ↦ ξInv r - ξ₀) (𝓝[<] 1) (𝓝 (ξtilde - ξ₀)) :=
      (hξInv_lim.mono_right nhdsWithin_le_nhds).sub_const _
    linarith [tendsto_nhds_unique (hL.congr' hev) hR]
  have hbot_lt : connectingXiBot D f lam γ v < ((ξ₀ - ξtilde : ℝ) : WithBot ℝ) := by
    have hexit := orbitExitS_mem_Ico hD hf hreg hv
    by_cases hcase : orbitExitS D f lam γ v = sMinusInf f lam ∧
        limitMMap D f lam γ v (sMinusInf f lam) = 0
    · rw [connectingXiBot_eq_bot hcase.1 hcase.2]
      exact WithBot.bot_lt_coe _
    · rw [connectingXiBot_eq_coe hcase]
      refine WithBot.coe_lt_coe.mpr ?_
      have hnot : 0 < limitMMap D f lam γ v (sMinusInf f lam) ∨
          sMinusInf f lam < orbitExitS D f lam γ v := by
        by_contra hneg; push Not at hneg
        exact hcase ⟨le_antisymm hneg.2 hexit.1, le_antisymm hneg.1 limitMMap_mem_Ico.1⟩
      let sₘ := (orbitExitS D f lam γ v + s₀) / 2
      have hsₘ_gt : orbitExitS D f lam γ v < sₘ := by dsimp [sₘ]; linarith [hs₀_oo_exit.1]
      have hsₘ_lt : sₘ < s₀ := by dsimp [sₘ]; linarith [hs₀_oo_exit.1]
      have hsₘ_lt1 : sₘ < 1 := hsₘ_lt.trans hs₀_oo_exit.2
      have h_le := le_of_tendsto (zetaMap_tendsto_exitS hD hf hreg hv hnot)
        (Filter.mem_of_superset (inter_mem_nhdsWithin (Ioi (orbitExitS D f lam γ v))
          (Iio_mem_nhds hsₘ_gt)) fun r hr ↦ (zetaMap_strictMonoOn hD hf hreg hv
            ⟨hr.1, (hr.2.trans hsₘ_lt1).le⟩ ⟨hsₘ_gt, hsₘ_lt1.le⟩ hr.2).le)
      exact hzeta_eq ▸ h_le.trans_lt (zetaMap_strictMonoOn hD hf hreg hv ⟨hsₘ_gt, hsₘ_lt1.le⟩
        (Ioo_subset_Ioc_self hs₀_oo_exit) hsₘ_lt)
  have hS_eq : connectingS D f lam γ v (ξ₀ - ξtilde) = s₀ := by
    rw [← hzeta_eq, connectingS_zetaMap hD hf hreg hv hs₀_oo_exit]
  refine ⟨hbot_lt, ?_, hS_eq.symm⟩
  rw [connectingM_apply, hS_eq, hm_eq₀]

/-- Finite-arrival uniqueness: for any orbit `(Mtilde, Stilde)` solving `(2.11)` in
the interior of `phaseRect` on `(ξ_lo, T)` (`T : WithTop ℝ`) and approaching `(0, 1)` as `ξ → T`,
the arrival coordinate `T` is finite (`T < ⊤`) if and only if `T = ↑ξ̃` for some `ξ̃ : ℝ` and
`(Mtilde, Stilde)` equals the shifted connecting orbit
`(connectingM (· - ξ̃), connectingS (· - ξ̃))` on `(ξ_lo, ξ̃)`. -/
theorem pros_unique {D f : ℝ → ℝ} {a b κ lam γ v : ℝ}
    (hD : DiffusionAssump D a b) (hf : SourceAssump f κ lam) (hreg : ParameterRegime f lam γ)
    (hv : 0 < v) {ξ_lo : WithBot ℝ} {T : WithTop ℝ} {Mtilde Stilde : ℝ → ℝ}
    (hode : ∀ ξ : ℝ, ξ_lo < (ξ : WithBot ℝ) → (ξ : WithTop ℝ) < T →
      Mtilde ξ ∈ Ioo 0 1 ∧ Stilde ξ ∈ Ioo (sMinusInf f lam) 1 ∧
      HasDerivAt Stilde ((γ / v) * f (Stilde ξ) * Mtilde ξ) ξ ∧
      HasDerivAt Mtilde ((v / (γ * D (Mtilde ξ))) *
        ((1 - Stilde ξ - lam * cumulRecip f (Stilde ξ)) - γ * Mtilde ξ)) ξ)
    (hM_lim : Tendsto Mtilde (WithTop.recTopCoe atTop (fun ξtilde ↦ 𝓝[<] ξtilde) T) (𝓝 0))
    (hS_lim : Tendsto Stilde (WithTop.recTopCoe atTop (fun ξtilde ↦ 𝓝[<] ξtilde) T) (𝓝 1)) :
    T < ⊤ ↔ ∃ ξtilde : ℝ, T = (ξtilde : WithTop ℝ) ∧
      ∀ ξ : ℝ, ξ_lo < (ξ : WithBot ℝ) → ξ < ξtilde →
        connectingXiBot D f lam γ v < ((ξ - ξtilde : ℝ) : WithBot ℝ) ∧
          Mtilde ξ = connectingM D f lam γ v (ξ - ξtilde) ∧
          Stilde ξ = connectingS D f lam γ v (ξ - ξtilde) := by
  constructor
  · intro hT_lt
    obtain ⟨ξtilde, rfl⟩ := WithTop.ne_top_iff_exists.mp hT_lt.ne
    refine ⟨ξtilde, rfl, pros_unique_shift hD hf hreg hv
      (fun ξ h1 h2 ↦ hode ξ h1 (WithTop.coe_lt_coe.mpr h2)) hM_lim hS_lim⟩
  · rintro ⟨ξtilde, rfl, _⟩
    exact WithTop.coe_lt_top ξtilde

/-- Exact characterization of `IsReducedTW`: any reduced travelling-wave solution `(M, S)` equals
`(connectingM, connectingS)` and satisfies `orbitExitS = sMinusInf` and
`limitMMap (sMinusInf) = 0`. -/
theorem isReducedTW_eq_connectingOrbit {D f : ℝ → ℝ} {a b κ lam γ v : ℝ}
    {M S : ℝ → ℝ} (hD : DiffusionAssump D a b) (hf : SourceAssump f κ lam)
    (hreg : ParameterRegime f lam γ)
    (hTW : IsReducedTW D f lam γ v (sMinusInf f lam) M S) :
    orbitExitS D f lam γ v = sMinusInf f lam ∧
      limitMMap D f lam γ v (sMinusInf f lam) = 0 ∧
      EqOn M (connectingM D f lam γ v) univ ∧
      EqOn S (connectingS D f lam γ v) univ := by
  obtain ⟨hv, hMS_mem, hM_cont, _, hS_c1, h_neg, hS_ode, _, _, h_right⟩ :=
    Eq.mp (isReducedTW_def D f lam γ v (sMinusInf f lam) M S) hTW
  have hM_lim : Tendsto M (𝓝[<] 0) (𝓝 0) := by
    have hM_at0 : Tendsto M (𝓝[<] 0) (𝓝 (M 0)) :=
      (hM_cont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    rwa [(h_right 0 le_rfl).1] at hM_at0
  have hS_lim : Tendsto S (𝓝[<] 0) (𝓝 1) := by
    have hS_at0 : Tendsto S (𝓝[<] 0) (𝓝 (S 0)) :=
      (hS_c1.continuous.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    rwa [(h_right 0 le_rfl).2] at hS_at0
  have huniq : ∀ ξ < (0 : ℝ),
      connectingXiBot D f lam γ v < (ξ : WithBot ℝ) ∧
        M ξ = connectingM D f lam γ v ξ ∧ S ξ = connectingS D f lam γ v ξ := fun ξ hξ ↦ by
    simpa only [sub_zero] using pros_unique_shift hD hf hreg hv (ξ_lo := ⊥) (ξtilde := 0)
      (fun ζ _ hζ ↦ by
        obtain ⟨hM_oo, hS_oo, hM_der⟩ := h_neg ζ hζ
        have hS_der : HasDerivAt S ((γ / v) * f (S ζ) * M ζ) ζ := by
          have := hS_ode ζ
          have hd : deriv S ζ = (γ / v) * f (S ζ) * M ζ := by
            field_simp [hv.ne'] at this ⊢; linarith
          exact hd ▸ (hS_c1.differentiable_one ζ).hasDerivAt
        exact ⟨hM_oo, hS_oo, hS_der, hM_der⟩) hM_lim hS_lim ξ (WithBot.bot_lt_coe ξ) hξ
  have hbot : orbitExitS D f lam γ v = sMinusInf f lam ∧
      limitMMap D f lam γ v (sMinusInf f lam) = 0 := by
    by_contra hnot
    have hbot_eq : ∃ b₀ : ℝ, connectingXiBot D f lam γ v = (b₀ : WithBot ℝ) := by
      rw [connectingXiBot_eq_coe hnot]
      exact ⟨_, rfl⟩
    obtain ⟨b₀, hb₀⟩ := hbot_eq
    have hlt := (huniq (min b₀ (-1) - 1) (by linarith [min_le_right b₀ (-1)])).1
    rw [hb₀, WithBot.coe_lt_coe] at hlt
    linarith [min_le_left b₀ (-1)]
  refine ⟨hbot.1, hbot.2, fun ξ _ ↦ ?_, fun ξ _ ↦ ?_⟩
  · rcases lt_or_ge ξ 0 with hξ | hξ
    · exact (huniq ξ hξ).2.1
    · rw [(h_right ξ hξ).1, connectingM_of_nonneg hD hf hreg hv hξ]
  · rcases lt_or_ge ξ 0 with hξ | hξ
    · exact (huniq ξ hξ).2.2
    · rw [(h_right ξ hξ).2, connectingS_of_nonneg D f lam γ v hξ]

end Uniqueness

end Papers.arxiv_2202_07748
