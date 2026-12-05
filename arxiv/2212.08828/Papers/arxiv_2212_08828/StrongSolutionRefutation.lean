module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sheng Wang, Yi Zhou, "Global well-posedness
   for radial extremal hypersurface equation in $\left(1+3 \right)$-dimensional Minkowski
   space-time in critical Sobolev space", arXiv:2212.08828 (v1),
   https://arxiv.org/abs/2212.08828, DOI: https://doi.org/10.1007/s40818-025-00228-w. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_08828.Defs
public import Papers.arxiv_2212_08828.HardyAndEnergy
public import Papers.arxiv_2212_08828.WaveTestFunction
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import all Papers.arxiv_2212_08828.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Initial-Data Inequality for Origin-Vanishing Solutions (`arXiv:2212.08828v1`)

This module formalizes the universal nonlinear initial-data inequality for `C²` time-like
solutions vanishing along `r = 0` (`initialData_ineq_of_origin_vanishing`), which is used in
`Papers.«arxiv-2212.08828».StrongSolutionNoExistence` to refute Theorems 1.4 and 1.5 of
`arXiv:2212.08828v1` under Definition 1.1 and Definition 1.2 (`IsStrongSolution`).

## Main declarations

- `initialData_ineq_of_origin_vanishing`: universal linear-wave test inequality on `[0, T₀]` for
  `C²` time-like solutions vanishing along `r = 0`.
-/

public section

namespace Papers.arxiv_2212_08828

open MeasureTheory Set Filter Topology

/-! ### 1. Nonlinear Initial-Data Inequality -/

private lemma continuousOn_intervalIntegral_rect {a b c d : ℝ} (hcd : c ≤ d)
    {K : ℝ → ℝ → ℝ} (hK : ContinuousOn (Function.uncurry K) (Icc a b ×ˢ Icc c d)) :
    ContinuousOn (fun t ↦ ∫ r in c..d, K t r) (Icc a b) := by
  intro t₀ ht₀
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).bddAbove_image hK.norm
  refine intervalIntegral.continuousWithinAt_of_dominated_interval
    (bound := fun _ ↦ M) ?_ ?_ intervalIntegrable_const ?_
  · filter_upwards [self_mem_nhdsWithin] with t ht
    have hc : ContinuousOn (K t) (Icc c d) :=
      hK.comp (continuousOn_const.prodMk continuousOn_id) fun r hr ↦ ⟨ht, hr⟩
    rw [uIoc_of_le hcd]
    exact (hc.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  · filter_upwards [self_mem_nhdsWithin] with t ht
    filter_upwards with r hr
    rw [uIoc_of_le hcd] at hr
    exact hM ⟨(t, r), ⟨ht, Ioc_subset_Icc_self hr⟩, rfl⟩
  · filter_upwards with r hr
    rw [uIoc_of_le hcd] at hr
    have hc : ContinuousOn (fun t ↦ K t r) (Icc a b) :=
      hK.comp (continuousOn_id.prodMk continuousOn_const)
        fun t ht ↦ ⟨ht, Ioc_subset_Icc_self hr⟩
    exact hc t₀ ht₀

private lemma hasDerivAt_etaWave_scaled_t {T₀ t r : ℝ} (hT₀ : 0 < T₀) (hr : 0 < r) :
    HasDerivAt (fun s ↦ etaWave (s / T₀) (r / T₀))
      ((1 / T₀) * etaWave_t (t / T₀) (r / T₀)) t ∧
    HasDerivAt (fun s ↦ (1 / T₀) * etaWave_t (s / T₀) (r / T₀))
      ((1 / T₀ ^ 2) * etaWave_tt (t / T₀) (r / T₀)) t := by
  have hρ : 0 < r / T₀ := div_pos hr hT₀
  have hs : HasDerivAt (fun s : ℝ ↦ s / T₀) (1 / T₀) t := by
    simpa using (hasDerivAt_id' t).div_const T₀
  have h1 : HasDerivAt (fun s ↦ etaWave (s / T₀) (r / T₀))
      ((1 / T₀) * etaWave_t (t / T₀) (r / T₀)) t := by
    simpa [Function.comp_def, mul_comm] using (hasDerivAt_etaWave_t (t / T₀) hρ).comp t hs
  have h2 : HasDerivAt (fun s ↦ (1 / T₀) * etaWave_t (s / T₀) (r / T₀))
      ((1 / T₀ ^ 2) * etaWave_tt (t / T₀) (r / T₀)) t := by
    have h := (((hasDerivAt_etaWave_tt (t / T₀) hρ).comp t hs).const_mul (1 / T₀)).congr_deriv
      (by ring : (1 / T₀) * (etaWave_tt (t / T₀) (r / T₀) * (1 / T₀)) =
        (1 / T₀ ^ 2) * etaWave_tt (t / T₀) (r / T₀))
    simpa [Function.comp_def] using h
  exact ⟨h1, h2⟩

private lemma hasDerivAt_etaWave_scaled_r {T₀ t r : ℝ} (hT₀ : 0 < T₀) (hr : 0 < r) :
    HasDerivAt (fun ρ ↦ etaWave (t / T₀) (ρ / T₀))
      ((1 / T₀) * etaWave_r (t / T₀) (r / T₀)) r ∧
    HasDerivAt (fun ρ ↦ (1 / T₀) * etaWave_r (t / T₀) (ρ / T₀))
      ((1 / T₀ ^ 2) * etaWave_rr (t / T₀) (r / T₀)) r := by
  have hρ : 0 < r / T₀ := div_pos hr hT₀
  have hs : HasDerivAt (fun ρ : ℝ ↦ ρ / T₀) (1 / T₀) r := by
    simpa using (hasDerivAt_id' r).div_const T₀
  have h1 : HasDerivAt (fun ρ ↦ etaWave (t / T₀) (ρ / T₀))
      ((1 / T₀) * etaWave_r (t / T₀) (r / T₀)) r := by
    simpa [Function.comp_def, mul_comm] using (hasDerivAt_etaWave_r (t / T₀) hρ).comp r hs
  have h2 : HasDerivAt (fun ρ ↦ (1 / T₀) * etaWave_r (t / T₀) (ρ / T₀))
      ((1 / T₀ ^ 2) * etaWave_rr (t / T₀) (r / T₀)) r := by
    have h := (((hasDerivAt_etaWave_rr (t / T₀) hρ).comp r hs).const_mul (1 / T₀)).congr_deriv
      (by ring : (1 / T₀) * (etaWave_rr (t / T₀) (r / T₀) * (1 / T₀)) =
        (1 / T₀ ^ 2) * etaWave_rr (t / T₀) (r / T₀))
    simpa [Function.comp_def] using h
  exact ⟨h1, h2⟩

private lemma etaWave_scaled_pde {T₀ t r : ℝ} (hT₀ : 0 < T₀) (ht : 0 ≤ t) (hr : 0 < r) :
    r * ((1 / T₀ ^ 2) * etaWave_tt (t / T₀) (r / T₀)) -
      ((1 / T₀) * etaWave_r (t / T₀) (r / T₀) +
        r * ((1 / T₀ ^ 2) * etaWave_rr (t / T₀) (r / T₀))) = 0 := by
  have hpde := etaWave_pde (div_nonneg ht hT₀.le) (div_pos hr hT₀)
  have heq : r * ((1 / T₀ ^ 2) * etaWave_tt (t / T₀) (r / T₀)) -
      ((1 / T₀) * etaWave_r (t / T₀) (r / T₀) +
        r * ((1 / T₀ ^ 2) * etaWave_rr (t / T₀) (r / T₀))) =
      (1 / T₀) * ((r / T₀) * etaWave_tt (t / T₀) (r / T₀) -
        (etaWave_r (t / T₀) (r / T₀) + (r / T₀) * etaWave_rr (t / T₀) (r / T₀))) := by
    field_simp [hT₀.ne']
  rw [heq, hpde, mul_zero]

private noncomputable def divFluxTVal (T : ℝ) (u : ℝ → ℝ → ℝ) (t r : ℝ) : ℝ :=
  (r * dttW T u t r * radialDelta T u t r -
    r * dtW T u t r * (dr u t r * dtrW T u t r - dtW T u t r * dttW T u t r)) /
    (radialDelta T u t r * Real.sqrt (radialDelta T u t r))

private lemma hasDerivWithinAt_divFluxT {T : ℝ} (hT : 0 < T) {u : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 (Function.uncurry u) (Icc 0 T ×ˢ (univ : Set ℝ)))
    (htl : IsTimelike T u) {t r : ℝ} (ht : t ∈ Icc 0 T) (hr : 0 < r) :
    HasDerivWithinAt (fun s ↦ r * dtW T u s r / Real.sqrt (radialDelta T u s r))
      (divFluxTVal T u t r) (Icc 0 T) t := by
  obtain ⟨_, _, hdtt, hdr_t, _, _⟩ := radialProfile_partials hT hu
  have hΔ : 0 < radialDelta T u t r := (isTimelike_iff T u).mp htl t ht r hr.le
  have hS : 0 < Real.sqrt (radialDelta T u t r) := Real.sqrt_pos.mpr hΔ
  have h1 : HasDerivWithinAt (fun s ↦ (dr u s r) ^ 2)
      (2 * dr u t r * dtrW T u t r) (Icc 0 T) t := by
    convert (hdr_t t ht r).pow 2 using 1
    ring
  have h2 : HasDerivWithinAt (fun s ↦ (dtW T u s r) ^ 2)
      (2 * dtW T u t r * dttW T u t r) (Icc 0 T) t := by
    convert (hdtt t ht r).pow 2 using 1
    ring
  have hΔ_t : HasDerivWithinAt (fun s ↦ radialDelta T u s r)
      (2 * dr u t r * dtrW T u t r - 2 * dtW T u t r * dttW T u t r) (Icc 0 T) t := by
    have heq : (fun s ↦ radialDelta T u s r) =
        fun s ↦ 1 + (dr u s r) ^ 2 - (dtW T u s r) ^ 2 := funext fun s ↦ radialDelta_def T u s r
    rw [heq]
    convert ((hasDerivWithinAt_const t (Icc 0 T) (1 : ℝ)).add h1).sub h2 using 1
    ring
  have hnum : HasDerivWithinAt (fun s ↦ r * dtW T u s r) (r * dttW T u t r) (Icc 0 T) t :=
    (hdtt t ht r).const_mul r
  convert hnum.div (hΔ_t.sqrt hΔ.ne') hS.ne' using 1
  dsimp only [divFluxTVal]
  have hsq : Real.sqrt (radialDelta T u t r) ^ 2 = radialDelta T u t r := Real.sq_sqrt hΔ.le
  field_simp [hS.ne', hΔ.ne']
  rw [hsq]
  ring

private lemma differentiableAt_divFluxR {T : ℝ} (hT : 0 < T) {u : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 (Function.uncurry u) (Icc 0 T ×ˢ (univ : Set ℝ)))
    (htl : IsTimelike T u) {t r : ℝ} (ht : t ∈ Icc 0 T) (hr : 0 < r) :
    DifferentiableAt ℝ (fun ρ ↦ ρ * dr u t ρ / Real.sqrt (radialDelta T u t ρ)) r := by
  obtain ⟨_, _, _, _, hdtr, hdrr⟩ := radialProfile_partials hT hu
  have hΔ : 0 < radialDelta T u t r := (isTimelike_iff T u).mp htl t ht r hr.le
  have hS : 0 < Real.sqrt (radialDelta T u t r) := Real.sqrt_pos.mpr hΔ
  have h1 : HasDerivAt (fun ρ ↦ (dr u t ρ) ^ 2) (2 * dr u t r * drr u t r) r := by
    convert (hdrr t ht r).pow 2 using 1
    ring
  have h2 : HasDerivAt (fun ρ ↦ (dtW T u t ρ) ^ 2) (2 * dtW T u t r * dtrW T u t r) r := by
    convert (hdtr t ht r).pow 2 using 1
    ring
  have hΔ_r : HasDerivAt (fun ρ ↦ radialDelta T u t ρ)
      (2 * dr u t r * drr u t r - 2 * dtW T u t r * dtrW T u t r) r := by
    have heq : (fun ρ ↦ radialDelta T u t ρ) =
        fun ρ ↦ 1 + (dr u t ρ) ^ 2 - (dtW T u t ρ) ^ 2 := funext fun ρ ↦ radialDelta_def T u t ρ
    rw [heq]
    convert ((hasDerivAt_const r (1 : ℝ)).add h1).sub h2 using 1
    ring
  have hnum : HasDerivAt (fun ρ ↦ ρ * dr u t ρ) (dr u t r + r * drr u t r) r := by
    convert (hasDerivAt_id' r).mul (hdrr t ht r) using 1
    ring
  exact (hnum.div (hΔ_r.sqrt hΔ.ne') hS.ne').differentiableAt

private lemma continuousOn_divFluxTVal {T T₀ δ : ℝ} (hT : 0 < T) (hT₀_le : T₀ ≤ T)
    (hδ : 0 < δ) {u : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 (Function.uncurry u) (Icc 0 T ×ˢ (univ : Set ℝ)))
    (htl : IsTimelike T u) :
    ContinuousOn (Function.uncurry (divFluxTVal T u)) (Icc 0 T₀ ×ˢ Icc δ T₀) := by
  obtain ⟨hdt_c, hdr_c, hdtt_c, hdtr_c, _⟩ := radialProfile_cont_partials hT hu
  let S : Set (ℝ × ℝ) := Icc 0 T₀ ×ˢ Icc δ T₀
  have hsub : S ⊆ Icc 0 T ×ˢ (univ : Set ℝ) := fun p hp ↦
    ⟨⟨hp.1.1, hp.1.2.trans hT₀_le⟩, mem_univ _⟩
  have hdt := hdt_c.mono hsub
  have hdr := hdr_c.mono hsub
  have hdtt := hdtt_c.mono hsub
  have hdtr := hdtr_c.mono hsub
  have hr_c : ContinuousOn (fun p : ℝ × ℝ ↦ p.2) S := continuousOn_snd
  have hΔ_c : ContinuousOn (Function.uncurry (radialDelta T u)) S := by
    have heq : Function.uncurry (radialDelta T u) =
        fun p ↦ 1 + (Function.uncurry (dr u) p) ^ 2 - (Function.uncurry (dtW T u) p) ^ 2 := by
      ext p
      exact radialDelta_def T u p.1 p.2
    rw [heq]
    exact (continuousOn_const.add (hdr.pow 2)).sub (hdt.pow 2)
  have hden_ne : ∀ p ∈ S,
      Function.uncurry (radialDelta T u) p *
        Real.sqrt (Function.uncurry (radialDelta T u) p) ≠ 0 := by
    intro p hp
    have hΔ := (isTimelike_iff T u).mp htl p.1 ⟨hp.1.1, hp.1.2.trans hT₀_le⟩ p.2
      (hδ.le.trans hp.2.1)
    exact mul_ne_zero hΔ.ne' (Real.sqrt_pos.mpr hΔ).ne'
  exact (((hr_c.mul hdtt).mul hΔ_c).sub
    ((hr_c.mul hdt).mul ((hdr.mul hdtr).sub (hdt.mul hdtt)))).div
    (hΔ_c.mul hΔ_c.sqrt) hden_ne

private lemma continuousOn_eta_bundle {T₀ δ : ℝ} (hT₀ : 0 < T₀) (hδ : 0 < δ) :
    let S : Set (ℝ × ℝ) := Icc 0 T₀ ×ˢ Icc δ T₀
    ContinuousOn (fun p : ℝ × ℝ ↦ etaWave (p.1 / T₀) (p.2 / T₀)) S ∧
    ContinuousOn (fun p : ℝ × ℝ ↦ (1 / T₀) * etaWave_t (p.1 / T₀) (p.2 / T₀)) S ∧
    ContinuousOn (fun p : ℝ × ℝ ↦ (1 / T₀) * etaWave_r (p.1 / T₀) (p.2 / T₀)) S ∧
    ContinuousOn (fun p : ℝ × ℝ ↦ (1 / T₀ ^ 2) * etaWave_tt (p.1 / T₀) (p.2 / T₀)) S ∧
    ContinuousOn (fun p : ℝ × ℝ ↦ (1 / T₀ ^ 2) * etaWave_rr (p.1 / T₀) (p.2 / T₀)) S := by
  let φ : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1 / T₀, p.2 / T₀)
  have hφ : Continuous φ := (continuous_fst.div_const T₀).prodMk (continuous_snd.div_const T₀)
  have hsub : ∀ p ∈ Icc 0 T₀ ×ˢ Icc δ T₀, φ p ∈ (univ : Set ℝ) ×ˢ Ioi 0 := fun p hp ↦
    ⟨mem_univ _, div_pos (hδ.trans_le hp.2.1) hT₀⟩
  exact ⟨continuousOn_etaWave.comp hφ.continuousOn hsub,
    continuousOn_const.mul (continuousOn_etaWave_t.comp hφ.continuousOn hsub),
    continuousOn_const.mul (continuousOn_etaWave_r.comp hφ.continuousOn hsub),
    continuousOn_const.mul (continuousOn_etaWave_tt.comp hφ.continuousOn hsub),
    continuousOn_const.mul (continuousOn_etaWave_rr.comp hφ.continuousOn hsub)⟩

private noncomputable def greenP (T T₀ : ℝ) (u : ℝ → ℝ → ℝ) (t r : ℝ) : ℝ :=
  (r * dtW T u t r / Real.sqrt (radialDelta T u t r)) * etaWave (t / T₀) (r / T₀) -
    r * (u t r - u 0 0) * ((1 / T₀) * etaWave_t (t / T₀) (r / T₀))

private noncomputable def greenQ (T T₀ : ℝ) (u : ℝ → ℝ → ℝ) (t r : ℝ) : ℝ :=
  (r * dr u t r / Real.sqrt (radialDelta T u t r)) * etaWave (t / T₀) (r / T₀) -
    r * (u t r - u 0 0) * ((1 / T₀) * etaWave_r (t / T₀) (r / T₀))

private noncomputable def greenPt (T T₀ : ℝ) (u : ℝ → ℝ → ℝ) (t r : ℝ) : ℝ :=
  divFluxTVal T u t r * etaWave (t / T₀) (r / T₀) +
    (r * dtW T u t r / Real.sqrt (radialDelta T u t r)) *
      ((1 / T₀) * etaWave_t (t / T₀) (r / T₀)) -
    r * dtW T u t r * ((1 / T₀) * etaWave_t (t / T₀) (r / T₀)) -
    r * (u t r - u 0 0) * ((1 / T₀ ^ 2) * etaWave_tt (t / T₀) (r / T₀))

private noncomputable def greenQr (T T₀ : ℝ) (u : ℝ → ℝ → ℝ) (t r : ℝ) : ℝ :=
  divFluxTVal T u t r * etaWave (t / T₀) (r / T₀) +
    (r * dr u t r / Real.sqrt (radialDelta T u t r)) *
      ((1 / T₀) * etaWave_r (t / T₀) (r / T₀)) -
    r * dr u t r * ((1 / T₀) * etaWave_r (t / T₀) (r / T₀)) -
    (u t r - u 0 0) * ((1 / T₀) * etaWave_r (t / T₀) (r / T₀) +
      r * ((1 / T₀ ^ 2) * etaWave_rr (t / T₀) (r / T₀)))

private noncomputable def greenRhs (T T₀ : ℝ) (u : ℝ → ℝ → ℝ) (t r : ℝ) : ℝ :=
  r * (nonlinTimeFlux (dtW T u t r) (dr u t r) * ((1 / T₀) * etaWave_t (t / T₀) (r / T₀)) -
    nonlinSpaceFlux (dtW T u t r) (dr u t r) * ((1 / T₀) * etaWave_r (t / T₀) (r / T₀)))

private lemma hasDerivAt_greenP {T T₀ : ℝ} (hT : 0 < T) (hT₀ : 0 < T₀) (hT₀_le : T₀ ≤ T)
    {u : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 (Function.uncurry u) (Icc 0 T ×ˢ (univ : Set ℝ)))
    (htl : IsTimelike T u) {t r : ℝ} (ht : t ∈ Ioo 0 T₀) (hr : 0 < r) :
    HasDerivAt (fun s ↦ greenP T T₀ u s r) (greenPt T T₀ u t r) t := by
  obtain ⟨hdt_p, _, _, _, _, _⟩ := radialProfile_partials hT hu
  have ht_T : t ∈ Ioo 0 T := ⟨ht.1, ht.2.trans_le hT₀_le⟩
  have hnhds : Icc 0 T ∈ 𝓝 t := Icc_mem_nhds ht_T.1 ht_T.2
  have hA_d : HasDerivAt (fun s ↦ r * dtW T u s r / Real.sqrt (radialDelta T u s r))
      (divFluxTVal T u t r) t :=
    (hasDerivWithinAt_divFluxT hT hu htl (Ioo_subset_Icc_self ht_T) hr).hasDerivAt hnhds
  have hv_d : HasDerivAt (fun s ↦ u s r - u 0 0) (dtW T u t r) t :=
    ((hdt_p t (Ioo_subset_Icc_self ht_T) r).hasDerivAt hnhds).sub_const (u 0 0)
  obtain ⟨hη_d, hηt_d⟩ := hasDerivAt_etaWave_scaled_t (t := t) hT₀ hr
  exact ((hA_d.mul hη_d).sub ((hv_d.const_mul r).mul hηt_d)).congr_deriv (by
    dsimp only [greenPt]; ring)

private lemma hasDerivAt_greenQ {T T₀ : ℝ} (hT : 0 < T) (hT₀ : 0 < T₀) (hT₀_le : T₀ ≤ T)
    {u : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 (Function.uncurry u) (Icc 0 T ×ˢ (univ : Set ℝ)))
    (htl : IsTimelike T u) (hpde : IsRadialExtremalEq T u)
    {t r : ℝ} (ht : t ∈ Icc 0 T₀) (hr : 0 < r) :
    HasDerivAt (fun ρ ↦ greenQ T T₀ u t ρ) (greenQr T T₀ u t r) r := by
  obtain ⟨_, hdr_p, _, _, _, _⟩ := radialProfile_partials hT hu
  have ht_T : t ∈ Icc 0 T := ⟨ht.1, ht.2.trans hT₀_le⟩
  have hdiffB := differentiableAt_divFluxR hT hu htl ht_T hr
  have hBeq : deriv (fun ρ ↦ ρ * dr u t ρ / Real.sqrt (radialDelta T u t ρ)) r =
      divFluxTVal T u t r := by
    have hp := hpde t ht_T r hr
    have hat := (hasDerivWithinAt_divFluxT hT hu htl ht_T hr).derivWithin
      (uniqueDiffOn_Icc hT t ht_T)
    linarith
  have hB_d : HasDerivAt (fun ρ ↦ ρ * dr u t ρ / Real.sqrt (radialDelta T u t ρ))
      (divFluxTVal T u t r) r := by
    rw [← hBeq]
    exact hdiffB.hasDerivAt
  have hv_d : HasDerivAt (fun ρ ↦ u t ρ - u 0 0) (dr u t r) r :=
    (hdr_p t ht_T r).sub_const (u 0 0)
  have hrv_d : HasDerivAt (fun ρ ↦ ρ * (u t ρ - u 0 0)) ((u t r - u 0 0) + r * dr u t r) r := by
    convert (hasDerivAt_id' r).mul hv_d using 1
    ring
  obtain ⟨hη_d, hηr_d⟩ := hasDerivAt_etaWave_scaled_r (t := t) hT₀ hr
  exact ((hB_d.mul hη_d).sub (hrv_d.mul hηr_d)).congr_deriv (by
    dsimp only [greenQr]; ring)

private lemma greenPt_eq_greenQr_sub {T T₀ : ℝ} (hT₀ : 0 < T₀) {u : ℝ → ℝ → ℝ}
    (htl : IsTimelike T u) (hT₀_le : T₀ ≤ T) {t r : ℝ} (ht : t ∈ Icc 0 T₀) (hr : 0 < r) :
    greenPt T T₀ u t r = greenQr T T₀ u t r - greenRhs T T₀ u t r := by
  have hΔ : 0 < radialDelta T u t r :=
    (isTimelike_iff T u).mp htl t ⟨ht.1, ht.2.trans hT₀_le⟩ r hr.le
  have hS0 : Real.sqrt (radialDelta T u t r) ≠ 0 := (Real.sqrt_pos.mpr hΔ).ne'
  have h1 : r * dtW T u t r / Real.sqrt (radialDelta T u t r) - r * dtW T u t r =
      -r * nonlinTimeFlux (dtW T u t r) (dr u t r) := by
    rw [nonlinTimeFlux_def, radialDelta_def]
    field_simp [hS0]
    ring
  have h2 : r * dr u t r / Real.sqrt (radialDelta T u t r) - r * dr u t r =
      -r * nonlinSpaceFlux (dtW T u t r) (dr u t r) := by
    rw [nonlinSpaceFlux_def, radialDelta_def]
    field_simp [hS0]
    ring
  have hpde_η := etaWave_scaled_pde hT₀ ht.1 hr
  simp only [greenPt, greenQr, greenRhs]
  linear_combination ((1 / T₀) * etaWave_t (t / T₀) (r / T₀)) * h1 -
    ((1 / T₀) * etaWave_r (t / T₀) (r / T₀)) * h2 - (u t r - u 0 0) * hpde_η

private lemma continuousOn_green_bundle {T T₀ δ : ℝ} (hT : 0 < T) (hT₀ : 0 < T₀)
    (hT₀_le : T₀ ≤ T) (hδ : 0 < δ) {u : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 (Function.uncurry u) (Icc 0 T ×ˢ (univ : Set ℝ)))
    (htl : IsTimelike T u) :
    let S : Set (ℝ × ℝ) := Icc 0 T₀ ×ˢ Icc δ T₀
    ContinuousOn (Function.uncurry (greenP T T₀ u)) S ∧
    ContinuousOn (Function.uncurry (greenQ T T₀ u)) S ∧
    ContinuousOn (Function.uncurry (greenPt T T₀ u)) S ∧
    ContinuousOn (Function.uncurry (greenQr T T₀ u)) S := by
  let S : Set (ℝ × ℝ) := Icc 0 T₀ ×ˢ Icc δ T₀
  have hsub : S ⊆ Icc 0 T ×ˢ (univ : Set ℝ) := fun p hp ↦
    ⟨⟨hp.1.1, hp.1.2.trans hT₀_le⟩, mem_univ _⟩
  obtain ⟨hdt_c, hdr_c, _, _, _⟩ := radialProfile_cont_partials hT hu
  obtain ⟨hη_c, hηt_c, hηr_c, hηtt_c, hηrr_c⟩ := continuousOn_eta_bundle hT₀ hδ (T₀ := T₀)
  have hu_c : ContinuousOn (fun p : ℝ × ℝ ↦ u p.1 p.2 - u 0 0) S :=
    (hu.continuousOn.mono hsub).sub continuousOn_const
  have hdtS := hdt_c.mono hsub
  have hdrS := hdr_c.mono hsub
  have hΔ_pos : ∀ p ∈ S, 0 < radialDelta T u p.1 p.2 := fun p hp ↦
    (isTimelike_iff T u).mp htl p.1 ⟨hp.1.1, hp.1.2.trans hT₀_le⟩ p.2 (hδ.le.trans hp.2.1)
  have hΔ_c : ContinuousOn (Function.uncurry (radialDelta T u)) S := by
    have heq : Function.uncurry (radialDelta T u) =
        fun p ↦ 1 + (Function.uncurry (dr u) p) ^ 2 - (Function.uncurry (dtW T u) p) ^ 2 := by
      ext p; exact radialDelta_def T u p.1 p.2
    rw [heq]
    exact (continuousOn_const.add (hdrS.pow 2)).sub (hdtS.pow 2)
  have hS_ne : ∀ p ∈ S, Real.sqrt (Function.uncurry (radialDelta T u) p) ≠ 0 := fun p hp ↦
    (Real.sqrt_pos.mpr (hΔ_pos p hp)).ne'
  have hA_c : ContinuousOn (fun p : ℝ × ℝ ↦
      p.2 * dtW T u p.1 p.2 / Real.sqrt (radialDelta T u p.1 p.2)) S :=
    (continuousOn_snd.mul hdtS).div hΔ_c.sqrt hS_ne
  have hB_c : ContinuousOn (fun p : ℝ × ℝ ↦
      p.2 * dr u p.1 p.2 / Real.sqrt (radialDelta T u p.1 p.2)) S :=
    (continuousOn_snd.mul hdrS).div hΔ_c.sqrt hS_ne
  have hAt_c : ContinuousOn (Function.uncurry (divFluxTVal T u)) S :=
    continuousOn_divFluxTVal hT hT₀_le hδ hu htl
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (hA_c.mul hη_c).sub ((continuousOn_snd.mul hu_c).mul hηt_c)
  · exact (hB_c.mul hη_c).sub ((continuousOn_snd.mul hu_c).mul hηr_c)
  · exact (((hAt_c.mul hη_c).add (hA_c.mul hηt_c)).sub
      ((continuousOn_snd.mul hdtS).mul hηt_c)).sub
      ((continuousOn_snd.mul hu_c).mul hηtt_c)
  · exact (((hAt_c.mul hη_c).add (hB_c.mul hηr_c)).sub
      ((continuousOn_snd.mul hdrS).mul hηr_c)).sub
      (hu_c.mul (hηr_c.add (continuousOn_snd.mul hηrr_c)))

private lemma continuousOn_slice_left {a b c d : ℝ} {F : ℝ → ℝ → ℝ}
    (hF : ContinuousOn (Function.uncurry F) (Icc a b ×ˢ Icc c d))
    {r : ℝ} (hr : r ∈ Icc c d) :
    ContinuousOn (fun t ↦ F t r) (Icc a b) :=
  hF.comp (continuousOn_id.prodMk continuousOn_const) fun _ ht ↦ ⟨ht, hr⟩

private lemma continuousOn_slice_right {a b c d : ℝ} {F : ℝ → ℝ → ℝ}
    (hF : ContinuousOn (Function.uncurry F) (Icc a b ×ˢ Icc c d))
    {t : ℝ} (ht : t ∈ Icc a b) :
    ContinuousOn (fun r ↦ F t r) (Icc c d) :=
  hF.comp (continuousOn_const.prodMk continuousOn_id) fun _ hr ↦ ⟨ht, hr⟩

private lemma green_identity_delta {T T₀ δ : ℝ} (hT : 0 < T) (hT₀ : 0 < T₀)
    (hT₀_half : T₀ ≤ T / 2) (hδ : 0 < δ) (hδT₀ : δ ≤ T₀) {u : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 (Function.uncurry u) (Icc 0 T ×ˢ (univ : Set ℝ)))
    (htl : IsTimelike T u) (hpde : IsRadialExtremalEq T u)
    (h0 : ∀ t ∈ Icc 0 T, dtW T u t 0 = 0 ∧ dr u t 0 = 0) :
    ∫ r in δ..T₀, r * ((u 0 r - u 0 0) * ((1 / T₀) * etaWave_t 0 (r / T₀)) -
        dtW T u 0 r * etaWave 0 (r / T₀)) =
      (-∫ r in δ..T₀, r * nonlinTimeFlux (dtW T u 0 r) (dr u 0 r) * etaWave 0 (r / T₀)) -
      (∫ t in (0 : ℝ)..δ, greenQ T T₀ u t δ) -
      (∫ t in (0 : ℝ)..T₀, ∫ r in δ..T₀, greenRhs T T₀ u t r) := by
  have hT₀_le : T₀ ≤ T := by linarith
  let S : Set (ℝ × ℝ) := Icc 0 T₀ ×ˢ Icc δ T₀
  obtain ⟨hP_c, hQ_c, hPt_c, hQr_c⟩ := continuousOn_green_bundle hT hT₀ hT₀_le hδ hu htl
  have hprod_int : Integrable (Function.uncurry (greenPt T T₀ u))
      ((volume.restrict (uIoc 0 T₀)).prod (volume.restrict (uIoc δ T₀))) := by
    have hint_cc : IntegrableOn (Function.uncurry (greenPt T T₀ u)) S :=
      hPt_c.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    rw [Measure.prod_restrict]
    exact hint_cc.mono_set (Set.prod_mono
      (by rw [uIoc_of_le hT₀.le]; exact Ioc_subset_Icc_self)
      (by rw [uIoc_of_le hδT₀]; exact Ioc_subset_Icc_self))
  have hswap := intervalIntegral_integral_swap hprod_int
  simp only [uIoc_of_le hδT₀, ← intervalIntegral.integral_of_le hδT₀] at hswap
  have hLHS_int : ∀ r ∈ uIcc δ T₀, ∫ t in (0 : ℝ)..T₀, greenPt T T₀ u t r = -greenP T T₀ u 0 r := by
    intro r hr
    rw [uIcc_of_le hδT₀] at hr
    have hP_line := continuousOn_slice_left hP_c hr
    have hPt_line := continuousOn_slice_left hPt_c hr
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT₀.le hP_line
      (fun t ht ↦ hasDerivAt_greenP hT hT₀ hT₀_le hu htl ht (hδ.trans_le hr.1))
      (by rwa [uIcc_of_le hT₀.le] : ContinuousOn _ (uIcc 0 T₀)).intervalIntegrable
    have hP_top : greenP T T₀ u T₀ r = 0 := by
      have hge : 7 / 8 ≤ T₀ / T₀ + r / T₀ := by
        rw [div_self hT₀.ne']
        linarith [div_nonneg (hδ.le.trans hr.1) hT₀.le]
      simp [greenP, etaWave_eq_zero_of_ge hge, etaWave_t_eq_zero_of_ge hge]
    rw [hftc, hP_top, zero_sub]
  have hRHS_int : ∀ t ∈ uIcc 0 T₀,
      ∫ r in δ..T₀, greenPt T T₀ u t r =
        -greenQ T T₀ u t δ - (∫ r in δ..T₀, greenRhs T T₀ u t r) := by
    intro t ht
    rw [uIcc_of_le hT₀.le] at ht
    have hQ_line := continuousOn_slice_right hQ_c ht
    have hQr_line := continuousOn_slice_right hQr_c ht
    have hPt_line := continuousOn_slice_right hPt_c ht
    have hrhs_line : ContinuousOn (fun r ↦ greenRhs T T₀ u t r) (Icc δ T₀) := by
      refine (hPt_line.sub hQr_line).neg.congr fun r hr ↦ ?_
      simp only [Pi.neg_apply, Pi.sub_apply]
      rw [greenPt_eq_greenQr_sub hT₀ htl hT₀_le ht (hδ.trans_le hr.1)]
      ring
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hδT₀ hQ_line
      (fun r hr ↦ hasDerivAt_greenQ hT hT₀ hT₀_le hu htl hpde ht (hδ.trans hr.1))
      (by rwa [uIcc_of_le hδT₀] : ContinuousOn _ (uIcc δ T₀)).intervalIntegrable
    have hQ_top : greenQ T T₀ u t T₀ = 0 := by
      have hge : 7 / 8 ≤ t / T₀ + T₀ / T₀ := by
        rw [div_self hT₀.ne']
        linarith [div_nonneg ht.1 hT₀.le]
      simp [greenQ, etaWave_eq_zero_of_ge hge, etaWave_r_eq_zero_of_ge hge]
    have hcongr : ∫ r in δ..T₀, greenPt T T₀ u t r =
        ∫ r in δ..T₀, (greenQr T T₀ u t r - greenRhs T T₀ u t r) :=
      intervalIntegral.integral_congr fun r hr ↦ by
        rw [uIcc_of_le hδT₀] at hr
        exact greenPt_eq_greenQr_sub hT₀ htl hT₀_le ht (hδ.trans_le hr.1)
    rw [hcongr, intervalIntegral.integral_sub
      (by rwa [uIcc_of_le hδT₀] : ContinuousOn (greenQr T T₀ u t) (uIcc δ T₀)).intervalIntegrable
      (by rwa [uIcc_of_le hδT₀] : ContinuousOn (greenRhs T T₀ u t) (uIcc δ T₀)).intervalIntegrable,
      hftc, hQ_top, zero_sub]
  have hQ_van : ∀ t ∈ Icc δ T₀, greenQ T T₀ u t δ = 0 := by
    intro t ht
    have hdv := diamond_vanishing_of_origin_vanishing hT hu htl hpde h0 t δ hδ.le ht.1
      (by linarith [ht.2, hT₀_half, hδT₀])
    simp [greenQ, hdv.2.1, hdv.2.2]
  have hQ_line_t : ContinuousOn (fun t ↦ greenQ T T₀ u t δ) (Icc 0 T₀) :=
    continuousOn_slice_left hQ_c ⟨le_rfl, hδT₀⟩
  have hQ_split : ∫ t in (0 : ℝ)..T₀, -greenQ T T₀ u t δ =
      -∫ t in (0 : ℝ)..δ, greenQ T T₀ u t δ := by
    have h0δ : ContinuousOn (fun t ↦ greenQ T T₀ u t δ) (uIcc 0 δ) :=
      hQ_line_t.mono (by rw [uIcc_of_le hδ.le]; exact Icc_subset_Icc_right hδT₀)
    have hδT : ContinuousOn (fun t ↦ greenQ T T₀ u t δ) (uIcc δ T₀) :=
      hQ_line_t.mono (by rw [uIcc_of_le hδT₀]; exact Icc_subset_Icc_left hδ.le)
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (h0δ.intervalIntegrable (μ := volume)) (hδT.intervalIntegrable (μ := volume))
    have hz : ∫ t in δ..T₀, greenQ T T₀ u t δ = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun t ht ↦ by
          rw [uIcc_of_le hδT₀] at ht
          exact hQ_van t ht, intervalIntegral.integral_zero]
    rw [intervalIntegral.integral_neg, ← hadd, hz, add_zero]
  have hrhs_c : ContinuousOn (Function.uncurry (greenRhs T T₀ u)) S := by
    refine (hPt_c.sub hQr_c).neg.congr fun ⟨t, r⟩ hp ↦ ?_
    simp only [Pi.neg_apply, Pi.sub_apply, Function.uncurry_apply_pair]
    rw [greenPt_eq_greenQr_sub hT₀ htl hT₀_le hp.1 (hδ.trans_le hp.2.1)]
    ring
  have hrhs_line_t : ContinuousOn (fun t ↦ ∫ r in δ..T₀, greenRhs T T₀ u t r) (Icc 0 T₀) :=
    continuousOn_intervalIntegral_rect hδT₀ hrhs_c
  have hP0_eq : ∀ r ∈ Icc δ T₀,
      -greenP T T₀ u 0 r = r * ((u 0 r - u 0 0) * ((1 / T₀) * etaWave_t 0 (r / T₀)) -
        dtW T u 0 r * etaWave 0 (r / T₀)) +
        r * nonlinTimeFlux (dtW T u 0 r) (dr u 0 r) * etaWave 0 (r / T₀) := by
    intro r hr
    have hΔ : 0 < radialDelta T u 0 r :=
      (isTimelike_iff T u).mp htl 0 ⟨le_rfl, hT.le⟩ r (hδ.le.trans hr.1)
    have hS0 : Real.sqrt (radialDelta T u 0 r) ≠ 0 := (Real.sqrt_pos.mpr hΔ).ne'
    simp only [greenP, zero_div]
    rw [nonlinTimeFlux_def, radialDelta_def]
    field_simp [hS0]
    ring
  have hP0_line : ContinuousOn (fun r ↦ greenP T T₀ u 0 r) (Icc δ T₀) :=
    continuousOn_slice_right hP_c ⟨le_rfl, hT₀.le⟩
  have hI0_c : ContinuousOn (fun r ↦ r * ((u 0 r - u 0 0) * ((1 / T₀) * etaWave_t 0 (r / T₀)) -
      dtW T u 0 r * etaWave 0 (r / T₀))) (Icc δ T₀) := by
    obtain ⟨hdt_c, _, _, _, _⟩ := radialProfile_cont_partials hT hu
    have hsub0 : MapsTo (fun r : ℝ ↦ ((0 : ℝ), r)) (Icc δ T₀) (Icc 0 T ×ˢ (univ : Set ℝ)) :=
      fun _ _ ↦ ⟨⟨le_rfl, hT.le⟩, mem_univ _⟩
    have hu0 : ContinuousOn (fun r ↦ u 0 r - u 0 0) (Icc δ T₀) :=
      (hu.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) hsub0).sub
        continuousOn_const
    have hdt0 : ContinuousOn (fun r ↦ dtW T u 0 r) (Icc δ T₀) :=
      hdt_c.comp (continuousOn_const.prodMk continuousOn_id) hsub0
    have hdiv : ContinuousOn (fun r ↦ r / T₀) (Icc δ T₀) := continuousOn_id.div_const T₀
    have hmap : ∀ r ∈ Icc δ T₀, r / T₀ ∈ Icc (0 : ℝ) 1 := fun r hr ↦
      ⟨div_nonneg (hδ.le.trans hr.1) hT₀.le, (div_le_one hT₀).mpr hr.2⟩
    have hη0 : ContinuousOn (fun r ↦ etaWave 0 (r / T₀)) (Icc δ T₀) :=
      continuousOn_etaWave_zero.comp hdiv hmap
    have hηt0 : ContinuousOn (fun r ↦ (1 / T₀) * etaWave_t 0 (r / T₀)) (Icc δ T₀) :=
      continuousOn_const.mul (continuousOn_etaWave_t_zero.comp hdiv hmap)
    exact continuousOn_id.mul ((hu0.mul hηt0).sub (hdt0.mul hη0))
  have hNt0_c : ContinuousOn (fun r ↦
      r * nonlinTimeFlux (dtW T u 0 r) (dr u 0 r) * etaWave 0 (r / T₀)) (Icc δ T₀) := by
    refine (hP0_line.neg.sub hI0_c).congr fun r hr ↦ ?_
    simp only [Pi.neg_apply, Pi.sub_apply]
    rw [hP0_eq r hr]
    ring
  have hL_eq : ∫ r in δ..T₀, ∫ t in (0 : ℝ)..T₀, greenPt T T₀ u t r =
      (∫ r in δ..T₀, r * ((u 0 r - u 0 0) * ((1 / T₀) * etaWave_t 0 (r / T₀)) -
        dtW T u 0 r * etaWave 0 (r / T₀))) +
        (∫ r in δ..T₀, r * nonlinTimeFlux (dtW T u 0 r) (dr u 0 r) * etaWave 0 (r / T₀)) := by
    rw [intervalIntegral.integral_congr hLHS_int,
      intervalIntegral.integral_congr fun r hr ↦ hP0_eq r (by rwa [uIcc_of_le hδT₀] at hr),
      intervalIntegral.integral_add
        (by rwa [uIcc_of_le hδT₀] : ContinuousOn _ (uIcc δ T₀)).intervalIntegrable
        (by rwa [uIcc_of_le hδT₀] : ContinuousOn _ (uIcc δ T₀)).intervalIntegrable]
  have hR_eq : ∫ t in (0 : ℝ)..T₀, ∫ r in δ..T₀, greenPt T T₀ u t r =
      (-∫ t in (0 : ℝ)..δ, greenQ T T₀ u t δ) -
        (∫ t in (0 : ℝ)..T₀, ∫ r in δ..T₀, greenRhs T T₀ u t r) := by
    have hQn : ContinuousOn (fun t ↦ -greenQ T T₀ u t δ) (uIcc 0 T₀) := by
      rw [uIcc_of_le hT₀.le]; exact hQ_line_t.neg
    have hrhs_l : ContinuousOn (fun t ↦ ∫ r in δ..T₀, greenRhs T T₀ u t r) (uIcc 0 T₀) := by
      rw [uIcc_of_le hT₀.le]; exact hrhs_line_t
    rw [intervalIntegral.integral_congr hRHS_int,
      intervalIntegral.integral_sub hQn.intervalIntegrable hrhs_l.intervalIntegrable,
      hQ_split]
  linarith [hswap, hL_eq, hR_eq]

private lemma greenRhs_bound {C₀ T T₀ δ : ℝ} (hT : 0 < T) (hT₀ : 0 < T₀)
    (hT₀_half : T₀ ≤ T / 2) (hδ : 0 < δ)
    (hC₀ : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ ρ ∈ Ioc (0 : ℝ) 1,
      τ ≤ ρ ∨ (τ ≤ 1 / 4 ∧ ρ ≤ 1 / 4) →
        |etaWave τ ρ| ≤ C₀ ∧ |etaWave_t τ ρ| ≤ C₀ ∧ |etaWave_r τ ρ| ≤ C₀)
    {u : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 (Function.uncurry u) (Icc 0 T ×ˢ (univ : Set ℝ)))
    (htl : IsTimelike T u) (hpde : IsRadialExtremalEq T u)
    (h0 : ∀ t ∈ Icc 0 T, dtW T u t 0 = 0 ∧ dr u t 0 = 0)
    {t r : ℝ} (ht : t ∈ Icc 0 T₀) (hr : r ∈ Icc δ T₀) :
    |greenRhs T T₀ u t r| ≤ (2 * C₀ / T₀) * (r * timeEnergyDensity (dtW T u t r) (dr u t r)) := by
  have hT₀_le : T₀ ≤ T := by linarith
  have hC₀_nn : 0 ≤ C₀ := (abs_nonneg _).trans (hC₀ 0 ⟨le_rfl, zero_le_one⟩ 1
    ⟨zero_lt_one, le_rfl⟩ (Or.inl zero_le_one)).1
  have hr0 : 0 < r := hδ.trans_le hr.1
  have hΔ : 0 < radialDelta T u t r :=
    (isTimelike_iff T u).mp htl t ⟨ht.1, ht.2.trans hT₀_le⟩ r hr0.le
  rw [radialDelta_def] at hΔ
  have he_nn : 0 ≤ timeEnergyDensity (dtW T u t r) (dr u t r) := timeEnergyDensity_nonneg hΔ
  rcases lt_or_ge r t with hrt | htr
  · have hdv := diamond_vanishing_of_origin_vanishing hT hu htl hpde h0 t r hr0.le hrt.le
      (by linarith [ht.2, hT₀_half])
    have hNt0 : nonlinTimeFlux (dtW T u t r) (dr u t r) = 0 := by
      simp [nonlinTimeFlux_def, hdv.1]
    have hNr0 : nonlinSpaceFlux (dtW T u t r) (dr u t r) = 0 := by
      simp [nonlinSpaceFlux_def, hdv.2.1]
    simp only [greenRhs, hNt0, hNr0, zero_mul, sub_zero, mul_zero, abs_zero]
    positivity
  · rcases le_or_gt (7 / 8 : ℝ) (t / T₀ + r / T₀) with hge | _
    · simp only [greenRhs, etaWave_t_eq_zero_of_ge hge, etaWave_r_eq_zero_of_ge hge,
        mul_zero, sub_zero, abs_zero]
      positivity
    · have hτ : t / T₀ ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg ht.1 hT₀.le, (div_le_one hT₀).mpr ht.2⟩
      have hρ : r / T₀ ∈ Ioc (0 : ℝ) 1 := ⟨div_pos hr0 hT₀, (div_le_one hT₀).mpr hr.2⟩
      obtain ⟨_, hηt_bd, hηr_bd⟩ := hC₀ (t / T₀) hτ (r / T₀) hρ
        (Or.inl (div_le_div_of_nonneg_right htr hT₀.le))
      have hηt_abs : |(1 / T₀) * etaWave_t (t / T₀) (r / T₀)| ≤ C₀ / T₀ := by
        rw [abs_mul, abs_of_pos (one_div_pos.mpr hT₀)]
        simpa [one_div, div_eq_inv_mul] using
          mul_le_mul_of_nonneg_left hηt_bd (one_div_pos.mpr hT₀).le
      have hηr_abs : |(1 / T₀) * etaWave_r (t / T₀) (r / T₀)| ≤ C₀ / T₀ := by
        rw [abs_mul, abs_of_pos (one_div_pos.mpr hT₀)]
        simpa [one_div, div_eq_inv_mul] using
          mul_le_mul_of_nonneg_left hηr_bd (one_div_pos.mpr hT₀).le
      have hNt := abs_nonlinTimeFlux_le_timeEnergyDensity hΔ
      have hNr := abs_nonlinSpaceFlux_le_timeEnergyDensity hΔ
      rw [greenRhs, abs_mul, abs_of_pos hr0]
      calc r * |nonlinTimeFlux (dtW T u t r) (dr u t r) * ((1 / T₀) * etaWave_t (t / T₀) (r / T₀)) -
            nonlinSpaceFlux (dtW T u t r) (dr u t r) * ((1 / T₀) * etaWave_r (t / T₀) (r / T₀))|
          ≤ r * (|nonlinTimeFlux (dtW T u t r) (dr u t r)| *
              |(1 / T₀) * etaWave_t (t / T₀) (r / T₀)| +
            |nonlinSpaceFlux (dtW T u t r) (dr u t r)| *
              |(1 / T₀) * etaWave_r (t / T₀) (r / T₀)|) := by
            refine mul_le_mul_of_nonneg_left ?_ hr0.le
            simpa [abs_mul] using abs_sub
              (nonlinTimeFlux (dtW T u t r) (dr u t r) * ((1 / T₀) * etaWave_t (t / T₀) (r / T₀)))
              (nonlinSpaceFlux (dtW T u t r) (dr u t r) * ((1 / T₀) * etaWave_r (t / T₀) (r / T₀)))
        _ ≤ r * (timeEnergyDensity (dtW T u t r) (dr u t r) * (C₀ / T₀) +
              timeEnergyDensity (dtW T u t r) (dr u t r) * (C₀ / T₀)) := by
            refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hr0.le
            · exact mul_le_mul hNt hηt_abs (abs_nonneg _) he_nn
            · exact mul_le_mul hNr hηr_abs (abs_nonneg _) he_nn
        _ = (2 * C₀ / T₀) * (r * timeEnergyDensity (dtW T u t r) (dr u t r)) := by ring

private lemma continuousOn_timeEnergy_line {T T₀ : ℝ} (hT : 0 < T) (hT₀_le : T₀ ≤ T)
    {u : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 (Function.uncurry u) (Icc 0 T ×ˢ (univ : Set ℝ)))
    (htl : IsTimelike T u) {t : ℝ} (ht : t ∈ Icc 0 T₀) :
    ContinuousOn (fun r ↦ r * timeEnergyDensity (dtW T u t r) (dr u t r)) (Icc 0 T₀) := by
  obtain ⟨hdt_c, hdr_c, _, _, _⟩ := radialProfile_cont_partials hT hu
  have ht_T : t ∈ Icc 0 T := ⟨ht.1, ht.2.trans hT₀_le⟩
  have hsub : MapsTo (fun r : ℝ ↦ (t, r)) (Icc 0 T₀) (Icc 0 T ×ˢ (univ : Set ℝ)) :=
    fun _ _ ↦ ⟨ht_T, mem_univ _⟩
  have hdt_l : ContinuousOn (fun r ↦ dtW T u t r) (Icc 0 T₀) :=
    hdt_c.comp (continuousOn_const.prodMk continuousOn_id) hsub
  have hdr_l : ContinuousOn (fun r ↦ dr u t r) (Icc 0 T₀) :=
    hdr_c.comp (continuousOn_const.prodMk continuousOn_id) hsub
  have hΔ_l : ContinuousOn (fun r ↦ 1 + (dr u t r) ^ 2 - (dtW T u t r) ^ 2) (Icc 0 T₀) :=
    (continuousOn_const.add (hdr_l.pow 2)).sub (hdt_l.pow 2)
  have hS_ne : ∀ r ∈ Icc 0 T₀, Real.sqrt (1 + (dr u t r) ^ 2 - (dtW T u t r) ^ 2) ≠ 0 := by
    intro r hr
    have hΔ := (isTimelike_iff T u).mp htl t ht_T r hr.1
    rw [radialDelta_def] at hΔ
    exact (Real.sqrt_pos.mpr hΔ).ne'
  have he_l : ContinuousOn (fun r ↦ timeEnergyDensity (dtW T u t r) (dr u t r)) (Icc 0 T₀) := by
    have h1 : ContinuousOn
        (fun r ↦ (1 + (dr u t r) ^ 2) /
          Real.sqrt (1 + (dr u t r) ^ 2 - (dtW T u t r) ^ 2) - 1) (Icc 0 T₀) :=
      ((continuousOn_const.add (hdr_l.pow 2)).div hΔ_l.sqrt hS_ne).sub continuousOn_const
    exact h1.congr fun r _ ↦ timeEnergyDensity_def _ _
  exact continuousOn_id.mul he_l

private lemma initialData_ineq_delta {C₀ T T₀ δ : ℝ} (hT : 0 < T) (hT₀ : 0 < T₀)
    (hT₀_half : T₀ ≤ T / 2) (hδ : 0 < δ) (hδT₀ : δ ≤ T₀)
    (hC₀ : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ ρ ∈ Ioc (0 : ℝ) 1,
      τ ≤ ρ ∨ (τ ≤ 1 / 4 ∧ ρ ≤ 1 / 4) →
        |etaWave τ ρ| ≤ C₀ ∧ |etaWave_t τ ρ| ≤ C₀ ∧ |etaWave_r τ ρ| ≤ C₀)
    {u : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 (Function.uncurry u) (Icc 0 T ×ˢ (univ : Set ℝ)))
    (htl : IsTimelike T u) (hpde : IsRadialExtremalEq T u)
    (h0 : ∀ t ∈ Icc 0 T, dtW T u t 0 = 0 ∧ dr u t 0 = 0) :
    |∫ r in δ..T₀, r * ((u 0 r - u 0 0) * ((1 / T₀) * etaWave_t 0 (r / T₀)) -
        dtW T u 0 r * etaWave 0 (r / T₀))| ≤
      (3 * C₀) * (∫ r in (0 : ℝ)..T₀, r * timeEnergyDensity (dtW T u 0 r) (dr u 0 r)) +
        |∫ t in (0 : ℝ)..δ, greenQ T T₀ u t δ| := by
  have hT₀_le : T₀ ≤ T := by linarith
  have hC₀_nn : 0 ≤ C₀ := (abs_nonneg _).trans (hC₀ 0 ⟨le_rfl, zero_le_one⟩ 1
    ⟨zero_lt_one, le_rfl⟩ (Or.inl zero_le_one)).1
  have htl' := (isTimelike_iff T u).mp htl
  let E₀ : ℝ := ∫ r in (0 : ℝ)..T₀, r * timeEnergyDensity (dtW T u 0 r) (dr u 0 r)
  have hE₀_cont : ContinuousOn (fun r ↦ r * timeEnergyDensity (dtW T u 0 r) (dr u 0 r))
      (uIcc 0 T₀) := by
    rw [uIcc_of_le hT₀.le]
    exact continuousOn_timeEnergy_line hT hT₀_le hu htl ⟨le_rfl, hT₀.le⟩
  have hE₀_int : IntervalIntegrable (fun r ↦ r * timeEnergyDensity (dtW T u 0 r) (dr u 0 r))
      volume 0 T₀ := hE₀_cont.intervalIntegrable
  have he_nn : ∀ t ∈ Icc 0 T₀, ∀ r ∈ Icc 0 T₀,
      0 ≤ r * timeEnergyDensity (dtW T u t r) (dr u t r) := by
    intro t ht r hr
    have hΔ := htl' t ⟨ht.1, ht.2.trans hT₀_le⟩ r hr.1
    rw [radialDelta_def] at hΔ
    exact mul_nonneg hr.1 (timeEnergyDensity_nonneg hΔ)
  have hE₀_nn : 0 ≤ E₀ :=
    intervalIntegral.integral_nonneg hT₀.le fun r hr ↦ he_nn 0 ⟨le_rfl, hT₀.le⟩ r hr
  have hT1 : |∫ r in δ..T₀, r * nonlinTimeFlux (dtW T u 0 r) (dr u 0 r) * etaWave 0 (r / T₀)| ≤
      C₀ * E₀ := by
    have hbd : ∀ r ∈ Ioc δ T₀,
        ‖r * nonlinTimeFlux (dtW T u 0 r) (dr u 0 r) * etaWave 0 (r / T₀)‖ ≤
          C₀ * (r * timeEnergyDensity (dtW T u 0 r) (dr u 0 r)) := by
      intro r hr
      have hr0 : 0 < r := hδ.trans hr.1
      have hΔ := htl' 0 ⟨le_rfl, hT.le⟩ r hr0.le
      rw [radialDelta_def] at hΔ
      have hη0 := (hC₀ 0 ⟨le_rfl, zero_le_one⟩ (r / T₀)
        ⟨div_pos hr0 hT₀, (div_le_one hT₀).mpr hr.2⟩ (Or.inl (div_nonneg hr0.le hT₀.le))).1
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hr0]
      calc r * |nonlinTimeFlux (dtW T u 0 r) (dr u 0 r)| * |etaWave 0 (r / T₀)|
          ≤ r * timeEnergyDensity (dtW T u 0 r) (dr u 0 r) * C₀ :=
            mul_le_mul
              (mul_le_mul_of_nonneg_left (abs_nonlinTimeFlux_le_timeEnergyDensity hΔ) hr0.le)
              hη0 (abs_nonneg _) (mul_nonneg hr0.le (timeEnergyDensity_nonneg hΔ))
        _ = C₀ * (r * timeEnergyDensity (dtW T u 0 r) (dr u 0 r)) := by ring
    have hle1 : |∫ r in δ..T₀, r * nonlinTimeFlux (dtW T u 0 r) (dr u 0 r) * etaWave 0 (r / T₀)| ≤
        ∫ r in δ..T₀, C₀ * (r * timeEnergyDensity (dtW T u 0 r) (dr u 0 r)) := by
      rw [← Real.norm_eq_abs]
      exact intervalIntegral.norm_integral_le_of_norm_le hδT₀
        (Filter.Eventually.of_forall hbd)
        ((hE₀_int.mono_set (by
          rw [uIcc_of_le hδT₀, uIcc_of_le hT₀.le]
          exact Icc_subset_Icc_left hδ.le)).const_mul C₀)
    have hle2 : ∫ r in δ..T₀, C₀ * (r * timeEnergyDensity (dtW T u 0 r) (dr u 0 r)) ≤ C₀ * E₀ := by
      rw [intervalIntegral.integral_const_mul]
      refine mul_le_mul_of_nonneg_left ?_ hC₀_nn
      exact intervalIntegral.integral_mono_interval hδ.le hδT₀ le_rfl
        (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
            exact he_nn 0 ⟨le_rfl, hT₀.le⟩ r ⟨hr.1.le, hr.2⟩)
        hE₀_int
    exact hle1.trans hle2
  have hT3_slice : ∀ t ∈ Icc 0 T₀, |∫ r in δ..T₀, greenRhs T T₀ u t r| ≤ (2 * C₀ / T₀) * E₀ := by
    intro t ht
    have hzero_above : ∀ r ∈ Icc (T₀ - t) T₀, greenRhs T T₀ u t r = 0 := by
      intro r hr
      have hge : 7 / 8 ≤ t / T₀ + r / T₀ := by
        have h1 : 1 ≤ (t + r) / T₀ := (one_le_div hT₀).mpr (by linarith [hr.1])
        linarith [add_div t r T₀]
      simp [greenRhs, etaWave_t_eq_zero_of_ge hge, etaWave_r_eq_zero_of_ge hge]
    rcases le_or_gt (T₀ - t) δ with hle | hlt
    · have hz : ∫ r in δ..T₀, greenRhs T T₀ u t r = 0 := by
        rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun r hr ↦ by
            rw [uIcc_of_le hδT₀] at hr
            exact hzero_above r ⟨hle.trans hr.1, hr.2⟩, intervalIntegral.integral_zero]
      rw [hz, abs_zero]
      positivity
    · have het_cont : ContinuousOn (fun r ↦ r * timeEnergyDensity (dtW T u t r) (dr u t r))
          (uIcc 0 T₀) := by
        rw [uIcc_of_le hT₀.le]
        exact continuousOn_timeEnergy_line hT hT₀_le hu htl ht
      have het_int : IntervalIntegrable (fun r ↦ r * timeEnergyDensity (dtW T u t r) (dr u t r))
          volume 0 T₀ := het_cont.intervalIntegrable
      have hsub_le : T₀ - t ≤ T₀ := sub_le_self T₀ ht.1
      have hsplit : ∫ r in δ..T₀, greenRhs T T₀ u t r =
          ∫ r in δ..(T₀ - t), greenRhs T T₀ u t r := by
        obtain ⟨_, _, hPt_c, hQr_c⟩ := continuousOn_green_bundle hT hT₀ hT₀_le hδ hu htl
        have hPt_l := continuousOn_slice_right hPt_c ht
        have hQr_l := continuousOn_slice_right hQr_c ht
        have hrhs_l : ContinuousOn (fun r ↦ greenRhs T T₀ u t r) (Icc δ T₀) := by
          refine (hPt_l.sub hQr_l).neg.congr fun r hr ↦ ?_
          simp only [Pi.neg_apply, Pi.sub_apply]
          rw [greenPt_eq_greenQr_sub hT₀ htl hT₀_le ht (hδ.trans_le hr.1)]
          ring
        have hi1 : IntervalIntegrable (fun r ↦ greenRhs T T₀ u t r) volume δ (T₀ - t) :=
          (hrhs_l.mono (t := uIcc δ (T₀ - t)) (by
            rw [uIcc_of_le hlt.le]; exact Icc_subset_Icc_right hsub_le)).intervalIntegrable
        have hi2 : IntervalIntegrable (fun r ↦ greenRhs T T₀ u t r) volume (T₀ - t) T₀ :=
          (hrhs_l.mono (t := uIcc (T₀ - t) T₀) (by
            rw [uIcc_of_le hsub_le]; exact Icc_subset_Icc_left hlt.le)).intervalIntegrable
        have hz2 : ∫ r in (T₀ - t)..T₀, greenRhs T T₀ u t r = 0 := by
          rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun r hr ↦ by
              rw [uIcc_of_le hsub_le] at hr
              exact hzero_above r hr, intervalIntegral.integral_zero]
        rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2, hz2, add_zero]
      rw [hsplit]
      have h1 : |∫ r in δ..(T₀ - t), greenRhs T T₀ u t r| ≤
          ∫ r in δ..(T₀ - t), (2 * C₀ / T₀) * (r * timeEnergyDensity (dtW T u t r) (dr u t r)) := by
        rw [← Real.norm_eq_abs]
        exact intervalIntegral.norm_integral_le_of_norm_le hlt.le
          (Filter.Eventually.of_forall fun r hr ↦
            greenRhs_bound hT hT₀ hT₀_half hδ hC₀ hu htl hpde h0 ht
              ⟨hr.1.le, hr.2.trans hsub_le⟩)
          ((het_int.mono_set (by
            rw [uIcc_of_le hlt.le, uIcc_of_le hT₀.le]
            exact Icc_subset_Icc hδ.le hsub_le)).const_mul (2 * C₀ / T₀))
      have h2 : ∫ r in δ..(T₀ - t), (2 * C₀ / T₀) *
            (r * timeEnergyDensity (dtW T u t r) (dr u t r)) ≤
          (2 * C₀ / T₀) *
            ∫ r in (0 : ℝ)..(T₀ - t), r * timeEnergyDensity (dtW T u t r) (dr u t r) := by
        rw [intervalIntegral.integral_const_mul]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact intervalIntegral.integral_mono_interval hδ.le hlt.le le_rfl
          (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
              exact he_nn t ht r ⟨hr.1.le, hr.2.trans hsub_le⟩)
          (het_int.mono_set (by
            rw [uIcc_of_le (sub_nonneg.mpr ht.2), uIcc_of_le hT₀.le]
            exact Icc_subset_Icc_right hsub_le))
      have hcone := cone_timeEnergy_le_initial hT₀ hT₀_le hu htl hpde ht
      exact (h1.trans h2).trans (mul_le_mul_of_nonneg_left hcone (by positivity))
  have hT3 : |∫ t in (0 : ℝ)..T₀, ∫ r in δ..T₀, greenRhs T T₀ u t r| ≤ 2 * C₀ * E₀ := by
    have hnorm : |∫ t in (0 : ℝ)..T₀, ∫ r in δ..T₀, greenRhs T T₀ u t r| ≤
        ∫ _t in (0 : ℝ)..T₀, (2 * C₀ / T₀) * E₀ := by
      rw [← Real.norm_eq_abs]
      exact intervalIntegral.norm_integral_le_of_norm_le hT₀.le
        (Filter.Eventually.of_forall fun t ht ↦ hT3_slice t (Ioc_subset_Icc_self ht))
        intervalIntegrable_const
    have hconst : ∫ _t in (0 : ℝ)..T₀, (2 * C₀ / T₀) * E₀ = 2 * C₀ * E₀ := by
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      field_simp [hT₀.ne']
    exact hnorm.trans_eq hconst
  have hgreen := green_identity_delta hT hT₀ hT₀_half hδ hδT₀ hu htl hpde h0
  rw [hgreen]
  have habs1 := abs_sub
    ((-∫ r in δ..T₀, r * nonlinTimeFlux (dtW T u 0 r) (dr u 0 r) * etaWave 0 (r / T₀)) -
      (∫ t in (0 : ℝ)..δ, greenQ T T₀ u t δ))
    (∫ t in (0 : ℝ)..T₀, ∫ r in δ..T₀, greenRhs T T₀ u t r)
  have habs2 := abs_sub
    (-∫ r in δ..T₀, r * nonlinTimeFlux (dtW T u 0 r) (dr u 0 r) * etaWave 0 (r / T₀))
    (∫ t in (0 : ℝ)..δ, greenQ T T₀ u t δ)
  rw [abs_neg] at habs2
  linarith [habs1, habs2, hT1, hT3]

private lemma tendsto_bdry_integral_zero {C₀ T T₀ : ℝ} (hT : 0 < T) (hT₀ : 0 < T₀)
    (hT₀_half : T₀ ≤ T / 2)
    (hC₀ : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ ρ ∈ Ioc (0 : ℝ) 1,
      τ ≤ ρ ∨ (τ ≤ 1 / 4 ∧ ρ ≤ 1 / 4) →
        |etaWave τ ρ| ≤ C₀ ∧ |etaWave_t τ ρ| ≤ C₀ ∧ |etaWave_r τ ρ| ≤ C₀)
    {u : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 (Function.uncurry u) (Icc 0 T ×ˢ (univ : Set ℝ)))
    (htl : IsTimelike T u) :
    Tendsto (fun δ : ℝ ↦ |∫ t in (0 : ℝ)..δ, greenQ T T₀ u t δ|) (𝓝[>] 0) (𝓝 0) := by
  have hT₀_le : T₀ ≤ T := by linarith
  have hC₀_nn : 0 ≤ C₀ := (abs_nonneg _).trans (hC₀ 0 ⟨le_rfl, zero_le_one⟩ 1
    ⟨zero_lt_one, le_rfl⟩ (Or.inl zero_le_one)).1
  obtain ⟨hdt_c, hdr_c, _, _, _⟩ := radialProfile_cont_partials hT hu
  let R : Set (ℝ × ℝ) := Icc 0 T₀ ×ˢ Icc 0 T₀
  have hR_sub : R ⊆ Icc 0 T ×ˢ (univ : Set ℝ) := fun p hp ↦
    ⟨⟨hp.1.1, hp.1.2.trans hT₀_le⟩, mem_univ _⟩
  have hR_comp : IsCompact R := isCompact_Icc.prod isCompact_Icc
  have hdr_R : ContinuousOn (Function.uncurry (dr u)) R := hdr_c.mono hR_sub
  have hu_R : ContinuousOn (Function.uncurry u) R := hu.continuousOn.mono hR_sub
  have hdt_R : ContinuousOn (Function.uncurry (dtW T u)) R := hdt_c.mono hR_sub
  have hΔ_R : ContinuousOn (Function.uncurry (radialDelta T u)) R := by
    have heq : Function.uncurry (radialDelta T u) =
        fun p ↦ 1 + (Function.uncurry (dr u) p) ^ 2 - (Function.uncurry (dtW T u) p) ^ 2 := by
      ext p; exact radialDelta_def T u p.1 p.2
    rw [heq]
    exact (continuousOn_const.add (hdr_R.pow 2)).sub (hdt_R.pow 2)
  have hS_ne : ∀ p ∈ R, Real.sqrt (Function.uncurry (radialDelta T u) p) ≠ 0 := fun p hp ↦
    (Real.sqrt_pos.mpr
      ((isTimelike_iff T u).mp htl p.1 ⟨hp.1.1, hp.1.2.trans hT₀_le⟩ p.2 hp.2.1)).ne'
  have hB_R : ContinuousOn (fun p : ℝ × ℝ ↦
      Function.uncurry (dr u) p / Real.sqrt (Function.uncurry (radialDelta T u) p)) R :=
    hdr_R.div hΔ_R.sqrt hS_ne
  obtain ⟨M1, hM1⟩ := hR_comp.bddAbove_image hB_R.norm
  obtain ⟨M2, hM2⟩ := hR_comp.bddAbove_image hu_R.norm
  have hM1_nn : 0 ≤ M1 := (norm_nonneg _).trans
    (hM1 ⟨(0, 0), ⟨⟨le_rfl, hT₀.le⟩, ⟨le_rfl, hT₀.le⟩⟩, rfl⟩)
  have hM2_nn : 0 ≤ M2 := (norm_nonneg _).trans
    (hM2 ⟨(0, 0), ⟨⟨le_rfl, hT₀.le⟩, ⟨le_rfl, hT₀.le⟩⟩, rfl⟩)
  let K : ℝ := T₀ * M1 * C₀ + T₀ * (M2 + |u 0 0|) * (C₀ / T₀)
  have hbd_ev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), |∫ t in (0 : ℝ)..δ, greenQ T T₀ u t δ| ≤ K * δ := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < T₀ / 4 by positivity)] with δ hδ
    have hδ0 : 0 < δ := hδ.1
    have hδT₀ : δ ≤ T₀ := by linarith [hδ.2]
    have hpt : ∀ t ∈ Icc 0 δ, ‖greenQ T T₀ u t δ‖ ≤ K := by
      intro t ht
      have hp_mem : (t, δ) ∈ R := ⟨⟨ht.1, ht.2.trans hδT₀⟩, ⟨hδ0.le, hδT₀⟩⟩
      have hτ : t / T₀ ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg ht.1 hT₀.le, (div_le_one hT₀).mpr (ht.2.trans hδT₀)⟩
      have hρ : δ / T₀ ∈ Ioc (0 : ℝ) 1 := ⟨div_pos hδ0 hT₀, (div_le_one hT₀).mpr hδT₀⟩
      have hτ4 : t / T₀ ≤ 1 / 4 := (div_le_div_of_nonneg_right ht.2 hT₀.le).trans
        (by rw [div_le_div_iff₀ hT₀ (by norm_num)]; linarith [hδ.2])
      have hρ4 : δ / T₀ ≤ 1 / 4 := by
        rw [div_le_div_iff₀ hT₀ (by norm_num)]; linarith [hδ.2]
      obtain ⟨hη_bd, _, hηr_bd⟩ := hC₀ (t / T₀) hτ (δ / T₀) hρ (Or.inr ⟨hτ4, hρ4⟩)
      have hB_bd : |dr u t δ / Real.sqrt (radialDelta T u t δ)| ≤ M1 := by
        have h : ‖dr u t δ / Real.sqrt (radialDelta T u t δ)‖ ≤ M1 :=
          hM1 ⟨(t, δ), hp_mem, rfl⟩
        rwa [Real.norm_eq_abs] at h
      have hu_bd : |u t δ| ≤ M2 := by
        have h : ‖u t δ‖ ≤ M2 := hM2 ⟨(t, δ), hp_mem, rfl⟩
        rwa [Real.norm_eq_abs] at h
      have hv_bd : |u t δ - u 0 0| ≤ M2 + |u 0 0| :=
        (abs_sub (u t δ) (u 0 0)).trans (by linarith)
      have hηr_abs : |(1 / T₀) * etaWave_r (t / T₀) (δ / T₀)| ≤ C₀ / T₀ := by
        rw [abs_mul, abs_of_pos (one_div_pos.mpr hT₀)]
        simpa [one_div, div_eq_inv_mul] using
          mul_le_mul_of_nonneg_left hηr_bd (one_div_pos.mpr hT₀).le
      rw [Real.norm_eq_abs, greenQ]
      calc |(δ * dr u t δ / Real.sqrt (radialDelta T u t δ)) * etaWave (t / T₀) (δ / T₀) -
            δ * (u t δ - u 0 0) * ((1 / T₀) * etaWave_r (t / T₀) (δ / T₀))|
          ≤ |(δ * dr u t δ / Real.sqrt (radialDelta T u t δ)) * etaWave (t / T₀) (δ / T₀)| +
            |δ * (u t δ - u 0 0) * ((1 / T₀) * etaWave_r (t / T₀) (δ / T₀))| := abs_sub _ _
        _ = δ * |dr u t δ / Real.sqrt (radialDelta T u t δ)| * |etaWave (t / T₀) (δ / T₀)| +
            δ * |u t δ - u 0 0| * |(1 / T₀) * etaWave_r (t / T₀) (δ / T₀)| := by
              rw [show δ * dr u t δ / Real.sqrt (radialDelta T u t δ) =
                  δ * (dr u t δ / Real.sqrt (radialDelta T u t δ)) by ring,
                abs_mul, abs_mul, abs_of_pos hδ0, abs_mul, abs_mul, abs_of_pos hδ0]
        _ ≤ T₀ * M1 * C₀ + T₀ * (M2 + |u 0 0|) * (C₀ / T₀) := by
              refine add_le_add ?_ ?_
              · exact mul_le_mul (mul_le_mul hδT₀ hB_bd (abs_nonneg _) hT₀.le)
                  hη_bd (abs_nonneg _) (mul_nonneg hT₀.le hM1_nn)
              · exact mul_le_mul (mul_le_mul hδT₀ hv_bd (abs_nonneg _) hT₀.le)
                  hηr_abs (abs_nonneg _) (mul_nonneg hT₀.le (by positivity))
    rw [← Real.norm_eq_abs]
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := δ)
      (C := K) fun t ht ↦ hpt t (by rw [uIoc_of_le hδ0.le] at ht; exact Ioc_subset_Icc_self ht)
    simpa [abs_of_pos hδ0, mul_comm] using hle
  have hlim_top : Tendsto (fun δ : ℝ ↦ K * δ) (𝓝[>] 0) (𝓝 0) := by
    have h := (tendsto_const_nhds (x := K)).mul (tendsto_id : Tendsto (fun δ : ℝ ↦ δ) (𝓝 0) (𝓝 0))
    rw [mul_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_top
    (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _) hbd_ev

/-- Universal nonlinear initial-data inequality for any `C²` time-like solution of `(1.4)`
vanishing along the symmetry axis `r = 0`: for every `T₀ ∈ (0, T / 2]`,
`|∫₀^{T₀} r ((u(0,r) - u(0,0)) (1/T₀) η_τ(0, r/T₀) - u_t(0,r) η(0, r/T₀)) dr| ≤ 3 C₀ E₀`. -/
theorem initialData_ineq_of_origin_vanishing {C₀ T T₀ : ℝ} (hT : 0 < T) (hT₀ : 0 < T₀)
    (hT₀_half : T₀ ≤ T / 2)
    (hC₀ : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ ρ ∈ Ioc (0 : ℝ) 1,
      τ ≤ ρ ∨ (τ ≤ 1 / 4 ∧ ρ ≤ 1 / 4) →
        |etaWave τ ρ| ≤ C₀ ∧ |etaWave_t τ ρ| ≤ C₀ ∧ |etaWave_r τ ρ| ≤ C₀)
    {u : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 (Function.uncurry u) (Icc 0 T ×ˢ (univ : Set ℝ)))
    (htl : IsTimelike T u) (hpde : IsRadialExtremalEq T u)
    (h0 : ∀ t ∈ Icc 0 T, dtW T u t 0 = 0 ∧ dr u t 0 = 0) :
    |∫ r in (0 : ℝ)..T₀,
        r * ((u 0 r - u 0 0) * ((1 / T₀) * etaWave_t 0 (r / T₀)) -
          dtW T u 0 r * etaWave 0 (r / T₀))| ≤
      (3 * C₀) * ∫ r in (0 : ℝ)..T₀, r * timeEnergyDensity (dtW T u 0 r) (dr u 0 r) := by
  have h0T : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  obtain ⟨hdt_c, _, _, _, _⟩ := radialProfile_cont_partials hT hu
  let f : ℝ → ℝ := fun r ↦
    r * ((u 0 r - u 0 0) * ((1 / T₀) * etaWave_t 0 (r / T₀)) -
      dtW T u 0 r * etaWave 0 (r / T₀))
  have hf_cont : ContinuousOn f (Icc 0 T₀) := by
    have hu0 : ContinuousOn (fun r ↦ u 0 r - u 0 0) (Icc 0 T₀) :=
      (hu.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
        fun r _ ↦ ⟨h0T, mem_univ _⟩).sub continuousOn_const
    have hdt0 : ContinuousOn (fun r ↦ dtW T u 0 r) (Icc 0 T₀) :=
      hdt_c.comp (continuousOn_const.prodMk continuousOn_id) fun r _ ↦ ⟨h0T, mem_univ _⟩
    have hdiv : ContinuousOn (fun r ↦ r / T₀) (Icc 0 T₀) := continuousOn_id.div_const T₀
    have hmap : ∀ r ∈ Icc 0 T₀, r / T₀ ∈ Icc (0 : ℝ) 1 := fun r hr ↦
      ⟨div_nonneg hr.1 hT₀.le, (div_le_one hT₀).mpr hr.2⟩
    have hη0 : ContinuousOn (fun r ↦ etaWave 0 (r / T₀)) (Icc 0 T₀) :=
      continuousOn_etaWave_zero.comp hdiv hmap
    have hηt0 : ContinuousOn (fun r ↦ (1 / T₀) * etaWave_t 0 (r / T₀)) (Icc 0 T₀) :=
      continuousOn_const.mul (continuousOn_etaWave_t_zero.comp hdiv hmap)
    exact continuousOn_id.mul ((hu0.mul hηt0).sub (hdt0.mul hη0))
  have hf_intOn : IntegrableOn f (uIcc 0 T₀) := by
    rw [uIcc_of_le hT₀.le]
    exact hf_cont.integrableOn_compact isCompact_Icc
  have hf_int : IntervalIntegrable f volume 0 T₀ :=
    (by rwa [uIcc_of_le hT₀.le] : ContinuousOn f (uIcc 0 T₀)).intervalIntegrable
  have hprim : ContinuousOn (fun δ ↦ ∫ r in (0 : ℝ)..δ, f r) (Icc 0 T₀) := by
    simpa [uIcc_of_le hT₀.le] using
      intervalIntegral.continuousOn_primitive_interval (a := (0 : ℝ)) (b := T₀) hf_intOn
  have hLHS_lim : Tendsto (fun δ ↦ |∫ r in δ..T₀, f r|) (𝓝[>] 0)
      (𝓝 |∫ r in (0 : ℝ)..T₀, f r|) := by
    have heq : ∀ δ ∈ Ioo (0 : ℝ) T₀,
        ∫ r in δ..T₀, f r = (∫ r in (0 : ℝ)..T₀, f r) - ∫ r in (0 : ℝ)..δ, f r := by
      intro δ hδ
      have h0δ := hf_int.mono_set
        (by rw [uIcc_of_le hδ.1.le, uIcc_of_le hT₀.le]; exact Icc_subset_Icc_right hδ.2.le)
      have hδT := hf_int.mono_set
        (by rw [uIcc_of_le hδ.2.le, uIcc_of_le hT₀.le]; exact Icc_subset_Icc_left hδ.1.le)
      linarith [intervalIntegral.integral_add_adjacent_intervals h0δ hδT]
    have ht0 : Tendsto (fun δ ↦ ∫ r in (0 : ℝ)..δ, f r) (𝓝[>] 0) (𝓝 0) := by
      have hc0 := (hprim 0 ⟨le_rfl, hT₀.le⟩).tendsto
      have hle : 𝓝[>] (0 : ℝ) ≤ 𝓝[Icc 0 T₀] 0 :=
        nhdsWithin_le_iff.mpr (Filter.Eventually.mono (Ioo_mem_nhdsGT hT₀)
          fun x hx ↦ ⟨hx.1.le, hx.2.le⟩)
      simpa using hc0.mono_left hle
    have ht1 : Tendsto (fun δ ↦ (∫ r in (0 : ℝ)..T₀, f r) - ∫ r in (0 : ℝ)..δ, f r)
        (𝓝[>] 0) (𝓝 (∫ r in (0 : ℝ)..T₀, f r)) := by
      simpa using tendsto_const_nhds.sub ht0
    exact (ht1.congr' (Filter.Eventually.mono (Ioo_mem_nhdsGT hT₀) fun δ hδ ↦ (heq δ hδ).symm)).abs
  have hB_lim := tendsto_bdry_integral_zero hT hT₀ hT₀_half hC₀ hu htl
  have hRHS_lim : Tendsto (fun δ : ℝ ↦
      (3 * C₀) * (∫ r in (0 : ℝ)..T₀, r * timeEnergyDensity (dtW T u 0 r) (dr u 0 r)) +
        |∫ t in (0 : ℝ)..δ, greenQ T T₀ u t δ|)
      (𝓝[>] 0)
      (𝓝 ((3 * C₀) * ∫ r in (0 : ℝ)..T₀, r * timeEnergyDensity (dtW T u 0 r) (dr u 0 r))) := by
    have h := (tendsto_const_nhds (x :=
      (3 * C₀) * ∫ r in (0 : ℝ)..T₀, r * timeEnergyDensity (dtW T u 0 r) (dr u 0 r))).add hB_lim
    rwa [add_zero] at h
  have hineq_ev : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      |∫ r in δ..T₀, f r| ≤
        (3 * C₀) * (∫ r in (0 : ℝ)..T₀, r * timeEnergyDensity (dtW T u 0 r) (dr u 0 r)) +
          |∫ t in (0 : ℝ)..δ, greenQ T T₀ u t δ| := by
    filter_upwards [Ioo_mem_nhdsGT hT₀] with δ hδ
    exact initialData_ineq_delta hT hT₀ hT₀_half hδ.1 hδ.2.le hC₀ hu htl hpde h0
  exact le_of_tendsto_of_tendsto hLHS_lim hRHS_lim hineq_ev

end Papers.arxiv_2212_08828
