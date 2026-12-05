module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sheng Wang, Yi Zhou, "Global well-posedness
   for radial extremal hypersurface equation in $\left(1+3 \right)$-dimensional Minkowski
   space-time in critical Sobolev space", arXiv:2212.08828 (v1), https://arxiv.org/abs/2212.08828,
   DOI: https://doi.org/10.1007/s40818-025-00228-w. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_08828.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import all Papers.arxiv_2212_08828.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weighted Hardy–Sobolev Bounds and Nonlinear Energy Estimates

This module establishes three foundational analytical components for the radial extremal
hypersurface equation in $(1+3)$-dimensional Minkowski space-time:

1. Weighted Hardy–Sobolev $L^\infty$ embeddings on $[0, \infty)$ and the forced origin-vanishing
   criterion $g(0) = 0$ for functions in $H^1_{\mathrm{rad}}(\mathbb{R}^2)$.
2. The exact nonlinear radial-direction energy density and flux satisfying the dissipative
   identity $(E)_r - (F)_t \le 0$, yielding uniqueness in backward light-cone diamonds from
   vanishing along the center $r = 0$.
3. The exact nonlinear time-direction energy density and flux satisfying the conservation law
   $(r e)_t = (r p)_r$, finite propagation speed on light cones, and pointwise domination of
   the nonlinear fluxes by the energy density.
-/

public section

namespace Papers.arxiv_2212_08828

open MeasureTheory Set Filter Topology

/-! ### Part A: Weighted Hardy–Sobolev L∞ Bounds and Origin Vanishing -/

/-- Any function continuous at `0` from the right with finite `H¹_rad` norm must vanish at `0`. -/
theorem eval_zero_eq_zero_of_memH1Rad {g : ℝ → ℝ}
    (hcont : ContinuousWithinAt g (Ici 0) 0) (hmem : MemH1Rad g) :
    g 0 = 0 := by
  by_contra hne
  have hpos : 0 < |g 0| / 2 := by positivity
  rw [Metric.continuousWithinAt_iff] at hcont
  obtain ⟨δ, hδ_pos, hδ⟩ := hcont (|g 0| / 2) hpos
  let δ' : ℝ := δ / 2
  have hδ'_pos : 0 < δ' := half_pos hδ_pos
  have hbound : ∀ r ∈ Ioc (0 : ℝ) δ',
      ‖(g 0 ^ 2 / 4) * r⁻¹‖ ≤ r * (deriv g r) ^ 2 + (g r) ^ 2 / r := by
    intro r hr
    have hr_pos : 0 < r := hr.1
    have hdist : dist r 0 < δ := by
      simpa [Real.dist_eq, abs_of_pos hr_pos] using hr.2.trans_lt (half_lt_self hδ_pos)
    have hgr := hδ hr_pos.le hdist
    rw [Real.dist_eq] at hgr
    have hlow : |g 0| / 2 ≤ |g r| := by
      have htri : |g 0| ≤ |g r| + |g r - g 0| := by
        calc |g 0| = |g r - (g r - g 0)| := by ring_nf
        _ ≤ |g r| + |g r - g 0| := abs_sub _ _
      linarith
    have hsq_low : g 0 ^ 2 / 4 ≤ g r ^ 2 := by
      have hsq : (|g 0| / 2) ^ 2 ≤ |g r| ^ 2 := pow_le_pow_left₀ (by positivity) hlow 2
      have h4 : (|g 0| / 2) ^ 2 = g 0 ^ 2 / 4 := by rw [div_pow, sq_abs]; norm_num
      rwa [h4, sq_abs] at hsq
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ (g 0 ^ 2 / 4) * r⁻¹)]
    calc (g 0 ^ 2 / 4) * r⁻¹ = (g 0 ^ 2 / 4) / r := by ring
      _ ≤ (g r) ^ 2 / r := div_le_div_of_nonneg_right hsq_low hr_pos.le
      _ ≤ r * (deriv g r) ^ 2 + (g r) ^ 2 / r := by
        have : 0 ≤ r * (deriv g r) ^ 2 := by positivity
        linarith
  have hmem_Ioc : IntegrableOn (fun r : ℝ ↦ r * (deriv g r) ^ 2 + (g r) ^ 2 / r)
      (Ioc 0 δ') :=
    ((memH1Rad_iff g).mp hmem).mono_set Ioc_subset_Ioi_self
  have hmeas : AEStronglyMeasurable (fun r : ℝ ↦ (g 0 ^ 2 / 4) * r⁻¹)
      (volume.restrict (Ioc 0 δ')) :=
    (continuousOn_const.fun_mul
      (continuousOn_id.inv₀ fun r (hr : r ∈ Ioc 0 δ') ↦ hr.1.ne')).aestronglyMeasurable
      measurableSet_Ioc
  have hint_scaled : IntegrableOn (fun r : ℝ ↦ (g 0 ^ 2 / 4) * r⁻¹) (Ioc 0 δ') :=
    hmem_Ioc.mono' hmeas <| by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      exact hbound r hr
  have hc_ne : g 0 ^ 2 / 4 ≠ 0 := by positivity
  have hint_inv : IntegrableOn (fun r : ℝ ↦ r⁻¹) (Ioc 0 δ') :=
    IntegrableOn.congr_fun (hint_scaled.const_mul (g 0 ^ 2 / 4)⁻¹)
      (fun r _ ↦ by field_simp [hc_ne]) measurableSet_Ioc
  have hint_ivl : IntervalIntegrable (fun r : ℝ ↦ r⁻¹) volume 0 δ' :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hδ'_pos.le).mpr hint_inv
  rw [intervalIntegrable_inv_iff, uIcc_of_le hδ'_pos.le] at hint_ivl
  rcases hint_ivl with h0 | h0
  · exact hδ'_pos.ne h0
  · exact h0 ⟨le_rfl, hδ'_pos.le⟩

/-- Pointwise weighted Hardy–Sobolev `L∞` bound on `[0, ∞)` for functions in `H¹_rad`
vanishing at `0`. -/
theorem sq_le_h1RadNormSq {g : ℝ → ℝ}
    (hcont : ContinuousOn g (Ici 0))
    (hdiff : ∀ r > 0, DifferentiableAt ℝ g r)
    (hc_deriv : ContinuousOn (deriv g) (Ioi 0))
    (h0 : g 0 = 0)
    (hmem : MemH1Rad g) :
    ∀ r ≥ 0, (g r) ^ 2 ≤ h1RadNormSq g := by
  intro r hr
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · rw [h0]; simpa using h1RadNormSq_nonneg g
  · have hbound_delta : ∀ δ ∈ Ioo 0 r, (g r) ^ 2 - (g δ) ^ 2 ≤ h1RadNormSq g := by
      intro δ hδ
      have hsub : Icc δ r ⊆ Ioi 0 := fun s hs ↦ hδ.1.trans_le hs.1
      have hsub_uIcc : uIcc δ r ⊆ Ioi 0 := by simpa [uIcc_of_le hδ.2.le] using hsub
      have hderiv_sq : ∀ s ∈ uIcc δ r,
          HasDerivAt (fun x ↦ (g x) ^ 2) (2 * g s * deriv g s) s := fun s hs ↦ by
        convert ((hdiff s (hsub_uIcc hs)).hasDerivAt).fun_pow 2 using 1; ring
      have hcont_prod : ContinuousOn (fun s ↦ 2 * g s * deriv g s) (uIcc δ r) := by
        rw [uIcc_of_le hδ.2.le]
        exact (continuousOn_const.fun_mul (hcont.mono (fun s hs ↦ (hsub hs).le))).fun_mul
          (hc_deriv.mono hsub)
      have hftc : ∫ s in δ..r, 2 * g s * deriv g s = (g r) ^ 2 - (g δ) ^ 2 :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_sq hcont_prod.intervalIntegrable
      have hint_rhs : IntervalIntegrable
          (fun s ↦ s * (deriv g s) ^ 2 + (g s) ^ 2 / s) volume δ r := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hδ.2.le]
        exact ((memH1Rad_iff g).mp hmem).mono_set (fun s hs ↦ hδ.1.trans hs.1)
      have hmono : ∫ s in δ..r, 2 * g s * deriv g s ≤
          ∫ s in δ..r, (s * (deriv g s) ^ 2 + (g s) ^ 2 / s) := by
        refine intervalIntegral.integral_mono_on hδ.2.le
          hcont_prod.intervalIntegrable hint_rhs fun s hs ↦ ?_
        have hs_pos : 0 < s := hsub hs
        have hsq : 0 ≤ (s * deriv g s - g s) ^ 2 / s := by positivity
        have hid : s * (deriv g s) ^ 2 + (g s) ^ 2 / s - 2 * g s * deriv g s =
            (s * deriv g s - g s) ^ 2 / s := by field_simp [hs_pos.ne']; ring
        linarith
      have hle_norm : ∫ s in δ..r, (s * (deriv g s) ^ 2 + (g s) ^ 2 / s) ≤ h1RadNormSq g := by
        rw [intervalIntegral.integral_of_le hδ.2.le, h1RadNormSq_def]
        refine integral_mono_measure
          (Measure.restrict_mono (show Ioc δ r ⊆ Ioi 0 from fun s hs ↦ hδ.1.trans hs.1) le_rfl)
          ?_ ((memH1Rad_iff g).mp hmem)
        refine ae_restrict_of_forall_mem measurableSet_Ioi fun s hs ↦ ?_
        have hs_le : 0 ≤ s := le_of_lt hs
        positivity
      linarith
    have htend_g : Tendsto g (𝓝[>] 0) (𝓝 0) := by
      have ht : Tendsto g (𝓝[Ici 0] 0) (𝓝 0) := by
        simpa [h0] using (hcont 0 (mem_Ici.mpr le_rfl)).tendsto
      exact ht.mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
    have htend : Tendsto (fun δ ↦ (g r) ^ 2 - (g δ) ^ 2) (𝓝[>] 0) (𝓝 ((g r) ^ 2)) := by
      simpa using tendsto_const_nhds.sub (htend_g.pow 2)
    exact le_of_tendsto htend (Filter.eventually_of_mem (Ioo_mem_nhdsGT hr_pos) hbound_delta)

/-- Pointwise weighted Hardy–Sobolev `L∞` bound on `[0, ∞)` for the radial derivative of a `C²`
function in `H²_rad` with `g'(0) = 0`. -/
theorem deriv_sq_le_h2RadNormSq {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ 2 g (Ici 0))
    (h0 : deriv g 0 = 0)
    (hmem : MemH2Rad g) :
    ∀ r ≥ 0, (deriv g r) ^ 2 ≤ h2RadNormSq g := by
  let h : ℝ → ℝ := derivWithin g (Ici 0)
  have heq_Ioi : ∀ r ∈ Ioi (0 : ℝ), h r = deriv g r := fun r hr ↦
    derivWithin_of_mem_nhds (Ici_mem_nhds hr)
  have heq_deriv_Ioi : ∀ r ∈ Ioi (0 : ℝ), deriv h r = deriv (deriv g) r := fun r hr ↦
    Filter.EventuallyEq.deriv_eq <|
      Filter.eventually_of_mem (Ioi_mem_nhds hr) (fun ρ hρ ↦ heq_Ioi ρ hρ)
  have hc1 : ContDiffOn ℝ 1 h (Ici 0) :=
    ((hg.fderivWithin (uniqueDiffOn_Ici 0) (m := 1) (by decide)).clm_apply
      (contDiffOn_const (c := (1 : ℝ)))).congr fun _ _ ↦ rfl
  have hc_deriv_h : ContinuousOn (deriv h) (Ioi 0) := by
    have hfd : ContinuousOn (fun r ↦ fderivWithin ℝ h (Ici 0) r 1) (Ici 0) :=
      (hc1.fderivWithin (uniqueDiffOn_Ici 0) (m := 0) (by decide)).continuousOn.clm_apply
        continuousOn_const
    refine (hfd.mono Ioi_subset_Ici_self).congr fun r hr ↦ ?_
    have hd := (hc1.differentiableOn (by decide) r hr.le).hasFDerivWithinAt
    exact (hd.hasFDerivAt (Ici_mem_nhds hr)).hasDerivAt.deriv.trans
      (by rw [hd.fderivWithin (uniqueDiffOn_Ici 0 r hr.le)])
  have hmem_h : MemH1Rad h := by
    rw [memH1Rad_iff]
    refine ((memH2Rad_iff g).mp hmem).congr_fun (fun r hr ↦ ?_) measurableSet_Ioi
    rw [heq_Ioi r hr, heq_deriv_Ioi r hr]
  have hh0 : h 0 = 0 :=
    eval_zero_eq_zero_of_memH1Rad (hc1.continuousOn 0 (mem_Ici.mpr le_rfl)) hmem_h
  have hnorm_eq : h1RadNormSq h = h2RadNormSq g := by
    rw [h1RadNormSq_def, h2RadNormSq_def]
    exact setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ by
      rw [heq_Ioi r hr, heq_deriv_Ioi r hr]
  have hbound := sq_le_h1RadNormSq hc1.continuousOn
    (fun r hr ↦ (hc1.differentiableOn (by decide) r hr.le).differentiableAt (Ici_mem_nhds hr))
    hc_deriv_h hh0 hmem_h
  intro r hr
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · rw [h0]; simpa using h2RadNormSq_nonneg g
  · simpa [heq_Ioi r hr_pos, hnorm_eq] using hbound r hr

/-! ### Helper Calculus, Continuity, and Integral Lemmas -/

private lemma contDiffOn_dtW_dr {u : ℝ → ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hu : ContDiffOn ℝ 2 (Function.uncurry u) (Icc 0 T ×ˢ (univ : Set ℝ))) :
    ContDiffOn ℝ 1 (Function.uncurry (dtW T u)) (Icc 0 T ×ˢ (univ : Set ℝ)) ∧
    ContDiffOn ℝ 1 (Function.uncurry (dr u)) (Icc 0 T ×ˢ (univ : Set ℝ)) := by
  have huniq_t : UniqueDiffOn ℝ (Icc 0 T) := uniqueDiffOn_Icc hT
  have huniq : UniqueDiffOn ℝ (Icc 0 T ×ˢ (univ : Set ℝ)) := huniq_t.prod uniqueDiffOn_univ
  have hfderiv_c1 : ContDiffOn ℝ 1
      (fderivWithin ℝ (Function.uncurry u) (Icc 0 T ×ˢ univ)) (Icc 0 T ×ˢ univ) :=
    hu.fderivWithin huniq (m := 1) (by decide)
  have hdt_eq : ∀ p ∈ Icc 0 T ×ˢ (univ : Set ℝ),
      Function.uncurry (dtW T u) p =
        fderivWithin ℝ (Function.uncurry u) (Icc 0 T ×ˢ univ) p (1, 0) := by
    intro p hp
    have hdf := (hu.differentiableOn (by decide) p hp).hasFDerivWithinAt
    have hm : HasDerivWithinAt (fun s ↦ (s, p.2)) (1, 0) (Icc 0 T) p.1 :=
      (hasDerivWithinAt_id p.1 (Icc 0 T)).prodMk (hasDerivWithinAt_const p.1 (Icc 0 T) p.2)
    have hc := hdf.comp_hasDerivWithinAt p.1 hm
      (fun s (hs : s ∈ Icc 0 T) ↦ (⟨hs, mem_univ p.2⟩ : (s, p.2) ∈ Icc 0 T ×ˢ (univ : Set ℝ)))
    change HasDerivWithinAt (fun s ↦ u s p.2) _ (Icc 0 T) p.1 at hc
    rw [Function.uncurry_apply_pair, dtW_def]
    exact hc.derivWithin (huniq_t p.1 hp.1)
  have hdr_eq : ∀ p ∈ Icc 0 T ×ˢ (univ : Set ℝ),
      Function.uncurry (dr u) p =
        fderivWithin ℝ (Function.uncurry u) (Icc 0 T ×ˢ univ) p (0, 1) := by
    intro p hp
    have hdf := (hu.differentiableOn (by decide) p hp).hasFDerivWithinAt
    have hm : HasDerivAt (fun ρ ↦ (p.1, ρ)) (0, 1) p.2 :=
      (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
    have hc := hasDerivWithinAt_univ.mp (hdf.comp_hasDerivWithinAt p.2
      (hm.hasDerivWithinAt (s := univ))
      (fun ρ _ ↦ (⟨hp.1, mem_univ ρ⟩ : (p.1, ρ) ∈ Icc 0 T ×ˢ (univ : Set ℝ))))
    change HasDerivAt (fun ρ ↦ u p.1 ρ) _ p.2 at hc
    rw [Function.uncurry_apply_pair, dr_def]
    exact hc.deriv
  exact ⟨(hfderiv_c1.clm_apply (contDiffOn_const (c := ((1 : ℝ), (0 : ℝ))))).congr hdt_eq,
    (hfderiv_c1.clm_apply (contDiffOn_const (c := ((0 : ℝ), (1 : ℝ))))).congr hdr_eq⟩

private lemma hasDerivAt_dtW_dr_along {u : ℝ → ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hu : ContDiffOn ℝ 2 (Function.uncurry u) (Icc 0 T ×ˢ (univ : Set ℝ)))
    {γ : ℝ → ℝ × ℝ} {x₀ v₁ v₂ : ℝ}
    (hγ : HasDerivAt γ (v₁, v₂) x₀)
    (ht : (γ x₀).1 ∈ Ioo 0 T) :
    HasDerivAt (fun x ↦ dtW T u (γ x).1 (γ x).2)
      (v₁ * dttW T u (γ x₀).1 (γ x₀).2 + v₂ * dtrW T u (γ x₀).1 (γ x₀).2) x₀ ∧
    HasDerivAt (fun x ↦ dr u (γ x).1 (γ x).2)
      (v₁ * dtrW T u (γ x₀).1 (γ x₀).2 + v₂ * drr u (γ x₀).1 (γ x₀).2) x₀ := by
  obtain ⟨hdt_c1, hdr_c1⟩ := contDiffOn_dtW_dr hT hu
  obtain ⟨_, _, hdtt, hdr_t, hdtr, hdrr⟩ := radialProfile_partials hT hu
  have hnhds : Icc 0 T ×ˢ (univ : Set ℝ) ∈ 𝓝 (γ x₀) :=
    prod_mem_nhds (Icc_mem_nhds ht.1 ht.2) univ_mem
  have ht_icc : (γ x₀).1 ∈ Icc 0 T := ⟨ht.1.le, ht.2.le⟩
  have hnhds_t : Icc 0 T ∈ 𝓝 (γ x₀).1 := Icc_mem_nhds ht.1 ht.2
  have hdiff_dt : DifferentiableAt ℝ (Function.uncurry (dtW T u)) (γ x₀) :=
    (hdt_c1.differentiableOn (by decide) (γ x₀) ⟨ht_icc, mem_univ _⟩).differentiableAt hnhds
  have hdiff_dr : DifferentiableAt ℝ (Function.uncurry (dr u)) (γ x₀) :=
    (hdr_c1.differentiableOn (by decide) (γ x₀) ⟨ht_icc, mem_univ _⟩).differentiableAt hnhds
  let L₁ := fderiv ℝ (Function.uncurry (dtW T u)) (γ x₀)
  let L₂ := fderiv ℝ (Function.uncurry (dr u)) (γ x₀)
  have hm₁ : HasDerivAt (fun s ↦ (s, (γ x₀).2)) (1, 0) (γ x₀).1 :=
    (hasDerivAt_id' (γ x₀).1).prodMk (hasDerivAt_const (γ x₀).1 (γ x₀).2)
  have hm₂ : HasDerivAt (fun ρ ↦ ((γ x₀).1, ρ)) (0, 1) (γ x₀).2 :=
    (hasDerivAt_const (γ x₀).2 (γ x₀).1).prodMk (hasDerivAt_id' (γ x₀).2)
  have hL₁_10 : L₁ (1, 0) = dttW T u (γ x₀).1 (γ x₀).2 :=
    (hdiff_dt.hasFDerivAt.comp_hasDerivAt_of_eq (γ x₀).1 hm₁ rfl).unique
      ((hdtt (γ x₀).1 ht_icc (γ x₀).2).hasDerivAt hnhds_t)
  have hL₁_01 : L₁ (0, 1) = dtrW T u (γ x₀).1 (γ x₀).2 :=
    (hdiff_dt.hasFDerivAt.comp_hasDerivAt_of_eq (γ x₀).2 hm₂ rfl).unique
      (hdtr (γ x₀).1 ht_icc (γ x₀).2)
  have hL₂_10 : L₂ (1, 0) = dtrW T u (γ x₀).1 (γ x₀).2 :=
    (hdiff_dr.hasFDerivAt.comp_hasDerivAt_of_eq (γ x₀).1 hm₁ rfl).unique
      ((hdr_t (γ x₀).1 ht_icc (γ x₀).2).hasDerivAt hnhds_t)
  have hL₂_01 : L₂ (0, 1) = drr u (γ x₀).1 (γ x₀).2 :=
    (hdiff_dr.hasFDerivAt.comp_hasDerivAt_of_eq (γ x₀).2 hm₂ rfl).unique
      (hdrr (γ x₀).1 ht_icc (γ x₀).2)
  have hv : (v₁, v₂) = v₁ • ((1 : ℝ), (0 : ℝ)) + v₂ • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  have h₁ : HasDerivAt (fun x ↦ dtW T u (γ x).1 (γ x).2) (L₁ (v₁, v₂)) x₀ :=
    hdiff_dt.hasFDerivAt.comp_hasDerivAt x₀ hγ
  have h₂ : HasDerivAt (fun x ↦ dr u (γ x).1 (γ x).2) (L₂ (v₁, v₂)) x₀ :=
    hdiff_dr.hasFDerivAt.comp_hasDerivAt x₀ hγ
  rw [hv, map_add, map_smul, map_smul, hL₁_10, hL₁_01, smul_eq_mul, smul_eq_mul] at h₁
  rw [hv, map_add, map_smul, map_smul, hL₂_10, hL₂_01, smul_eq_mul, smul_eq_mul] at h₂
  exact ⟨h₁, h₂⟩

private lemma continuousOn_partials_comp {α : Type*} [TopologicalSpace α]
    {u : ℝ → ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hu : ContDiffOn ℝ 2 (Function.uncurry u) (Icc 0 T ×ˢ (univ : Set ℝ)))
    {φ : α → ℝ × ℝ} {s : Set α} (hφ : ContinuousOn φ s)
    (hmaps : ∀ x ∈ s, (φ x).1 ∈ Icc 0 T) :
    ContinuousOn (fun x ↦ dtW T u (φ x).1 (φ x).2) s ∧
    ContinuousOn (fun x ↦ dr u (φ x).1 (φ x).2) s ∧
    ContinuousOn (fun x ↦ dttW T u (φ x).1 (φ x).2) s ∧
    ContinuousOn (fun x ↦ dtrW T u (φ x).1 (φ x).2) s ∧
    ContinuousOn (fun x ↦ drr u (φ x).1 (φ x).2) s := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := radialProfile_cont_partials hT hu
  have hsub : ∀ x ∈ s, φ x ∈ Icc 0 T ×ˢ (univ : Set ℝ) := fun x hx ↦ ⟨hmaps x hx, mem_univ _⟩
  exact ⟨h1.comp hφ hsub, h2.comp hφ hsub, h3.comp hφ hsub, h4.comp hφ hsub, h5.comp hφ hsub⟩

private lemma hasDerivAt_sub_mul (a b x : ℝ) :
    HasDerivAt (fun t ↦ a - b * t) (-b) x := by
  convert (hasDerivAt_const x a).fun_sub ((hasDerivAt_id' x).const_mul b) using 1
  ring

private lemma integral_scale_shift (f : ℝ → ℝ) (a d : ℝ) :
    ∫ t in a..(a + d), f t = ∫ s in (0 : ℝ)..1, d * f (a + s * d) := by
  have hc := intervalIntegral.smul_integral_comp_add_mul f d a (a := 0) (b := 1)
  simp only [smul_eq_mul, mul_zero, add_zero, mul_one] at hc
  rw [← intervalIntegral.integral_const_mul] at hc
  exact hc.symm.trans (intervalIntegral.integral_congr fun s _ ↦ by simp [mul_comm])

private lemma div_sqrt_deriv_alg (S D0 N0 N' Dh : ℝ) (hS2 : S ^ 2 = D0) (hS : S ≠ 0) :
    (N' * S - N0 * ((2 * Dh) / (2 * S))) / S ^ 2 = (N' * D0 - N0 * Dh) / (D0 * S) := by
  subst hS2; field_simp [hS]

private lemma hasDerivWithinAt_div_sqrt {N D : ℝ → ℝ} {N' Dhalf' : ℝ} {s : Set ℝ} {x₀ : ℝ}
    (hN : HasDerivWithinAt N N' s x₀) (hD : HasDerivWithinAt D (2 * Dhalf') s x₀)
    (hDpos : 0 < D x₀) :
    HasDerivWithinAt (fun x ↦ N x / Real.sqrt (D x))
      ((N' * D x₀ - N x₀ * Dhalf') / (D x₀ * Real.sqrt (D x₀))) s x₀ := by
  have hS_ne : Real.sqrt (D x₀) ≠ 0 := (Real.sqrt_pos.mpr hDpos).ne'
  convert hN.fun_div (hD.sqrt hDpos.ne') hS_ne using 1
  exact (div_sqrt_deriv_alg _ _ _ _ _ (Real.sq_sqrt hDpos.le) hS_ne).symm

private lemma hasDerivWithinAt_radialDelta_pair {f g : ℝ → ℝ} {f' g' : ℝ} {s : Set ℝ} {x₀ : ℝ}
    (hf : HasDerivWithinAt f f' s x₀) (hg : HasDerivWithinAt g g' s x₀) :
    HasDerivWithinAt (fun x ↦ 1 + (g x) ^ 2 - (f x) ^ 2)
      (2 * (g x₀ * g' - f x₀ * f')) s x₀ := by
  have h1 : HasDerivWithinAt (fun x ↦ (g x) ^ 2) (2 * g x₀ * g') s x₀ := by
    convert hg.fun_pow 2 using 1; ring
  have h2 : HasDerivWithinAt (fun x ↦ (f x) ^ 2) (2 * f x₀ * f') s x₀ := by
    convert hf.fun_pow 2 using 1; ring
  convert ((hasDerivWithinAt_const x₀ s (1 : ℝ)).fun_add h1).fun_sub h2 using 1
  ring

private lemma continuousOn_radialDelta_fn {α : Type*} [TopologicalSpace α]
    {f g : α → ℝ} {s : Set α} (hf : ContinuousOn f s) (hg : ContinuousOn g s) :
    ContinuousOn (fun x ↦ 1 + (g x) ^ 2 - (f x) ^ 2) s :=
  (continuousOn_const.fun_add (hg.fun_pow 2)).fun_sub (hf.fun_pow 2)

private lemma continuousOn_intervalIntegral_zero_one {a b : ℝ} {K : ℝ → ℝ → ℝ}
    (hK : ContinuousOn (Function.uncurry K) (Icc a b ×ˢ Icc 0 1)) :
    ContinuousOn (fun x ↦ ∫ s in (0 : ℝ)..1, K x s) (Icc a b) := by
  intro x₀ hx₀
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).bddAbove_image hK.norm
  refine intervalIntegral.continuousWithinAt_of_dominated_interval
    (bound := fun _ ↦ M) ?_ ?_ intervalIntegrable_const ?_
  · filter_upwards [self_mem_nhdsWithin] with x hx
    have hcont_s : ContinuousOn (K x) (Icc 0 1) :=
      hK.comp (continuousOn_const.prodMk continuousOn_id) (fun s hs ↦ ⟨hx, hs⟩)
    rw [uIoc_of_le zero_le_one]
    exact (hcont_s.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  · filter_upwards [self_mem_nhdsWithin] with x hx
    filter_upwards with s hs
    rw [uIoc_of_le zero_le_one] at hs
    exact hM ⟨(x, s), ⟨hx, Ioc_subset_Icc_self hs⟩, rfl⟩
  · filter_upwards with s hs
    rw [uIoc_of_le zero_le_one] at hs
    have hcont_x : ContinuousOn (fun x ↦ K x s) (Icc a b) :=
      hK.comp (continuousOn_id.prodMk continuousOn_const)
        (fun x hx ↦ ⟨hx, Ioc_subset_Icc_self hs⟩)
    exact hcont_x x₀ hx₀

private lemma hasDerivAt_intervalIntegral_zero_one {a b x₀ : ℝ}
    (hx₀ : x₀ ∈ Ioo a b) {K K' : ℝ → ℝ → ℝ}
    (hK : ContinuousOn (Function.uncurry K) (Icc a b ×ˢ Icc 0 1))
    (hK' : ContinuousOn (Function.uncurry K') (Icc a b ×ˢ Icc 0 1))
    (hdiff : ∀ x ∈ Ioo a b, ∀ s ∈ Ioc (0 : ℝ) 1, HasDerivAt (fun y ↦ K y s) (K' x s) x) :
    HasDerivAt (fun x ↦ ∫ s in (0 : ℝ)..1, K x s) (∫ s in (0 : ℝ)..1, K' x₀ s) x₀ := by
  let a' : ℝ := (a + x₀) / 2
  let b' : ℝ := (x₀ + b) / 2
  have ha' : a < a' := by dsimp [a']; linarith [hx₀.1]
  have hx₀_a' : a' < x₀ := by dsimp [a']; linarith [hx₀.1]
  have hx₀_b' : x₀ < b' := by dsimp [b']; linarith [hx₀.2]
  have hb' : b' < b := by dsimp [b']; linarith [hx₀.2]
  have hsub_icc : Icc a' b' ⊆ Ioo a b := fun x hx ↦ ⟨ha'.trans_le hx.1, hx.2.trans_lt hb'⟩
  have hsub_outer : Icc a' b' ⊆ Icc a b := hsub_icc.trans Ioo_subset_Icc_self
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).bddAbove_image
    ((hK'.norm).mono (Set.prod_mono_left hsub_outer))
  have hs_mem : Icc a' b' ∈ 𝓝 x₀ := Icc_mem_nhds hx₀_a' hx₀_b'
  have hF_meas : ∀ᶠ x in 𝓝 x₀,
      AEStronglyMeasurable (K x) (volume.restrict (uIoc (0 : ℝ) 1)) := by
    filter_upwards [hs_mem] with x hx
    have hcont_s : ContinuousOn (K x) (Icc 0 1) :=
      hK.comp (continuousOn_const.prodMk continuousOn_id) (fun s hs ↦ ⟨hsub_outer hx, hs⟩)
    rw [uIoc_of_le zero_le_one]
    exact (hcont_s.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hF_int : IntervalIntegrable (K x₀) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le zero_le_one]
    exact hK.comp (continuousOn_const.prodMk continuousOn_id)
      (fun s hs ↦ ⟨⟨hx₀.1.le, hx₀.2.le⟩, hs⟩)
  have hF'_meas : AEStronglyMeasurable (K' x₀) (volume.restrict (uIoc (0 : ℝ) 1)) := by
    have hcont_s : ContinuousOn (K' x₀) (Icc 0 1) :=
      hK'.comp (continuousOn_const.prodMk continuousOn_id)
        (fun s hs ↦ ⟨⟨hx₀.1.le, hx₀.2.le⟩, hs⟩)
    rw [uIoc_of_le zero_le_one]
    exact (hcont_s.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have h_bound : ∀ᵐ s ∂volume, s ∈ uIoc (0 : ℝ) 1 → ∀ x ∈ Icc a' b', ‖K' x s‖ ≤ M := by
    filter_upwards with s hs x hx
    rw [uIoc_of_le zero_le_one] at hs
    exact hM ⟨(x, s), ⟨hx, Ioc_subset_Icc_self hs⟩, rfl⟩
  have h_diff' : ∀ᵐ s ∂volume, s ∈ uIoc (0 : ℝ) 1 → ∀ x ∈ Icc a' b',
      HasDerivAt (fun y ↦ K y s) (K' x s) x := by
    filter_upwards with s hs x hx
    rw [uIoc_of_le zero_le_one] at hs
    exact hdiff x (hsub_icc hx) s hs
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le hs_mem hF_meas
    hF_int hF'_meas h_bound intervalIntegrable_const h_diff').2

private lemma eqOn_zero_of_intervalIntegral_eq_zero {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hcont : ContinuousOn f (Icc a b)) (hnn : ∀ x ∈ Icc a b, 0 ≤ f x)
    (hint : ∫ x in a..b, f x = 0) :
    ∀ x ∈ Icc a b, f x = 0 := by
  have heq_Ioo : EqOn f 0 (Ioo a b) := by
    intro x hx
    by_contra hne
    have hpos : 0 < f x := lt_of_le_of_ne (hnn x (Ioo_subset_Icc_self hx)) (Ne.symm hne)
    have hca : ContinuousAt f x := (hcont x (Ioo_subset_Icc_self hx)).continuousAt
      (Icc_mem_nhds hx.1 hx.2)
    obtain ⟨ε, hε_pos, hε⟩ := Metric.eventually_nhds_iff.mp (hca.eventually (Ioi_mem_nhds hpos))
    let δ : ℝ := min (ε / 2) (min ((x - a) / 2) ((b - x) / 2))
    have hδ_pos : 0 < δ := by
      simp only [δ, lt_min_iff]
      exact ⟨half_pos hε_pos, by linarith [hx.1], by linarith [hx.2]⟩
    have hsub_supp : Ioo (x - δ) (x + δ) ⊆ Function.support f ∩ Ioc a b := by
      intro y hy
      have h1 : δ ≤ (x - a) / 2 := (min_le_right _ _).trans (min_le_left _ _)
      have h2 : δ ≤ (b - x) / 2 := (min_le_right _ _).trans (min_le_right _ _)
      have h3 : δ ≤ ε / 2 := min_le_left _ _
      have hdist : dist y x < ε := by
        rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith [hy.1], by linarith [hy.2, hε_pos]⟩
      exact ⟨Function.mem_support.mpr (hε hdist).ne', ⟨by linarith [hy.1], by linarith [hy.2]⟩⟩
    have hfi : IntervalIntegrable f volume a b :=
      (by rwa [uIcc_of_le hab.le] : ContinuousOn f (uIcc a b)).intervalIntegrable
    have h0 : 0 ≤ᵐ[volume.restrict (uIoc a b)] f := by
      rw [uIoc_of_le hab.le]
      exact ae_restrict_of_forall_mem measurableSet_Ioc fun y hy ↦ hnn y (Ioc_subset_Icc_self hy)
    have hpos_int : 0 < ∫ y in a..b, f y := by
      rw [intervalIntegral.integral_pos_iff_support_of_nonneg_ae' h0 hfi]
      refine ⟨hab, ?_⟩
      have hm : 0 < volume (Ioo (x - δ) (x + δ)) := by
        rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (by linarith)
      exact hm.trans_le (measure_mono hsub_supp)
    linarith
  have hcl : Icc a b ⊆ closure (Ioo a b) := by rw [closure_Ioo hab.ne]
  exact fun x hx ↦ heq_Ioo.of_subset_closure hcont
    (continuous_zero : Continuous (0 : ℝ → ℝ)).continuousOn Ioo_subset_Icc_self hcl hx

/-! ### Part B: Exact Nonlinear Radial-Direction Energy and Diamond Vanishing -/

/-- Radial-direction nonlinear energy density `E(a, b) = 1 - (1 - a²) / √(1 + b² - a²)`. -/
noncomputable def radEnergyDensity (a b : ℝ) : ℝ :=
  1 - (1 - a ^ 2) / Real.sqrt (1 + b ^ 2 - a ^ 2)

/-- Radial-direction nonlinear energy flux `F(a, b) = a b / √(1 + b² - a²)`. -/
noncomputable def radEnergyFlux (a b : ℝ) : ℝ :=
  a * b / Real.sqrt (1 + b ^ 2 - a ^ 2)

lemma radEnergyDensity_def (a b : ℝ) :
    radEnergyDensity a b = 1 - (1 - a ^ 2) / Real.sqrt (1 + b ^ 2 - a ^ 2) := by rfl

lemma radEnergyFlux_def (a b : ℝ) :
    radEnergyFlux a b = a * b / Real.sqrt (1 + b ^ 2 - a ^ 2) := by rfl

/-- When `|a| < 1`, the radial energy density dominates the absolute radial flux. -/
theorem radEnergyDensity_sub_abs_flux_nonneg {a b : ℝ} (ha : |a| < 1) :
    |radEnergyFlux a b| ≤ radEnergyDensity a b := by
  have ha2 : a ^ 2 < 1 := by nlinarith [abs_lt.mp ha]
  have hΔ : 0 < 1 + b ^ 2 - a ^ 2 := by nlinarith [sq_nonneg b]
  have hS : 0 < Real.sqrt (1 + b ^ 2 - a ^ 2) := Real.sqrt_pos.mpr hΔ
  rw [radEnergyFlux_def, radEnergyDensity_def, abs_div, abs_of_pos hS]
  have hsq : ((1 - a ^ 2) + |a * b|) ^ 2 ≤ 1 + b ^ 2 - a ^ 2 := by
    rcases le_or_gt 0 (a * b) with hab | hab
    · rw [abs_of_nonneg hab]; nlinarith [sq_nonneg (b - a)]
    · rw [abs_of_neg hab]; nlinarith [sq_nonneg (b + a)]
  have hdiv : ((1 - a ^ 2) + |a * b|) / Real.sqrt (1 + b ^ 2 - a ^ 2) ≤ 1 :=
    (div_le_one hS).mpr (Real.le_sqrt_of_sq_le hsq)
  linarith [show ((1 - a ^ 2) + |a * b|) / Real.sqrt (1 + b ^ 2 - a ^ 2) =
      (1 - a ^ 2) / Real.sqrt (1 + b ^ 2 - a ^ 2) +
        |a * b| / Real.sqrt (1 + b ^ 2 - a ^ 2) by ring]

/-- Nonnegativity of the radial energy density for `|a| < 1`. -/
theorem radEnergyDensity_nonneg {a b : ℝ} (ha : |a| < 1) :
    0 ≤ radEnergyDensity a b :=
  (abs_nonneg _).trans (radEnergyDensity_sub_abs_flux_nonneg ha)

/-- Characterization of zero radial energy density for `|a| < 1`. -/
theorem radEnergyDensity_eq_zero_iff {a b : ℝ} (ha : |a| < 1) :
    radEnergyDensity a b = 0 ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro h
    have ha2 : a ^ 2 < 1 := by nlinarith [abs_lt.mp ha]
    have hΔ : 0 < 1 + b ^ 2 - a ^ 2 := by nlinarith [sq_nonneg b]
    have hS : 0 < Real.sqrt (1 + b ^ 2 - a ^ 2) := Real.sqrt_pos.mpr hΔ
    rw [radEnergyDensity_def] at h
    have hS_eq : Real.sqrt (1 + b ^ 2 - a ^ 2) = 1 - a ^ 2 :=
      ((div_eq_one_iff_eq hS.ne').mp (by linarith)).symm
    have hsq : 1 + b ^ 2 - a ^ 2 = (1 - a ^ 2) ^ 2 := by rw [← Real.sq_sqrt hΔ.le, hS_eq]
    have hsum : b ^ 2 + a ^ 2 * (1 - a ^ 2) = 0 := by linarith
    have hb2 : b ^ 2 = 0 := by nlinarith [sq_nonneg b, sq_nonneg a]
    have ha_mul : a ^ 2 * (1 - a ^ 2) = 0 := by linarith
    rcases mul_eq_zero.mp ha_mul with ha_sq | h1a
    · exact ⟨sq_eq_zero_iff.mp ha_sq, sq_eq_zero_iff.mp hb2⟩
    · linarith
  · rintro ⟨rfl, rfl⟩
    simp [radEnergyDensity_def]

private noncomputable abbrev radEnergyDerivVal (a b a' b' : ℝ) : ℝ :=
  (a * a' * (1 + 2 * b ^ 2 - a ^ 2) + (1 - a ^ 2) * b * b') /
    ((1 + b ^ 2 - a ^ 2) * Real.sqrt (1 + b ^ 2 - a ^ 2))

private lemma continuousOn_radEnergyDensity_fn {α : Type*} [TopologicalSpace α]
    {f g : α → ℝ} {s : Set α} (hf : ContinuousOn f s) (hg : ContinuousOn g s)
    (hΔ : ∀ x ∈ s, 0 < 1 + (g x) ^ 2 - (f x) ^ 2) :
    ContinuousOn (fun x ↦ radEnergyDensity (f x) (g x)) s := by
  have hS_ne : ∀ x ∈ s, Real.sqrt (1 + (g x) ^ 2 - (f x) ^ 2) ≠ 0 :=
    fun x hx ↦ (Real.sqrt_pos.mpr (hΔ x hx)).ne'
  have hc : ContinuousOn
      (fun x ↦ 1 - (1 - (f x) ^ 2) / Real.sqrt (1 + (g x) ^ 2 - (f x) ^ 2)) s :=
    continuousOn_const.fun_sub
      ((continuousOn_const.fun_sub (hf.fun_pow 2)).div
        (continuousOn_radialDelta_fn hf hg).sqrt hS_ne)
  exact hc.congr fun x _ ↦ radEnergyDensity_def _ _

private lemma continuousOn_radEnergyDerivVal {α : Type*} [TopologicalSpace α]
    {f g f' g' : α → ℝ} {s : Set α}
    (hf : ContinuousOn f s) (hg : ContinuousOn g s)
    (hf' : ContinuousOn f' s) (hg' : ContinuousOn g' s)
    (hΔ : ∀ x ∈ s, 0 < 1 + (g x) ^ 2 - (f x) ^ 2) :
    ContinuousOn (fun x ↦ radEnergyDerivVal (f x) (g x) (f' x) (g' x)) s := by
  have hΔ_c := continuousOn_radialDelta_fn hf hg
  have hden_ne : ∀ x ∈ s,
      (1 + (g x) ^ 2 - (f x) ^ 2) * Real.sqrt (1 + (g x) ^ 2 - (f x) ^ 2) ≠ 0 :=
    fun x hx ↦ mul_ne_zero (hΔ x hx).ne' (Real.sqrt_pos.mpr (hΔ x hx)).ne'
  have h1 : ContinuousOn (fun x ↦ 1 + 2 * (g x) ^ 2 - (f x) ^ 2) s :=
    (continuousOn_const.fun_add (continuousOn_const.fun_mul (hg.fun_pow 2))).fun_sub
      (hf.fun_pow 2)
  have h2 : ContinuousOn (fun x ↦ 1 - (f x) ^ 2) s :=
    continuousOn_const.fun_sub (hf.fun_pow 2)
  exact (((hf.fun_mul hf').fun_mul h1).fun_add ((h2.fun_mul hg).fun_mul hg')).div
    (hΔ_c.fun_mul hΔ_c.sqrt) hden_ne

private lemma hasDerivWithinAt_radEnergyDensity_pair {f g : ℝ → ℝ} {f' g' : ℝ} {s : Set ℝ}
    {x₀ : ℝ} (hf : HasDerivWithinAt f f' s x₀) (hg : HasDerivWithinAt g g' s x₀)
    (hΔ : 0 < 1 + (g x₀) ^ 2 - (f x₀) ^ 2) :
    HasDerivWithinAt (fun x ↦ radEnergyDensity (f x) (g x))
      (radEnergyDerivVal (f x₀) (g x₀) f' g') s x₀ := by
  have h1 : HasDerivWithinAt (fun x ↦ 1 - (f x) ^ 2) (-2 * f x₀ * f') s x₀ := by
    convert (hasDerivWithinAt_const x₀ s (1 : ℝ)).fun_sub (hf.fun_pow 2) using 1; ring
  have hdiv := hasDerivWithinAt_div_sqrt h1 (hasDerivWithinAt_radialDelta_pair hf hg) hΔ
  have hsub := (hasDerivWithinAt_const x₀ s (1 : ℝ)).fun_sub hdiv
  have heq : (fun x ↦ radEnergyDensity (f x) (g x)) =
      (fun x ↦ 1 - (1 - (f x) ^ 2) / Real.sqrt (1 + (g x) ^ 2 - (f x) ^ 2)) :=
    funext fun x ↦ radEnergyDensity_def _ _
  rw [heq]
  convert hsub using 1
  dsimp only [radEnergyDerivVal]
  rw [zero_sub, ← neg_div]
  congr 1
  ring

private lemma hasDerivAt_radEnergyDensity_pair {f g : ℝ → ℝ} {f' g' x₀ : ℝ}
    (hf : HasDerivAt f f' x₀) (hg : HasDerivAt g g' x₀) (hΔ : 0 < 1 + (g x₀) ^ 2 - (f x₀) ^ 2) :
    HasDerivAt (fun x ↦ radEnergyDensity (f x) (g x))
      (radEnergyDerivVal (f x₀) (g x₀) f' g') x₀ :=
  hasDerivWithinAt_univ.mp
    (hasDerivWithinAt_radEnergyDensity_pair hf.hasDerivWithinAt hg.hasDerivWithinAt hΔ)

private lemma hasDerivWithinAt_radEnergyFlux_time {u : ℝ → ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hu : ContDiffOn ℝ 2 (Function.uncurry u) (Icc 0 T ×ˢ (univ : Set ℝ)))
    {t r : ℝ} (ht : t ∈ Icc 0 T) (hΔ : 0 < radialDelta T u t r) :
    HasDerivWithinAt (fun s ↦ radEnergyFlux (dtW T u s r) (dr u s r))
      ((dr u t r * dttW T u t r * (1 + (dr u t r) ^ 2) +
        dtW T u t r * dtrW T u t r * (1 - (dtW T u t r) ^ 2)) /
        (radialDelta T u t r * Real.sqrt (radialDelta T u t r))) (Icc 0 T) t := by
  obtain ⟨_, _, hdtt, hdr_t, _, _⟩ := radialProfile_partials hT hu
  have ha := hdtt t ht r
  have hb := hdr_t t ht r
  have hΔ' : 0 < 1 + (dr u t r) ^ 2 - (dtW T u t r) ^ 2 := by simpa [radialDelta_def] using hΔ
  have hnum : HasDerivWithinAt (fun s ↦ dtW T u s r * dr u s r)
      (dttW T u t r * dr u t r + dtW T u t r * dtrW T u t r) (Icc 0 T) t := by
    convert ha.fun_mul hb using 1
  have hdiv := hasDerivWithinAt_div_sqrt hnum (hasDerivWithinAt_radialDelta_pair ha hb) hΔ'
  have heq : (fun s ↦ radEnergyFlux (dtW T u s r) (dr u s r)) =
      (fun s ↦ dtW T u s r * dr u s r / Real.sqrt (1 + (dr u s r) ^ 2 - (dtW T u s r) ^ 2)) :=
    funext fun s ↦ radEnergyFlux_def _ _
  rw [heq]
  convert hdiv using 1
  rw [radialDelta_def]
  congr 1
  ring

/-- Pointwise radial-direction energy-flux dissipation identity for `C²` solutions of the
quasilinear radial extremal hypersurface equation. -/
theorem hasDeriv_radEnergyDensity_sub_flux {u : ℝ → ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hu : ContDiffOn ℝ 2 (Function.uncurry u) (Icc 0 T ×ˢ (univ : Set ℝ)))
    (hpde : IsQuasilinearRadialEq T u)
    {t r : ℝ} (ht : t ∈ Icc 0 T) (hr : 0 < r) (hΔ : 0 < radialDelta T u t r) :
    deriv (fun ρ ↦ radEnergyDensity (dtW T u t ρ) (dr u t ρ)) r -
      derivWithin (fun s ↦ radEnergyFlux (dtW T u s r) (dr u s r)) (Icc 0 T) t =
    -(dr u t r) ^ 2 / (r * Real.sqrt (radialDelta T u t r)) := by
  obtain ⟨_, _, _, _, hdtr, hdrr⟩ := radialProfile_partials hT hu
  have hΔ' : 0 < 1 + (dr u t r) ^ 2 - (dtW T u t r) ^ 2 := by simpa [radialDelta_def] using hΔ
  have hEr := (hasDerivAt_radEnergyDensity_pair (hdtr t ht r) (hdrr t ht r) hΔ').deriv
  have hFt := (hasDerivWithinAt_radEnergyFlux_time hT hu ht hΔ).derivWithin
    (uniqueDiffOn_Icc hT t ht)
  rw [hEr, hFt]
  dsimp only [radEnergyDerivVal]
  rw [← radialDelta_def]
  have hnum : r * ((dtW T u t r * dtrW T u t r * (1 + 2 * (dr u t r) ^ 2 - (dtW T u t r) ^ 2) +
      (1 - (dtW T u t r) ^ 2) * dr u t r * drr u t r) -
      (dr u t r * dttW T u t r * (1 + (dr u t r) ^ 2) +
        dtW T u t r * dtrW T u t r * (1 - (dtW T u t r) ^ 2))) =
      -(dr u t r) ^ 2 * radialDelta T u t r := by
    have hq' : r * ((1 - (dtW T u t r) ^ 2) * drr u t r - dttW T u t r * (1 + (dr u t r) ^ 2) +
        2 * dtW T u t r * dr u t r * dtrW T u t r) = -(dr u t r) * radialDelta T u t r := by
      linarith [hpde t ht r hr]
    calc
      _ = dr u t r * (r * ((1 - (dtW T u t r) ^ 2) * drr u t r -
          dttW T u t r * (1 + (dr u t r) ^ 2) + 2 * dtW T u t r * dr u t r * dtrW T u t r)) := by
        ring
      _ = _ := by rw [hq']; ring
  have hS_ne : Real.sqrt (radialDelta T u t r) ≠ 0 := (Real.sqrt_pos.mpr hΔ).ne'
  field_simp [hS_ne, hΔ.ne', hr.ne']
  calc
    _ = r * ((dtW T u t r * dtrW T u t r * (1 + 2 * (dr u t r) ^ 2 - (dtW T u t r) ^ 2) +
        (1 - (dtW T u t r) ^ 2) * dr u t r * drr u t r) -
        (dr u t r * dttW T u t r * (1 + (dr u t r) ^ 2) +
          dtW T u t r * dtrW T u t r * (1 - (dtW T u t r) ^ 2))) := by ring
    _ = _ := by rw [hnum]; ring

private lemma radEnergy_antitoneOn_subinterval {u : ℝ → ℝ → ℝ} {T ρ₀ ρ₁ : ℝ} (hT : 0 < T)
    (hu : ContDiffOn ℝ 2 (Function.uncurry u) (Icc 0 T ×ˢ (univ : Set ℝ)))
    (hpde : IsQuasilinearRadialEq T u)
    (hρ₀ : 0 ≤ ρ₀) (hρ₁ : ρ₁ ≤ T / 2)
    (hbound : ∀ r ∈ Icc ρ₀ ρ₁, ∀ t ∈ Icc r (T - r), |dtW T u t r| < 1) :
    AntitoneOn (fun r ↦ ∫ t in r..(T - r), radEnergyDensity (dtW T u t r) (dr u t r))
      (Icc ρ₀ ρ₁) := by
  let E : ℝ → ℝ → ℝ := fun t r ↦ radEnergyDensity (dtW T u t r) (dr u t r)
  let F : ℝ → ℝ → ℝ := fun t r ↦ radEnergyFlux (dtW T u t r) (dr u t r)
  let G : ℝ → ℝ := fun r ↦ ∫ t in r..(T - r), E t r
  let K : ℝ → ℝ → ℝ := fun r s ↦ (T - 2 * r) * E (r + s * (T - 2 * r)) r
  have hG_eq : ∀ r : ℝ, G r = ∫ s in (0 : ℝ)..1, K r s := fun r ↦ by
    simpa [G, K, show r + (T - 2 * r) = T - r by ring] using
      integral_scale_shift (fun t ↦ E t r) r (T - 2 * r)
  have hmaps : ∀ r ∈ Icc ρ₀ ρ₁, ∀ s ∈ Icc (0 : ℝ) 1,
      r + s * (T - 2 * r) ∈ Icc r (T - r) := fun r hr s hs ↦ by
    have h2r : 0 ≤ T - 2 * r := by linarith [hr.2, hρ₁]
    exact ⟨by nlinarith [hs.1, h2r], by nlinarith [hs.2, h2r]⟩
  have hmaps_T : ∀ r ∈ Icc ρ₀ ρ₁, ∀ s ∈ Icc (0 : ℝ) 1,
      r + s * (T - 2 * r) ∈ Icc 0 T := fun r hr s hs ↦
    ⟨(hρ₀.trans hr.1).trans (hmaps r hr s hs).1,
      (hmaps r hr s hs).2.trans (sub_le_self T (hρ₀.trans hr.1))⟩
  have hΔ_pos : ∀ r ∈ Icc ρ₀ ρ₁, ∀ t ∈ Icc r (T - r), 0 < radialDelta T u t r :=
    fun r hr t ht ↦ by
      have ha2 : (dtW T u t r) ^ 2 < 1 := by nlinarith [abs_lt.mp (hbound r hr t ht)]
      rw [radialDelta_def]; nlinarith [sq_nonneg (dr u t r)]
  let E_t : ℝ → ℝ → ℝ := fun t r ↦
    radEnergyDerivVal (dtW T u t r) (dr u t r) (dttW T u t r) (dtrW T u t r)
  let E_r : ℝ → ℝ → ℝ := fun t r ↦
    radEnergyDerivVal (dtW T u t r) (dr u t r) (dtrW T u t r) (drr u t r)
  let φ : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1 + p.2 * (T - 2 * p.1), p.1)
  obtain ⟨hdt_c, hdr_c, hdtt_c, hdtr_c, hdrr_c⟩ :=
    continuousOn_partials_comp hT hu (by fun_prop : Continuous φ).continuousOn
      (fun p hp ↦ hmaps_T p.1 (mem_prod.mp hp).1 p.2 (mem_prod.mp hp).2)
  have hΔ_bd_p : ∀ p ∈ Icc ρ₀ ρ₁ ×ˢ Icc (0 : ℝ) 1,
      0 < 1 + (dr u (φ p).1 (φ p).2) ^ 2 - (dtW T u (φ p).1 (φ p).2) ^ 2 := fun p hp ↦ by
    have ⟨hp1, hp2⟩ := mem_prod.mp hp
    simpa [radialDelta_def] using hΔ_pos p.1 hp1 (φ p).1 (hmaps p.1 hp1 p.2 hp2)
  have hE_c := continuousOn_radEnergyDensity_fn hdt_c hdr_c hΔ_bd_p
  have hK_cont : ContinuousOn (Function.uncurry K) (Icc ρ₀ ρ₁ ×ˢ Icc 0 1) :=
    (by fun_prop : ContinuousOn (fun p : ℝ × ℝ ↦ T - 2 * p.1)
      (Icc ρ₀ ρ₁ ×ˢ Icc 0 1)).fun_mul hE_c
  have hG_cont : ContinuousOn G (Icc ρ₀ ρ₁) :=
    (continuousOn_intervalIntegral_zero_one hK_cont).congr fun r _ ↦ hG_eq r
  let K' : ℝ → ℝ → ℝ := fun r s ↦
    -2 * E (r + s * (T - 2 * r)) r +
      (T - 2 * r) * ((1 - 2 * s) * E_t (r + s * (T - 2 * r)) r + E_r (r + s * (T - 2 * r)) r)
  have hK'_cont : ContinuousOn (Function.uncurry K') (Icc ρ₀ ρ₁ ×ˢ Icc 0 1) :=
    (continuousOn_const.fun_mul hE_c).fun_add
      ((by fun_prop : ContinuousOn (fun p : ℝ × ℝ ↦ T - 2 * p.1)
        (Icc ρ₀ ρ₁ ×ˢ Icc 0 1)).fun_mul
        (((by fun_prop : ContinuousOn (fun p : ℝ × ℝ ↦ 1 - 2 * p.2)
          (Icc ρ₀ ρ₁ ×ˢ Icc 0 1)).fun_mul
          (continuousOn_radEnergyDerivVal hdt_c hdr_c hdtt_c hdtr_c hΔ_bd_p)).fun_add
          (continuousOn_radEnergyDerivVal hdt_c hdr_c hdtr_c hdrr_c hΔ_bd_p)))
  have hG_deriv : ∀ r₀ ∈ interior (Icc ρ₀ ρ₁),
      HasDerivWithinAt G (∫ s in (0 : ℝ)..1, K' r₀ s) (interior (Icc ρ₀ ρ₁)) r₀ := by
    intro r₀ hr₀
    rw [interior_Icc] at hr₀
    have hdiff_K : ∀ r ∈ Ioo ρ₀ ρ₁, ∀ s ∈ Ioc (0 : ℝ) 1,
        HasDerivAt (fun ρ ↦ K ρ s) (K' r s) r := by
      intro r hr s hs
      have hr_icc : r ∈ Icc ρ₀ ρ₁ := Ioo_subset_Icc_self hr
      have h2r : 0 < T - 2 * r := by linarith [hr.2, hρ₁]
      let t := r + s * (T - 2 * r)
      have ht_Ioo : t ∈ Ioo 0 T :=
        ⟨by nlinarith [hρ₀, hr.1, hs.1, h2r], by nlinarith [hρ₀, hr.1, hs.2, h2r]⟩
      have hΔ' : 0 < 1 + (dr u t r) ^ 2 - (dtW T u t r) ^ 2 := by
        simpa [radialDelta_def] using
          hΔ_pos r hr_icc t (hmaps r hr_icc s (Ioc_subset_Icc_self hs))
      have h1 : HasDerivAt (fun ρ ↦ ρ + s * (T - 2 * ρ)) (1 - 2 * s) r := by
        convert (hasDerivAt_id' r).fun_add ((hasDerivAt_sub_mul T 2 r).const_mul s) using 1
        ring
      obtain ⟨ha, hb⟩ := hasDerivAt_dtW_dr_along hT hu (h1.prodMk (hasDerivAt_id' r)) ht_Ioo
      have hE_d := hasDerivAt_radEnergyDensity_pair ha hb hΔ'
      convert (hasDerivAt_sub_mul T 2 r).fun_mul hE_d using 1
      dsimp only [K', E, E_t, E_r, t]; ring
    have hderiv_raw := hasDerivAt_intervalIntegral_zero_one hr₀ hK_cont hK'_cont hdiff_K
    exact (hderiv_raw.congr_of_eventuallyEq
      (Eventually.of_forall fun r ↦ hG_eq r)).hasDerivWithinAt
  have hG_nonpos : ∀ r₀ ∈ interior (Icc ρ₀ ρ₁), ∫ s in (0 : ℝ)..1, K' r₀ s ≤ 0 := by
    intro r₀ hr₀
    rw [interior_Icc] at hr₀
    have hr₀_icc : r₀ ∈ Icc ρ₀ ρ₁ := Ioo_subset_Icc_self hr₀
    have hr₀_pos : 0 < r₀ := hρ₀.trans_lt hr₀.1
    have hr₀_lt_Tr : r₀ < T - r₀ := by linarith [hr₀.2, hρ₁]
    have hftc_s : ∀ s ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun σ ↦ (1 - 2 * σ) * E (r₀ + σ * (T - 2 * r₀)) r₀)
          (-2 * E (r₀ + s * (T - 2 * r₀)) r₀ +
            (T - 2 * r₀) * (1 - 2 * s) * E_t (r₀ + s * (T - 2 * r₀)) r₀) s := by
      intro s hs
      rw [uIcc_of_le zero_le_one] at hs
      let t := r₀ + s * (T - 2 * r₀)
      have ht_mem : t ∈ Icc r₀ (T - r₀) := hmaps r₀ hr₀_icc s hs
      have ht_Ioo : t ∈ Ioo 0 T := ⟨hr₀_pos.trans_le ht_mem.1, by linarith [ht_mem.2]⟩
      have hΔ' : 0 < 1 + (dr u t r₀) ^ 2 - (dtW T u t r₀) ^ 2 := by
        simpa [radialDelta_def] using hΔ_pos r₀ hr₀_icc t ht_mem
      have h1 : HasDerivAt (fun σ ↦ r₀ + σ * (T - 2 * r₀)) (T - 2 * r₀) s := by
        convert (hasDerivAt_const s r₀).fun_add
          ((hasDerivAt_id' s).mul_const (T - 2 * r₀)) using 1
        ring
      obtain ⟨ha, hb⟩ := hasDerivAt_dtW_dr_along hT hu (h1.prodMk (hasDerivAt_const s r₀)) ht_Ioo
      have hE_d := hasDerivAt_radEnergyDensity_pair ha hb hΔ'
      convert (hasDerivAt_sub_mul 1 2 s).fun_mul hE_d using 1
      dsimp only [E, E_t, t]; ring
    obtain ⟨hdt_s, hdr_s, hdtt_s, hdtr_s, _⟩ := continuousOn_partials_comp hT hu
      (φ := fun s ↦ (r₀ + s * (T - 2 * r₀), r₀)) (s := Icc 0 1) (by fun_prop)
      (fun s hs ↦ hmaps_T r₀ hr₀_icc s hs)
    have hΔ_bd_s : ∀ s ∈ Icc (0 : ℝ) 1,
        0 < 1 + (dr u (r₀ + s * (T - 2 * r₀)) r₀) ^ 2 -
          (dtW T u (r₀ + s * (T - 2 * r₀)) r₀) ^ 2 := fun s hs ↦ by
      simpa [radialDelta_def] using hΔ_pos r₀ hr₀_icc _ (hmaps r₀ hr₀_icc s hs)
    have hcont_bdry : ContinuousOn (fun s ↦ -2 * E (r₀ + s * (T - 2 * r₀)) r₀ +
        (T - 2 * r₀) * (1 - 2 * s) * E_t (r₀ + s * (T - 2 * r₀)) r₀) (uIcc (0 : ℝ) 1) := by
      rw [uIcc_of_le zero_le_one]
      exact (continuousOn_const.fun_mul
        (continuousOn_radEnergyDensity_fn hdt_s hdr_s hΔ_bd_s)).fun_add
        ((continuousOn_const.fun_mul
          (by fun_prop : ContinuousOn (fun s : ℝ ↦ 1 - 2 * s) (Icc 0 1))).fun_mul
          (continuousOn_radEnergyDerivVal hdt_s hdr_s hdtt_s hdtr_s hΔ_bd_s))
    have hint_bdry : ∫ s in (0 : ℝ)..1, (-2 * E (r₀ + s * (T - 2 * r₀)) r₀ +
        (T - 2 * r₀) * (1 - 2 * s) * E_t (r₀ + s * (T - 2 * r₀)) r₀) =
        -E (T - r₀) r₀ - E r₀ r₀ := by
      have hres :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt hftc_s hcont_bdry.intervalIntegrable
      convert hres using 1
      ring_nf
    have hsubT_t : ∀ t ∈ Icc r₀ (T - r₀), (t, r₀).1 ∈ Icc 0 T := fun t ht ↦
      ⟨hr₀_pos.le.trans ht.1, ht.2.trans (sub_le_self T hr₀_pos.le)⟩
    obtain ⟨hdt_t, hdr_t, _, hdtr_t, hdrr_t⟩ := continuousOn_partials_comp hT hu
      (φ := fun t ↦ (t, r₀)) (s := Icc r₀ (T - r₀)) (by fun_prop) hsubT_t
    have hΔ_bd_t : ∀ t ∈ Icc r₀ (T - r₀),
        0 < 1 + (dr u t r₀) ^ 2 - (dtW T u t r₀) ^ 2 := fun t ht ↦ by
      simpa [radialDelta_def] using hΔ_pos r₀ hr₀_icc t ht
    have hcont_Er : ContinuousOn (fun t ↦ E_r t r₀) (Icc r₀ (T - r₀)) :=
      continuousOn_radEnergyDerivVal hdt_t hdr_t hdtr_t hdrr_t hΔ_bd_t
    have hint_Er_cov : ∫ s in (0 : ℝ)..1, (T - 2 * r₀) * E_r (r₀ + s * (T - 2 * r₀)) r₀ =
        ∫ t in r₀..(T - r₀), E_r t r₀ := by
      simpa [show r₀ + (T - 2 * r₀) = T - r₀ by ring] using
        (integral_scale_shift (fun t ↦ E_r t r₀) r₀ (T - 2 * r₀)).symm
    have hcont_Er_s : ContinuousOn (fun s ↦ (T - 2 * r₀) * E_r (r₀ + s * (T - 2 * r₀)) r₀)
        (Icc 0 1) :=
      continuousOn_const.fun_mul
        (hcont_Er.comp (by fun_prop) (fun s hs ↦ hmaps r₀ hr₀_icc s hs))
    have hK'_split : ∫ s in (0 : ℝ)..1, K' r₀ s =
        (∫ t in r₀..(T - r₀), E_r t r₀) + (-E (T - r₀) r₀ - E r₀ r₀) := by
      have hadd := intervalIntegral.integral_add
        ((hcont_Er_s.mono (by rw [uIcc_of_le zero_le_one])).intervalIntegrable (μ := volume))
        hcont_bdry.intervalIntegrable
      rw [← hint_Er_cov, ← hint_bdry, ← hadd]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      dsimp only [K']; ring
    have hFt_hasDeriv : ∀ t ∈ uIcc r₀ (T - r₀),
        HasDerivAt (fun s ↦ F s r₀)
          (E_r t r₀ + (dr u t r₀) ^ 2 / (r₀ * Real.sqrt (radialDelta T u t r₀))) t := by
      intro t ht
      rw [uIcc_of_le hr₀_lt_Tr.le] at ht
      have ht_Ioo : t ∈ Ioo 0 T := ⟨hr₀_pos.trans_le ht.1, by linarith [ht.2]⟩
      have ht_T : t ∈ Icc 0 T := Ioo_subset_Icc_self ht_Ioo
      have hΔ : 0 < radialDelta T u t r₀ := hΔ_pos r₀ hr₀_icc t ht
      have hFt_w := hasDerivWithinAt_radEnergyFlux_time hT hu ht_T hΔ
      have hFt_d := hFt_w.hasDerivAt (Icc_mem_nhds ht_Ioo.1 ht_Ioo.2)
      have hΔ' : 0 < 1 + (dr u t r₀) ^ 2 - (dtW T u t r₀) ^ 2 := by
        simpa [radialDelta_def] using hΔ
      obtain ⟨_, _, _, _, hdtr, hdrr⟩ := radialProfile_partials hT hu
      have h1 := (hasDerivAt_radEnergyDensity_pair (hdtr t ht_T r₀) (hdrr t ht_T r₀) hΔ').deriv
      have h2 := hasDeriv_radEnergyDensity_sub_flux hT hu hpde ht_T hr₀_pos hΔ
      rw [neg_div] at h2
      have hEr_eq : E_r t r₀ = deriv (fun ρ ↦ radEnergyDensity (dtW T u t ρ) (dr u t ρ)) r₀ :=
        h1.symm
      have heq_d : derivWithin (fun s ↦ F s r₀) (Icc 0 T) t =
          (dr u t r₀ * dttW T u t r₀ * (1 + (dr u t r₀) ^ 2) +
            dtW T u t r₀ * dtrW T u t r₀ * (1 - (dtW T u t r₀) ^ 2)) /
            (radialDelta T u t r₀ * Real.sqrt (radialDelta T u t r₀)) :=
        hFt_w.derivWithin (uniqueDiffOn_Icc hT t ht_T)
      dsimp only [F] at heq_d
      convert hFt_d using 1
      rw [hEr_eq]
      linarith [h2, heq_d]
    have hcont_diss : ContinuousOn
        (fun t ↦ (dr u t r₀) ^ 2 / (r₀ * Real.sqrt (radialDelta T u t r₀)))
        (Icc r₀ (T - r₀)) := by
      have hΔ_t := continuousOn_radialDelta_fn hdt_t hdr_t
      have hden_ne : ∀ t ∈ Icc r₀ (T - r₀), r₀ * Real.sqrt (radialDelta T u t r₀) ≠ 0 :=
        fun t ht ↦ mul_ne_zero hr₀_pos.ne' (Real.sqrt_pos.mpr (hΔ_pos r₀ hr₀_icc t ht)).ne'
      have hc : ContinuousOn
          (fun t ↦ (dr u t r₀) ^ 2 / (r₀ * Real.sqrt (1 + (dr u t r₀) ^ 2 - (dtW T u t r₀) ^ 2)))
          (Icc r₀ (T - r₀)) :=
        (hdr_t.fun_pow 2).div (continuousOn_const.fun_mul hΔ_t.sqrt)
          (fun t ht ↦ by simpa [radialDelta_def] using hden_ne t ht)
      exact hc.congr fun t _ ↦ by rw [radialDelta_def]
    have hint_Ft : ∫ t in r₀..(T - r₀),
        (E_r t r₀ + (dr u t r₀) ^ 2 / (r₀ * Real.sqrt (radialDelta T u t r₀))) =
        F (T - r₀) r₀ - F r₀ r₀ :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt hFt_hasDeriv
        ((hcont_Er.fun_add hcont_diss).mono (by rw [uIcc_of_le hr₀_lt_Tr.le])).intervalIntegrable
    have hint_Er_val : ∫ t in r₀..(T - r₀), E_r t r₀ =
        F (T - r₀) r₀ - F r₀ r₀ -
          ∫ t in r₀..(T - r₀), (dr u t r₀) ^ 2 / (r₀ * Real.sqrt (radialDelta T u t r₀)) := by
      have hadd := intervalIntegral.integral_add
        ((hcont_Er.mono (by rw [uIcc_of_le hr₀_lt_Tr.le])).intervalIntegrable (μ := volume))
        (hcont_diss.mono (by rw [uIcc_of_le hr₀_lt_Tr.le])).intervalIntegrable
      linarith
    rw [hK'_split, hint_Er_val]
    have h1' : F (T - r₀) r₀ ≤ E (T - r₀) r₀ := (le_abs_self _).trans
      (radEnergyDensity_sub_abs_flux_nonneg
        (hbound r₀ hr₀_icc (T - r₀) ⟨hr₀_lt_Tr.le, le_rfl⟩))
    have h2' : -F r₀ r₀ ≤ E r₀ r₀ := (neg_le_abs _).trans
      (radEnergyDensity_sub_abs_flux_nonneg (hbound r₀ hr₀_icc r₀ ⟨le_rfl, hr₀_lt_Tr.le⟩))
    have h3 : 0 ≤ ∫ t in r₀..(T - r₀),
        (dr u t r₀) ^ 2 / (r₀ * Real.sqrt (radialDelta T u t r₀)) :=
      intervalIntegral.integral_nonneg hr₀_lt_Tr.le fun t ht ↦ by
        have hΔ : 0 < radialDelta T u t r₀ := hΔ_pos r₀ hr₀_icc t ht
        positivity
    linarith
  exact antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc ρ₀ ρ₁) hG_cont hG_deriv hG_nonpos

/-- Diamond vanishing (uniqueness from `r = 0`): if a `C²` time-like solution of `(1.4)` on
`[0, T] × ℝ` satisfies `u_t(t, 0) = u_r(t, 0) = 0` for all `t ∈ [0, T]`, then `u` is constant
throughout the causal diamond `{(t, r) : 0 ≤ r ≤ t ≤ T - r}`. -/
theorem diamond_vanishing_of_origin_vanishing {u : ℝ → ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hu : ContDiffOn ℝ 2 (Function.uncurry u) (Icc 0 T ×ˢ (univ : Set ℝ)))
    (htl : IsTimelike T u)
    (hpde : IsRadialExtremalEq T u)
    (h0 : ∀ t ∈ Icc 0 T, dtW T u t 0 = 0 ∧ dr u t 0 = 0) :
    ∀ t r : ℝ, 0 ≤ r → r ≤ t → t ≤ T - r →
      dtW T u t r = 0 ∧ dr u t r = 0 ∧ u t r = u 0 0 := by
  have hq : IsQuasilinearRadialEq T u :=
    (isRadialExtremalEq_iff_isQuasilinearRadialEq hT hu htl).mp hpde
  obtain ⟨hdt_cont, _, _, _, _⟩ := radialProfile_cont_partials hT hu
  obtain ⟨hdt_p, hdr_p, _, _, hdtr, hdrr⟩ := radialProfile_partials hT hu
  let S : Set ℝ := {ρ ∈ Icc 0 (T / 2) |
    ∀ r ∈ Icc 0 ρ, ∀ t ∈ Icc r (T - r), dtW T u t r = 0 ∧ dr u t r = 0}
  have h0_mem : 0 ∈ S := ⟨⟨le_rfl, by linarith⟩, fun r hr t ht ↦ by
    have hr0 : r = 0 := le_antisymm hr.2 hr.1
    subst hr0
    exact h0 t (by simpa using ht)⟩
  have hS_bdd : BddAbove S := ⟨T / 2, fun ρ hρ ↦ hρ.1.2⟩
  let ρstar : ℝ := sSup S
  have hρstar_nonneg : 0 ≤ ρstar := le_csSup hS_bdd h0_mem
  have hρstar_le : ρstar ≤ T / 2 := csSup_le ⟨0, h0_mem⟩ (fun ρ hρ ↦ hρ.1.2)
  have hρstar_mem : ρstar ∈ S := by
    refine ⟨⟨hρstar_nonneg, hρstar_le⟩, fun r hr t ht ↦ ?_⟩
    rcases lt_or_eq_of_le hr.2 with hr_lt | rfl
    · obtain ⟨ρ, hρS, hrρ⟩ := exists_lt_of_lt_csSup ⟨0, h0_mem⟩ hr_lt
      exact hρS.2 r ⟨hr.1, hrρ.le⟩ t ht
    · rcases eq_or_lt_of_le hρstar_nonneg with h0eq | hpos
      · rw [← h0eq] at ht ⊢; exact h0 t (by simpa using ht)
      · have ht_T : t ∈ Icc 0 T := ⟨hpos.le.trans ht.1, ht.2.trans (sub_le_self T hpos.le)⟩
        have hcont_dt : Continuous (fun ρ ↦ dtW T u t ρ) :=
          continuous_iff_continuousAt.mpr fun ρ ↦ (hdtr t ht_T ρ).continuousAt
        have hcont_dr : Continuous (fun ρ ↦ dr u t ρ) :=
          continuous_iff_continuousAt.mpr fun ρ ↦ (hdrr t ht_T ρ).continuousAt
        have hev_eq : ∀ᶠ ρ' in 𝓝[<] ρstar, dtW T u t ρ' = 0 ∧ dr u t ρ' = 0 := by
          filter_upwards [Ioo_mem_nhdsLT hpos] with ρ' hρ'
          obtain ⟨ρ, hρS, hρ'_lt⟩ := exists_lt_of_lt_csSup ⟨0, h0_mem⟩ hρ'.2
          exact hρS.2 ρ' ⟨hρ'.1.le, hρ'_lt.le⟩ t
            ⟨hρ'.2.le.trans ht.1, ht.2.trans (by linarith [hρ'.2])⟩
        have hdt_lim := (hcont_dt.continuousAt (x := ρstar)).tendsto.mono_left
          (nhdsWithin_le_nhds (s := Iio ρstar))
        have hdr_lim := (hcont_dr.continuousAt (x := ρstar)).tendsto.mono_left
          (nhdsWithin_le_nhds (s := Iio ρstar))
        exact ⟨tendsto_nhds_unique hdt_lim
            (tendsto_const_nhds.congr' (hev_eq.mono fun _ h ↦ h.1.symm)),
          tendsto_nhds_unique hdr_lim
            (tendsto_const_nhds.congr' (hev_eq.mono fun _ h ↦ h.2.symm))⟩
  have hρstar_eq : ρstar = T / 2 := by
    by_contra hne
    have hlt : ρstar < T / 2 := lt_of_le_of_ne hρstar_le hne
    let g : Icc (0 : ℝ) (T / 2) × Icc (0 : ℝ) 1 → ℝ :=
      fun p ↦ |dtW T u (p.1.1 + p.2.1 * (T - 2 * p.1.1)) p.1.1|
    have hg_cont : Continuous g := by
      have hφ : Continuous (fun p : Icc (0 : ℝ) (T / 2) × Icc (0 : ℝ) 1 ↦
          (p.1.1 + p.2.1 * (T - 2 * p.1.1), p.1.1)) := by fun_prop
      have hsub : ∀ p : Icc (0 : ℝ) (T / 2) × Icc (0 : ℝ) 1,
          (p.1.1 + p.2.1 * (T - 2 * p.1.1), p.1.1) ∈ Icc 0 T ×ˢ (univ : Set ℝ) := fun p ↦ by
        have h2r : 0 ≤ T - 2 * p.1.1 := by linarith [p.1.2.2]
        exact ⟨⟨by nlinarith [p.1.2.1, p.2.2.1, h2r], by nlinarith [p.1.2.1, p.2.2.2, h2r]⟩,
          mem_univ _⟩
      exact (hdt_cont.comp_continuous hφ hsub).abs
    let x₀ : Icc (0 : ℝ) (T / 2) := ⟨ρstar, ⟨hρstar_nonneg, hρstar_le⟩⟩
    have hx₀_ev : ∀ y ∈ (univ : Set (Icc (0 : ℝ) 1)), ∀ᶠ z in 𝓝 (x₀, y), g z < 1 :=
      fun y _ ↦ by
        have h2r : 0 ≤ T - 2 * ρstar := by linarith
        have ht_mem : ρstar + y.1 * (T - 2 * ρstar) ∈ Icc ρstar (T - ρstar) :=
          ⟨by nlinarith [y.2.1, h2r], by nlinarith [y.2.2, h2r]⟩
        have hval := (hρstar_mem.2 ρstar ⟨hρstar_nonneg, le_rfl⟩ _ ht_mem).1
        have hy0 : g (x₀, y) = 0 := by simp [g, x₀, hval]
        exact hg_cont.continuousAt.eventually (by rw [hy0]; exact Iio_mem_nhds zero_lt_one)
    have hev_x : ∀ᶠ x in 𝓝 x₀, ∀ y ∈ (univ : Set (Icc (0 : ℝ) 1)), g (x, y) < 1 :=
      (isCompact_univ :
        IsCompact (univ : Set (Icc (0 : ℝ) 1))).eventually_forall_of_forall_eventually hx₀_ev
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hev_x
    let ρ₁ : ℝ := min ((ρstar + T / 2) / 2) (ρstar + δ / 2)
    have hρstar_lt_ρ₁ : ρstar < ρ₁ := by
      simp only [ρ₁, lt_min_iff]; exact ⟨by linarith, by linarith⟩
    have hρ₁_lt : ρ₁ < T / 2 := (min_le_left _ _).trans_lt (by linarith)
    have hbound : ∀ r ∈ Icc ρstar ρ₁, ∀ t ∈ Icc r (T - r), |dtW T u t r| < 1 := by
      intro r hr t ht
      have h2r : 0 < T - 2 * r := by linarith [hr.2.trans_lt hρ₁_lt]
      let s : ℝ := (t - r) / (T - 2 * r)
      have hs_mem : s ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (sub_nonneg.mpr ht.1) h2r.le, (div_le_one h2r).mpr (by linarith [ht.2])⟩
      have hdist : dist (⟨r, ⟨hρstar_nonneg.trans hr.1,
          (hr.2.trans_lt hρ₁_lt).le⟩⟩ : Icc (0 : ℝ) (T / 2)) x₀ < δ := by
        rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hr.1)]
        linarith [hr.2.trans (min_le_right ((ρstar + T / 2) / 2) (ρstar + δ / 2))]
      have ht_eq : r + s * (T - 2 * r) = t := by
        dsimp [s]; rw [div_mul_cancel₀ _ h2r.ne']; ring
      simpa [g, ht_eq] using hδ hdist ⟨s, hs_mem⟩ (mem_univ _)
    have hanti := radEnergy_antitoneOn_subinterval hT hu hq hρstar_nonneg hρ₁_lt.le hbound
    have hG0 : ∫ t in ρstar..(T - ρstar),
        radEnergyDensity (dtW T u t ρstar) (dr u t ρstar) = 0 := by
      rw [intervalIntegral.integral_of_le (by linarith)]
      refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
      have hpair := hρstar_mem.2 ρstar ⟨hρstar_nonneg, le_rfl⟩ t (Ioc_subset_Icc_self ht)
      simp [radEnergyDensity_def, hpair.1, hpair.2]
    have hρ₁_mem : ρ₁ ∈ S := by
      refine ⟨⟨hρstar_nonneg.trans hρstar_lt_ρ₁.le, hρ₁_lt.le⟩, fun r hr t ht ↦ ?_⟩
      rcases le_or_gt r ρstar with hr_le | hr_gt
      · exact hρstar_mem.2 r ⟨hr.1, hr_le⟩ t ht
      · have hr_icc : r ∈ Icc ρstar ρ₁ := ⟨hr_gt.le, hr.2⟩
        have hGr_le : ∫ τ in r..(T - r), radEnergyDensity (dtW T u τ r) (dr u τ r) ≤ 0 := by
          rw [← hG0]; exact hanti ⟨le_rfl, hρstar_lt_ρ₁.le⟩ hr_icc hr_gt.le
        have hr_lt_Tr : r < T - r := by linarith [hr.2, hρ₁_lt]
        have hnn : ∀ τ ∈ Icc r (T - r), 0 ≤ radEnergyDensity (dtW T u τ r) (dr u τ r) :=
          fun τ hτ ↦ radEnergyDensity_nonneg (hbound r hr_icc τ hτ)
        have hGr_eq : ∫ τ in r..(T - r), radEnergyDensity (dtW T u τ r) (dr u τ r) = 0 :=
          le_antisymm hGr_le (intervalIntegral.integral_nonneg hr_lt_Tr.le hnn)
        have hsubT : ∀ τ ∈ Icc r (T - r), (τ, r).1 ∈ Icc 0 T := fun τ hτ ↦
          ⟨hr.1.trans hτ.1, hτ.2.trans (sub_le_self T hr.1)⟩
        obtain ⟨hdt_τ, hdr_τ, _, _, _⟩ :=
          continuousOn_partials_comp hT hu (by fun_prop) hsubT
        have hcont_r := continuousOn_radEnergyDensity_fn hdt_τ hdr_τ fun τ hτ ↦ by
          simpa [radialDelta_def] using htl τ (hsubT τ hτ) r hr.1
        have hE0 := eqOn_zero_of_intervalIntegral_eq_zero hr_lt_Tr hcont_r hnn hGr_eq t ht
        exact (radEnergyDensity_eq_zero_iff (hbound r hr_icc t ht)).mp hE0
    linarith [le_csSup hS_bdd hρ₁_mem]
  have hvanish : ∀ r ∈ Icc 0 (T / 2), ∀ t ∈ Icc r (T - r),
      dtW T u t r = 0 ∧ dr u t r = 0 := by
    rw [← hρstar_eq]; exact hρstar_mem.2
  intro t r hr hrt htT
  have hr_half : r ∈ Icc 0 (T / 2) := ⟨hr, by linarith⟩
  obtain ⟨hdt_val, hdr_val⟩ := hvanish r hr_half t ⟨hrt, htT⟩
  refine ⟨hdt_val, hdr_val, ?_⟩
  have ht0 : 0 ≤ t := hr.trans hrt
  have ht_le_T : t ≤ T := htT.trans (sub_le_self T hr)
  have hut0 : u t 0 = u 0 0 := by
    have hcont_t : ContinuousOn (fun s ↦ u s 0) (Icc 0 t) :=
      hu.continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
        (fun s hs ↦ ⟨⟨hs.1, hs.2.trans ht_le_T⟩, mem_univ _⟩)
    have hderiv_t : ∀ s ∈ Ioo 0 t, HasDerivAt (fun x ↦ u x 0) 0 s := fun s hs ↦ by
      have hs_T : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.le.trans ht_le_T⟩
      have hd := (hdt_p s hs_T 0).hasDerivAt (Icc_mem_nhds hs.1 (hs.2.trans_le ht_le_T))
      rwa [(h0 s hs_T).1] at hd
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht0 hcont_t hderiv_t
      (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (0 : ℝ)) (uIcc 0 t)).intervalIntegrable
    simp only [intervalIntegral.integral_zero] at hftc
    linarith
  have hutr : u t r = u t 0 := by
    have hcont_r : ContinuousOn (fun ρ ↦ u t ρ) (Icc 0 r) :=
      hu.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
        (fun ρ _ ↦ ⟨⟨ht0, ht_le_T⟩, mem_univ _⟩)
    have hderiv_r : ∀ ρ ∈ Ioo 0 r, HasDerivAt (fun y ↦ u t y) 0 ρ := fun ρ hρ ↦ by
      have hρ_half : ρ ∈ Icc 0 (T / 2) := ⟨hρ.1.le, hρ.2.le.trans hr_half.2⟩
      have ht_mem : t ∈ Icc ρ (T - ρ) := ⟨hρ.2.le.trans hrt, htT.trans (by linarith [hρ.2])⟩
      have hd := hdr_p t ⟨ht0, ht_le_T⟩ ρ
      rwa [(hvanish ρ hρ_half t ht_mem).2] at hd
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr hcont_r hderiv_r
      (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (0 : ℝ)) (uIcc 0 r)).intervalIntegrable
    simp only [intervalIntegral.integral_zero] at hftc
    linarith
  rw [hutr, hut0]

/-! ### Part C: Exact Nonlinear Time-Direction Energy and Flux Domination -/

/-- Time-direction nonlinear energy density `e(a, b) = (1 + b²) / √(1 + b² - a²) - 1`. -/
noncomputable def timeEnergyDensity (a b : ℝ) : ℝ :=
  (1 + b ^ 2) / Real.sqrt (1 + b ^ 2 - a ^ 2) - 1

/-- Time-direction nonlinear energy flux `p(a, b) = a b / √(1 + b² - a²)`. -/
noncomputable def timeEnergyFlux (a b : ℝ) : ℝ :=
  a * b / Real.sqrt (1 + b ^ 2 - a ^ 2)

/-- Nonlinear time-derivative remainder flux `a (1 - 1 / √(1 + b² - a²))`. -/
noncomputable def nonlinTimeFlux (a b : ℝ) : ℝ :=
  a * (1 - 1 / Real.sqrt (1 + b ^ 2 - a ^ 2))

/-- Nonlinear space-derivative remainder flux `b (1 - 1 / √(1 + b² - a²))`. -/
noncomputable def nonlinSpaceFlux (a b : ℝ) : ℝ :=
  b * (1 - 1 / Real.sqrt (1 + b ^ 2 - a ^ 2))

lemma timeEnergyDensity_def (a b : ℝ) :
    timeEnergyDensity a b = (1 + b ^ 2) / Real.sqrt (1 + b ^ 2 - a ^ 2) - 1 := by rfl

lemma timeEnergyFlux_def (a b : ℝ) :
    timeEnergyFlux a b = a * b / Real.sqrt (1 + b ^ 2 - a ^ 2) := by rfl

lemma nonlinTimeFlux_def (a b : ℝ) :
    nonlinTimeFlux a b = a * (1 - 1 / Real.sqrt (1 + b ^ 2 - a ^ 2)) := by rfl

lemma nonlinSpaceFlux_def (a b : ℝ) :
    nonlinSpaceFlux a b = b * (1 - 1 / Real.sqrt (1 + b ^ 2 - a ^ 2)) := by rfl

/-- Pointwise domination of the time-direction energy flux by the energy density for all
time-like slopes `1 + b² - a² > 0`. -/
theorem timeEnergyDensity_sub_abs_flux_nonneg {a b : ℝ} (hΔ : 0 < 1 + b ^ 2 - a ^ 2) :
    |timeEnergyFlux a b| ≤ timeEnergyDensity a b := by
  have hS : 0 < Real.sqrt (1 + b ^ 2 - a ^ 2) := Real.sqrt_pos.mpr hΔ
  rw [timeEnergyFlux_def, timeEnergyDensity_def, abs_div, abs_of_pos hS]
  have hab_lt : |a * b| < 1 + b ^ 2 := by
    have hsq : |a * b| ^ 2 < (1 + b ^ 2) ^ 2 := by rw [sq_abs]; nlinarith [sq_nonneg b]
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq
  have hsq : 1 + b ^ 2 - a ^ 2 ≤ (1 + b ^ 2 - |a * b|) ^ 2 := by
    rcases le_or_gt 0 (a * b) with hab | hab
    · rw [abs_of_nonneg hab]; nlinarith [sq_nonneg (b - a)]
    · rw [abs_of_neg hab]; nlinarith [sq_nonneg (b + a)]
  have hle : Real.sqrt (1 + b ^ 2 - a ^ 2) ≤ 1 + b ^ 2 - |a * b| :=
    Real.sqrt_le_iff.mpr ⟨by linarith, hsq⟩
  have hdiv : (Real.sqrt (1 + b ^ 2 - a ^ 2) + |a * b|) / Real.sqrt (1 + b ^ 2 - a ^ 2) ≤
      (1 + b ^ 2) / Real.sqrt (1 + b ^ 2 - a ^ 2) :=
    div_le_div_of_nonneg_right (by linarith) hS.le
  have hid : (Real.sqrt (1 + b ^ 2 - a ^ 2) + |a * b|) / Real.sqrt (1 + b ^ 2 - a ^ 2) =
      1 + |a * b| / Real.sqrt (1 + b ^ 2 - a ^ 2) := by field_simp [hS.ne']
  linarith

/-- Nonnegativity of the time-direction energy density whenever `1 + b² - a² > 0`. -/
theorem timeEnergyDensity_nonneg {a b : ℝ} (hΔ : 0 < 1 + b ^ 2 - a ^ 2) :
    0 ≤ timeEnergyDensity a b :=
  (abs_nonneg _).trans (timeEnergyDensity_sub_abs_flux_nonneg hΔ)

private lemma mul_abs_one_sub_inv_sqrt_le {c a b : ℝ} (hΔ : 0 < 1 + b ^ 2 - a ^ 2)
    (hnum : |c| * |Real.sqrt (1 + b ^ 2 - a ^ 2) - 1| ≤
      1 + b ^ 2 - Real.sqrt (1 + b ^ 2 - a ^ 2)) :
    |c * (1 - 1 / Real.sqrt (1 + b ^ 2 - a ^ 2))| ≤ timeEnergyDensity a b := by
  have hS : 0 < Real.sqrt (1 + b ^ 2 - a ^ 2) := Real.sqrt_pos.mpr hΔ
  rw [timeEnergyDensity_def, abs_mul]
  have h1 : |1 - 1 / Real.sqrt (1 + b ^ 2 - a ^ 2)| =
      |Real.sqrt (1 + b ^ 2 - a ^ 2) - 1| / Real.sqrt (1 + b ^ 2 - a ^ 2) := by
    rw [show 1 - 1 / Real.sqrt (1 + b ^ 2 - a ^ 2) =
        (Real.sqrt (1 + b ^ 2 - a ^ 2) - 1) / Real.sqrt (1 + b ^ 2 - a ^ 2) by
      field_simp [hS.ne'], abs_div, abs_of_pos hS]
  rw [h1]
  have hdiv := div_le_div_of_nonneg_right hnum hS.le
  have hid : (1 + b ^ 2 - Real.sqrt (1 + b ^ 2 - a ^ 2)) / Real.sqrt (1 + b ^ 2 - a ^ 2) =
      (1 + b ^ 2) / Real.sqrt (1 + b ^ 2 - a ^ 2) - 1 := by field_simp [hS.ne']
  linarith [show |c| * (|Real.sqrt (1 + b ^ 2 - a ^ 2) - 1| / Real.sqrt (1 + b ^ 2 - a ^ 2)) =
      |c| * |Real.sqrt (1 + b ^ 2 - a ^ 2) - 1| / Real.sqrt (1 + b ^ 2 - a ^ 2) by ring]

/-- Pointwise domination of `nonlinTimeFlux` by `timeEnergyDensity` whenever `1 + b² - a² > 0`. -/
theorem abs_nonlinTimeFlux_le_timeEnergyDensity {a b : ℝ} (hΔ : 0 < 1 + b ^ 2 - a ^ 2) :
    |nonlinTimeFlux a b| ≤ timeEnergyDensity a b := by
  rw [nonlinTimeFlux_def]
  refine mul_abs_one_sub_inv_sqrt_le hΔ ?_
  have hS : 0 < Real.sqrt (1 + b ^ 2 - a ^ 2) := Real.sqrt_pos.mpr hΔ
  rcases le_or_gt 1 (Real.sqrt (1 + b ^ 2 - a ^ 2)) with hS1 | hS1
  · rw [abs_of_nonneg (sub_nonneg.mpr hS1)]
    have hba : a ^ 2 ≤ b ^ 2 := by
      have h1le : (1 : ℝ) ≤ 1 + b ^ 2 - a ^ 2 := by rw [← Real.sq_sqrt hΔ.le]; nlinarith
      linarith
    have hsq : (|a| + 1) ^ 2 * (1 + b ^ 2 - a ^ 2) ≤ (1 + b ^ 2 + |a|) ^ 2 := by
      have hdiff : (1 + b ^ 2 + |a|) ^ 2 - (|a| + 1) ^ 2 * (1 + b ^ 2 - a ^ 2) =
          b ^ 2 * (b ^ 2 - a ^ 2) + b ^ 2 + a ^ 2 * (1 + |a|) ^ 2 := by
        nlinarith [sq_abs a]
      have hnn : 0 ≤ b ^ 2 * (b ^ 2 - a ^ 2) + b ^ 2 + a ^ 2 * (1 + |a|) ^ 2 := by
        nlinarith [sq_nonneg b, sq_nonneg a, sq_nonneg (1 + |a|)]
      linarith
    have hle : (|a| + 1) * Real.sqrt (1 + b ^ 2 - a ^ 2) ≤ 1 + b ^ 2 + |a| := by
      have hsq' : ((|a| + 1) * Real.sqrt (1 + b ^ 2 - a ^ 2)) ^ 2 ≤ (1 + b ^ 2 + |a|) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hΔ.le]; exact hsq
      exact le_of_sq_le_sq hsq' (by positivity)
    linarith
  · rw [abs_of_neg (sub_neg.mpr hS1), neg_sub]
    rcases le_or_gt |a| 1 with ha1 | ha1
    · have hmul := mul_le_mul_of_nonneg_right ha1 (sub_nonneg.mpr hS1.le)
      nlinarith [sq_nonneg b]
    · have ha_le : |a| ≤ 1 + b ^ 2 := by
        have hsq : |a| ^ 2 ≤ (1 + b ^ 2) ^ 2 := by rw [sq_abs]; nlinarith [sq_nonneg b]
        exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hsq
      nlinarith [hS.le, ha1]

/-- Pointwise domination of `nonlinSpaceFlux` by `timeEnergyDensity` whenever
`1 + b² - a² > 0`. -/
theorem abs_nonlinSpaceFlux_le_timeEnergyDensity {a b : ℝ} (hΔ : 0 < 1 + b ^ 2 - a ^ 2) :
    |nonlinSpaceFlux a b| ≤ timeEnergyDensity a b := by
  rw [nonlinSpaceFlux_def]
  refine mul_abs_one_sub_inv_sqrt_le hΔ ?_
  have hS : 0 < Real.sqrt (1 + b ^ 2 - a ^ 2) := Real.sqrt_pos.mpr hΔ
  rcases le_or_gt 1 (Real.sqrt (1 + b ^ 2 - a ^ 2)) with hS1 | hS1
  · rw [abs_of_nonneg (sub_nonneg.mpr hS1)]
    have hsq : (|b| + 1) ^ 2 * (1 + b ^ 2 - a ^ 2) ≤ (1 + b ^ 2 + |b|) ^ 2 := by
      have h1' : (|b| + 1) ^ 2 * (1 + b ^ 2 - a ^ 2) ≤ (|b| + 1) ^ 2 * (1 + b ^ 2) := by
        nlinarith [sq_nonneg (|b| + 1), sq_nonneg a]
      have h2' : (1 + b ^ 2 + |b|) ^ 2 - (|b| + 1) ^ 2 * (1 + b ^ 2) = b ^ 2 := by
        nlinarith [sq_abs b]
      nlinarith [sq_nonneg b]
    have hle : (|b| + 1) * Real.sqrt (1 + b ^ 2 - a ^ 2) ≤ 1 + b ^ 2 + |b| := by
      have hsq' : ((|b| + 1) * Real.sqrt (1 + b ^ 2 - a ^ 2)) ^ 2 ≤ (1 + b ^ 2 + |b|) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hΔ.le]; exact hsq
      exact le_of_sq_le_sq hsq' (by positivity)
    linarith
  · rw [abs_of_neg (sub_neg.mpr hS1), neg_sub]
    rcases le_or_gt |b| 1 with hb1 | hb1
    · have hmul := mul_le_mul_of_nonneg_right hb1 (sub_nonneg.mpr hS1.le)
      nlinarith [sq_nonneg b]
    · have hb_le : |b| ≤ 1 + b ^ 2 := by nlinarith [sq_nonneg (|b| - 1), sq_abs b]
      nlinarith [hS.le, hb1]

/-- Quadratic upper bound for the time-direction energy density at zero time velocity. -/
theorem timeEnergyDensity_zero_left_le (b : ℝ) :
    timeEnergyDensity 0 b ≤ b ^ 2 / 2 := by
  have hpos : 0 < 1 + b ^ 2 := by positivity
  have hS : 0 < Real.sqrt (1 + b ^ 2) := Real.sqrt_pos.mpr hpos
  rw [timeEnergyDensity_def]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero]
  have hid : (1 + b ^ 2) / Real.sqrt (1 + b ^ 2) - 1 = Real.sqrt (1 + b ^ 2) - 1 := by
    have := Real.mul_self_sqrt hpos.le; field_simp [hS.ne']; linarith
  rw [hid]
  have hle : Real.sqrt (1 + b ^ 2) ≤ 1 + b ^ 2 / 2 :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [sq_nonneg (b ^ 2)]⟩
  linarith

private noncomputable abbrev timeEnergyDerivVal (a b a' b' : ℝ) : ℝ :=
  (b * b' * (1 + b ^ 2 - 2 * a ^ 2) + (1 + b ^ 2) * a * a') /
    ((1 + b ^ 2 - a ^ 2) * Real.sqrt (1 + b ^ 2 - a ^ 2))

private lemma continuousOn_timeEnergyDensity_fn {α : Type*} [TopologicalSpace α]
    {f g : α → ℝ} {s : Set α} (hf : ContinuousOn f s) (hg : ContinuousOn g s)
    (hΔ : ∀ x ∈ s, 0 < 1 + (g x) ^ 2 - (f x) ^ 2) :
    ContinuousOn (fun x ↦ timeEnergyDensity (f x) (g x)) s := by
  have hS_ne : ∀ x ∈ s, Real.sqrt (1 + (g x) ^ 2 - (f x) ^ 2) ≠ 0 :=
    fun x hx ↦ (Real.sqrt_pos.mpr (hΔ x hx)).ne'
  have hc : ContinuousOn
      (fun x ↦ (1 + (g x) ^ 2) / Real.sqrt (1 + (g x) ^ 2 - (f x) ^ 2) - 1) s :=
    ((continuousOn_const.fun_add (hg.fun_pow 2)).div
      (continuousOn_radialDelta_fn hf hg).sqrt hS_ne).fun_sub continuousOn_const
  exact hc.congr fun x _ ↦ timeEnergyDensity_def _ _

private lemma continuousOn_timeEnergyDerivVal {α : Type*} [TopologicalSpace α]
    {f g f' g' : α → ℝ} {s : Set α}
    (hf : ContinuousOn f s) (hg : ContinuousOn g s)
    (hf' : ContinuousOn f' s) (hg' : ContinuousOn g' s)
    (hΔ : ∀ x ∈ s, 0 < 1 + (g x) ^ 2 - (f x) ^ 2) :
    ContinuousOn (fun x ↦ timeEnergyDerivVal (f x) (g x) (f' x) (g' x)) s := by
  have hΔ_c := continuousOn_radialDelta_fn hf hg
  have hden_ne : ∀ x ∈ s,
      (1 + (g x) ^ 2 - (f x) ^ 2) * Real.sqrt (1 + (g x) ^ 2 - (f x) ^ 2) ≠ 0 :=
    fun x hx ↦ mul_ne_zero (hΔ x hx).ne' (Real.sqrt_pos.mpr (hΔ x hx)).ne'
  have h1 : ContinuousOn (fun x ↦ 1 + (g x) ^ 2 - 2 * (f x) ^ 2) s :=
    (continuousOn_const.fun_add (hg.fun_pow 2)).fun_sub
      (continuousOn_const.fun_mul (hf.fun_pow 2))
  have h2 : ContinuousOn (fun x ↦ 1 + (g x) ^ 2) s :=
    continuousOn_const.fun_add (hg.fun_pow 2)
  exact (((hg.fun_mul hg').fun_mul h1).fun_add ((h2.fun_mul hf).fun_mul hf')).div
    (hΔ_c.fun_mul hΔ_c.sqrt) hden_ne

private lemma hasDerivWithinAt_timeEnergyDensity_pair {f g : ℝ → ℝ} {f' g' : ℝ} {s : Set ℝ}
    {x₀ : ℝ} (hf : HasDerivWithinAt f f' s x₀) (hg : HasDerivWithinAt g g' s x₀)
    (hΔ : 0 < 1 + (g x₀) ^ 2 - (f x₀) ^ 2) :
    HasDerivWithinAt (fun x ↦ timeEnergyDensity (f x) (g x))
      (timeEnergyDerivVal (f x₀) (g x₀) f' g') s x₀ := by
  have h1 : HasDerivWithinAt (fun x ↦ 1 + (g x) ^ 2) (2 * g x₀ * g') s x₀ := by
    convert (hasDerivWithinAt_const x₀ s (1 : ℝ)).fun_add (hg.fun_pow 2) using 1; ring
  have hdiv := hasDerivWithinAt_div_sqrt h1 (hasDerivWithinAt_radialDelta_pair hf hg) hΔ
  have hsub := hdiv.fun_sub (hasDerivWithinAt_const x₀ s (1 : ℝ))
  have heq : (fun x ↦ timeEnergyDensity (f x) (g x)) =
      (fun x ↦ (1 + (g x) ^ 2) / Real.sqrt (1 + (g x) ^ 2 - (f x) ^ 2) - 1) :=
    funext fun x ↦ timeEnergyDensity_def _ _
  rw [heq]
  convert hsub using 1
  dsimp only [timeEnergyDerivVal]
  rw [sub_zero]
  congr 1
  ring

private lemma hasDerivAt_timeEnergyDensity_pair {f g : ℝ → ℝ} {f' g' x₀ : ℝ}
    (hf : HasDerivAt f f' x₀) (hg : HasDerivAt g g' x₀) (hΔ : 0 < 1 + (g x₀) ^ 2 - (f x₀) ^ 2) :
    HasDerivAt (fun x ↦ timeEnergyDensity (f x) (g x))
      (timeEnergyDerivVal (f x₀) (g x₀) f' g') x₀ :=
  hasDerivWithinAt_univ.mp
    (hasDerivWithinAt_timeEnergyDensity_pair hf.hasDerivWithinAt hg.hasDerivWithinAt hΔ)

private lemma hasDerivWithinAt_timeEnergyDensity {u : ℝ → ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hu : ContDiffOn ℝ 2 (Function.uncurry u) (Icc 0 T ×ˢ (univ : Set ℝ)))
    {t r : ℝ} (ht : t ∈ Icc 0 T) (hΔ : 0 < radialDelta T u t r) :
    HasDerivWithinAt (fun s ↦ r * timeEnergyDensity (dtW T u s r) (dr u s r))
      (r * timeEnergyDerivVal (dtW T u t r) (dr u t r) (dttW T u t r) (dtrW T u t r))
      (Icc 0 T) t := by
  obtain ⟨_, _, hdtt, hdr_t, _, _⟩ := radialProfile_partials hT hu
  have hΔ' : 0 < 1 + (dr u t r) ^ 2 - (dtW T u t r) ^ 2 := by simpa [radialDelta_def] using hΔ
  exact (hasDerivWithinAt_timeEnergyDensity_pair (hdtt t ht r) (hdr_t t ht r) hΔ').const_mul r

private lemma hasDerivAt_timeEnergyFlux {u : ℝ → ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hu : ContDiffOn ℝ 2 (Function.uncurry u) (Icc 0 T ×ˢ (univ : Set ℝ)))
    {t r : ℝ} (ht : t ∈ Icc 0 T) (hΔ : 0 < radialDelta T u t r) :
    HasDerivAt (fun ρ ↦ ρ * timeEnergyFlux (dtW T u t ρ) (dr u t ρ))
      ((dtW T u t r * dr u t r * radialDelta T u t r +
        r * (dr u t r * dtrW T u t r * (1 + (dr u t r) ^ 2) +
          dtW T u t r * drr u t r * (1 - (dtW T u t r) ^ 2))) /
        (radialDelta T u t r * Real.sqrt (radialDelta T u t r))) r := by
  obtain ⟨_, _, _, _, hdtr, hdrr⟩ := radialProfile_partials hT hu
  have ha := (hdtr t ht r).hasDerivWithinAt (s := univ)
  have hb := (hdrr t ht r).hasDerivWithinAt (s := univ)
  have hΔ' : 0 < 1 + (dr u t r) ^ 2 - (dtW T u t r) ^ 2 := by simpa [radialDelta_def] using hΔ
  have hnum : HasDerivWithinAt (fun ρ ↦ ρ * (dtW T u t ρ * dr u t ρ))
      (dtW T u t r * dr u t r + r * (dtrW T u t r * dr u t r + dtW T u t r * drr u t r))
      univ r := by
    convert (hasDerivAt_id' r).hasDerivWithinAt.fun_mul (ha.fun_mul hb) using 1
    ring
  have hdiv := hasDerivWithinAt_div_sqrt hnum (hasDerivWithinAt_radialDelta_pair ha hb) hΔ'
  have heq : (fun ρ ↦ ρ * timeEnergyFlux (dtW T u t ρ) (dr u t ρ)) =
      (fun ρ ↦ ρ * (dtW T u t ρ * dr u t ρ) /
        Real.sqrt (1 + (dr u t ρ) ^ 2 - (dtW T u t ρ) ^ 2)) :=
    funext fun ρ ↦ by rw [timeEnergyFlux_def]; ring
  rw [heq]
  refine hasDerivWithinAt_univ.mp ?_
  convert hdiv using 1
  rw [radialDelta_def]
  congr 1
  ring

/-- Exact local conservation law `(r e)_t = (r p)_r` for `C²` time-like solutions of `(1.4)`. -/
theorem hasDeriv_timeEnergyDensity_eq_flux {u : ℝ → ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hu : ContDiffOn ℝ 2 (Function.uncurry u) (Icc 0 T ×ˢ (univ : Set ℝ)))
    (htl : IsTimelike T u)
    (hpde : IsRadialExtremalEq T u)
    {t r : ℝ} (ht : t ∈ Icc 0 T) (hr : 0 < r) :
    derivWithin (fun s ↦ r * timeEnergyDensity (dtW T u s r) (dr u s r)) (Icc 0 T) t =
      deriv (fun ρ ↦ ρ * timeEnergyFlux (dtW T u t ρ) (dr u t ρ)) r := by
  have hΔ : 0 < radialDelta T u t r := (isTimelike_iff T u).mp htl t ht r hr.le
  have hq := (isRadialExtremalEq_iff_isQuasilinearRadialEq hT hu htl).mp hpde t ht r hr
  have het := (hasDerivWithinAt_timeEnergyDensity hT hu ht hΔ).derivWithin
    (uniqueDiffOn_Icc hT t ht)
  have hpr := (hasDerivAt_timeEnergyFlux hT hu ht hΔ).deriv
  rw [het, hpr]
  dsimp only [timeEnergyDerivVal]
  rw [← radialDelta_def, mul_div_assoc']
  have hq' : r * (1 + (dr u t r) ^ 2) * dttW T u t r - r * (1 - (dtW T u t r) ^ 2) * drr u t r -
      2 * r * dtW T u t r * dr u t r * dtrW T u t r - dr u t r * radialDelta T u t r = 0 := by
    linarith
  congr 1
  calc
    _ = dtW T u t r * (r * (1 + (dr u t r) ^ 2) * dttW T u t r -
        r * (1 - (dtW T u t r) ^ 2) * drr u t r -
        2 * r * dtW T u t r * dr u t r * dtrW T u t r -
        dr u t r * radialDelta T u t r) +
        (dtW T u t r * dr u t r * radialDelta T u t r +
          r * (dr u t r * dtrW T u t r * (1 + (dr u t r) ^ 2) +
            dtW T u t r * drr u t r * (1 - (dtW T u t r) ^ 2))) := by ring
    _ = _ := by rw [hq', mul_zero, zero_add]

/-- Finite propagation speed / light-cone monotonicity of the nonlinear time-direction energy
for `C²` time-like solutions of `(1.4)`. -/
theorem cone_timeEnergy_le_initial {u : ℝ → ℝ → ℝ} {T T₀ : ℝ}
    (hT₀ : 0 < T₀) (hT₀T : T₀ ≤ T)
    (hu : ContDiffOn ℝ 2 (Function.uncurry u) (Icc 0 T ×ˢ (univ : Set ℝ)))
    (htl : IsTimelike T u)
    (hpde : IsRadialExtremalEq T u)
    {t : ℝ} (ht : t ∈ Icc 0 T₀) :
    ∫ r in (0 : ℝ)..(T₀ - t), r * timeEnergyDensity (dtW T u t r) (dr u t r) ≤
      ∫ r in (0 : ℝ)..T₀, r * timeEnergyDensity (dtW T u 0 r) (dr u 0 r) := by
  have hT : 0 < T := hT₀.trans_le hT₀T
  have htl' := (isTimelike_iff T u).mp htl
  let e : ℝ → ℝ → ℝ := fun t r ↦ timeEnergyDensity (dtW T u t r) (dr u t r)
  let p : ℝ → ℝ → ℝ := fun t r ↦ timeEnergyFlux (dtW T u t r) (dr u t r)
  let g : ℝ → ℝ → ℝ := fun t r ↦ r * e t r
  let H : ℝ → ℝ := fun s ↦ ∫ r in (0 : ℝ)..(T₀ - s), g s r
  let K : ℝ → ℝ → ℝ := fun s σ ↦ (T₀ - s) * g s (σ * (T₀ - s))
  have hH_eq : ∀ s : ℝ, H s = ∫ σ in (0 : ℝ)..1, K s σ := fun s ↦ by
    simpa [H, K] using integral_scale_shift (fun r ↦ g s r) 0 (T₀ - s)
  have hmaps : ∀ s ∈ Icc 0 T₀, ∀ σ ∈ Icc (0 : ℝ) 1,
      (s, σ * (T₀ - s)).1 ∈ Icc 0 T := fun s hs _ _ ↦ ⟨hs.1, hs.2.trans hT₀T⟩
  have hΔ_bd_p : ∀ q ∈ Icc 0 T₀ ×ˢ Icc (0 : ℝ) 1,
      0 < 1 + (dr u q.1 (q.2 * (T₀ - q.1))) ^ 2 -
        (dtW T u q.1 (q.2 * (T₀ - q.1))) ^ 2 := fun q hq ↦ by
    have ⟨hq1, hq2⟩ := mem_prod.mp hq
    simpa [radialDelta_def] using
      htl' q.1 (hmaps q.1 hq1 q.2 hq2) (q.2 * (T₀ - q.1))
        (mul_nonneg hq2.1 (sub_nonneg.mpr hq1.2))
  let e_t : ℝ → ℝ → ℝ := fun s r ↦
    timeEnergyDerivVal (dtW T u s r) (dr u s r) (dttW T u s r) (dtrW T u s r)
  let e_r : ℝ → ℝ → ℝ := fun s r ↦
    timeEnergyDerivVal (dtW T u s r) (dr u s r) (dtrW T u s r) (drr u s r)
  let g_t : ℝ → ℝ → ℝ := fun s r ↦ r * e_t s r
  let g_r : ℝ → ℝ → ℝ := fun s r ↦ e s r + r * e_r s r
  let φ : ℝ × ℝ → ℝ × ℝ := fun q ↦ (q.1, q.2 * (T₀ - q.1))
  obtain ⟨hdt_c, hdr_c, hdtt_c, hdtr_c, hdrr_c⟩ :=
    continuousOn_partials_comp hT hu (by fun_prop : Continuous φ).continuousOn
      (fun q hq ↦ hmaps q.1 (mem_prod.mp hq).1 q.2 (mem_prod.mp hq).2)
  have he_c := continuousOn_timeEnergyDensity_fn hdt_c hdr_c hΔ_bd_p
  have hr_c : ContinuousOn (fun q : ℝ × ℝ ↦ (φ q).2) (Icc 0 T₀ ×ˢ Icc 0 1) := by fun_prop
  have hg_cont : ContinuousOn (fun q : ℝ × ℝ ↦ g (φ q).1 (φ q).2) (Icc 0 T₀ ×ˢ Icc 0 1) :=
    hr_c.fun_mul he_c
  have hK_cont : ContinuousOn (Function.uncurry K) (Icc 0 T₀ ×ˢ Icc 0 1) :=
    (by fun_prop : ContinuousOn (fun q : ℝ × ℝ ↦ T₀ - q.1)
      (Icc 0 T₀ ×ˢ Icc 0 1)).fun_mul hg_cont
  have hH_cont : ContinuousOn H (Icc 0 T₀) :=
    (continuousOn_intervalIntegral_zero_one hK_cont).congr fun s _ ↦ hH_eq s
  let K' : ℝ → ℝ → ℝ := fun s σ ↦
    -g s (σ * (T₀ - s)) + (T₀ - s) * (g_t s (σ * (T₀ - s)) - σ * g_r s (σ * (T₀ - s)))
  have hK'_cont : ContinuousOn (Function.uncurry K') (Icc 0 T₀ ×ˢ Icc 0 1) :=
    hg_cont.fun_neg.fun_add
      ((by fun_prop : ContinuousOn (fun q : ℝ × ℝ ↦ T₀ - q.1)
        (Icc 0 T₀ ×ˢ Icc 0 1)).fun_mul
        ((hr_c.fun_mul
          (continuousOn_timeEnergyDerivVal hdt_c hdr_c hdtt_c hdtr_c hΔ_bd_p)).fun_sub
          ((by fun_prop : ContinuousOn (fun q : ℝ × ℝ ↦ q.2)
            (Icc 0 T₀ ×ˢ Icc 0 1)).fun_mul
            (he_c.fun_add (hr_c.fun_mul
              (continuousOn_timeEnergyDerivVal hdt_c hdr_c hdtr_c hdrr_c hΔ_bd_p))))))
  have hH_deriv : ∀ s₀ ∈ interior (Icc 0 T₀),
      HasDerivWithinAt H (∫ σ in (0 : ℝ)..1, K' s₀ σ) (interior (Icc 0 T₀)) s₀ := by
    intro s₀ hs₀
    rw [interior_Icc] at hs₀
    have hdiff_K : ∀ s ∈ Ioo 0 T₀, ∀ σ ∈ Ioc (0 : ℝ) 1,
        HasDerivAt (fun y ↦ K y σ) (K' s σ) s := by
      intro s hs σ hσ
      let r := σ * (T₀ - s)
      have hs_T : s ∈ Ioo 0 T := ⟨hs.1, hs.2.trans_le hT₀T⟩
      have hΔ' : 0 < 1 + (dr u s r) ^ 2 - (dtW T u s r) ^ 2 := by
        simpa [radialDelta_def] using
          htl' s (Ioo_subset_Icc_self hs_T) r (mul_nonneg hσ.1.le (sub_nonneg.mpr hs.2.le))
      have hTs_d : HasDerivAt (fun y ↦ T₀ - y) (-1) s := by
        convert (hasDerivAt_const s T₀).fun_sub (hasDerivAt_id' s) using 1
        ring
      have hr_d : HasDerivAt (fun y ↦ σ * (T₀ - y)) (-σ) s := by
        convert hTs_d.const_mul σ using 1
        ring
      obtain ⟨ha, hb⟩ := hasDerivAt_dtW_dr_along hT hu ((hasDerivAt_id' s).prodMk hr_d) hs_T
      have he_d := hasDerivAt_timeEnergyDensity_pair ha hb hΔ'
      have hg_d : HasDerivAt (fun y ↦ g y (σ * (T₀ - y))) (g_t s r - σ * g_r s r) s := by
        convert hr_d.fun_mul he_d using 1
        dsimp only [g_t, g_r, e_t, e_r, e, r]; ring
      convert hTs_d.fun_mul hg_d using 1
      dsimp only [K', g, r]; ring
    have hderiv_raw := hasDerivAt_intervalIntegral_zero_one hs₀ hK_cont hK'_cont hdiff_K
    exact (hderiv_raw.congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ hH_eq s)).hasDerivWithinAt
  have hH_nonpos : ∀ s₀ ∈ interior (Icc 0 T₀), ∫ σ in (0 : ℝ)..1, K' s₀ σ ≤ 0 := by
    intro s₀ hs₀
    rw [interior_Icc] at hs₀
    have hs₀_T : s₀ ∈ Icc 0 T := ⟨hs₀.1.le, hs₀.2.le.trans hT₀T⟩
    have hTs_pos : 0 < T₀ - s₀ := sub_pos.mpr hs₀.2
    have hftc_σ : ∀ σ ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun τ ↦ τ * g s₀ (τ * (T₀ - s₀)))
          (g s₀ (σ * (T₀ - s₀)) + (T₀ - s₀) * σ * g_r s₀ (σ * (T₀ - s₀))) σ := by
      intro σ hσ
      rw [uIcc_of_le zero_le_one] at hσ
      let r := σ * (T₀ - s₀)
      have hΔ' : 0 < 1 + (dr u s₀ r) ^ 2 - (dtW T u s₀ r) ^ 2 := by
        simpa [radialDelta_def] using htl' s₀ hs₀_T r (mul_nonneg hσ.1 hTs_pos.le)
      obtain ⟨_, _, _, _, hdtr, hdrr⟩ := radialProfile_partials hT hu
      have hmul_d : HasDerivAt (fun τ ↦ τ * (T₀ - s₀)) (T₀ - s₀) σ := by
        convert (hasDerivAt_id' σ).mul_const (T₀ - s₀) using 1
        ring
      have ha := (hdtr s₀ hs₀_T r).comp σ hmul_d
      change HasDerivAt (fun τ ↦ dtW T u s₀ (τ * (T₀ - s₀))) (dtrW T u s₀ r * (T₀ - s₀)) σ at ha
      have hb := (hdrr s₀ hs₀_T r).comp σ hmul_d
      change HasDerivAt (fun τ ↦ dr u s₀ (τ * (T₀ - s₀))) (drr u s₀ r * (T₀ - s₀)) σ at hb
      have he_d := hasDerivAt_timeEnergyDensity_pair ha hb hΔ'
      have hg_d : HasDerivAt (fun τ ↦ g s₀ (τ * (T₀ - s₀))) ((T₀ - s₀) * g_r s₀ r) σ := by
        convert hmul_d.fun_mul he_d using 1
        dsimp only [g_r, e_r, e, r]; ring
      convert (hasDerivAt_id' σ).fun_mul hg_d using 1
      dsimp only [g, r]; ring
    obtain ⟨hdt_σ, hdr_σ, _, hdtr_σ, hdrr_σ⟩ := continuousOn_partials_comp hT hu
      (φ := fun σ ↦ (s₀, σ * (T₀ - s₀))) (s := Icc 0 1) (by fun_prop) (fun _ _ ↦ hs₀_T)
    have hΔ_bd_σ : ∀ σ ∈ Icc (0 : ℝ) 1,
        0 < 1 + (dr u s₀ (σ * (T₀ - s₀))) ^ 2 - (dtW T u s₀ (σ * (T₀ - s₀))) ^ 2 :=
      fun σ hσ ↦ hΔ_bd_p (s₀, σ) ⟨Ioo_subset_Icc_self hs₀, hσ⟩
    have he_σ := continuousOn_timeEnergyDensity_fn hdt_σ hdr_σ hΔ_bd_σ
    have hg_σ : ContinuousOn (fun σ ↦ g s₀ (σ * (T₀ - s₀))) (Icc 0 1) :=
      (by fun_prop : ContinuousOn (fun σ : ℝ ↦ σ * (T₀ - s₀)) (Icc 0 1)).fun_mul he_σ
    have hgr_σ : ContinuousOn (fun σ ↦ g_r s₀ (σ * (T₀ - s₀))) (Icc 0 1) :=
      he_σ.fun_add
        ((by fun_prop : ContinuousOn (fun σ : ℝ ↦ σ * (T₀ - s₀)) (Icc 0 1)).fun_mul
          (continuousOn_timeEnergyDerivVal hdt_σ hdr_σ hdtr_σ hdrr_σ hΔ_bd_σ))
    have hcont_bdry : ContinuousOn
        (fun σ ↦ g s₀ (σ * (T₀ - s₀)) + (T₀ - s₀) * σ * g_r s₀ (σ * (T₀ - s₀)))
        (uIcc (0 : ℝ) 1) := by
      rw [uIcc_of_le zero_le_one]
      exact hg_σ.fun_add ((continuousOn_const.fun_mul continuousOn_id).fun_mul hgr_σ)
    have hint_bdry : ∫ σ in (0 : ℝ)..1,
        (g s₀ (σ * (T₀ - s₀)) + (T₀ - s₀) * σ * g_r s₀ (σ * (T₀ - s₀))) = g s₀ (T₀ - s₀) := by
      simpa using
        intervalIntegral.integral_eq_sub_of_hasDerivAt hftc_σ hcont_bdry.intervalIntegrable
    obtain ⟨hdt_r, hdr_r, hdtt_r, hdtr_r, _⟩ := continuousOn_partials_comp hT hu
      (φ := fun r ↦ (s₀, r)) (s := Icc 0 (T₀ - s₀)) (by fun_prop) (fun _ _ ↦ hs₀_T)
    have hΔ_bd_r : ∀ r ∈ Icc 0 (T₀ - s₀),
        0 < 1 + (dr u s₀ r) ^ 2 - (dtW T u s₀ r) ^ 2 := fun r hr ↦ by
      simpa [radialDelta_def] using htl' s₀ hs₀_T r hr.1
    have hcont_gt : ContinuousOn (fun r ↦ g_t s₀ r) (Icc 0 (T₀ - s₀)) :=
      continuousOn_id.fun_mul (continuousOn_timeEnergyDerivVal hdt_r hdr_r hdtt_r hdtr_r hΔ_bd_r)
    have hint_gt_cov : ∫ σ in (0 : ℝ)..1, (T₀ - s₀) * g_t s₀ (σ * (T₀ - s₀)) =
        ∫ r in (0 : ℝ)..(T₀ - s₀), g_t s₀ r := by
      simpa using (integral_scale_shift (fun r ↦ g_t s₀ r) 0 (T₀ - s₀)).symm
    have hcont_gt_σ : ContinuousOn (fun σ ↦ (T₀ - s₀) * g_t s₀ (σ * (T₀ - s₀))) (Icc 0 1) :=
      continuousOn_const.fun_mul (hcont_gt.comp (by fun_prop)
        (fun σ hσ ↦ ⟨mul_nonneg hσ.1 hTs_pos.le, mul_le_of_le_one_left hTs_pos.le hσ.2⟩))
    have hK'_split : ∫ σ in (0 : ℝ)..1, K' s₀ σ =
        (∫ r in (0 : ℝ)..(T₀ - s₀), g_t s₀ r) - g s₀ (T₀ - s₀) := by
      have hsub := intervalIntegral.integral_sub
        ((hcont_gt_σ.mono (by rw [uIcc_of_le zero_le_one])).intervalIntegrable (μ := volume))
        hcont_bdry.intervalIntegrable
      rw [hint_gt_cov, hint_bdry] at hsub
      rw [← hsub]
      refine intervalIntegral.integral_congr fun σ _ ↦ ?_
      dsimp only [K']; ring
    have hcont_rp : ContinuousOn (fun r ↦ r * p s₀ r) (Icc 0 (T₀ - s₀)) := by
      have hΔ_r := continuousOn_radialDelta_fn hdt_r hdr_r
      have hS_ne' : ∀ r ∈ Icc 0 (T₀ - s₀),
          Real.sqrt (1 + (dr u s₀ r) ^ 2 - (dtW T u s₀ r) ^ 2) ≠ 0 :=
        fun r hr ↦ (Real.sqrt_pos.mpr (hΔ_bd_r r hr)).ne'
      have hp_r : ContinuousOn (fun r ↦ p s₀ r) (Icc 0 (T₀ - s₀)) :=
        ((hdt_r.fun_mul hdr_r).div hΔ_r.sqrt hS_ne').congr fun _ _ ↦ timeEnergyFlux_def _ _
      exact continuousOn_id.fun_mul hp_r
    have hderiv_rp : ∀ r ∈ Ioo 0 (T₀ - s₀), HasDerivAt (fun ρ ↦ ρ * p s₀ ρ) (g_t s₀ r) r := by
      intro r hr
      have hΔ : 0 < radialDelta T u s₀ r := htl' s₀ hs₀_T r hr.1.le
      have hfl := hasDerivAt_timeEnergyFlux hT hu hs₀_T hΔ
      have heq := hasDeriv_timeEnergyDensity_eq_flux hT hu htl hpde hs₀_T hr.1
      have hgt_eq : g_t s₀ r = derivWithin (fun s ↦ r * e s r) (Icc 0 T) s₀ :=
        ((hasDerivWithinAt_timeEnergyDensity hT hu hs₀_T hΔ).derivWithin
          (uniqueDiffOn_Icc hT s₀ hs₀_T)).symm
      convert hfl using 1
      rw [hgt_eq, heq, ← hfl.deriv]
    have hint_gt_val : ∫ r in (0 : ℝ)..(T₀ - s₀), g_t s₀ r = (T₀ - s₀) * p s₀ (T₀ - s₀) := by
      simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hTs_pos.le hcont_rp
        hderiv_rp (hcont_gt.mono (by rw [uIcc_of_le hTs_pos.le])).intervalIntegrable
    rw [hK'_split, hint_gt_val]
    have hΔ_bdry : 0 < 1 + (dr u s₀ (T₀ - s₀)) ^ 2 - (dtW T u s₀ (T₀ - s₀)) ^ 2 := by
      simpa [radialDelta_def] using htl' s₀ hs₀_T (T₀ - s₀) hTs_pos.le
    have hflux_le : p s₀ (T₀ - s₀) ≤ e s₀ (T₀ - s₀) :=
      (le_abs_self _).trans (timeEnergyDensity_sub_abs_flux_nonneg hΔ_bdry)
    change (T₀ - s₀) * p s₀ (T₀ - s₀) - (T₀ - s₀) * e s₀ (T₀ - s₀) ≤ 0
    nlinarith [hTs_pos, hflux_le]
  have hanti : AntitoneOn H (Icc 0 T₀) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T₀) hH_cont hH_deriv hH_nonpos
  simpa [H, g, e] using hanti ⟨le_rfl, hT₀.le⟩ ht ht.1

end Papers.arxiv_2212_08828

end
