/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuhki Hosoya, "On the Fragility of the
   Basis on the Hamilton-Jacobi-Bellman Equation in Economic Dynamics", arXiv:2203.10595 (v4),
   https://arxiv.org/abs/2203.10595, DOI: https://doi.org/10.1016/j.jmateco.2024.102940.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.ScalarSubdifferential
public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2203_10595.Defs

import PaperLib.Analysis.ODE.Caratheodory
import PaperLib.Analysis.ODE.CauchyPeano
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Comparison Principle, Pure Accumulation Path, and Monotonicity of the Value Function

Comparison lemma for scalar differential inequalities (`Lemma 1`), global existence, uniqueness,
positive lower bound, and affine-envelope upper bound for the pure accumulation path
$\hat{k}(t, k)$ solving $\dot{k}(t) = f(k(t))$, and monotonicity of the value
function $\bar{V}(k)$ in initial capital $k > 0$.

## Main declarations

* `Papers.arxiv_2203_10595.lemma1_comparison_right`,
  `Papers.arxiv_2203_10595.lemma1_comparison_left`,
  `Papers.arxiv_2203_10595.lemma1_comparison`,
  `Papers.arxiv_2203_10595.lemma1_comparison_of_hasDerivWithinAt`:
  one-sided Lipschitz comparison principle for positive scalar solutions on $[0, T]$.
* `Papers.arxiv_2203_10595.Theorem2ConditionII`, `Papers.arxiv_2203_10595.kPlus`,
  `Papers.arxiv_2203_10595.pureAccumPath`, `Papers.arxiv_2203_10595.exists_pureAccumPath`,
  `Papers.arxiv_2203_10595.pureAccumPath_ge_pos`,
  `Papers.arxiv_2203_10595.pureAccumPath_le_kPlus`,
  `Papers.arxiv_2203_10595.pureAccumPath_unique`:
  global pure accumulation path and uniform positive lower and exponential upper bounds.
* `Papers.arxiv_2203_10595.valueFunction_mono_of_ii`,
  `Papers.arxiv_2203_10595.valueFunctionReal_monoOn`:
  monotonicity of the value function in initial capital under condition (ii).

## Source correspondence

* `main.tex` (`arXiv:2203.10595v4`):
  Appendix Subsection C.1 (`Lemma 1`, , , ) and
  Appendix Subsection C.2.

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2203_10595

section ComparisonLemma

private lemma isCompact_Icc_sep_le {a b : ℝ} {φ ψ : ℝ → ℝ}
    (hφ : ContinuousOn φ (Icc a b)) (hψ : ContinuousOn ψ (Icc a b)) :
    IsCompact {t ∈ Icc a b | φ t ≤ ψ t} := by
  have heq : {t ∈ Icc a b | φ t ≤ ψ t} =
      (fun t : Icc a b ↦ (t : ℝ)) '' {t : Icc a b | φ t ≤ ψ t} := by
    ext x; simp only [mem_ofPred_eq, mem_image, Subtype.exists, exists_and_right, exists_eq_right]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩
  rw [heq]
  exact ((isCompact_iff_isCompact_univ.mp isCompact_Icc).of_isClosed_subset
    (isClosed_le (continuousOn_iff_continuous_domRestrict.mp hφ)
      (continuousOn_iff_continuous_domRestrict.mp hψ)) (subset_univ _)).image
    continuous_subtype_val

private lemma ac_and_ae_hasDerivAt_to_integral {k g : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hk_ac : AbsolutelyContinuousOnInterval k 0 T)
    (hk_deriv : ∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt k (g t) t) :
    IntegrableOn g (Icc 0 T) ∧ ∀ t ∈ Icc 0 T, k t = k 0 + ∫ s in (0 : ℝ)..t, g s := by
  have h1 := (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mp hk_ac.intervalIntegrable_deriv
  have hg_int : IntegrableOn g (Icc 0 T) := h1.congr_fun_ae (hk_deriv.mono fun _ ht ↦ ht.deriv)
  exact ⟨hg_int, (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    hT hg_int).mp ⟨hk_ac, hk_deriv⟩⟩

private lemma ac_and_ae_hasDerivAt_of_hasDerivWithinAt_Icc {k g : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hk_cont : ContinuousOn k (Icc 0 T)) (hg_cont : ContinuousOn g (Icc 0 T))
    (hk_deriv : ∀ t ∈ Icc 0 T, HasDerivWithinAt k (g t) (Icc 0 T) t) :
    AbsolutelyContinuousOnInterval k 0 T ∧
      ∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt k (g t) t := by
  have hg_int : IntegrableOn g (Icc 0 T) := hg_cont.integrableOn_Icc
  refine (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    hT hg_int).mpr fun t ht ↦ ?_
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · simp
  let G : ℝ → ℝ := fun u ↦ k u - (k 0 + ∫ s in (0 : ℝ)..u, g s)
  have hprim : ContinuousOn (fun u ↦ ∫ s in (0 : ℝ)..u, g s) (Icc 0 T) := by
    have h := intervalIntegral.continuousOn_primitive_interval (uIcc_of_le hT ▸ hg_int)
    rwa [uIcc_of_le hT] at h
  have hG_cont : ContinuousOn G (Icc 0 t) :=
    (hk_cont.sub (continuousOn_const.add hprim)).mono (Icc_subset_Icc_right ht.2)
  have hG_deriv : ∀ u ∈ Ioo 0 t, HasDerivAt G 0 u := fun u hu ↦ by
    have huT : u ∈ Ioo 0 T := ⟨hu.1, hu.2.trans_le ht.2⟩
    have hdp := intervalIntegral.integral_hasDerivAt_right
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hu.1.le).mpr
        (hg_int.mono_set (Icc_subset_Icc_right (hu.2.le.trans ht.2))))
      ⟨Ioo 0 T, Ioo_mem_nhds huT.1 huT.2,
        (hg_cont.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo⟩
      (hg_cont.continuousAt (Icc_mem_nhds huT.1 huT.2))
    exact (((hk_deriv u (Ioo_subset_Icc_self huT)).hasDerivAt (Icc_mem_nhds huT.1 huT.2)).sub
      ((hasDerivAt_const u (k 0)).add hdp)).congr_deriv (by ring)
  have hconst : ∀ u ∈ Ioo 0 t, G u = G (t / 2) := fun u hu ↦
    (convex_Ioo 0 t).is_const_of_fderivWithin_eq_zero
      (fun x hx ↦ (hG_deriv x hx).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ by
        rw [(hG_deriv x hx).hasFDerivAt.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Ioo 0 t x hx)]
        simp)
      hu ⟨half_pos ht_pos, half_lt_self ht_pos⟩
  have hnhds0 : (𝓝[Ioo 0 t] 0).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo ht_pos.ne]
    exact left_mem_Icc.mpr ht_pos.le
  have hnhdst : (𝓝[Ioo 0 t] t).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo ht_pos.ne]
    exact right_mem_Icc.mpr ht_pos.le
  have hG0 : G 0 = G (t / 2) := tendsto_nhds_unique
    ((hG_cont 0 (left_mem_Icc.mpr ht_pos.le)).mono Ioo_subset_Icc_self)
    (tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun u hu ↦ (hconst u hu).symm))
  have hGt : G t = G (t / 2) := tendsto_nhds_unique
    ((hG_cont t (right_mem_Icc.mpr ht_pos.le)).mono Ioo_subset_Icc_self)
    (tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun u hu ↦ (hconst u hu).symm))
  exact sub_eq_zero.mp (hGt.trans (hG0.symm.trans (by simp [G])))

private lemma exists_box_lipschitz_of_nhdsWithin {h : ℝ → ℝ → ℝ} {t₀ k₀ : ℝ}
    (ht₀ : t₀ ∈ Ici (0 : ℝ)) (hk₀ : k₀ ∈ Ioi (0 : ℝ))
    (hlip : ∀ t ∈ Ici (0 : ℝ), ∀ k ∈ Ioi (0 : ℝ),
      ∃ U ∈ 𝓝[(Ici (0 : ℝ) ×ˢ Ioi (0 : ℝ))] (t, k), ∃ L : ℝ,
        ∀ s x y, (s, x) ∈ U → (s, y) ∈ U → |h s x - h s y| ≤ L * |x - y|) :
    ∃ δ > 0, ∃ L ≥ 0, ∀ t ∈ Icc t₀ (t₀ + δ),
      ∀ x ∈ Icc (k₀ - δ) (k₀ + δ), ∀ y ∈ Icc (k₀ - δ) (k₀ + δ),
        |h t x - h t y| ≤ L * |x - y| := by
  obtain ⟨U, hU, L, hL⟩ := hlip t₀ ht₀ k₀ hk₀
  rw [mem_nhdsWithin] at hU; obtain ⟨V, hV_open, hV_mem, hVU⟩ := hU
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hV_open (t₀, k₀) hV_mem
  refine ⟨min (r / 2) (k₀ / 2), lt_min (half_pos hr) (half_pos hk₀), max L 0, le_max_right L 0, ?_⟩
  intro t ht x hx y hy
  have hmem : ∀ z ∈ Icc (k₀ - min (r / 2) (k₀ / 2)) (k₀ + min (r / 2) (k₀ / 2)), (t, z) ∈ U := by
    intro z hz
    have hm1 : min (r / 2) (k₀ / 2) ≤ r / 2 := min_le_left _ _
    have hm2 : min (r / 2) (k₀ / 2) ≤ k₀ / 2 := min_le_right _ _
    have hdt : |t - t₀| ≤ r / 2 := by rw [abs_of_nonneg (sub_nonneg.mpr ht.1)]; linarith [ht.2]
    have hdz : |z - k₀| ≤ r / 2 := abs_sub_le_iff.mpr ⟨by linarith [hz.2], by linarith [hz.1]⟩
    refine hVU ⟨hball ?_, ht₀.trans ht.1, ?_⟩
    · rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      exact (max_le hdt hdz).trans_lt (half_lt_self hr)
    · change 0 < z; have : 0 < k₀ := hk₀; linarith [hz.1]
  exact (hL t x y (hmem x hx) (hmem y hy)).trans
    (mul_le_mul_of_nonneg_right (le_max_left L 0) (abs_nonneg _))

private lemma exists_first_cross_of_gt {k₁ k₂ : ℝ → ℝ} {T : ℝ}
    (hk₀ : k₁ 0 ≤ k₂ 0) (hk₁_cont : ContinuousOn k₁ (Icc 0 T))
    (hk₂_cont : ContinuousOn k₂ (Icc 0 T)) (hex : ∃ t_star ∈ Icc 0 T, k₂ t_star < k₁ t_star) :
    ∃ t_star ∈ Icc 0 T, ∃ t_plus ∈ Ico 0 t_star,
      k₁ t_plus = k₂ t_plus ∧ ∀ s ∈ Ioc t_plus t_star, k₂ s < k₁ s := by
  obtain ⟨t_star, ht_star, hgt_star⟩ := hex
  have ht_star_pos : 0 < t_star := lt_of_le_of_ne ht_star.1 (fun h0 ↦ by subst h0; linarith)
  let S : Set ℝ := {t ∈ Icc 0 t_star | k₁ t ≤ k₂ t}
  have hsub : Icc 0 t_star ⊆ Icc 0 T := Icc_subset_Icc_right ht_star.2
  have hS_comp : IsCompact S := isCompact_Icc_sep_le (hk₁_cont.mono hsub) (hk₂_cont.mono hsub)
  set t_plus : ℝ := sSup S
  have ht_plus_mem : t_plus ∈ S := hS_comp.sSup_mem ⟨0, ⟨le_rfl, ht_star_pos.le⟩, hk₀⟩
  have ht_plus_lt : t_plus < t_star := lt_of_le_of_ne ht_plus_mem.1.2 (fun heq ↦ by
    have hle := ht_plus_mem.2; rw [heq] at hle; linarith)
  have hgt_after : ∀ s ∈ Ioc t_plus t_star, k₂ s < k₁ s := fun s hs ↦ by
    by_contra hle; push Not at hle
    exact not_lt_of_ge (le_csSup hS_comp.bddAbove ⟨⟨ht_plus_mem.1.1.trans hs.1.le, hs.2⟩, hle⟩) hs.1
  have heq_plus : k₁ t_plus = k₂ t_plus := by
    refine le_antisymm ht_plus_mem.2 ?_
    have hnhds : (𝓝[Ioc t_plus t_star] t_plus).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioc ht_plus_lt.ne]
      exact left_mem_Icc.mpr ht_plus_lt.le
    have hc : ContinuousWithinAt (fun s ↦ k₁ s - k₂ s) (Ioc t_plus t_star) t_plus :=
      ((hk₁_cont t_plus (hsub ht_plus_mem.1)).sub (hk₂_cont t_plus (hsub ht_plus_mem.1))).mono
        fun s hs ↦ hsub ⟨ht_plus_mem.1.1.trans hs.1.le, hs.2⟩
    have hge : 0 ≤ k₁ t_plus - k₂ t_plus := ge_of_tendsto hc
      (eventually_nhdsWithin_of_forall fun s hs ↦ sub_nonneg.mpr (hgt_after s hs).le)
    linarith
  exact ⟨t_star, ht_star, t_plus, ⟨ht_plus_mem.1.1, ht_plus_lt⟩, heq_plus, hgt_after⟩

private lemma lemma1_comparison_core {h₁ h₂ h_lip : ℝ → ℝ → ℝ} {T k₁₀ k₂₀ : ℝ}
    {k₁ k₂ : ℝ → ℝ} (hT : 0 ≤ T) (hk₀_le : k₁₀ ≤ k₂₀)
    (hh_le₁ : ∀ t ∈ Icc 0 T, ∀ k > 0, h₁ t k ≤ h_lip t k)
    (hh_le₂ : ∀ t ∈ Icc 0 T, ∀ k > 0, h_lip t k ≤ h₂ t k)
    (hhl_cont : ContinuousOn (Function.uncurry h_lip) (Ici 0 ×ˢ Ioi 0))
    (hhl_lip : ∀ t₀ ∈ Ici (0 : ℝ), ∀ k₀ ∈ Ioi (0 : ℝ),
      ∃ U ∈ 𝓝[(Ici (0 : ℝ) ×ˢ Ioi (0 : ℝ))] (t₀, k₀), ∃ L : ℝ,
        ∀ t x y, (t, x) ∈ U → (t, y) ∈ U → |h_lip t x - h_lip t y| ≤ L * |x - y|)
    (hk₁_init : k₁ 0 = k₁₀) (hk₂_init : k₂ 0 = k₂₀)
    (hk₁_pos : ∀ t ∈ Icc 0 T, 0 < k₁ t) (hk₂_pos : ∀ t ∈ Icc 0 T, 0 < k₂ t)
    (hk₁_ac : AbsolutelyContinuousOnInterval k₁ 0 T)
    (hk₁_deriv : ∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt k₁ (h₁ t (k₁ t)) t)
    (hk₂_ac : AbsolutelyContinuousOnInterval k₂ 0 T)
    (hk₂_deriv : ∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt k₂ (h₂ t (k₂ t)) t) :
    ∀ t ∈ Icc 0 T, k₁ t ≤ k₂ t := by
  by_contra hnot; push Not at hnot
  have hk₁_cont : ContinuousOn k₁ (Icc 0 T) := by simpa [uIcc_of_le hT] using hk₁_ac.continuousOn
  have hk₂_cont : ContinuousOn k₂ (Icc 0 T) := by simpa [uIcc_of_le hT] using hk₂_ac.continuousOn
  obtain ⟨t_star, ht_star, t_plus, ht_plus, heq_plus, hgt_after⟩ :=
    exists_first_cross_of_gt (by linarith) hk₁_cont hk₂_cont hnot
  have ht_plus_T : t_plus ∈ Icc 0 T := ⟨ht_plus.1, ht_plus.2.le.trans ht_star.2⟩
  obtain ⟨δ, hδ, L, hL0, hbox⟩ :=
    exists_box_lipschitz_of_nhdsWithin ht_plus.1 (hk₁_pos t_plus ht_plus_T) hhl_lip
  have hnhds1 := Metric.tendsto_nhds.mp (hk₁_cont t_plus ht_plus_T) δ hδ
  have hnhds2 := Metric.tendsto_nhds.mp (hk₂_cont t_plus ht_plus_T) δ hδ
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hnhds1 hnhds2
  obtain ⟨r₁, hr₁, hball1⟩ := hnhds1; obtain ⟨r₂, hr₂, hball2⟩ := hnhds2
  let step : ℝ := min (t_star - t_plus) (min δ (min (min (r₁ / 2) (r₂ / 2)) (1 / (L + 1))))
  have hstep_pos : 0 < step := lt_min (sub_pos.mpr ht_plus.2)
    (lt_min hδ (lt_min (lt_min (half_pos hr₁) (half_pos hr₂)) (by positivity)))
  have hstep_le_star : step ≤ t_star - t_plus := min_le_left _ _
  have hstep_le_δ : step ≤ δ := (min_le_right _ _).trans (min_le_left _ _)
  have hstep_le_r : step ≤ min (r₁ / 2) (r₂ / 2) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hstep_le_L : step ≤ 1 / (L + 1) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  let t_hi : ℝ := t_plus + step
  have ht_hi_T : t_hi ∈ Icc 0 T :=
    ⟨by linarith [ht_plus.1], (by linarith : t_hi ≤ t_star).trans ht_star.2⟩
  have hsub_hi : Icc t_plus t_hi ⊆ Icc 0 T := Icc_subset_Icc ht_plus.1 ht_hi_T.2
  obtain ⟨s_star, hs_star, hs_max⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (by linarith : t_plus ≤ t_hi)) ((hk₁_cont.sub hk₂_cont).mono hsub_hi)
  have hdiff_s_pos : 0 < k₁ s_star - k₂ s_star :=
    (sub_pos.mpr (hgt_after t_hi ⟨by linarith, by linarith⟩)).trans_le
      (hs_max (right_mem_Icc.mpr (by linarith)))
  obtain ⟨hh₁_int, hk₁_eq⟩ := ac_and_ae_hasDerivAt_to_integral hT hk₁_ac hk₁_deriv
  obtain ⟨hh₂_int, hk₂_eq⟩ := ac_and_ae_hasDerivAt_to_integral hT hk₂_ac hk₂_deriv
  have hs_T : s_star ∈ Icc 0 T := hsub_hi hs_star
  have hi1 : IntervalIntegrable (fun u ↦ h₁ u (k₁ u)) volume t_plus s_star :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hs_star.1).mpr
      (hh₁_int.mono_set (Icc_subset_Icc ht_plus.1 hs_T.2))
  have hil1 : IntervalIntegrable (fun u ↦ h_lip u (k₁ u)) volume t_plus s_star :=
    ((hhl_cont.comp (continuousOn_id.prodMk hk₁_cont) fun u hu ↦ ⟨hu.1, hk₁_pos u hu⟩).mono
      (Icc_subset_Icc ht_plus.1 hs_T.2)).intervalIntegrable_of_Icc hs_star.1
  have hil2 : IntervalIntegrable (fun u ↦ h_lip u (k₂ u)) volume t_plus s_star :=
    ((hhl_cont.comp (continuousOn_id.prodMk hk₂_cont) fun u hu ↦ ⟨hu.1, hk₂_pos u hu⟩).mono
      (Icc_subset_Icc ht_plus.1 hs_T.2)).intervalIntegrable_of_Icc hs_star.1
  have hi2 : IntervalIntegrable (fun u ↦ h₂ u (k₂ u)) volume t_plus s_star :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hs_star.1).mpr
      (hh₂_int.mono_set (Icc_subset_Icc ht_plus.1 hs_T.2))
  have hk₁_s : k₁ s_star = k₁ t_plus + ∫ u in t_plus..s_star, h₁ u (k₁ u) := by
    have := intervalIntegral.integral_add_adjacent_intervals
      ((intervalIntegrable_iff_integrableOn_Icc_of_le ht_plus.1).mpr
        (hh₁_int.mono_set (Icc_subset_Icc_right ht_plus_T.2))) hi1
    linarith [hk₁_eq t_plus ht_plus_T, hk₁_eq s_star hs_T]
  have hk₂_s : k₂ s_star = k₂ t_plus + ∫ u in t_plus..s_star, h₂ u (k₂ u) := by
    have := intervalIntegral.integral_add_adjacent_intervals
      ((intervalIntegrable_iff_integrableOn_Icc_of_le ht_plus.1).mpr
        (hh₂_int.mono_set (Icc_subset_Icc_right ht_plus_T.2))) hi2
    linarith [hk₂_eq t_plus ht_plus_T, hk₂_eq s_star hs_T]
  have hint_le1 : (∫ u in t_plus..s_star, h₁ u (k₁ u)) ≤ ∫ u in t_plus..s_star, h_lip u (k₁ u) :=
    intervalIntegral.integral_mono_on hs_star.1 hi1 hil1 fun u hu ↦
      hh_le₁ u (Icc_subset_Icc ht_plus.1 hs_T.2 hu) _
        (hk₁_pos u (Icc_subset_Icc ht_plus.1 hs_T.2 hu))
  have hint_le2 : (∫ u in t_plus..s_star, h_lip u (k₂ u)) ≤ ∫ u in t_plus..s_star, h₂ u (k₂ u) :=
    intervalIntegral.integral_mono_on hs_star.1 hil2 hi2 fun u hu ↦
      hh_le₂ u (Icc_subset_Icc ht_plus.1 hs_T.2 hu) _
        (hk₂_pos u (Icc_subset_Icc ht_plus.1 hs_T.2 hu))
  have hint_lip : (∫ u in t_plus..s_star, (h_lip u (k₁ u) - h_lip u (k₂ u))) ≤
      ∫ u in t_plus..s_star, L * (k₁ s_star - k₂ s_star) := by
    refine intervalIntegral.integral_mono_on hs_star.1 (hil1.sub hil2) intervalIntegrable_const ?_
    intro u hu; have hu_hi : u ∈ Icc t_plus t_hi := ⟨hu.1, hu.2.trans hs_star.2⟩
    have hd_u : dist u t_plus ≤ min (r₁ / 2) (r₂ / 2) := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hu.1)]; linarith [hu_hi.2]
    have hb1 := abs_sub_le_iff.mp (hball1 (hd_u.trans_lt
      ((min_le_left _ _).trans_lt (half_lt_self hr₁))) (hsub_hi hu_hi)).le
    have hb2 := abs_sub_le_iff.mp (hball2 (hd_u.trans_lt
      ((min_le_right _ _).trans_lt (half_lt_self hr₂))) (hsub_hi hu_hi)).le
    rw [← heq_plus] at hb2
    have hdiff_nn : 0 ≤ k₁ u - k₂ u := by
      rcases eq_or_lt_of_le hu.1 with rfl | hgt_u
      · simp [heq_plus]
      · exact sub_nonneg.mpr
          (hgt_after u ⟨hgt_u, hu.2.trans (hs_star.2.trans (by linarith [hstep_le_star]))⟩).le
    calc h_lip u (k₁ u) - h_lip u (k₂ u)
      _ ≤ |h_lip u (k₁ u) - h_lip u (k₂ u)| := le_abs_self _
      _ ≤ L * |k₁ u - k₂ u| := hbox u ⟨hu.1, by linarith [hu_hi.2]⟩
          (k₁ u) ⟨by linarith [hb1.2], by linarith [hb1.1]⟩
          (k₂ u) ⟨by linarith [hb2.2], by linarith [hb2.1]⟩
      _ = L * (k₁ u - k₂ u) := by rw [abs_of_nonneg hdiff_nn]
      _ ≤ L * (k₁ s_star - k₂ s_star) := mul_le_mul_of_nonneg_left (hs_max hu_hi) hL0
  have hLs_lt : L * (s_star - t_plus) < 1 :=
    (mul_le_mul_of_nonneg_left (by linarith [hs_star.2] : s_star - t_plus ≤ 1 / (L + 1))
      hL0).trans_lt (by rw [mul_one_div]; exact (div_lt_one (by positivity)).mpr (by linarith))
  rw [intervalIntegral.integral_sub hil1 hil2, intervalIntegral.integral_const,
    smul_eq_mul] at hint_lip
  have : k₁ s_star - k₂ s_star ≤ (L * (s_star - t_plus)) * (k₁ s_star - k₂ s_star) := by
    linarith [hk₁_s, hk₂_s, heq_plus, hint_le1, hint_le2, hint_lip]
  nlinarith

/-- **Lemma 1 (right-hand Lipschitz case, $i^* = 2$).**
If $h_1(t, k) \le h_2(t, k)$ on $[0, T] \times \mathbb{R}_{++}$, $h_2$ is continuous and locally
Lipschitz in $k$ on $\mathbb{R}_+ \times \mathbb{R}_{++}$, and $k_1, k_2$ are positive on $[0, T]$
and absolutely continuous solutions to $\dot{k}_i(t) = h_i(t, k_i(t))$ with $k_1(0) \le k_2(0)$,
then $k_1(t) \le k_2(t)$ for all $t \in [0, T]$. -/
theorem lemma1_comparison_right {h₁ h₂ : ℝ → ℝ → ℝ} {T k₁₀ k₂₀ : ℝ} {k₁ k₂ : ℝ → ℝ}
    (hT : 0 ≤ T) (hk₀_le : k₁₀ ≤ k₂₀) (hh_le : ∀ t ∈ Icc 0 T, ∀ k > 0, h₁ t k ≤ h₂ t k)
    (hh₂_cont : ContinuousOn (Function.uncurry h₂) (Ici 0 ×ˢ Ioi 0))
    (hh₂_lip : ∀ t₀ ∈ Ici (0 : ℝ), ∀ k₀ ∈ Ioi (0 : ℝ),
      ∃ U ∈ 𝓝[(Ici (0 : ℝ) ×ˢ Ioi (0 : ℝ))] (t₀, k₀), ∃ L : ℝ,
        ∀ t x y, (t, x) ∈ U → (t, y) ∈ U → |h₂ t x - h₂ t y| ≤ L * |x - y|)
    (hk₁_init : k₁ 0 = k₁₀) (hk₂_init : k₂ 0 = k₂₀)
    (hk₁_pos : ∀ t ∈ Icc 0 T, 0 < k₁ t) (hk₂_pos : ∀ t ∈ Icc 0 T, 0 < k₂ t)
    (hk₁_ac : AbsolutelyContinuousOnInterval k₁ 0 T)
    (hk₁_deriv : ∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt k₁ (h₁ t (k₁ t)) t)
    (hk₂_ac : AbsolutelyContinuousOnInterval k₂ 0 T)
    (hk₂_deriv : ∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt k₂ (h₂ t (k₂ t)) t) :
    ∀ t ∈ Icc 0 T, k₁ t ≤ k₂ t :=
  lemma1_comparison_core hT hk₀_le hh_le (fun _ _ _ _ ↦ le_rfl) hh₂_cont hh₂_lip
    hk₁_init hk₂_init hk₁_pos hk₂_pos hk₁_ac hk₁_deriv hk₂_ac hk₂_deriv

/-- **Lemma 1 (left-hand Lipschitz case, $i^* = 1$).**
Symmetric counterpart of `lemma1_comparison_right` when $h_1$ is continuous and locally
Lipschitz in $k$ on $\mathbb{R}_+ \times \mathbb{R}_{++}$. -/
theorem lemma1_comparison_left {h₁ h₂ : ℝ → ℝ → ℝ} {T k₁₀ k₂₀ : ℝ} {k₁ k₂ : ℝ → ℝ}
    (hT : 0 ≤ T) (hk₀_le : k₁₀ ≤ k₂₀) (hh_le : ∀ t ∈ Icc 0 T, ∀ k > 0, h₁ t k ≤ h₂ t k)
    (hh₁_cont : ContinuousOn (Function.uncurry h₁) (Ici 0 ×ˢ Ioi 0))
    (hh₁_lip : ∀ t₀ ∈ Ici (0 : ℝ), ∀ k₀ ∈ Ioi (0 : ℝ),
      ∃ U ∈ 𝓝[(Ici (0 : ℝ) ×ˢ Ioi (0 : ℝ))] (t₀, k₀), ∃ L : ℝ,
        ∀ t x y, (t, x) ∈ U → (t, y) ∈ U → |h₁ t x - h₁ t y| ≤ L * |x - y|)
    (hk₁_init : k₁ 0 = k₁₀) (hk₂_init : k₂ 0 = k₂₀)
    (hk₁_pos : ∀ t ∈ Icc 0 T, 0 < k₁ t) (hk₂_pos : ∀ t ∈ Icc 0 T, 0 < k₂ t)
    (hk₁_ac : AbsolutelyContinuousOnInterval k₁ 0 T)
    (hk₁_deriv : ∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt k₁ (h₁ t (k₁ t)) t)
    (hk₂_ac : AbsolutelyContinuousOnInterval k₂ 0 T)
    (hk₂_deriv : ∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt k₂ (h₂ t (k₂ t)) t) :
    ∀ t ∈ Icc 0 T, k₁ t ≤ k₂ t :=
  lemma1_comparison_core hT hk₀_le (fun _ _ _ _ ↦ le_rfl) hh_le hh₁_cont hh₁_lip
    hk₁_init hk₂_init hk₁_pos hk₂_pos hk₁_ac hk₁_deriv hk₂_ac hk₂_deriv

/-- **Lemma 1 (combined form for $i^* \in \{1, 2\}$).**
Comparison principle for positive solutions to $\dot{k}_i(t) = h_i(t, k_i(t))$ when either $h_1$
or $h_2$ is continuous and locally Lipschitz in $k$ on $\mathbb{R}_+ \times \mathbb{R}_{++}$. -/
theorem lemma1_comparison {h₁ h₂ : ℝ → ℝ → ℝ} {T k₁₀ k₂₀ : ℝ} {k₁ k₂ : ℝ → ℝ}
    (hT : 0 ≤ T) (hk₀_le : k₁₀ ≤ k₂₀) (hh_le : ∀ t ∈ Icc 0 T, ∀ k > 0, h₁ t k ≤ h₂ t k)
    (hreg :
      (ContinuousOn (Function.uncurry h₁) (Ici 0 ×ˢ Ioi 0) ∧
        ∀ t₀ ∈ Ici (0 : ℝ), ∀ k₀ ∈ Ioi (0 : ℝ),
          ∃ U ∈ 𝓝[(Ici (0 : ℝ) ×ˢ Ioi (0 : ℝ))] (t₀, k₀), ∃ L : ℝ,
            ∀ t x y, (t, x) ∈ U → (t, y) ∈ U → |h₁ t x - h₁ t y| ≤ L * |x - y|) ∨
      (ContinuousOn (Function.uncurry h₂) (Ici 0 ×ˢ Ioi 0) ∧
        ∀ t₀ ∈ Ici (0 : ℝ), ∀ k₀ ∈ Ioi (0 : ℝ),
          ∃ U ∈ 𝓝[(Ici (0 : ℝ) ×ˢ Ioi (0 : ℝ))] (t₀, k₀), ∃ L : ℝ,
            ∀ t x y, (t, x) ∈ U → (t, y) ∈ U → |h₂ t x - h₂ t y| ≤ L * |x - y|))
    (hk₁_init : k₁ 0 = k₁₀) (hk₂_init : k₂ 0 = k₂₀)
    (hk₁_pos : ∀ t ∈ Icc 0 T, 0 < k₁ t) (hk₂_pos : ∀ t ∈ Icc 0 T, 0 < k₂ t)
    (hk₁_ac : AbsolutelyContinuousOnInterval k₁ 0 T)
    (hk₁_deriv : ∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt k₁ (h₁ t (k₁ t)) t)
    (hk₂_ac : AbsolutelyContinuousOnInterval k₂ 0 T)
    (hk₂_deriv : ∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt k₂ (h₂ t (k₂ t)) t) :
    ∀ t ∈ Icc 0 T, k₁ t ≤ k₂ t :=
  hreg.elim
    (fun ⟨hc, hl⟩ ↦ lemma1_comparison_left hT hk₀_le hh_le hc hl
      hk₁_init hk₂_init hk₁_pos hk₂_pos hk₁_ac hk₁_deriv hk₂_ac hk₂_deriv)
    (fun ⟨hc, hl⟩ ↦ lemma1_comparison_right hT hk₀_le hh_le hc hl
      hk₁_init hk₂_init hk₁_pos hk₂_pos hk₁_ac hk₁_deriv hk₂_ac hk₂_deriv)

/-- Specialization of `lemma1_comparison` to everywhere-differentiable solutions on `[0, T]`
with continuous right-hand sides along the trajectories. -/
theorem lemma1_comparison_of_hasDerivWithinAt {h₁ h₂ : ℝ → ℝ → ℝ} {T k₁₀ k₂₀ : ℝ} {k₁ k₂ : ℝ → ℝ}
    (hT : 0 ≤ T) (hk₀_le : k₁₀ ≤ k₂₀) (hh_le : ∀ t ∈ Icc 0 T, ∀ k > 0, h₁ t k ≤ h₂ t k)
    (hreg :
      (ContinuousOn (Function.uncurry h₁) (Ici 0 ×ˢ Ioi 0) ∧
        ∀ t₀ ∈ Ici (0 : ℝ), ∀ k₀ ∈ Ioi (0 : ℝ),
          ∃ U ∈ 𝓝[(Ici (0 : ℝ) ×ˢ Ioi (0 : ℝ))] (t₀, k₀), ∃ L : ℝ,
            ∀ t x y, (t, x) ∈ U → (t, y) ∈ U → |h₁ t x - h₁ t y| ≤ L * |x - y|) ∨
      (ContinuousOn (Function.uncurry h₂) (Ici 0 ×ˢ Ioi 0) ∧
        ∀ t₀ ∈ Ici (0 : ℝ), ∀ k₀ ∈ Ioi (0 : ℝ),
          ∃ U ∈ 𝓝[(Ici (0 : ℝ) ×ˢ Ioi (0 : ℝ))] (t₀, k₀), ∃ L : ℝ,
            ∀ t x y, (t, x) ∈ U → (t, y) ∈ U → |h₂ t x - h₂ t y| ≤ L * |x - y|))
    (hk₁_init : k₁ 0 = k₁₀) (hk₂_init : k₂ 0 = k₂₀)
    (hk₁_pos : ∀ t ∈ Icc 0 T, 0 < k₁ t) (hk₂_pos : ∀ t ∈ Icc 0 T, 0 < k₂ t)
    (hk₁_cont : ContinuousOn k₁ (Icc 0 T)) (hk₂_cont : ContinuousOn k₂ (Icc 0 T))
    (hh₁_t_cont : ContinuousOn (fun t ↦ h₁ t (k₁ t)) (Icc 0 T))
    (hh₂_t_cont : ContinuousOn (fun t ↦ h₂ t (k₂ t)) (Icc 0 T))
    (hk₁_deriv : ∀ t ∈ Icc 0 T, HasDerivWithinAt k₁ (h₁ t (k₁ t)) (Icc 0 T) t)
    (hk₂_deriv : ∀ t ∈ Icc 0 T, HasDerivWithinAt k₂ (h₂ t (k₂ t)) (Icc 0 T) t) :
    ∀ t ∈ Icc 0 T, k₁ t ≤ k₂ t := by
  obtain ⟨h1_ac, h1_ae⟩ :=
    ac_and_ae_hasDerivAt_of_hasDerivWithinAt_Icc hT hk₁_cont hh₁_t_cont hk₁_deriv
  obtain ⟨h2_ac, h2_ae⟩ :=
    ac_and_ae_hasDerivAt_of_hasDerivWithinAt_Icc hT hk₂_cont hh₂_t_cont hk₂_deriv
  exact lemma1_comparison hT hk₀_le hh_le hreg hk₁_init hk₂_init hk₁_pos hk₂_pos
    h1_ac h1_ae h2_ac h2_ae

end ComparisonLemma

section PureAccumulation

/-- **Condition (ii) of Theorem 2.**
There exist $k_1, k_2 > 0$ and $p_2 \in \partial f(k_2)$ such that $D_+ f(k_1) > \rho > p_2 > 0$. -/
@[expose] def Theorem2ConditionII (ρ : ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ k₁ > 0, ∃ k₂ > 0, ∃ p₂ ∈ ConcaveOn.scalarSubdiff (Ici 0) f k₂,
    derivWithin f (Ioi k₁) k₁ > ρ ∧ ρ > p₂ ∧ p₂ > 0

theorem theorem2ConditionII_iff {ρ : ℝ} {f : ℝ → ℝ} :
    Theorem2ConditionII ρ f ↔
      ∃ k₁ > 0, ∃ k₂ > 0, ∃ p₂ ∈ ConcaveOn.scalarSubdiff (Ici 0) f k₂,
        derivWithin f (Ioi k₁) k₁ > ρ ∧ ρ > p₂ ∧ p₂ > 0 := Iff.rfl

/-- Upper comparison trajectory $k^+(t) = e^{p_2 t}[k + A(1 - e^{-p_2 t})]$ with
$A = (f(k_2) - p_2 k_2) / p_2$ solving $\dot{k}^+(t) = p_2(k^+(t) - k_2) + f(k_2)$,
$k^+(0) = k$. -/
@[expose] noncomputable def kPlus (f : ℝ → ℝ) (p₂ k₂ k t : ℝ) : ℝ :=
  Real.exp (p₂ * t) * (k + ((f k₂ - p₂ * k₂) / p₂) * (1 - Real.exp (-p₂ * t)))

/-- Explicit unfolding of `kPlus`. -/
@[simp]
theorem kPlus_apply (f : ℝ → ℝ) (p₂ k₂ k t : ℝ) :
    kPlus f p₂ k₂ k t =
      Real.exp (p₂ * t) * (k + ((f k₂ - p₂ * k₂) / p₂) * (1 - Real.exp (-p₂ * t))) := rfl

/-- Initial value $k^+(0) = k$. -/
theorem kPlus_zero (f : ℝ → ℝ) (p₂ k₂ k : ℝ) : kPlus f p₂ k₂ k 0 = k := by simp [kPlus]

/-- Positivity of $k^+(t)$ for $t \ge 0$ when $p_2 > 0$, $k > 0$, and $f(k_2) - p_2 k_2 \ge 0$. -/
theorem kPlus_pos {f : ℝ → ℝ} {p₂ k₂ k t : ℝ}
    (hp₂ : 0 < p₂) (hk : 0 < k) (hA : 0 ≤ f k₂ - p₂ * k₂) (ht : 0 ≤ t) :
    0 < kPlus f p₂ k₂ k t := by
  dsimp [kPlus]
  have h1 : Real.exp (-p₂ * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  exact mul_pos (Real.exp_pos _)
    (by linarith [mul_nonneg (div_nonneg hA hp₂.le) (sub_nonneg.mpr h1)])

/-- Monotonicity of $k^+(t)$ on $\mathbb{R}_+$ when $p_2 > 0$, $k > 0$, and
$f(k_2) - p_2 k_2 \ge 0$. -/
theorem kPlus_monotoneOn {f : ℝ → ℝ} {p₂ k₂ k : ℝ}
    (hp₂ : 0 < p₂) (hk : 0 < k) (hA : 0 ≤ f k₂ - p₂ * k₂) :
    MonotoneOn (kPlus f p₂ k₂ k) (Ici 0) := by
  intro s hs t ht hst; dsimp [kPlus]
  have hexp1 : Real.exp (p₂ * s) ≤ Real.exp (p₂ * t) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hst hp₂.le)
  have hexp2 : 1 - Real.exp (-p₂ * s) ≤ 1 - Real.exp (-p₂ * t) := by
    have : Real.exp (-p₂ * t) ≤ Real.exp (-p₂ * s) := Real.exp_le_exp.mpr (by nlinarith); linarith
  have hterm : 0 ≤ ((f k₂ - p₂ * k₂) / p₂) * (1 - Real.exp (-p₂ * s)) :=
    mul_nonneg (div_nonneg hA hp₂.le)
      (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [show 0 ≤ s from hs])))
  exact mul_le_mul hexp1
    (add_le_add_right (mul_le_mul_of_nonneg_left hexp2 (div_nonneg hA hp₂.le)) k)
    (by linarith) (Real.exp_nonneg _)

/-- Differential equation $\dot{k}^+(t) = p_2(k^+(t) - k_2) + f(k_2)$ satisfied by `kPlus`. -/
theorem kPlus_hasDerivAt {f : ℝ → ℝ} {p₂ k₂ k : ℝ} (hp₂ : p₂ ≠ 0) (t : ℝ) :
    HasDerivAt (kPlus f p₂ k₂ k) (p₂ * (kPlus f p₂ k₂ k t - k₂) + f k₂) t := by
  set A : ℝ := (f k₂ - p₂ * k₂) / p₂
  have hrew : kPlus f p₂ k₂ k = fun s ↦ (k + A) * Real.exp (p₂ * s) - A := by
    ext s; dsimp [kPlus, A]
    have hexp : Real.exp (p₂ * s) * Real.exp (-p₂ * s) = 1 := by
      rw [← Real.exp_add, show p₂ * s + -p₂ * s = 0 by ring, Real.exp_zero]
    calc Real.exp (p₂ * s) * (k + A * (1 - Real.exp (-p₂ * s)))
      _ = (k + A) * Real.exp (p₂ * s) - A * (Real.exp (p₂ * s) * Real.exp (-p₂ * s)) := by ring
      _ = (k + A) * Real.exp (p₂ * s) - A := by rw [hexp, mul_one]
  rw [hrew]
  have hd1 : HasDerivAt (fun s : ℝ ↦ p₂ * s) p₂ t := by simpa using (hasDerivAt_id t).const_mul p₂
  refine ((hd1.exp.const_mul (k + A)).sub_const A).congr_deriv ?_
  have hpA : p₂ * A = f k₂ - p₂ * k₂ := mul_div_cancel₀ _ hp₂
  calc (k + A) * (Real.exp (p₂ * t) * p₂)
    _ = p₂ * ((k + A) * Real.exp (p₂ * t) - A) + p₂ * A := by ring
    _ = p₂ * ((k + A) * Real.exp (p₂ * t) - A - k₂) + f k₂ := by rw [hpA]; ring

/-- Under Assumption F, any supporting slope $p_2 \in \partial f(k_2)$ satisfies
$f(x) \le p_2(x - k_2) + f(k_2)$ for all $x \ge 0$ and $f(k_2) - p_2 k_2 \ge 0$. -/
theorem AssumptionF.le_tangent_of_mem_scalarSubdiff {f : ℝ → ℝ} (hf : AssumptionF f)
    {k₂ p₂ : ℝ} (hp₂ : p₂ ∈ ConcaveOn.scalarSubdiff (Ici 0) f k₂) :
    0 ≤ f k₂ - p₂ * k₂ ∧ ∀ x ≥ 0, f x ≤ p₂ * (x - k₂) + f k₂ := by
  have h0 := hp₂ 0 (le_rfl : (0 : ℝ) ∈ Ici 0); rw [hf.2.2] at h0
  exact ⟨by linarith, fun x hx ↦ by linarith [hp₂ x hx]⟩

/-- Under Assumption F, if $D_+ f(k_1) > 0$ at $k_1 > 0$, then $f(\varepsilon) > 0$ for every
$\varepsilon \in (0, k_1)$. -/
theorem AssumptionF.pos_of_lt_of_rightDeriv_pos {f : ℝ → ℝ} (hf : AssumptionF f)
    {k₁ ε : ℝ} (hk₁ : 0 < k₁) (hd₁ : 0 < derivWithin f (Ioi k₁) k₁)
    (hε0 : 0 < ε) (hε1 : ε < k₁) : 0 < f ε := by
  have hk₁_int : k₁ ∈ interior (Ici (0 : ℝ)) := by rwa [interior_Ici]
  obtain ⟨p₁, hp₁⟩ := hf.2.1.nonempty_scalarSubdiff_of_mem_interior hk₁_int
  have hp₁_sub : p₁ ∈ ConcaveOn.scalarSubdiff (Ici 0) f k₁ := hp₁
  rw [hf.2.1.scalarSubdiff_eq_Icc_of_mem_interior hk₁_int] at hp₁
  have hp₁_pos : 0 < p₁ := hd₁.trans_le hp₁.1
  have hfk₁_ge := (hf.le_tangent_of_mem_scalarSubdiff hp₁_sub).1
  have hfk₁_pos : 0 < f k₁ := by nlinarith
  have hconc := hf.2.1.2 (le_rfl : (0 : ℝ) ∈ Ici 0) hk₁.le
    (sub_nonneg.mpr ((div_le_one hk₁).mpr hε1.le)) (div_nonneg hε0.le hk₁.le)
    (sub_add_cancel 1 (ε / k₁))
  simp only [smul_eq_mul, mul_zero, zero_add, div_mul_cancel₀ _ hk₁.ne', hf.2.2] at hconc
  exact (mul_pos (div_pos hε0 hk₁) hfk₁_pos).trans_le hconc

/-- The pure accumulation path $\hat{k}(t, k)$ solving $\dot{k}(t) = f(k(t))$, $k(0) = k$. -/
noncomputable def pureAccumPath (f : ℝ → ℝ) (k t : ℝ) : ℝ := by
  classical
  exact if h : ∃ y : ℝ → ℝ, y 0 = k ∧
      ∀ s ∈ Ici (0 : ℝ), 0 < y s ∧ HasDerivWithinAt y (f (y s)) (Ici 0) s then
    Classical.choose h t
  else 0

private lemma pureAccum_finite_horizon_bounds {f : ℝ → ℝ} (hf : AssumptionF f) {k₁ k₂ p₂ k : ℝ}
    (hk₁ : 0 < k₁) (hp₂_sub : p₂ ∈ ConcaveOn.scalarSubdiff (Ici 0) f k₂)
    (hd₁ : 0 < derivWithin f (Ioi k₁) k₁) (hp₂ : 0 < p₂) (hk : 0 < k) {T : ℝ} (hT : 0 < T)
    {z : ℝ → ℝ} (hz0 : z 0 = k) (hz_pos : ∀ t ∈ Icc 0 T, 0 < z t)
    (hz_deriv : ∀ t ∈ Icc 0 T, HasDerivWithinAt z (f (z t)) (Icc 0 T) t) :
    ∀ t ∈ Icc 0 T, min k k₁ / 2 ≤ z t ∧ z t ≤ kPlus f p₂ k₂ k t := by
  let ε : ℝ := min k k₁ / 2
  have hε_pos : 0 < ε := half_pos (lt_min hk hk₁)
  have hε_lt_k : ε < k := by dsimp [ε]; linarith [min_le_left k k₁]
  have hfε_pos : 0 < f ε :=
    hf.pos_of_lt_of_rightDeriv_pos hk₁ hd₁ hε_pos (by dsimp [ε]; linarith [min_le_right k k₁])
  obtain ⟨hA_nn, htan⟩ := hf.le_tangent_of_mem_scalarSubdiff hp₂_sub
  have hz_cont : ContinuousOn z (Icc 0 T) := fun t ht ↦ (hz_deriv t ht).continuousWithinAt
  have hupper_t : ∀ t ∈ Icc 0 T, z t ≤ kPlus f p₂ k₂ k t :=
    lemma1_comparison_of_hasDerivWithinAt hT.le le_rfl (fun _ _ x hx ↦ htan x hx.le)
      (Or.inr ⟨((continuous_const.mul (continuous_snd.sub continuous_const)).add
          continuous_const).continuousOn,
        fun _ _ _ _ ↦ ⟨univ, Filter.univ_mem, p₂, fun _ x y _ _ ↦ by
          rw [show p₂ * (x - k₂) + f k₂ - (p₂ * (y - k₂) + f k₂) = p₂ * (x - y) by ring,
            abs_mul, abs_of_pos hp₂]⟩⟩)
      hz0 (kPlus_zero f p₂ k₂ k) hz_pos (fun t ht ↦ kPlus_pos hp₂ hk hA_nn ht.1)
      hz_cont (fun t _ ↦ (kPlus_hasDerivAt hp₂.ne' t).continuousAt.continuousWithinAt)
      (hf.1.comp hz_cont fun t ht ↦ (hz_pos t ht).le)
      (fun t _ ↦ ((continuousAt_const.mul ((kPlus_hasDerivAt hp₂.ne' t).continuousAt.sub
        continuousAt_const)).add continuousAt_const).continuousWithinAt)
      hz_deriv (fun t _ ↦ (kPlus_hasDerivAt hp₂.ne' t).hasDerivWithinAt)
  have hlower_t : ∀ t ∈ Icc 0 T, ε ≤ z t := by
    by_contra hnot; push Not at hnot
    obtain ⟨t_bad, ht_bad, hz_bad⟩ := hnot
    have ht_bad_pos : 0 < t_bad := lt_of_le_of_ne ht_bad.1 (fun h0 ↦ by subst h0; linarith)
    let S : Set ℝ := {s ∈ Icc 0 t_bad | ε ≤ z s}
    have hsub : Icc 0 t_bad ⊆ Icc 0 T := Icc_subset_Icc_right ht_bad.2
    have hS_comp : IsCompact S := isCompact_Icc_sep_le continuousOn_const (hz_cont.mono hsub)
    set t_plus : ℝ := sSup S
    have ht_plus_mem : t_plus ∈ S :=
      hS_comp.sSup_mem ⟨0, ⟨le_rfl, ht_bad_pos.le⟩, hε_lt_k.le.trans hz0.ge⟩
    have ht_plus_lt : t_plus < t_bad := lt_of_le_of_ne ht_plus_mem.1.2 (fun heq ↦ by
      have hle := ht_plus_mem.2; rw [heq] at hle; linarith)
    have hlt_after : ∀ s ∈ Ioc t_plus t_bad, z s < ε := fun s hs ↦ by
      by_contra hle; push Not at hle
      exact not_lt_of_ge
        (le_csSup hS_comp.bddAbove ⟨⟨ht_plus_mem.1.1.trans hs.1.le, hs.2⟩, hle⟩) hs.1
    have hz_plus : z t_plus = ε := by
      refine le_antisymm ?_ ht_plus_mem.2
      have hnhds : (𝓝[Ioc t_plus t_bad] t_plus).NeBot := by
        rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioc ht_plus_lt.ne]
        exact left_mem_Icc.mpr ht_plus_lt.le
      have hc_ioc : ContinuousWithinAt z (Ioc t_plus t_bad) t_plus :=
        (hz_cont t_plus (hsub ht_plus_mem.1)).mono
          fun s hs ↦ ⟨ht_plus_mem.1.1.trans hs.1.le, hs.2.trans ht_bad.2⟩
      exact le_of_tendsto hc_ioc (eventually_nhdsWithin_of_forall fun s hs ↦ (hlt_after s hs).le)
    have hd_right : HasDerivWithinAt z (f ε) (Ioi t_plus) t_plus := by
      have hd0 := hz_deriv t_plus (hsub ht_plus_mem.1); rw [hz_plus] at hd0
      refine hd0.mono_of_mem_nhdsWithin (mem_nhdsWithin.mpr ⟨Ioo (-1) t_bad, isOpen_Ioo,
        ⟨by linarith [ht_plus_mem.1.1], ht_plus_lt⟩, fun s ⟨⟨_, hsb⟩, hsp⟩ ↦
          ⟨ht_plus_mem.1.1.trans hsp.le, hsb.le.trans ht_bad.2⟩⟩)
    have hsl_tend := hasDerivWithinAt_iff_tendsto_slope.mp hd_right
    simp only [mem_Ioi, lt_self_iff_false, not_false_eq_true, sdiff_singleton_eq_self] at hsl_tend
    obtain ⟨s, hs_sl, hs_ioo⟩ :=
      ((hsl_tend.eventually (lt_mem_nhds hfε_pos)).and (Ioo_mem_nhdsGT ht_plus_lt)).exists
    rw [slope_def_field, hz_plus] at hs_sl
    have := (div_pos_iff_of_pos_right (sub_pos.mpr hs_ioo.1)).mp hs_sl
    exact not_lt_of_ge (hlt_after s ⟨hs_ioo.1, hs_ioo.2.le⟩).le (by linarith)
  exact fun t ht ↦ ⟨hlower_t t ht, hupper_t t ht⟩

/-- Global existence of a positive solution to $\dot{k}(t) = f(k(t))$, $k(0) = k$
with uniform positive lower bound $\min(k, k_1)/2$ and upper bound $k^+(t)$. -/
theorem exists_pureAccumPath {f : ℝ → ℝ} (hf : AssumptionF f) {k₁ k₂ p₂ k : ℝ} (hk₁ : 0 < k₁)
    (hp₂_sub : p₂ ∈ ConcaveOn.scalarSubdiff (Ici 0) f k₂)
    (hd₁ : 0 < derivWithin f (Ioi k₁) k₁) (hp₂ : 0 < p₂) (hk : 0 < k) :
    ∃ y : ℝ → ℝ, y 0 = k ∧
      ∀ t ∈ Ici (0 : ℝ), 0 < y t ∧ HasDerivWithinAt y (f (y t)) (Ici 0) t ∧
        min k k₁ / 2 ≤ y t ∧ y t ≤ kPlus f p₂ k₂ k t := by
  let ε : ℝ := min k k₁ / 2
  have hε_pos : 0 < ε := half_pos (lt_min hk hk₁)
  have hε_lt_k : ε ≤ k := by dsimp [ε]; linarith [min_le_left k k₁]
  obtain ⟨hA_nn, _⟩ := hf.le_tangent_of_mem_scalarSubdiff hp₂_sub
  have hk_le_kPlus : ∀ T : ℝ, 0 < T → k ≤ kPlus f p₂ k₂ k T := fun T hT ↦ by
    simpa only [kPlus_zero] using
      kPlus_monotoneOn hp₂ hk hA_nn (le_rfl : (0 : ℝ) ∈ Ici 0) hT.le hT.le
  obtain ⟨y, hy0, hy_all⟩ := ODE.exists_forall_ge_hasDerivWithinAt_Ici_of_bounds
    hk (hf.1.mono Ioi_subset_Ici_self) (fun _ _ ↦ hε_pos)
    (fun T hT ↦ hε_lt_k.trans (hk_le_kPlus T hT))
    (fun _ _ _ _ _ ↦ le_rfl) ((kPlus_monotoneOn hp₂ hk hA_nn).mono fun _ hx ↦ le_of_lt hx)
    (fun T hT ↦ ⟨hε_lt_k, hk_le_kPlus T hT⟩)
    (fun T hT z hz0 hz_pos hz_deriv t ht ↦ by
      rw [zero_add] at hz_pos hz_deriv ht
      obtain ⟨hlo, hhi⟩ := pureAccum_finite_horizon_bounds hf hk₁ hp₂_sub hd₁ hp₂ hk hT
        hz0 hz_pos hz_deriv t ht
      exact ⟨hlo, hhi.trans (kPlus_monotoneOn hp₂ hk hA_nn ht.1 hT.le ht.2)⟩)
  refine ⟨y, hy0, fun t ht ↦ ?_⟩
  obtain ⟨hy_pos, hy_deriv⟩ := hy_all t ht
  have ht1 : 0 < t + 1 := by linarith [show 0 ≤ t from ht]
  obtain ⟨hlo, hhi⟩ := pureAccum_finite_horizon_bounds hf hk₁ hp₂_sub hd₁ hp₂ hk
    ht1 hy0 (fun s hs ↦ (hy_all s hs.1).1)
    (fun s hs ↦ (hy_all s hs.1).2.mono Icc_subset_Ici_self) t ⟨ht, by linarith⟩
  exact ⟨hy_pos, hy_deriv, hlo, hhi⟩

private lemma pureAccumPath_spec_aux {f : ℝ → ℝ} (hf : AssumptionF f) {k₁ k₂ p₂ k : ℝ}
    (hk₁ : 0 < k₁) (hp₂_sub : p₂ ∈ ConcaveOn.scalarSubdiff (Ici 0) f k₂)
    (hd₁ : 0 < derivWithin f (Ioi k₁) k₁) (hp₂ : 0 < p₂) (hk : 0 < k) :
    pureAccumPath f k 0 = k ∧
      ∀ t ∈ Ici (0 : ℝ), 0 < pureAccumPath f k t ∧
        HasDerivWithinAt (pureAccumPath f k) (f (pureAccumPath f k t)) (Ici 0) t := by
  classical
  have hex : ∃ y : ℝ → ℝ, y 0 = k ∧
      ∀ s ∈ Ici (0 : ℝ), 0 < y s ∧ HasDerivWithinAt y (f (y s)) (Ici 0) s := by
    obtain ⟨y, hy0, hy⟩ := exists_pureAccumPath hf hk₁ hp₂_sub hd₁ hp₂ hk
    exact ⟨y, hy0, fun s hs ↦ ⟨(hy s hs).1, (hy s hs).2.1⟩⟩
  have hfun : pureAccumPath f k = Classical.choose hex := by
    ext s; dsimp only [pureAccumPath]; rw [dite_eq_left_of_eq_true (eq_true hex)]
  rw [hfun]; exact Classical.choose_spec hex

/-- Initial condition $\hat{k}(0, k) = k$ of `pureAccumPath`. -/
theorem pureAccumPath_zero {f : ℝ → ℝ} (hf : AssumptionF f) {k₁ k₂ p₂ k : ℝ} (hk₁ : 0 < k₁)
    (hp₂_sub : p₂ ∈ ConcaveOn.scalarSubdiff (Ici 0) f k₂)
    (hd₁ : 0 < derivWithin f (Ioi k₁) k₁) (hp₂ : 0 < p₂) (hk : 0 < k) :
    pureAccumPath f k 0 = k :=
  (pureAccumPath_spec_aux hf hk₁ hp₂_sub hd₁ hp₂ hk).1

/-- Strict positivity $\hat{k}(t, k) > 0$ for all $t \ge 0$. -/
theorem pureAccumPath_pos {f : ℝ → ℝ} (hf : AssumptionF f) {k₁ k₂ p₂ k : ℝ} (hk₁ : 0 < k₁)
    (hp₂_sub : p₂ ∈ ConcaveOn.scalarSubdiff (Ici 0) f k₂) (hd₁ : 0 < derivWithin f (Ioi k₁) k₁)
    (hp₂ : 0 < p₂) (hk : 0 < k) {t : ℝ} (ht : 0 ≤ t) : 0 < pureAccumPath f k t :=
  ((pureAccumPath_spec_aux hf hk₁ hp₂_sub hd₁ hp₂ hk).2 t ht).1

/-- Differential equation $\dot{\hat{k}}(t, k) = f(\hat{k}(t, k))$ on $\mathbb{R}_+$. -/
theorem pureAccumPath_hasDerivWithinAt {f : ℝ → ℝ} (hf : AssumptionF f) {k₁ k₂ p₂ k : ℝ}
    (hk₁ : 0 < k₁) (hp₂_sub : p₂ ∈ ConcaveOn.scalarSubdiff (Ici 0) f k₂)
    (hd₁ : 0 < derivWithin f (Ioi k₁) k₁) (hp₂ : 0 < p₂) (hk : 0 < k) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (pureAccumPath f k) (f (pureAccumPath f k t)) (Ici 0) t :=
  ((pureAccumPath_spec_aux hf hk₁ hp₂_sub hd₁ hp₂ hk).2 t ht).2

/-- Continuity of $t \mapsto \hat{k}(t, k)$ on $\mathbb{R}_+$. -/
theorem pureAccumPath_continuousOn {f : ℝ → ℝ} (hf : AssumptionF f) {k₁ k₂ p₂ k : ℝ} (hk₁ : 0 < k₁)
    (hp₂_sub : p₂ ∈ ConcaveOn.scalarSubdiff (Ici 0) f k₂)
    (hd₁ : 0 < derivWithin f (Ioi k₁) k₁) (hp₂ : 0 < p₂) (hk : 0 < k) :
    ContinuousOn (pureAccumPath f k) (Ici 0) :=
  fun _ ht ↦ (pureAccumPath_hasDerivWithinAt hf hk₁ hp₂_sub hd₁ hp₂ hk ht).continuousWithinAt

/-- Uniform positive lower bound $\hat{k}(t, k) \ge \min(k, k_1)/2 > 0$ for all $t \ge 0$. -/
theorem pureAccumPath_ge_pos {f : ℝ → ℝ} (hf : AssumptionF f) {k₁ k₂ p₂ k : ℝ} (hk₁ : 0 < k₁)
    (hp₂_sub : p₂ ∈ ConcaveOn.scalarSubdiff (Ici 0) f k₂) (hd₁ : 0 < derivWithin f (Ioi k₁) k₁)
    (hp₂ : 0 < p₂) (hk : 0 < k) {t : ℝ} (ht : 0 ≤ t) :
    min k k₁ / 2 ≤ pureAccumPath f k t :=
  (pureAccum_finite_horizon_bounds hf hk₁ hp₂_sub hd₁ hp₂ hk (T := t + 1) (by linarith)
    (pureAccumPath_zero hf hk₁ hp₂_sub hd₁ hp₂ hk)
    (fun s hs ↦ pureAccumPath_pos hf hk₁ hp₂_sub hd₁ hp₂ hk hs.1)
    (fun s hs ↦ (pureAccumPath_hasDerivWithinAt hf hk₁ hp₂_sub hd₁ hp₂ hk hs.1).mono
      Icc_subset_Ici_self) t ⟨ht, by linarith⟩).1

/-- Upper bound $\hat{k}(t, k) \le k^+(t)$ for all $t \ge 0$. -/
theorem pureAccumPath_le_kPlus {f : ℝ → ℝ} (hf : AssumptionF f) {k₁ k₂ p₂ k : ℝ} (hk₁ : 0 < k₁)
    (hp₂_sub : p₂ ∈ ConcaveOn.scalarSubdiff (Ici 0) f k₂) (hd₁ : 0 < derivWithin f (Ioi k₁) k₁)
    (hp₂ : 0 < p₂) (hk : 0 < k) {t : ℝ} (ht : 0 ≤ t) :
    pureAccumPath f k t ≤ kPlus f p₂ k₂ k t :=
  (pureAccum_finite_horizon_bounds hf hk₁ hp₂_sub hd₁ hp₂ hk (T := t + 1) (by linarith)
    (pureAccumPath_zero hf hk₁ hp₂_sub hd₁ hp₂ hk)
    (fun s hs ↦ pureAccumPath_pos hf hk₁ hp₂_sub hd₁ hp₂ hk hs.1)
    (fun s hs ↦ (pureAccumPath_hasDerivWithinAt hf hk₁ hp₂_sub hd₁ hp₂ hk hs.1).mono
      Icc_subset_Ici_self) t ⟨ht, by linarith⟩).2

/-- Uniqueness of the positive solution to $\dot{k}(t) = f(k(t))$, $k(0) = k$ on $[0, T]$. -/
theorem pureAccumPath_unique {f : ℝ → ℝ} (hf : AssumptionF f) {k₁ k₂ p₂ k : ℝ} (hk₁ : 0 < k₁)
    (hp₂_sub : p₂ ∈ ConcaveOn.scalarSubdiff (Ici 0) f k₂) (hd₁ : 0 < derivWithin f (Ioi k₁) k₁)
    (hp₂ : 0 < p₂) (hk : 0 < k) {T : ℝ} (hT : 0 ≤ T) {y : ℝ → ℝ} (hy0 : y 0 = k)
    (hy_pos : ∀ t ∈ Icc 0 T, 0 < y t) (hy_ac : AbsolutelyContinuousOnInterval y 0 T)
    (hy_deriv : ∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt y (f (y t)) t) :
    ∀ t ∈ Icc 0 T, y t = pureAccumPath f k t := by
  have hp_cont : ContinuousOn (pureAccumPath f k) (Icc 0 T) :=
    (pureAccumPath_continuousOn hf hk₁ hp₂_sub hd₁ hp₂ hk).mono Icc_subset_Ici_self
  obtain ⟨hp_ac, hp_ae⟩ := ac_and_ae_hasDerivAt_of_hasDerivWithinAt_Icc hT hp_cont
    (hf.1.comp hp_cont fun t ht ↦ (pureAccumPath_pos hf hk₁ hp₂_sub hd₁ hp₂ hk ht.1).le)
    fun t ht ↦ (pureAccumPath_hasDerivWithinAt hf hk₁ hp₂_sub hd₁ hp₂ hk ht.1).mono
      Icc_subset_Ici_self
  have hcont_f : ContinuousOn (Function.uncurry (fun _ x : ℝ ↦ f x)) (Ici (0 : ℝ) ×ˢ Ioi 0) :=
    hf.1.comp continuousOn_snd fun _ hp ↦ hp.2.le
  have hlip_f : ∀ t₀ ∈ Ici (0 : ℝ), ∀ x₀ ∈ Ioi (0 : ℝ),
      ∃ U ∈ 𝓝[(Ici (0 : ℝ) ×ˢ Ioi (0 : ℝ))] (t₀, x₀), ∃ L : ℝ,
        ∀ t x y, (t, x) ∈ U → (t, y) ∈ U → |f x - f y| ≤ L * |x - y| := fun t₀ _ x₀ hx₀ ↦ by
    have hx₀_int : x₀ ∈ interior (Ici (0 : ℝ)) := by rwa [interior_Ici]
    obtain ⟨K, U₀, hU₀, hK⟩ := hf.2.1.locallyLipschitzOn_interior hx₀_int
    rw [isOpen_interior.nhdsWithin_eq hx₀_int] at hU₀
    have hprod : (univ ×ˢ U₀ : Set (ℝ × ℝ)) ∈ 𝓝 (t₀, x₀) := by
      rw [nhds_prod_eq]; exact Filter.prod_mem_prod Filter.univ_mem hU₀
    exact ⟨univ ×ˢ U₀, nhdsWithin_le_nhds hprod, (K : ℝ),
      fun _ x y hx hy ↦ by simpa [Real.dist_eq] using hK.dist_le_mul x hx.2 y hy.2⟩
  have hle1 := lemma1_comparison_right hT le_rfl (fun _ _ _ _ ↦ le_rfl) hcont_f hlip_f
    hy0 (pureAccumPath_zero hf hk₁ hp₂_sub hd₁ hp₂ hk)
    hy_pos (fun t ht ↦ pureAccumPath_pos hf hk₁ hp₂_sub hd₁ hp₂ hk ht.1)
    hy_ac hy_deriv hp_ac hp_ae
  have hle2 := lemma1_comparison_right hT le_rfl (fun _ _ _ _ ↦ le_rfl) hcont_f hlip_f
    (pureAccumPath_zero hf hk₁ hp₂_sub hd₁ hp₂ hk) hy0
    (fun t ht ↦ pureAccumPath_pos hf hk₁ hp₂_sub hd₁ hp₂ hk ht.1) hy_pos
    hp_ac hp_ae hy_ac hy_deriv
  exact fun t ht ↦ le_antisymm (hle1 t ht) (hle2 t ht)

end PureAccumulation

section ValueFunctionMonotone

private def clampIcc (a b x : ℝ) : ℝ := max a (min b x)

private lemma clampIcc_mem {a b : ℝ} (hab : a ≤ b) (x : ℝ) : clampIcc a b x ∈ Icc a b :=
  ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩

private lemma clampIcc_eq_self {a b x : ℝ} (hx : x ∈ Icc a b) : clampIcc a b x = x := by
  simp [clampIcc, min_eq_right hx.2, max_eq_right hx.1]

private lemma lipschitzWith_clampIcc (a b : ℝ) : LipschitzWith 1 (clampIcc a b) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq]
  have hmin : |min b x - min b y| ≤ |x - y| := by
    rcases le_total b x with hbx | hxb <;> rcases le_total b y with hby | hyb
    · simp [min_eq_left hbx, min_eq_left hby]
    · simp only [min_eq_left hbx, min_eq_right hyb, abs_of_nonneg (sub_nonneg.mpr hyb),
        abs_of_nonneg (sub_nonneg.mpr (hyb.trans hbx))]; linarith
    · simp only [min_eq_right hxb, min_eq_left hby, abs_of_nonpos (sub_nonpos.mpr hxb),
        abs_of_nonpos (sub_nonpos.mpr (hxb.trans hby))]; linarith
    · simp [min_eq_right hxb, min_eq_right hyb]
  rcases le_total a (min b x) with hax | hxa <;> rcases le_total a (min b y) with hay | hya
  · simp [clampIcc, max_eq_right hax, max_eq_right hay, hmin]
  · simp only [clampIcc, max_eq_right hax, max_eq_left hya, abs_of_nonneg (sub_nonneg.mpr hax)]
    exact (by linarith : min b x - a ≤ min b x - min b y).trans ((le_abs_self _).trans hmin)
  · simp only [clampIcc, max_eq_left hxa, max_eq_right hay, abs_of_nonpos (sub_nonpos.mpr hay)]
    exact (by linarith : -(a - min b y) ≤ min b y - min b x).trans ((le_abs_self _).trans
      (by rwa [abs_sub_comm]))
  · simp [clampIcc, max_eq_left hxa, max_eq_left hya]

private lemma ae_hasDerivAt_Ioi_of_Icc {k g : ℝ → ℝ}
    (h : ∀ n : ℕ, ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) ((n + 1 : ℕ) : ℝ)), HasDerivAt k (g t) t) :
    ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), HasDerivAt k (g t) t := by
  have hcov : Ioi (0 : ℝ) ⊆ ⋃ n : ℕ, Icc (0 : ℝ) ((n + 1 : ℕ) : ℝ) := fun t ht ↦ by
    obtain ⟨n, hn⟩ := exists_nat_gt t
    exact mem_iUnion.mpr ⟨n, ht.le, hn.le.trans (by push_cast; linarith)⟩
  refine ae_restrict_of_ae_restrict_of_subset hcov ?_
  rw [ae_restrict_iff' (MeasurableSet.iUnion fun _ ↦ measurableSet_Icc)]
  filter_upwards [ae_all_iff.mpr fun n ↦ (ae_restrict_iff' measurableSet_Icc).mp (h n)]
    with t hall ht
  obtain ⟨n, hn⟩ := mem_iUnion.mp ht; exact hall n hn

private lemma gronwall_sub_le_zero {u₁ u₂ g₁ g₂ : ℝ → ℝ} {T K : ℝ}
    (hK : 0 ≤ K) (hu₀ : u₁ 0 ≤ u₂ 0)
    (hu₁_cont : ContinuousOn u₁ (Icc 0 T)) (hu₂_cont : ContinuousOn u₂ (Icc 0 T))
    (hg₁_int : IntegrableOn g₁ (Icc 0 T)) (hg₂_int : IntegrableOn g₂ (Icc 0 T))
    (hu₁_eq : ∀ t ∈ Icc 0 T, u₁ t = u₁ 0 + ∫ s in (0 : ℝ)..t, g₁ s)
    (hu₂_eq : ∀ t ∈ Icc 0 T, u₂ t = u₂ 0 + ∫ s in (0 : ℝ)..t, g₂ s)
    (hlip : ∀ s ∈ Icc 0 T, u₂ s ≤ u₁ s → g₁ s - g₂ s ≤ K * (u₁ s - u₂ s)) :
    ∀ t ∈ Icc 0 T, u₁ t ≤ u₂ t := by
  by_contra hnot; push Not at hnot
  obtain ⟨t_star, ht_star, t_plus, ht_plus, heq_plus, hgt_after⟩ :=
    exists_first_cross_of_gt hu₀ hu₁_cont hu₂_cont hnot
  have hsub : Icc t_plus t_star ⊆ Icc 0 T := Icc_subset_Icc ht_plus.1 ht_star.2
  have ht_plus_T : t_plus ∈ Icc 0 T := hsub (left_mem_Icc.mpr ht_plus.2.le)
  let w : ℝ → ℝ := fun s ↦ u₁ s - u₂ s
  have hw_cont : ContinuousOn w (Icc t_plus t_star) := (hu₁_cont.sub hu₂_cont).mono hsub
  have hw_le : ∀ t ∈ Icc t_plus t_star, w t ≤ 0 + ∫ s in t_plus..t, K * w s := by
    intro t ht; have ht_T : t ∈ Icc 0 T := hsub ht
    have hi1_0 := (intervalIntegrable_iff_integrableOn_Icc_of_le ht_plus.1).mpr
      (hg₁_int.mono_set (Icc_subset_Icc_right ht_plus_T.2))
    have hi1_t := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
      (hg₁_int.mono_set (Icc_subset_Icc ht_plus.1 ht_T.2))
    have hi2_0 := (intervalIntegrable_iff_integrableOn_Icc_of_le ht_plus.1).mpr
      (hg₂_int.mono_set (Icc_subset_Icc_right ht_plus_T.2))
    have hi2_t := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
      (hg₂_int.mono_set (Icc_subset_Icc ht_plus.1 ht_T.2))
    have hsp1 := intervalIntegral.integral_add_adjacent_intervals hi1_0 hi1_t
    have hsp2 := intervalIntegral.integral_add_adjacent_intervals hi2_0 hi2_t
    have hwt : w t = ∫ s in t_plus..t, (g₁ s - g₂ s) := by
      rw [intervalIntegral.integral_sub hi1_t hi2_t]; dsimp [w]
      linarith [hu₁_eq t ht_T, hu₁_eq t_plus ht_plus_T, hu₂_eq t ht_T, hu₂_eq t_plus ht_plus_T,
        heq_plus]
    have hint_le : (∫ s in t_plus..t, (g₁ s - g₂ s)) ≤ ∫ s in t_plus..t, K * w s := by
      refine intervalIntegral.integral_mono_on ht.1 (hi1_t.sub hi2_t)
        (intervalIntegrable_const.mul_continuousOn
          (hw_cont.mono (uIcc_of_le ht.1 ▸ Icc_subset_Icc_right ht.2))) fun s hs ↦ ?_
      have hge_s : u₂ s ≤ u₁ s := by
        rcases eq_or_lt_of_le hs.1 with rfl | hsp
        · exact heq_plus.ge
        · exact (hgt_after s ⟨hsp, hs.2.trans ht.2⟩).le
      exact hlip s (hsub ⟨hs.1, hs.2.trans ht.2⟩) hge_s
    linarith
  have hgr := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1 hw_cont
    (integrableOn_const (hs := measure_Icc_lt_top.ne))
    (Eventually.of_forall fun _ ↦ hK) hw_le t_star (right_mem_Icc.mpr ht_plus.2.le)
  simp only [zero_mul] at hgr
  have hgt_star := hgt_after t_star (right_mem_Ioc.mpr ht_plus.2)
  dsimp [w] at hgr; linarith

private noncomputable def pureAccumUpper (f : ℝ → ℝ) (k' t : ℝ) : ℝ :=
  pureAccumPath f k' (max t 0) + 1

private noncomputable def clampedAdmissibleRHS (f c : ℝ → ℝ) (k' δ t x : ℝ) : ℝ :=
  f (clampIcc δ (pureAccumUpper f k' t) x) - c t

private lemma clampedAdmissibleRHS_isCaratheodoryLipschitzOn {f c : ℝ → ℝ} (hf : AssumptionF f)
    (hc_loc : LocallyIntegrableOn c (Ici 0)) {k₁ k₂ p₂ k' δ T : ℝ}
    (hk₁ : 0 < k₁) (hp₂_sub : p₂ ∈ ConcaveOn.scalarSubdiff (Ici 0) f k₂)
    (hd₁ : 0 < derivWithin f (Ioi k₁) k₁) (hp₂ : 0 < p₂)
    (hk' : 0 < k') (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1) (hT : 0 ≤ T) :
    ∃ L ≥ 0, ODE.IsCaratheodoryLipschitzOn (clampedAdmissibleRHS f c k' δ) 0 T (fun _ ↦ L) := by
  obtain ⟨hA_nn, _⟩ := hf.le_tangent_of_mem_scalarSubdiff hp₂_sub
  let M : ℝ := kPlus f p₂ k₂ k' T + 1
  have hsub_int : Icc δ M ⊆ interior (Ici (0 : ℝ)) := by
    rw [interior_Ici]; exact fun x hx ↦ hδ_pos.trans_le hx.1
  obtain ⟨K, hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact isCompact_Icc
    (hf.2.1.locallyLipschitzOn_interior.mono hsub_int)
  have hc_int : IntegrableOn c (Icc 0 T) :=
    (hc_loc.mono_set Icc_subset_Ici_self).integrableOn_isCompact isCompact_Icc
  have hup_cont : ContinuousOn (pureAccumUpper f k') (Icc 0 T) :=
    ((pureAccumPath_continuousOn hf hk₁ hp₂_sub hd₁ hp₂ hk').comp
      (continuous_id.max continuous_const).continuousOn
      (fun _ _ ↦ le_max_right _ _)).add continuousOn_const
  have hup_ge : ∀ t : ℝ, δ ≤ pureAccumUpper f k' t := fun t ↦ by
    dsimp [pureAccumUpper]
    linarith [pureAccumPath_pos hf hk₁ hp₂_sub hd₁ hp₂ hk' (le_max_right t 0)]
  refine ⟨(K : ℝ), K.coe_nonneg, hT, integrableOn_const (hs := measure_Icc_lt_top.ne),
    Eventually.of_forall fun _ ↦ K.coe_nonneg, fun x ↦ ?_, ?_, ?_⟩
  · have hcl : ContinuousOn (fun t ↦ f (clampIcc δ (pureAccumUpper f k' t) x)) (Icc 0 T) :=
      hf.1.comp (continuousOn_const.sup (hup_cont.inf continuousOn_const))
        fun t _ ↦ hδ_pos.le.trans (clampIcc_mem (hup_ge t) x).1
    exact (hcl.aestronglyMeasurable measurableSet_Icc).sub hc_int.aestronglyMeasurable
  · have hcl : ContinuousOn (fun t ↦ f (clampIcc δ (pureAccumUpper f k' t) 0)) (Icc 0 T) :=
      hf.1.comp (continuousOn_const.sup (hup_cont.inf continuousOn_const))
        fun t _ ↦ hδ_pos.le.trans (clampIcc_mem (hup_ge t) 0).1
    exact hcl.integrableOn_Icc.sub hc_int
  · rw [ae_restrict_iff' measurableSet_Icc]
    refine Eventually.of_forall fun t ht x y ↦ ?_
    have hup_le : pureAccumUpper f k' t ≤ M := by
      dsimp [pureAccumUpper]; rw [max_eq_left ht.1]
      exact add_le_add_left ((pureAccumPath_le_kPlus hf hk₁ hp₂_sub hd₁ hp₂ hk' ht.1).trans
        (kPlus_monotoneOn hp₂ hk' hA_nn ht.1 hT ht.2)) 1
    have hx_mem : clampIcc δ (pureAccumUpper f k' t) x ∈ Icc δ M :=
      ⟨(clampIcc_mem (hup_ge t) x).1, (clampIcc_mem (hup_ge t) x).2.trans hup_le⟩
    have hy_mem : clampIcc δ (pureAccumUpper f k' t) y ∈ Icc δ M :=
      ⟨(clampIcc_mem (hup_ge t) y).1, (clampIcc_mem (hup_ge t) y).2.trans hup_le⟩
    dsimp [clampedAdmissibleRHS]; rw [sub_sub_sub_cancel_right]
    calc |f (clampIcc δ (pureAccumUpper f k' t) x) - f (clampIcc δ (pureAccumUpper f k' t) y)|
      _ ≤ (K : ℝ) * |clampIcc δ (pureAccumUpper f k' t) x -
            clampIcc δ (pureAccumUpper f k' t) y| := by
          simpa [Real.dist_eq] using hK.dist_le_mul _ hx_mem _ hy_mem
      _ ≤ (K : ℝ) * |x - y| := mul_le_mul_of_nonneg_left
          (by simpa [Real.dist_eq] using
            (lipschitzWith_clampIcc δ (pureAccumUpper f k' t)).dist_le_mul x y) K.coe_nonneg

private lemma exists_admissible_ge_of_gt {ρ : ℝ} {u : ℝ → EReal} {f : ℝ → ℝ}
    (hρ : AssumptionR ρ) (hf : AssumptionF f) (hii : Theorem2ConditionII ρ f)
    {k k' : ℝ} (hk : 0 < k) (hkk' : k < k') {k_path c : ℝ → ℝ}
    (hadm : IsAdmissible ρ u f k k_path c) :
    ∃ k_bar : ℝ → ℝ, IsAdmissible ρ u f k' k_bar c := by
  classical
  obtain ⟨k₁, hk₁, k₂, hk₂, p₂, hp₂_sub, hd₁_gt, hρ_gt, hp₂⟩ := hii
  have hd₁ : 0 < derivWithin f (Ioi k₁) k₁ := hρ.trans hd₁_gt
  have hk' : 0 < k' := hk.trans hkk'
  obtain ⟨hA_nn, _⟩ := hf.le_tangent_of_mem_scalarSubdiff hp₂_sub
  let δ : ℕ → ℝ := fun m ↦ (min k' 1 / 2) / ((m : ℝ) + 1)
  have hδ_pos : ∀ m, 0 < δ m := fun m ↦ div_pos (half_pos (lt_min hk' zero_lt_one)) (by positivity)
  have hδ_le_half : ∀ m, δ m ≤ min k' 1 / 2 :=
    fun m ↦ div_le_self (half_pos (lt_min hk' zero_lt_one)).le
      (by linarith [Nat.cast_nonneg (α := ℝ) m])
  have hδ_le_one : ∀ m, δ m ≤ 1 := fun m ↦
    (hδ_le_half m).trans (by linarith [min_le_right k' 1])
  have hδ_lt_k' : ∀ m, δ m < k' := fun m ↦
    (hδ_le_half m).trans_lt (by linarith [min_le_left k' 1, hk'])
  have hδ_anti : Antitone δ := fun m n hmn ↦
    div_le_div_of_nonneg_left (half_pos (lt_min hk' zero_lt_one)).le (by positivity) (by gcongr)
  have hcarath : ∀ (m : ℕ) (T : ℝ), 0 ≤ T →
      ∃ L ≥ 0, ODE.IsCaratheodoryLipschitzOn (clampedAdmissibleRHS f c k' (δ m)) 0 T (fun _ ↦ L) :=
    fun m T hT ↦ clampedAdmissibleRHS_isCaratheodoryLipschitzOn hf hadm.2.2.2.1 hk₁ hp₂_sub hd₁
      hp₂ hk' (hδ_pos m) (hδ_le_one m) hT
  let solOn (m : ℕ) (T : ℝ) (hT : 0 ≤ T) : ℝ → ℝ :=
    (Classical.choose_spec (hcarath m T hT)).2.forwardSol k'
  have hsolOn_agree_T : ∀ (m : ℕ) {T₁ T₂ : ℝ} (hT₁ : 0 ≤ T₁) (hT₂ : 0 ≤ T₂),
      T₁ ≤ T₂ → ∀ t ∈ Icc 0 T₁, solOn m T₁ hT₁ t = solOn m T₂ hT₂ t := by
    intro m T₁ T₂ hT₁ hT₂ hT₁₂
    have hcar1 := (Classical.choose_spec (hcarath m T₁ hT₁)).2
    have hcar2 := (Classical.choose_spec (hcarath m T₂ hT₂)).2
    have hsub : Icc 0 T₁ ⊆ Icc 0 T₂ := Icc_subset_Icc_right hT₁₂
    exact fun t ht ↦ (hcar1.eqOn_forwardSol_of_eq_add_intervalIntegral
      ((hcar2.continuousOn_forwardSol k').mono hsub)
      (fun s hs ↦ hcar2.forwardSol_eq_add_intervalIntegral k' s (hsub hs)) ht).symm
  let idxOf (t : ℝ) : ℕ := ⌊max t 0⌋₊ + 1
  have hidx_pos : ∀ t : ℝ, (0 : ℝ) ≤ (idxOf t : ℝ) := fun _ ↦ Nat.cast_nonneg _
  have hlt_idx : ∀ t : ℝ, t < (idxOf t : ℝ) := fun t ↦ by
    dsimp [idxOf]; push_cast; linarith [le_max_left t 0, Nat.lt_floor_add_one (max t 0)]
  let y_m (m : ℕ) (t : ℝ) : ℝ := solOn m (idxOf t) (hidx_pos t) t
  have hym_eq_solOn : ∀ (m : ℕ) {T : ℝ} (hT : 0 ≤ T),
      ∀ t ∈ Icc 0 T, y_m m t = solOn m T hT t := by
    intro m T hT t ht; let N : ℝ := max T (idxOf t); have hN : 0 ≤ N := hT.trans (le_max_left _ _)
    exact (hsolOn_agree_T m (hidx_pos t) hN (le_max_right _ _) t ⟨ht.1, (hlt_idx t).le⟩).trans
      (hsolOn_agree_T m hT hN (le_max_left _ _) t ht).symm
  have hym0 : ∀ m, y_m m 0 = k' := fun m ↦ by
    rw [hym_eq_solOn m le_rfl 0 (left_mem_Icc.mpr le_rfl)]
    exact (Classical.choose_spec (hcarath m 0 le_rfl)).2.forwardSol_initial k'
  have hym_cont : ∀ m, ContinuousOn (y_m m) (Ici 0) := by
    intro m t ht; have hT : 0 ≤ t + 1 := by linarith [show 0 ≤ t from ht]
    have ht_mem : t ∈ Icc 0 (t + 1) := ⟨ht, by linarith⟩
    have hc := (Classical.choose_spec (hcarath m (t + 1) hT)).2.continuousOn_forwardSol k'
    have hcongr : EqOn (y_m m) (solOn m (t + 1) hT) (Icc 0 (t + 1)) :=
      fun s hs ↦ hym_eq_solOn m hT s hs
    exact ((hc t ht_mem).congr hcongr (hcongr ht_mem)).mono_of_mem_nhdsWithin
      (mem_nhdsWithin.mpr ⟨Iio (t + 1), isOpen_Iio, lt_add_one t, fun s ⟨hs1, hs2⟩ ↦ ⟨hs2, hs1.le⟩⟩)
  have hf_sub_le : ∀ {δ₀ : ℝ}, 0 < δ₀ →
      ∃ K ≥ 0, ∀ x ≥ 0, ∀ y ≥ δ₀, y ≤ x → f x - f y ≤ K * (x - y) := by
    intro δ₀ hδ₀
    let K : ℝ := max (derivWithin f (Iio δ₀) δ₀) 0
    refine ⟨K, le_max_right _ _, fun x hx y hy hyx ↦ ?_⟩
    have hy_int : y ∈ interior (Ici (0 : ℝ)) := by
      rw [interior_Ici]; exact hδ₀.trans_le hy
    have hδ_int : δ₀ ∈ interior (Ici (0 : ℝ)) := by rwa [interior_Ici]
    have hp_mem : derivWithin f (Iio y) y ∈ ConcaveOn.scalarSubdiff (Ici 0) f y := by
      rw [hf.2.1.scalarSubdiff_eq_Icc_of_mem_interior hy_int]
      exact ⟨hf.2.1.rightDeriv_le_leftDeriv_of_mem_interior hy_int, le_rfl⟩
    have hp_le : derivWithin f (Iio y) y ≤ K :=
      (hf.2.1.antitoneOn_leftDeriv hδ_int hy_int hy).trans (le_max_left _ _)
    exact (hp_mem x hx).trans (mul_le_mul_of_nonneg_right hp_le (sub_nonneg.mpr hyx))
  have hym_int_of_ge : ∀ (m : ℕ) {b : ℝ} (hb : 0 ≤ b),
      (∀ t ∈ Icc 0 b, δ m ≤ y_m m t ∧ y_m m t ≤ pureAccumUpper f k' t) →
      IntegrableOn (fun s ↦ f (y_m m s) - c s) (Icc 0 b) ∧
        ∀ t ∈ Icc 0 b, y_m m t = k' + ∫ s in (0 : ℝ)..t, (f (y_m m s) - c s) := by
    intro m b hb hband; have hcar_b := (Classical.choose_spec (hcarath m b hb)).2
    have hcongr_rhs : EqOn (fun s ↦ clampedAdmissibleRHS f c k' (δ m) s (solOn m b hb s))
        (fun s ↦ f (y_m m s) - c s) (Icc 0 b) := fun s hs ↦ by
      dsimp [clampedAdmissibleRHS]
      rw [← hym_eq_solOn m hb s hs, clampIcc_eq_self (hband s hs)]
    refine ⟨(hcar_b.integrableOn_comp (hcar_b.continuousOn_forwardSol k')).congr_fun
      hcongr_rhs measurableSet_Icc, fun t ht ↦ ?_⟩
    rw [hym_eq_solOn m hb t ht]; dsimp [solOn]
    rw [hcar_b.forwardSol_eq_add_intervalIntegral k' t ht]; congr 1
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht.1] at hs; exact hcongr_rhs ⟨hs.1, hs.2.trans ht.2⟩
  have hym_le_khat : ∀ (m : ℕ) {b : ℝ}, 0 ≤ b →
      (∀ t ∈ Icc 0 b, δ m ≤ y_m m t) → ∀ t ∈ Icc 0 b, y_m m t ≤ pureAccumPath f k' t := by
    intro m b hb hge
    obtain ⟨K, hK0, hK⟩ := hf_sub_le (half_pos (lt_min hk' hk₁))
    have hcar_b := (Classical.choose_spec (hcarath m b hb)).2
    have hk_hat_cont : ContinuousOn (pureAccumPath f k') (Icc 0 b) :=
      (pureAccumPath_continuousOn hf hk₁ hp₂_sub hd₁ hp₂ hk').mono Icc_subset_Ici_self
    have hfk_cont : ContinuousOn (fun s ↦ f (pureAccumPath f k' s)) (Icc 0 b) :=
      hf.1.comp hk_hat_cont fun s hs ↦ (pureAccumPath_pos hf hk₁ hp₂_sub hd₁ hp₂ hk' hs.1).le
    obtain ⟨_, hkhat_eq⟩ := ac_and_ae_hasDerivAt_to_integral hb
      (ac_and_ae_hasDerivAt_of_hasDerivWithinAt_Icc hb hk_hat_cont hfk_cont
        fun s hs ↦ (pureAccumPath_hasDerivWithinAt hf hk₁ hp₂_sub hd₁ hp₂ hk' hs.1).mono
          Icc_subset_Ici_self).1
      (ac_and_ae_hasDerivAt_of_hasDerivWithinAt_Icc hb hk_hat_cont hfk_cont
        fun s hs ↦ (pureAccumPath_hasDerivWithinAt hf hk₁ hp₂_sub hd₁ hp₂ hk' hs.1).mono
          Icc_subset_Ici_self).2
    have hsol_eq : ∀ s ∈ Icc 0 b, hcar_b.forwardSol k' s = y_m m s := fun s hs ↦
      (hym_eq_solOn m hb s hs).symm
    refine gronwall_sub_le_zero (g₁ := fun s ↦ clampedAdmissibleRHS f c k' (δ m) s (y_m m s)) hK0
      (by rw [hym0 m, pureAccumPath_zero hf hk₁ hp₂_sub hd₁ hp₂ hk'])
      ((hym_cont m).mono Icc_subset_Ici_self) hk_hat_cont
      ((hcar_b.integrableOn_comp (hcar_b.continuousOn_forwardSol k')).congr_fun
        (fun s hs ↦ by dsimp only; rw [hsol_eq s hs]) measurableSet_Icc)
      hfk_cont.integrableOn_Icc
      (fun t ht ↦ by
        rw [hym0 m, hym_eq_solOn m hb t ht]; dsimp [solOn]
        rw [hcar_b.forwardSol_eq_add_intervalIntegral k' t ht]; congr 1
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [uIcc_of_le ht.1] at hs; rw [hsol_eq s ⟨hs.1, hs.2.trans ht.2⟩])
      hkhat_eq fun s hs hle_s ↦ ?_
    have hcl_le : clampIcc (δ m) (pureAccumUpper f k' s) (y_m m s) ≤ y_m m s := by
      dsimp [clampIcc]; exact max_le (hge s hs) (min_le_right _ _)
    have hcl_ge : pureAccumPath f k' s ≤ clampIcc (δ m) (pureAccumUpper f k' s) (y_m m s) := by
      dsimp [clampIcc, pureAccumUpper]; rw [max_eq_left hs.1]
      exact le_max_of_le_right (le_min (by linarith) hle_s)
    have hkh_ge : min k' k₁ / 2 ≤ pureAccumPath f k' s :=
      pureAccumPath_ge_pos hf hk₁ hp₂_sub hd₁ hp₂ hk' hs.1
    have hc_nn : 0 ≤ c s := hadm.2.1 s hs.1
    dsimp [clampedAdmissibleRHS]
    have hstep := hK _ ((half_pos (lt_min hk' hk₁)).le.trans (hkh_ge.trans hcl_ge)) _ hkh_ge hcl_ge
    have hmul : K * (clampIcc (δ m) (pureAccumUpper f k' s) (y_m m s) - pureAccumPath f k' s) ≤
        K * (y_m m s - pureAccumPath f k' s) :=
      mul_le_mul_of_nonneg_left (by linarith) hK0
    linarith
  have hym_band : ∀ (m : ℕ) {b : ℝ} (hb : 0 ≤ b),
      (∀ t ∈ Icc 0 b, δ m ≤ y_m m t) →
      ∀ t ∈ Icc 0 b, δ m ≤ y_m m t ∧ y_m m t ≤ pureAccumUpper f k' t :=
    fun m b hb hge t ht ↦ ⟨hge t ht, by
      dsimp [pureAccumUpper]; rw [max_eq_left ht.1]; linarith [hym_le_khat m hb hge t ht]⟩
  have hym_agree_mn : ∀ {m n : ℕ} {b : ℝ}, m ≤ n → 0 ≤ b →
      (∀ t ∈ Icc 0 b, δ m ≤ y_m m t) → ∀ t ∈ Icc 0 b, y_m n t = y_m m t := by
    intro m n b hmn hb hge
    have hcar_n := (Classical.choose_spec (hcarath n b hb)).2
    have hband := hym_band m hb hge
    obtain ⟨_, hint_m⟩ := hym_int_of_ge m hb hband
    have heq := hcar_n.eqOn_forwardSol_of_eq_add_intervalIntegral
      ((hym_cont m).mono Icc_subset_Ici_self)
      (fun t ht ↦ by
        rw [hint_m t ht]; congr 1; refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [uIcc_of_le ht.1] at hs; have hsb : s ∈ Icc 0 b := ⟨hs.1, hs.2.trans ht.2⟩
        dsimp [clampedAdmissibleRHS]
        rw [clampIcc_eq_self ⟨(hδ_anti hmn).trans (hband s hsb).1, (hband s hsb).2⟩])
    exact fun t ht ↦ (hym_eq_solOn n hb t ht).trans (heq ht).symm
  have hkpath_le_ym : ∀ (m : ℕ) {b : ℝ}, 0 ≤ b →
      (∀ t ∈ Icc 0 b, δ m ≤ y_m m t) → ∀ t ∈ Icc 0 b, k_path t ≤ y_m m t := by
    intro m b hb hge; obtain ⟨K, hK0, hK⟩ := hf_sub_le (hδ_pos m)
    have hband := hym_band m hb hge
    obtain ⟨hint_y_int, hint_y⟩ := hym_int_of_ge m hb hband
    have hkp_cont : ContinuousOn k_path (Icc 0 b) := by
      rcases eq_or_lt_of_le hb with rfl | hb_pos
      · rw [Icc_self]; exact continuousOn_singleton k_path 0
      · simpa [uIcc_of_le hb_pos.le] using (hadm.2.2.1 b hb_pos).continuousOn
    refine gronwall_sub_le_zero (g₁ := fun s ↦ f (k_path s) - c s) hK0
      (by rw [hadm.2.2.2.2.2.2, hym0 m]; exact hkk'.le)
      hkp_cont ((hym_cont m).mono Icc_subset_Ici_self)
      ((hf.1.comp hkp_cont fun s hs ↦ hadm.1 s hs.1).integrableOn_Icc.sub
        ((hadm.2.2.2.1.mono_set Icc_subset_Ici_self).integrableOn_isCompact isCompact_Icc))
      hint_y_int
      (fun t ht ↦ by rw [hadm.2.2.2.2.2.2]; exact IsAdmissible.eq_add_intervalIntegral hf hadm ht.1)
      (fun t ht ↦ by rw [hym0 m]; exact hint_y t ht) fun s hs hle_s ↦
        by linarith [hK (k_path s) (hadm.1 s hs.1) (y_m m s) (hge s hs) hle_s]
  let goodSet : ℕ → Set ℝ := fun m ↦ {T ≥ 0 | ∀ t ∈ Icc 0 T, δ m ≤ y_m m t}
  have hgood0_pos : ∃ r₀ > 0, r₀ ∈ goodSet 0 := by
    have hnhds := Metric.tendsto_nhds.mp (hym_cont 0 0 (le_rfl : (0 : ℝ) ∈ Ici 0))
      ((k' - δ 0) / 2) (half_pos (sub_pos.mpr (hδ_lt_k' 0)))
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hnhds
    obtain ⟨r, hr, hball⟩ := hnhds
    refine ⟨r / 2, half_pos hr, (half_pos hr).le, fun t ht ↦ ?_⟩
    have hb := abs_sub_le_iff.mp (hball (by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]; linarith [ht.2]) ht.1).le
    rw [hym0 0] at hb; linarith [hb.2]
  let G_all : Set ℝ := ⋃ m : ℕ, goodSet m
  by_cases hbdd : BddAbove G_all
  · set T₀ : ℝ := sSup G_all
    obtain ⟨r₀, hr₀, hr₀_mem⟩ := hgood0_pos
    have hr₀_G : r₀ ∈ G_all := mem_iUnion.mpr ⟨0, hr₀_mem⟩
    have hG_ne : G_all.Nonempty := ⟨r₀, hr₀_G⟩
    have hT₀_pos : 0 < T₀ := hr₀.trans_le (le_csSup hbdd hr₀_G)
    have hex_m : ∀ t ∈ Ico 0 T₀, ∃ m : ℕ, t ∈ goodSet m := fun t ht ↦ by
      obtain ⟨T, hT_mem, htT⟩ := exists_lt_of_lt_csSup hG_ne ht.2
      obtain ⟨m, hm⟩ := mem_iUnion.mp hT_mem
      exact ⟨m, ht.1, fun s hs ↦ hm.2 s ⟨hs.1, hs.2.trans htT.le⟩⟩
    let y_lim : ℝ → ℝ := fun t ↦
      if h : t ∈ Ico 0 T₀ then y_m (Classical.choose (hex_m t h)) t else 0
    have hylim_eq : ∀ {m : ℕ} {t : ℝ}, t ∈ Ico 0 T₀ → t ∈ goodSet m → y_lim t = y_m m t := by
      intro m t ht htm
      have hd : y_lim t = y_m (Classical.choose (hex_m t ht)) t := by
        dsimp only [y_lim]; rw [dite_eq_left_of_eq_true (eq_true ht)]
      rw [hd]; set m₀ := Classical.choose (hex_m t ht)
      have hm₀ : t ∈ goodSet m₀ := Classical.choose_spec (hex_m t ht)
      rcases le_total m₀ m with hle | hle
      · exact (hym_agree_mn hle ht.1 hm₀.2 t (right_mem_Icc.mpr ht.1)).symm
      · exact hym_agree_mn hle ht.1 htm.2 t (right_mem_Icc.mpr ht.1)
    have hylim_bounds : ∀ t ∈ Ico 0 T₀, k_path t ≤ y_lim t ∧ y_lim t ≤ pureAccumPath f k' t := by
      intro t ht; obtain ⟨m, hm⟩ := hex_m t ht; rw [hylim_eq ht hm]
      exact ⟨hkpath_le_ym m ht.1 hm.2 t (right_mem_Icc.mpr ht.1),
        hym_le_khat m ht.1 hm.2 t (right_mem_Icc.mpr ht.1)⟩
    let M₀ : ℝ := kPlus f p₂ k₂ k' T₀ + 1
    have hylim_le_M₀ : ∀ t ∈ Ico 0 T₀, 0 ≤ y_lim t ∧ y_lim t ≤ M₀ := fun t ht ↦
      ⟨(hadm.1 t ht.1).trans (hylim_bounds t ht).1, (hylim_bounds t ht).2.trans
        ((pureAccumPath_le_kPlus hf hk₁ hp₂_sub hd₁ hp₂ hk' ht.1).trans
          ((kPlus_monotoneOn hp₂ hk' hA_nn ht.1 hT₀_pos.le ht.2.le).trans
            (le_add_of_nonneg_right zero_le_one)))⟩
    obtain ⟨Bf, hBf⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hf.1.mono (fun _ hx ↦ hx.1 : Icc 0 M₀ ⊆ Ici 0))
    have hc_int_T₀ : IntegrableOn c (Icc 0 T₀) :=
      (hadm.2.2.2.1.mono_set Icc_subset_Ici_self).integrableOn_isCompact isCompact_Icc
    have hylim_cont_ico : ContinuousOn y_lim (Ico 0 T₀) := by
      intro t ht; obtain ⟨T₁, hT₁_mem, htT₁⟩ := exists_lt_of_lt_csSup hG_ne ht.2
      obtain ⟨m₁, hm₁⟩ := mem_iUnion.mp hT₁_mem
      have hcongr : ∀ᶠ s in 𝓝[Ico 0 T₀] t, y_m m₁ s = y_lim s := by
        rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
        refine ⟨T₁ - t, sub_pos.mpr htT₁, fun s hdist hs ↦ ?_⟩
        have hs_lt : s < T₁ := by rw [Real.dist_eq, abs_sub_lt_iff] at hdist; linarith [hdist.1]
        exact (hylim_eq hs ⟨hs.1, fun r hr ↦ hm₁.2 r ⟨hr.1, hr.2.trans hs_lt.le⟩⟩).symm
      have hval : y_m m₁ t = y_lim t :=
        (hylim_eq ht ⟨ht.1, fun r hr ↦ hm₁.2 r ⟨hr.1, hr.2.trans htT₁.le⟩⟩).symm
      exact ((hym_cont m₁ t ht.1).mono Ico_subset_Ici_self).congr_of_eventuallyEq
        (hcongr.mono fun _ h ↦ h.symm) hval.symm
    have hylim_int_eq : ∀ t ∈ Ico 0 T₀,
        y_lim t = k' + ∫ s in (0 : ℝ)..t, (f (y_lim s) - c s) := by
      intro t ht; obtain ⟨m, hm⟩ := hex_m t ht
      obtain ⟨_, hint_m⟩ := hym_int_of_ge m ht.1 (hym_band m ht.1 hm.2)
      rw [hylim_eq ht hm, hint_m t (right_mem_Icc.mpr ht.1)]; congr 1
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le ht.1] at hs
      rw [hylim_eq ⟨hs.1, hs.2.trans_lt ht.2⟩ ⟨hs.1, fun r hr ↦ hm.2 r ⟨hr.1, hr.2.trans hs.2⟩⟩]
    have hfy_int_T₀ : IntegrableOn (fun s ↦ f (y_lim s) - c s) (Icc 0 T₀) := by
      have hconst_int : IntegrableOn (fun _ : ℝ ↦ max Bf 0) (Ico 0 T₀) :=
        integrableOn_const (hs := measure_Ico_lt_top.ne)
      have hf_ico : IntegrableOn (fun s ↦ f (y_lim s)) (Ico 0 T₀) := by
        refine hconst_int.mono'
          ((hf.1.comp hylim_cont_ico fun s hs ↦ (hylim_le_M₀ s hs).1).aestronglyMeasurable
            measurableSet_Ico) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ico] with s hs
        exact (hBf (y_lim s) (hylim_le_M₀ s hs)).trans (le_max_left Bf 0)
      have hico_int : IntegrableOn (fun s ↦ f (y_lim s) - c s) (Ico 0 T₀) :=
        hf_ico.sub (hc_int_T₀.mono_set Ico_subset_Icc_self)
      rw [IntegrableOn, ← Measure.restrict_congr_set Ico_ae_eq_Icc]
      exact hico_int
    let P : ℝ → ℝ := fun t ↦ k' + ∫ s in (0 : ℝ)..t, (f (y_lim s) - c s)
    have hP_cont : ContinuousOn P (Icc 0 T₀) := by
      have h := intervalIntegral.continuousOn_primitive_interval
        (uIcc_of_le hT₀_pos.le ▸ hfy_int_T₀)
      rw [uIcc_of_le hT₀_pos.le] at h; exact continuousOn_const.add h
    have hnhds_ioo : (𝓝[Ioo 0 T₀] T₀).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo hT₀_pos.ne]
      exact right_mem_Icc.mpr hT₀_pos.le
    have hlim_P : Tendsto y_lim (𝓝[Ioo 0 T₀] T₀) (𝓝 (P T₀)) :=
      ((hP_cont T₀ (right_mem_Icc.mpr hT₀_pos.le)).mono Ioo_subset_Icc_self).congr'
        (eventually_nhdsWithin_of_forall fun t ht ↦ (hylim_int_eq t ⟨ht.1.le, ht.2⟩).symm)
    have hlim_zero : Tendsto y_lim (𝓝[Ioo 0 T₀] T₀) (𝓝 0) := by
      have hL_nn : 0 ≤ P T₀ := ge_of_tendsto hlim_P
        (eventually_nhdsWithin_of_forall fun t ht ↦ (hylim_le_M₀ t ⟨ht.1.le, ht.2⟩).1)
      rcases eq_or_lt_of_le hL_nn with hL0 | hL_pos
      · simpa only [← hL0] using hlim_P
      exfalso
      have hev_L : ∀ᶠ t in 𝓝[Ioo 0 T₀] T₀, P T₀ / 2 < y_lim t :=
        hlim_P (lt_mem_nhds (half_lt_self hL_pos))
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev_L
      obtain ⟨δ₁, hδ₁, hball_L⟩ := hev_L
      let a : ℝ := max 0 (T₀ - δ₁ / 2)
      obtain ⟨m₁, hm₁⟩ := hex_m a ⟨le_max_left _ _, max_lt hT₀_pos (sub_lt_self T₀ (half_pos hδ₁))⟩
      let α : ℝ := min (P T₀ / 2) (δ m₁)
      have hα_pos : 0 < α := lt_min (half_pos hL_pos) (hδ_pos m₁)
      have hylim_ge_α : ∀ t ∈ Ico 0 T₀, α ≤ y_lim t := fun t ht ↦ by
        rcases le_or_gt t a with hta | hat
        · rw [hylim_eq ht ⟨ht.1, fun r hr ↦ hm₁.2 r ⟨hr.1, hr.2.trans hta⟩⟩]
          exact (min_le_right _ _).trans (hm₁.2 t ⟨ht.1, hta⟩)
        · have ht_pos : 0 < t := (le_max_left (0 : ℝ) _).trans_lt hat
          exact (min_le_left _ _).trans (hball_L (by
            rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht.2)]
            linarith [le_max_right (0 : ℝ) (T₀ - δ₁ / 2)]) ⟨ht_pos, ht.2⟩).le
      obtain ⟨m₂, hm₂⟩ := exists_nat_gt ((min k' 1 / 2) / (α / 2))
      have hδm₂_lt : δ m₂ < α / 2 := by
        dsimp [δ]; rw [div_lt_iff₀ (by positivity)]
        have := (div_lt_iff₀ (half_pos hα_pos)).mp hm₂; nlinarith [half_pos hα_pos]
      let N : ℕ := max m₁ m₂
      have hδN_lt_α : δ N < α :=
        ((hδ_anti (le_max_right m₁ m₂)).trans_lt hδm₂_lt).trans (half_lt_self hα_pos)
      have hymN_gt : ∀ t ∈ Icc 0 T₀, δ N < y_m N t := by
        by_contra hnot_N; push Not at hnot_N
        let S_bad : Set ℝ := {t ∈ Icc 0 T₀ | y_m N t ≤ δ N}
        have hS_comp : IsCompact S_bad :=
          isCompact_Icc_sep_le ((hym_cont N).mono Icc_subset_Ici_self) continuousOn_const
        set t_hit : ℝ := sInf S_bad
        have ht_hit_mem : t_hit ∈ S_bad :=
          hS_comp.sInf_mem (by obtain ⟨t, ht, hle⟩ := hnot_N; exact ⟨t, ht, hle⟩)
        have ht_hit_pos : 0 < t_hit := lt_of_le_of_ne ht_hit_mem.1.1 fun h0 ↦ by
          have hb : y_m N t_hit ≤ δ N := ht_hit_mem.2; rw [← h0, hym0 N] at hb
          exact not_lt_of_ge hb (hδ_lt_k' N)
        have ht_hit_gt_before : ∀ s ∈ Ico 0 t_hit, δ N < y_m N s := fun s hs ↦ by
          by_contra hslt; push Not at hslt
          exact not_lt_of_ge (csInf_le hS_comp.bddBelow
            ⟨⟨hs.1, hs.2.le.trans ht_hit_mem.1.2⟩, hslt⟩) hs.2
        have ht_hit_eq : y_m N t_hit = δ N := by
          refine le_antisymm ht_hit_mem.2 ?_
          have hnhds_hit : (𝓝[Ioo 0 t_hit] t_hit).NeBot := by
            rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo ht_hit_pos.ne]
            exact right_mem_Icc.mpr ht_hit_pos.le
          have hc_hit : ContinuousWithinAt (y_m N) (Ioo 0 t_hit) t_hit :=
            (hym_cont N t_hit ht_hit_mem.1.1).mono fun _ hs ↦ le_of_lt hs.1
          exact ge_of_tendsto hc_hit
            (eventually_nhdsWithin_of_forall fun s hs ↦
              (ht_hit_gt_before s ⟨hs.1.le, hs.2⟩).le)
        have ht_hit_good : t_hit ∈ goodSet N := ⟨ht_hit_mem.1.1, fun s hs ↦ by
          rcases eq_or_lt_of_le hs.2 with rfl | hslt_hit
          · exact ht_hit_eq.ge
          · exact (ht_hit_gt_before s ⟨hs.1, hslt_hit⟩).le⟩
        rcases lt_or_eq_of_le ht_hit_mem.1.2 with hlt_T₀ | heq_T₀
        · have := hylim_eq ⟨ht_hit_mem.1.1, hlt_T₀⟩ ht_hit_good
          have := hylim_ge_α t_hit ⟨ht_hit_mem.1.1, hlt_T₀⟩; linarith [ht_hit_mem.2]
        · have heq_all : ∀ s ∈ Ico 0 T₀, y_lim s = y_m N s := fun s hs ↦
            hylim_eq hs ⟨hs.1, fun r hr ↦ ht_hit_good.2 r
              ⟨hr.1, hr.2.trans (hs.2.le.trans heq_T₀.ge)⟩⟩
          have hc_T₀ : ContinuousWithinAt (y_m N) (Ioo 0 T₀) T₀ :=
            (hym_cont N T₀ hT₀_pos.le).mono fun _ hs ↦ le_of_lt hs.1
          have hle_α : α ≤ y_m N T₀ := ge_of_tendsto hc_T₀
            (eventually_nhdsWithin_of_forall fun s hs ↦ by
              rw [← heq_all s ⟨hs.1.le, hs.2⟩]; exact hylim_ge_α s ⟨hs.1.le, hs.2⟩)
          have hhit_le := ht_hit_mem.2; rw [heq_T₀] at hhit_le; linarith
      have hnhds_T₀ := Metric.tendsto_nhds.mp (hym_cont N T₀ hT₀_pos.le) _
        (half_pos (sub_pos.mpr (hymN_gt T₀ (right_mem_Icc.mpr hT₀_pos.le))))
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hnhds_T₀
      obtain ⟨r_ext, hr_ext, hball_ext⟩ := hnhds_T₀
      have hext_good : T₀ + r_ext / 2 ∈ goodSet N := ⟨by linarith, fun t ht ↦ by
        rcases le_or_gt t T₀ with htT₀ | hT₀t
        · exact (hymN_gt t ⟨ht.1, htT₀⟩).le
        · have hb := abs_sub_le_iff.mp (hball_ext (by
            rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hT₀t.le)]; linarith [ht.2]) ht.1).le
          linarith [hb.2, hymN_gt T₀ (right_mem_Icc.mpr hT₀_pos.le)]⟩
      linarith [le_csSup hbdd (mem_iUnion.mpr ⟨N, hext_good⟩), half_pos hr_ext]
    have hPT₀_zero : P T₀ = 0 := tendsto_nhds_unique hlim_P hlim_zero
    have hkpath_T₀ : k_path T₀ = 0 := by
      have hkp_cont : ContinuousOn k_path (Icc 0 T₀) := by
        simpa [uIcc_of_le hT₀_pos.le] using (hadm.2.2.1 T₀ hT₀_pos).continuousOn
      exact le_antisymm (le_of_tendsto_of_tendsto
        ((hkp_cont T₀ (right_mem_Icc.mpr hT₀_pos.le)).mono Ioo_subset_Icc_self) hlim_zero
        (eventually_nhdsWithin_of_forall fun t ht ↦ (hylim_bounds t ⟨ht.1.le, ht.2⟩).1))
        (hadm.1 T₀ hT₀_pos.le)
    let k_bar : ℝ → ℝ := fun t ↦ if t < T₀ then y_lim t else k_path t
    have hkbar_lt : ∀ {t : ℝ}, t < T₀ → k_bar t = y_lim t := fun hlt ↦
      ite_eq_left_iff.mpr fun hnot ↦ absurd hlt hnot
    have hkbar_ge : ∀ {t : ℝ}, T₀ ≤ t → k_bar t = k_path t := fun hge ↦
      ite_eq_right_iff.mpr fun hnot ↦ absurd hnot (not_lt.mpr hge)
    have hkbar_nonneg : ∀ t ≥ 0, 0 ≤ k_bar t := fun t ht ↦ by
      rcases lt_or_ge t T₀ with hlt | hge
      · rw [hkbar_lt hlt]; exact (hylim_le_M₀ t ⟨ht, hlt⟩).1
      · rw [hkbar_ge hge]; exact hadm.1 t ht
    have hkbar_eq_P : EqOn k_bar P (Icc 0 T₀) := fun t ht ↦ by
      rcases lt_or_eq_of_le ht.2 with hlt | rfl
      · rw [hkbar_lt hlt, hylim_int_eq t ⟨ht.1, hlt⟩]
      · rw [hkbar_ge le_rfl, hkpath_T₀, hPT₀_zero]
    have hkbar_cont_T₀ : ContinuousOn k_bar (Icc 0 T₀) :=
      hP_cont.congr hkbar_eq_P
    have hkbar_cont_all : ∀ {T : ℝ} (hT : 0 ≤ T), ContinuousOn k_bar (Icc 0 T) := by
      intro T hT; rcases le_or_gt T T₀ with hTT₀ | hT₀T
      · exact hkbar_cont_T₀.mono (Icc_subset_Icc_right hTT₀)
      · have hkp_cont : ContinuousOn k_path (Icc 0 T) := by
          simpa [uIcc_of_le hT] using (hadm.2.2.1 T (hT₀_pos.trans hT₀T)).continuousOn
        have htail_cont : ContinuousOn k_bar (Icc T₀ T) :=
          (hkp_cont.mono (Icc_subset_Icc_left hT₀_pos.le)).congr fun r hr ↦ hkbar_ge hr.1
        simpa [Icc_union_Icc_eq_Icc hT₀_pos.le hT₀T.le] using
          hkbar_cont_T₀.union_of_isClosed htail_cont isClosed_Icc isClosed_Icc
    have hkbar_int_T₀ : ∀ t ∈ Icc 0 T₀,
        k_bar t = k' + ∫ s in (0 : ℝ)..t, (f (k_bar s) - c s) := fun t ht ↦ by
      rw [hkbar_eq_P ht]; dsimp [P]; congr 1
      refine intervalIntegral.integral_congr_ae ?_
      have hne : ∀ᵐ s : ℝ, s ≠ T₀ := by simp [ae_iff, measure_singleton]
      filter_upwards [hne] with s hsT₀ hs
      rw [uIoc_of_le ht.1] at hs
      rw [hkbar_lt (lt_of_le_of_ne (hs.2.trans ht.2) hsT₀)]
    have hkbar_int_all : ∀ {T : ℝ} (hT : 0 ≤ T),
        ∀ t ∈ Icc 0 T, k_bar t = k' + ∫ s in (0 : ℝ)..t, (f (k_bar s) - c s) := by
      intro T hT t ht; rcases le_or_gt t T₀ with htT₀ | hT₀t
      · exact hkbar_int_T₀ t ⟨ht.1, htT₀⟩
      · have hT₀T : T₀ ≤ T := hT₀t.le.trans ht.2
        have hkp_cont : ContinuousOn k_path (Icc 0 T) := by
          simpa [uIcc_of_le hT] using (hadm.2.2.1 T (hT₀_pos.trans_le hT₀T)).continuousOn
        have hfkp_int : IntegrableOn (fun s ↦ f (k_path s) - c s) (Icc 0 T) :=
          (hf.1.comp hkp_cont fun s hs ↦ hadm.1 s hs.1).integrableOn_Icc.sub
            ((hadm.2.2.2.1.mono_set Icc_subset_Ici_self).integrableOn_isCompact isCompact_Icc)
        have hsp_kp := intervalIntegral.integral_add_adjacent_intervals
          ((intervalIntegrable_iff_integrableOn_Icc_of_le hT₀_pos.le).mpr
            (hfkp_int.mono_set (Icc_subset_Icc_right hT₀T)))
          ((intervalIntegrable_iff_integrableOn_Icc_of_le hT₀t.le).mpr
            (hfkp_int.mono_set (Icc_subset_Icc hT₀_pos.le ht.2)))
        have hkp_tail : k_path t = k_path T₀ + ∫ s in T₀..t, (f (k_path s) - c s) := by
          linarith [IsAdmissible.eq_add_intervalIntegral hf hadm ht.1,
            IsAdmissible.eq_add_intervalIntegral hf hadm hT₀_pos.le]
        have hcongr_tail : (∫ s in T₀..t, (f (k_path s) - c s)) =
            ∫ s in T₀..t, (f (k_bar s) - c s) :=
          intervalIntegral.integral_congr fun s hs ↦ by
            rw [uIcc_of_le hT₀t.le] at hs; rw [hkbar_ge hs.1]
        have hfkb_int : IntegrableOn (fun s ↦ f (k_bar s) - c s) (Icc 0 T) :=
          (hf.1.comp (hkbar_cont_all hT) fun s hs ↦ hkbar_nonneg s hs.1).integrableOn_Icc.sub
            ((hadm.2.2.2.1.mono_set Icc_subset_Ici_self).integrableOn_isCompact isCompact_Icc)
        have hsp_kb := intervalIntegral.integral_add_adjacent_intervals
          ((intervalIntegrable_iff_integrableOn_Icc_of_le hT₀_pos.le).mpr
            (hfkb_int.mono_set (Icc_subset_Icc_right hT₀T)))
          ((intervalIntegrable_iff_integrableOn_Icc_of_le hT₀t.le).mpr
            (hfkb_int.mono_set (Icc_subset_Icc hT₀_pos.le ht.2)))
        have hkbar_T₀_eq : k_bar T₀ = k_path T₀ := hkbar_ge le_rfl
        have hkbar_t : k_bar t = k_path t := hkbar_ge hT₀t.le
        linarith [hkbar_int_T₀ T₀ (right_mem_Icc.mpr hT₀_pos.le)]
    have hkbar_ac_ae : ∀ {T : ℝ} (hT : 0 ≤ T),
        AbsolutelyContinuousOnInterval k_bar 0 T ∧
          ∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt k_bar (f (k_bar t) - c t) t := by
      intro T hT
      have hg_int : IntegrableOn (fun s ↦ f (k_bar s) - c s) (Icc 0 T) :=
        (hf.1.comp (hkbar_cont_all hT) fun s hs ↦ hkbar_nonneg s hs.1).integrableOn_Icc.sub
          ((hadm.2.2.2.1.mono_set Icc_subset_Ici_self).integrableOn_isCompact isCompact_Icc)
      refine (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
        hT hg_int).mpr fun t ht ↦ ?_
      have hk0 : k_bar 0 = k' := by simpa using hkbar_int_all hT 0 (left_mem_Icc.mpr hT)
      rw [hk0]; exact hkbar_int_all hT t ht
    refine ⟨k_bar, hkbar_nonneg, hadm.2.1, fun T hT ↦ (hkbar_ac_ae hT.le).1,
      hadm.2.2.2.1, hadm.2.2.2.2.1,
      ae_hasDerivAt_Ioi_of_Icc fun n ↦ (hkbar_ac_ae (Nat.cast_nonneg (n + 1))).2, ?_⟩
    simpa using hkbar_int_all le_rfl 0 (left_mem_Icc.mpr le_rfl)
  · rw [not_bddAbove_iff] at hbdd
    have hex_m_all : ∀ t ≥ 0, ∃ m : ℕ, t ∈ goodSet m := fun t ht ↦ by
      obtain ⟨T, hT_mem, htT⟩ := hbdd t; obtain ⟨m, hm⟩ := mem_iUnion.mp hT_mem
      exact ⟨m, ht, fun s hs ↦ hm.2 s ⟨hs.1, hs.2.trans htT.le⟩⟩
    let k_bar : ℝ → ℝ := fun t ↦ y_m (Classical.choose (hex_m_all (max t 0) (le_max_right t 0))) t
    have hkbar_eq : ∀ {m : ℕ} {t : ℝ}, 0 ≤ t → t ∈ goodSet m → k_bar t = y_m m t := by
      intro m t ht htm; dsimp [k_bar]
      set m₀ := Classical.choose (hex_m_all (max t 0) (le_max_right t 0))
      have hm₀ : max t 0 ∈ goodSet m₀ :=
        Classical.choose_spec (hex_m_all (max t 0) (le_max_right t 0))
      rw [max_eq_left ht] at hm₀
      rcases le_total m₀ m with hle | hle
      · exact (hym_agree_mn hle ht hm₀.2 t (right_mem_Icc.mpr ht)).symm
      · exact hym_agree_mn hle ht htm.2 t (right_mem_Icc.mpr ht)
    have hkbar_ac_ae : ∀ {T : ℝ} (hT : 0 ≤ T),
        AbsolutelyContinuousOnInterval k_bar 0 T ∧
          ∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt k_bar (f (k_bar t) - c t) t := by
      intro T hT; obtain ⟨m, hm⟩ := hex_m_all T hT
      obtain ⟨hint_m_int, hint_m⟩ := hym_int_of_ge m hT (hym_band m hT hm.2)
      have hcongr : EqOn k_bar (y_m m) (Icc 0 T) := fun t ht ↦
        hkbar_eq ht.1 ⟨ht.1, fun s hs ↦ hm.2 s ⟨hs.1, hs.2.trans ht.2⟩⟩
      refine (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
        hT (hint_m_int.congr_fun (fun s hs ↦ by rw [hcongr hs]) measurableSet_Icc)).mpr
        fun t ht ↦ ?_
      rw [hcongr (left_mem_Icc.mpr hT), hym0 m, hcongr ht, hint_m t ht]; congr 1
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le ht.1] at hs; rw [hcongr ⟨hs.1, hs.2.trans ht.2⟩]
    refine ⟨k_bar, fun t ht ↦ by
      obtain ⟨m, hm⟩ := hex_m_all t ht; rw [hkbar_eq ht hm]
      exact (hadm.1 t ht).trans (hkpath_le_ym m ht hm.2 t (right_mem_Icc.mpr ht)),
      hadm.2.1, fun T hT ↦ (hkbar_ac_ae hT.le).1, hadm.2.2.2.1, hadm.2.2.2.2.1,
      ae_hasDerivAt_Ioi_of_Icc fun n ↦ (hkbar_ac_ae (Nat.cast_nonneg (n + 1))).2, ?_⟩
    obtain ⟨m, hm⟩ := hex_m_all 0 le_rfl; rw [hkbar_eq le_rfl hm, hym0 m]

/-- **Monotonicity of the value function in `EReal` (Appendix Subsection C.2).**
Under Assumptions R and F and condition (ii) of Theorem 2, $\bar{V}(k) \le \bar{V}(k')$
whenever $0 < k \le k'$. -/
theorem valueFunction_mono_of_ii {ρ : ℝ} {u : ℝ → EReal} {f : ℝ → ℝ}
    (hρ : AssumptionR ρ) (hf : AssumptionF f) (hii : Theorem2ConditionII ρ f)
    {k k' : ℝ} (hk : 0 < k) (hkk' : k ≤ k') :
    valueFunction ρ u f k ≤ valueFunction ρ u f k' := by
  rcases eq_or_lt_of_le hkk' with rfl | hlt
  · exact le_rfl
  refine sSup_le ?_
  rintro _ ⟨k_path, c, hadm, rfl⟩
  obtain ⟨k_bar, hadm_bar⟩ := exists_admissible_ge_of_gt hρ hf hii hk hlt hadm
  exact le_sSup ⟨k_bar, c, hadm_bar, rfl⟩

/-- **Monotonicity of the real-valued value function on $\mathbb{R}_{++}$ (Subsection C.2).**
When $\bar{V}$ takes finite real values on $\mathbb{R}_{++}$ under Assumptions R and F and
condition (ii), `valueFunctionReal ρ u f` is monotone on $(0, \infty)$. -/
theorem valueFunctionReal_monoOn {ρ : ℝ} {u : ℝ → EReal} {f : ℝ → ℝ}
    (hρ : AssumptionR ρ) (hf : AssumptionF f) (hii : Theorem2ConditionII ρ f)
    (hV_fin : ∀ k > 0, ∃ v : ℝ, valueFunction ρ u f k = (v : EReal)) :
    MonotoneOn (valueFunctionReal ρ u f) (Ioi 0) := by
  intro k hk k' hk' hkk'
  obtain ⟨v, hv⟩ := hV_fin k hk
  obtain ⟨v', hv'⟩ := hV_fin k' hk'
  have hle := valueFunction_mono_of_ii (u := u) hρ hf hii hk hkk'
  rw [hv, hv', EReal.coe_le_coe_iff] at hle
  simpa [valueFunctionReal_def, hv, hv'] using hle

end ValueFunctionMonotone

end Papers.arxiv_2203_10595
