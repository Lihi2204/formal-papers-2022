module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleksei Kulikov, "Functionals with extrema
   at reproducing kernels", arXiv:2203.12349, https://arxiv.org/abs/2203.12349, DOI:
   https://doi.org/10.1007/s00039-022-00608-5. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_12349.StarShapedMax
public import Papers.arxiv_2203_12349.SuperlevelMonotonicity
public import Papers.arxiv_2203_12349.WeightedBergmanKernel

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Layercake

/-!
# Bergman-Space Distribution Identities, Layer-Cake Formula, and Star-Shaped Extrema

This module formalizes the Bergman-space distribution-function norm identity, change of variables,
divergence cases, signed layer-cake representation, and Remark 4.2 (star-shaped Bergman functional
extremum) from Section 4 of Kulikov (`arXiv:2203.12349v1`).

## Main results

- `integral_hypDistFun_weightedBergman`, `bergmanChangeOfVar_norm_identity`: distribution-function
  norm identity `∫ t in Ioi 0, hypDistFun f p α t = ‖f‖ ^ p / (α - 1)` (`main.tex:360`) and the
  change of variables `x = t ^ (1 - 1 / α)` (`main.tex:363-370`).
- `bergman_lintegral_eq_top_of_tendsto_pos`, `bergman_lintegral_neg_eq_top_of_tendsto_neg`:
  divergence cases when `lim_{t → 0⁺} G(t) ≠ 0` (`main.tex:357`).
- `bergman_integral_eq_integral_hypDistFun_mul`, `bergman_integral_constOne_eq_maxProfile`,
  `bergman_integral_eq_reproKernel`: signed layer-cake representation (`main.tex:358`), value at
  the constant function `1`, and Möbius invariance for reproducing kernels (`main.tex:249`).
- `bergman_functional_le_maxProfile_of_starShaped`: Remark 4.2 (`\label{rem}`, `main.tex:411-413`)
  for general star-shaped derivatives `s(x) = g(x ^ (α / (α - 1)))`.

All theorems are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2203_12349

open Complex Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real

/-! ### 1. Distribution-Function Norm Identity and Change of Variables -/

section DistributionIdentity

private lemma superlevelWeight_ae_nonneg {p α : ℝ} (f : WeightedBergman p α) :
    0 ≤ᵐ[hypMeasure] superlevelWeight f p α :=
  ae_mem_ball_hypMeasure.mono fun _ hz ↦ superlevelWeight_nonneg hz

private lemma superlevelWeight_ae_le_one {p α : ℝ} (hp : 0 < p) (hα : 1 < α)
    {f : WeightedBergman p α} (hf : ‖f‖ = 1) :
    ∀ᵐ z ∂hypMeasure, superlevelWeight f p α z ≤ 1 := by
  filter_upwards [ae_mem_ball_hypMeasure] with z hz
  have h := WeightedBergman.weightedBergman_point_bound hp hα f hz
  rw [hf, Real.one_rpow] at h
  simpa [superlevelWeight_def] using h

private lemma hypMeasure_zero_set_aux {p α : ℝ} (_hp : 0 < p) (_hα : 1 < α)
    {f : WeightedBergman p α} (hf : f ≠ 0) :
    hypMeasure {z ∈ ball (0 : ℂ) 1 | f z = 0} = 0 := by
  classical
  let Z : Set ℂ := {z ∈ ball (0 : ℂ) 1 | f z = 0}
  have hcount : Z.Countable := by
    have hiso : ∀ z ∈ Z, ∃ s ∈ 𝓝 z, s ∩ Z ⊆ {z} := by
      intro z hz
      by_contra hnot
      push Not at hnot
      have hfreq : ∃ᶠ w in 𝓝[≠] z, f w = 0 := by
        rw [Filter.frequently_iff]
        intro U hU
        rw [mem_nhdsWithin] at hU
        rcases hU with ⟨V, hV_open, hzV, hVU⟩
        obtain ⟨w, ⟨hwV, hwZ⟩, hwne⟩ := Set.not_subset.mp (hnot V (hV_open.mem_nhds hzV))
        exact ⟨w, hVU ⟨hwV, hwne⟩, hwZ.2⟩
      have heq0 : EqOn f 0 (ball (0 : ℂ) 1) :=
        f.analyticOnNhd.eqOn_zero_of_preconnected_of_frequently_eq_zero
          (convex_ball (0 : ℂ) 1).isPreconnected hz.1 hfreq
      exact hf (WeightedBergman.ext fun w hw ↦ by simpa using heq0 hw)
    have hball : ∀ z ∈ Z, ∃ r : ℝ, 0 < r ∧ ball z r ∩ Z ⊆ {z} := fun z hz ↦ by
      obtain ⟨s, hs, hsub⟩ := hiso z hz
      obtain ⟨r, hr, hbr⟩ := Metric.mem_nhds_iff.mp hs
      exact ⟨r, hr, fun w hw ↦ hsub ⟨hbr hw.1, hw.2⟩⟩
    choose r hr_pos hr_sub using hball
    let r₀ : ℂ → ℝ := fun z ↦ if hz : z ∈ Z then r z hz / 2 else 0
    have hdisj : Z.PairwiseDisjoint (fun z ↦ ball z (r₀ z)) := by
      intro z₁ hz₁ z₂ hz₂ hne
      rw [Function.onFun, Set.disjoint_left]
      intro w hw₁ hw₂
      rw [mem_ball] at hw₁ hw₂
      simp only [r₀, hz₁, hz₂, ↓reduceDIte] at hw₁ hw₂
      rcases le_total (r z₁ hz₁) (r z₂ hz₂) with hle | hle
      · have hz₁_in : z₁ ∈ ball z₂ (r z₂ hz₂) := by
          rw [mem_ball]
          calc dist z₁ z₂ ≤ dist z₁ w + dist w z₂ := dist_triangle z₁ w z₂
            _ = dist w z₁ + dist w z₂ := by rw [dist_comm z₁ w]
            _ < r z₁ hz₁ / 2 + r z₂ hz₂ / 2 := add_lt_add hw₁ hw₂
            _ ≤ r z₂ hz₂ := by linarith
        exact hne (mem_singleton_iff.mp (hr_sub z₂ hz₂ ⟨hz₁_in, hz₁⟩))
      · have hz₂_in : z₂ ∈ ball z₁ (r z₁ hz₁) := by
          rw [mem_ball]
          calc dist z₂ z₁ ≤ dist z₂ w + dist w z₁ := dist_triangle z₂ w z₁
            _ = dist w z₂ + dist w z₁ := by rw [dist_comm z₂ w]
            _ < r z₂ hz₂ / 2 + r z₁ hz₁ / 2 := add_lt_add hw₂ hw₁
            _ ≤ r z₁ hz₁ := by linarith
        exact hne (mem_singleton_iff.mp (hr_sub z₁ hz₁ ⟨hz₂_in, hz₂⟩)).symm
    exact hdisj.countable_of_isOpen (fun z _ ↦ isOpen_ball) (fun z hz ↦ by
      refine ⟨z, ?_⟩
      simp only [r₀, hz, ↓reduceDIte, mem_ball_self (half_pos (hr_pos z hz))])
  exact hypMeasure_absolutelyContinuous_volume (hcount.measure_zero volume)

/-- For a nonzero function `f : WeightedBergman p α`, its zero set in `ball 0 1` has zero
hyperbolic measure. -/
theorem hypMeasure_zero_set_weightedBergman {p α : ℝ} (hp : 0 < p) (hα : 1 < α)
    {f : WeightedBergman p α} (hf : f ≠ 0) :
    hypMeasure {z ∈ ball (0 : ℂ) 1 | f z = 0} = 0 :=
  hypMeasure_zero_set_aux hp hα hf

/-- For `‖f‖ = 1`, `superlevelWeight f p α z ∈ (0, 1]` almost everywhere for `hypMeasure`. -/
theorem ae_superlevelWeight_mem_Ioc {p α : ℝ} (hp : 0 < p) (hα : 1 < α)
    {f : WeightedBergman p α} (hf : ‖f‖ = 1) :
    ∀ᵐ z ∂hypMeasure, superlevelWeight f p α z ∈ Ioc 0 1 := by
  have : Fact (0 < p) := ⟨hp⟩
  have hf_ne : f ≠ 0 := by
    intro h0; rw [h0, WeightedBergman.norm_zero] at hf; exact zero_ne_one hf
  have hzero : ∀ᵐ z ∂hypMeasure, z ∉ {w ∈ ball (0 : ℂ) 1 | f w = 0} :=
    ae_iff.mpr (by simpa using hypMeasure_zero_set_weightedBergman hp hα hf_ne)
  filter_upwards [ae_mem_ball_hypMeasure, superlevelWeight_ae_le_one hp hα hf, hzero] with
    z hz hle hnz
  have hfz : f z ≠ 0 := fun h0 ↦ hnz ⟨hz, h0⟩
  have h1z : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [_root_.norm_nonneg z, mem_ball_zero_iff.mp hz]
  have hpos : 0 < superlevelWeight f p α z := by
    rw [superlevelWeight_def]
    exact mul_pos (Real.rpow_pos_of_pos (norm_pos_iff.mpr hfz) p) (Real.rpow_pos_of_pos h1z α)
  exact ⟨hpos, hle⟩

private lemma superlevelSet_eq_setOf_lt {p α : ℝ} (hp : 0 < p) (f : WeightedBergman p α)
    {t : ℝ} (ht : 0 < t) :
    {z : ℂ | t < superlevelWeight f p α z} = superlevelSet f p α t := by
  ext z
  simp only [mem_ofPred_eq, superlevelSet_def, superlevelWeight_def]
  refine ⟨fun hlt ↦ ⟨?_, hlt⟩, fun h ↦ h.2⟩
  by_contra hz
  rw [f.apply_of_notMem hz, norm_zero, Real.zero_rpow hp.ne', zero_mul] at hlt
  exact not_lt.mpr ht.le hlt

/-- The weighted pointwise function `superlevelWeight f p α` is integrable with respect to
`hypMeasure` for every `f : WeightedBergman p α` (`0 < p`, `1 < α`). -/
theorem integrable_superlevelWeight {p α : ℝ} (_hp : 0 < p) (hα : 1 < α)
    (f : WeightedBergman p α) :
    Integrable (superlevelWeight f p α) hypMeasure := by
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  have hw_meas :
      Measurable (fun z : ℂ ↦ ENNReal.ofReal ((α - 1) * (1 - ‖z‖ ^ 2) ^ α)) := by fun_prop
  have hint : Integrable (fun z ↦ ‖f z‖ ^ p) (weightedBergmanMeasure α) := f.integrable_norm_rpow
  rw [weightedBergmanMeasure_def,
    integrable_withDensity_iff_integrable_smul' hw_meas
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)] at hint
  have hcongr :
      (fun z ↦ (ENNReal.ofReal ((α - 1) * (1 - ‖z‖ ^ 2) ^ α)).toReal • ‖f z‖ ^ p) =ᵐ[hypMeasure]
        fun z ↦ (α - 1) * superlevelWeight f p α z := by
    filter_upwards [ae_mem_ball_hypMeasure] with z hz
    have h1z : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [_root_.norm_nonneg z, mem_ball_zero_iff.mp hz]
    rw [ENNReal.toReal_ofReal (mul_nonneg hα1.le (Real.rpow_nonneg h1z.le _)),
      smul_eq_mul, superlevelWeight_def]
    ring
  have hmul : Integrable (fun z ↦ (α - 1) * superlevelWeight f p α z) hypMeasure :=
    hint.congr hcongr
  simpa [inv_mul_cancel_left₀ hα1.ne'] using hmul.const_mul (α - 1)⁻¹

/-- Hyperbolic integral identity:
`∫ z, superlevelWeight f p α z ∂hypMeasure = ‖f‖ ^ p / (α - 1)`. -/
theorem integral_superlevelWeight {p α : ℝ} (hp : 0 < p) (hα : 1 < α)
    (f : WeightedBergman p α) :
    ∫ z, superlevelWeight f p α z ∂hypMeasure = ‖f‖ ^ p / (α - 1) := by
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  have hw_meas :
      Measurable (fun z : ℂ ↦ ENNReal.ofReal ((α - 1) * (1 - ‖z‖ ^ 2) ^ α)) := by fun_prop
  have hnorm : ‖f‖ ^ p = ∫ z, ‖f z‖ ^ p ∂weightedBergmanMeasure α :=
    WeightedBergman.norm_rpow_eq_integral hp f
  rw [weightedBergmanMeasure_def,
    integral_withDensity_eq_integral_toReal_smul hw_meas
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)] at hnorm
  have hcongr :
      (fun z ↦ (ENNReal.ofReal ((α - 1) * (1 - ‖z‖ ^ 2) ^ α)).toReal • ‖f z‖ ^ p) =ᵐ[hypMeasure]
        fun z ↦ (α - 1) * superlevelWeight f p α z := by
    filter_upwards [ae_mem_ball_hypMeasure] with z hz
    have h1z : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [_root_.norm_nonneg z, mem_ball_zero_iff.mp hz]
    rw [ENNReal.toReal_ofReal (mul_nonneg hα1.le (Real.rpow_nonneg h1z.le _)),
      smul_eq_mul, superlevelWeight_def]
    ring
  rw [integral_congr_ae hcongr, integral_const_mul] at hnorm
  rw [hnorm, mul_div_cancel_left₀ _ hα1.ne']

/-- **Bergman distribution-function norm identity (`main.tex:360`)**:
for `0 < p`, `1 < α`, and `f : WeightedBergman p α`,
`∫ t in Set.Ioi (0 : ℝ), hypDistFun f p α t = ‖f‖ ^ p / (α - 1)`. -/
theorem integral_hypDistFun_weightedBergman {p α : ℝ} (hp : 0 < p) (hα : 1 < α)
    (f : WeightedBergman p α) :
    ∫ t in Ioi (0 : ℝ), hypDistFun f p α t = ‖f‖ ^ p / (α - 1) := by
  rw [← integral_superlevelWeight hp hα f]
  have hlc := (integrable_superlevelWeight hp hα f).integral_eq_integral_meas_lt
    (superlevelWeight_ae_nonneg f)
  rw [hlc]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  rw [superlevelSet_eq_setOf_lt hp f ht, hypDistFun_def]

/-- `hypDistFun f p α` is integrable on `Set.Ioi 0` for every `f : WeightedBergman p α`. -/
theorem integrableOn_hypDistFun_weightedBergman {p α : ℝ} (hp : 0 < p) (hα : 1 < α)
    (f : WeightedBergman p α) :
    IntegrableOn (hypDistFun f p α) (Ioi (0 : ℝ)) := by
  have hint := integrable_superlevelWeight hp hα f
  have hlc := lintegral_eq_lintegral_meas_lt hypMeasure (superlevelWeight_ae_nonneg f)
    hint.aemeasurable
  have hlt : ∫⁻ t in Ioi (0 : ℝ), hypMeasure {z | t < superlevelWeight f p α z} < ⊤ := by
    rw [← hlc]; exact hint.lintegral_lt_top
  have hdecay := WeightedBergman.tendsto_weightedBergman_weight_zero hp hα f
  have haesm : AEStronglyMeasurable (hypDistFun f p α) (volume.restrict (Ioi (0 : ℝ))) :=
    (continuousOn_hypDistFun hp.le (zero_lt_one.trans hα) f.differentiableOn hdecay)
      |>.aestronglyMeasurable measurableSet_Ioi
  refine ⟨haesm, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun t ↦ hypDistFun_nonneg f p α t)]
  refine (le_of_eq ?_).trans_lt hlt
  refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  rw [superlevelSet_eq_setOf_lt hp f ht, hypDistFun_def, measureReal_def,
    ENNReal.ofReal_toReal (hypMeasure_superlevelSet_ne_top_of_decay ht hdecay)]

private lemma sSup_superlevelWeight_nonneg {p α : ℝ} (hp : 0 < p) (hα : 1 < α)
    (f : WeightedBergman p α) :
    0 ≤ sSup (superlevelWeight f p α '' ball (0 : ℂ) 1) := by
  have hne : (superlevelWeight f p α '' ball (0 : ℂ) 1).Nonempty :=
    ⟨superlevelWeight f p α 0, 0, mem_ball_self zero_lt_one, rfl⟩
  have hbdd := bddAbove_superlevelWeight_of_decay hp.le (zero_lt_one.trans hα).le
    f.differentiableOn (WeightedBergman.tendsto_weightedBergman_weight_zero hp hα f)
  exact (superlevelWeight_nonneg (mem_ball_self zero_lt_one)).trans
    (le_csSup hbdd ⟨0, mem_ball_self zero_lt_one, rfl⟩)

/-- For `‖f‖ = 1`, the supremum of `superlevelWeight f p α` on the unit disk is at most `1`. -/
theorem sSup_superlevelWeight_le_one {p α : ℝ} (hp : 0 < p) (hα : 1 < α)
    {f : WeightedBergman p α} (hf : ‖f‖ = 1) :
    sSup (superlevelWeight f p α '' ball (0 : ℂ) 1) ≤ 1 := by
  have hne : (superlevelWeight f p α '' ball (0 : ℂ) 1).Nonempty :=
    ⟨superlevelWeight f p α 0, 0, mem_ball_self zero_lt_one, rfl⟩
  refine csSup_le hne ?_
  rintro _ ⟨z, hz, rfl⟩
  have h := WeightedBergman.weightedBergman_point_bound hp hα f hz
  rw [hf, Real.one_rpow] at h
  simpa [superlevelWeight_def] using h

/-- For nonzero `f`, the supremum of `superlevelWeight f p α` on the unit disk is positive. -/
theorem sSup_superlevelWeight_pos {p α : ℝ} (hp : 0 < p) (hα : 1 < α)
    {f : WeightedBergman p α} (hf : f ≠ 0) :
    0 < sSup (superlevelWeight f p α '' ball (0 : ℂ) 1) := by
  have hbdd := bddAbove_superlevelWeight_of_decay hp.le (zero_lt_one.trans hα).le
    f.differentiableOn (WeightedBergman.tendsto_weightedBergman_weight_zero hp hα f)
  have hex : ∃ z ∈ ball (0 : ℂ) 1, f z ≠ 0 := by
    by_contra hall; push Not at hall
    exact hf (WeightedBergman.ext fun z hz ↦ by simpa using hall z hz)
  rcases hex with ⟨z, hz, hfz⟩
  have h1z : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [_root_.norm_nonneg z, mem_ball_zero_iff.mp hz]
  have hpos : 0 < superlevelWeight f p α z := by
    rw [superlevelWeight_def]
    exact mul_pos (Real.rpow_pos_of_pos (norm_pos_iff.mpr hfz) p) (Real.rpow_pos_of_pos h1z α)
  exact hpos.trans_le (le_csSup hbdd ⟨z, hz, rfl⟩)

/-- Interval-integral version of the Bergman distribution-function norm identity over `0..t₀`. -/
theorem intervalIntegral_hypDistFun_weightedBergman {p α : ℝ} (hp : 0 < p) (hα : 1 < α)
    (f : WeightedBergman p α) :
    ∫ t in (0 : ℝ)..(sSup (superlevelWeight f p α '' ball (0 : ℂ) 1)), hypDistFun f p α t =
      ‖f‖ ^ p / (α - 1) := by
  set t₀ := sSup (superlevelWeight f p α '' ball (0 : ℂ) 1)
  have ht₀_nn : 0 ≤ t₀ := sSup_superlevelWeight_nonneg hp hα f
  rw [intervalIntegral.integral_of_le ht₀_nn, ← integral_hypDistFun_weightedBergman hp hα f]
  symm
  refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
    (measurableSet_Ioi : MeasurableSet (Ioi (0 : ℝ))).nullMeasurableSet Ioc_subset_Ioi_self ?_
  filter_upwards with t ht
  exact hypDistFun_eq_zero_of_sSup_le hp.le (zero_lt_one.trans hα).le f.differentiableOn
    (WeightedBergman.tendsto_weightedBergman_weight_zero hp hα f)
      (le_of_not_ge fun hle ↦ ht.2 ⟨ht.1, hle⟩)

/-- Change-of-variables algebraic identity relating `hypDistFun` and `monotoneFunc`. -/
theorem rpow_mul_hypDistFun_eq_monotoneFunc_sub {p α : ℝ} (hα : 1 < α)
    (f : WeightedBergman p α) {x : ℝ} (hx : 0 < x) :
    x ^ (1 / (α - 1)) * hypDistFun f p α (x ^ (α / (α - 1))) =
      monotoneFunc f p α (x ^ (α / (α - 1))) - x ^ (1 / (α - 1)) := by
  have hα0 : α ≠ 0 := (zero_lt_one.trans hα).ne'
  have hα1 : α - 1 ≠ 0 := sub_ne_zero.mpr hα.ne'
  rw [monotoneFunc_def, ← Real.rpow_mul hx.le,
    show α / (α - 1) * (1 / α) = 1 / (α - 1) by field_simp [hα0, hα1]]
  ring

private lemma integral_Ioi_hypDistFun_mul_eq_changeOfVar {p α : ℝ} (hp : 0 < p) (hα : 1 < α)
    (f : WeightedBergman p α) (g : ℝ → ℝ) :
    ∫ t in Ioi (0 : ℝ), hypDistFun f p α t * g t =
      (α / (α - 1)) *
        ∫ x in (0 : ℝ)..((sSup (superlevelWeight f p α '' ball (0 : ℂ) 1)) ^ ((α - 1) / α)),
          (monotoneFunc f p α (x ^ (α / (α - 1))) - x ^ (1 / (α - 1))) *
            g (x ^ (α / (α - 1))) := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  have hq : 0 < α / (α - 1) := div_pos hα0 hα1
  set t₀ := sSup (superlevelWeight f p α '' ball (0 : ℂ) 1)
  set x₀ := t₀ ^ ((α - 1) / α)
  have ht₀_nn : 0 ≤ t₀ := sSup_superlevelWeight_nonneg hp hα f
  have hx₀_nn : 0 ≤ x₀ := Real.rpow_nonneg ht₀_nn _
  have hsub := MeasureTheory.integral_comp_rpow_Ioi_of_pos (g :=
    fun t ↦ hypDistFun f p α t * g t) hq
  rw [← hsub]
  have hcongr : ∀ x ∈ Ioi (0 : ℝ),
      ((α / (α - 1)) * x ^ (α / (α - 1) - 1)) • (hypDistFun f p α (x ^ (α / (α - 1))) *
        g (x ^ (α / (α - 1)))) =
      (α / (α - 1)) * ((monotoneFunc f p α (x ^ (α / (α - 1))) - x ^ (1 / (α - 1))) *
        g (x ^ (α / (α - 1)))) := fun x hx ↦ by
    have hexp : α / (α - 1) - 1 = 1 / (α - 1) := by field_simp [hα1.ne']; ring
    rw [smul_eq_mul, hexp, mul_assoc, ← mul_assoc (x ^ (1 / (α - 1))),
      rpow_mul_hypDistFun_eq_monotoneFunc_sub hα f hx]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
    intervalIntegral.integral_of_le hx₀_nn]
  congr 1
  refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
    (measurableSet_Ioi : MeasurableSet (Ioi (0 : ℝ))).nullMeasurableSet Ioc_subset_Ioi_self ?_
  filter_upwards with x hx
  have hx_gt : x₀ < x := lt_of_not_ge fun hle ↦ hx.2 ⟨hx.1, hle⟩
  have hpow_ge : t₀ ≤ x ^ (α / (α - 1)) := by
    have hx₀_pow : x₀ ^ (α / (α - 1)) = t₀ := by
      rw [← Real.rpow_mul ht₀_nn,
        show (α - 1) / α * (α / (α - 1)) = 1 by field_simp [hα0.ne', hα1.ne'], Real.rpow_one]
    rw [← hx₀_pow]
    exact Real.rpow_le_rpow hx₀_nn hx_gt.le hq.le
  have hμ0 : hypDistFun f p α (x ^ (α / (α - 1))) = 0 :=
    hypDistFun_eq_zero_of_sSup_le hp.le hα0.le f.differentiableOn
      (WeightedBergman.tendsto_weightedBergman_weight_zero hp hα f) hpow_ge
  rw [← rpow_mul_hypDistFun_eq_monotoneFunc_sub hα f hx.1, hμ0, mul_zero, zero_mul]

/-- **Change-of-variables norm identity (`main.tex:363-366`)**:
under `x = t ^ (1 - 1 / α)`, with `h(x) = monotoneFunc f p α (x ^ (α / (α - 1)))`,
`∫ x in 0..x₀, (h x - x ^ (1 / (α - 1))) = ‖f‖ ^ p / α`. -/
theorem bergmanChangeOfVar_norm_identity {p α : ℝ} (hp : 0 < p) (hα : 1 < α)
    (f : WeightedBergman p α) :
    ∫ x in (0 : ℝ)..((sSup (superlevelWeight f p α '' ball (0 : ℂ) 1)) ^ ((α - 1) / α)),
      (monotoneFunc f p α (x ^ (α / (α - 1))) - x ^ (1 / (α - 1))) = ‖f‖ ^ p / α := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  have h1 := integral_Ioi_hypDistFun_mul_eq_changeOfVar hp hα f (fun _ ↦ (1 : ℝ))
  simp only [mul_one] at h1
  rw [integral_hypDistFun_weightedBergman hp hα f] at h1
  have hmul : (α / (α - 1)) * (‖f‖ ^ p / α) = ‖f‖ ^ p / (α - 1) := by
    field_simp [hα0.ne', hα1.ne']
  exact mul_left_cancel₀ (div_pos hα0 hα1).ne' (h1.symm.trans hmul.symm)

end DistributionIdentity

/-! ### 2. Divergence Cases and Layer-Cake Representation (`main.tex:357-358`) -/

section LayerCakeAndDivergence

private lemma hypMeasure_ball_diff_closedBall_eq_top {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    hypMeasure (ball (0 : ℂ) 1 \ closedBall (0 : ℂ) r) = ⊤ := by
  have hcb_lt : hypMeasure (closedBall (0 : ℂ) r) < ⊤ := by
    rw [hypMeasure_closedBall_zero hr0 hr1]; exact ENNReal.ofReal_lt_top
  have hball_top : hypMeasure (ball (0 : ℂ) 1) = ⊤ := by
    refine ENNReal.eq_top_of_forall_nnreal_le fun C ↦ ?_
    let c : ℝ := (C : ℝ)
    let R : ℝ := Real.sqrt ((c + 1) / (c + 2))
    have hc0 : 0 ≤ c := NNReal.coe_nonneg C
    have hR0 : 0 ≤ R := Real.sqrt_nonneg _
    have hR1 : R < 1 := by
      rw [Real.sqrt_lt' zero_lt_one, one_pow, div_lt_one (by linarith)]; linarith
    have hRsq : R ^ 2 = (c + 1) / (c + 2) := Real.sq_sqrt (by positivity)
    have hval : R ^ 2 / (1 - R ^ 2) = c + 1 := by
      rw [hRsq]; field_simp [show c + 2 ≠ 0 by linarith]; ring
    calc ((C : ℝ≥0) : ℝ≥0∞)
        = ENNReal.ofReal c := (ENNReal.ofReal_coe_nnreal).symm
      _ ≤ ENNReal.ofReal (R ^ 2 / (1 - R ^ 2)) :=
          ENNReal.ofReal_le_ofReal (by rw [hval]; linarith)
      _ = hypMeasure (ball (0 : ℂ) R) := (hypMeasure_ball_zero hR0 hR1).symm
      _ ≤ hypMeasure (ball (0 : ℂ) 1) := measure_mono (ball_subset_ball hR1.le)
  have hsub : closedBall (0 : ℂ) r ⊆ ball (0 : ℂ) 1 := closedBall_subset_ball hr1
  have hadd := measure_add_sdiff (μ := hypMeasure)
    (isClosed_closedBall (x := (0 : ℂ)) (ε := r)).nullMeasurableSet (ball (0 : ℂ) 1)
  rw [union_eq_self_of_subset_left hsub, hball_top] at hadd
  by_contra hne
  exact (ENNReal.add_lt_top.mpr ⟨hcb_lt, lt_top_iff_ne_top.mpr hne⟩).ne hadd

/-- **Divergence for positive limit (`main.tex:357`)**: if `Tendsto G (𝓝[>] 0) (𝓝 L)` with `0 < L`
and `f ≠ 0`, then `∫⁻ z, ENNReal.ofReal (G (superlevelWeight f p α z)) ∂hypMeasure = ⊤`. -/
theorem bergman_lintegral_eq_top_of_tendsto_pos {p α L : ℝ} {G : ℝ → ℝ} (hp : 0 < p) (hα : 1 < α)
    {f : WeightedBergman p α} (hf : f ≠ 0) (hL : 0 < L)
    (hG : Tendsto G (𝓝[>] 0) (𝓝 L)) :
    ∫⁻ z, ENNReal.ofReal (G (superlevelWeight f p α z)) ∂hypMeasure = ⊤ := by
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), L / 2 < G t :=
    hG.eventually (Ioi_mem_nhds (by linarith))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  rcases hev with ⟨δ, hδ, hδG⟩
  obtain ⟨r, hr1, hr⟩ := WeightedBergman.tendsto_weightedBergman_weight_zero hp hα f δ hδ
  let r' : ℝ := max r 0
  have hr'0 : 0 ≤ r' := le_max_right r 0
  have hr'1 : r' < 1 := max_lt hr1 zero_lt_one
  let A : Set ℂ := (ball (0 : ℂ) 1 \ closedBall (0 : ℂ) r') \ {z ∈ ball (0 : ℂ) 1 | f z = 0}
  have hA_meas : hypMeasure A = ⊤ := by
    have hZ0 : hypMeasure {z ∈ ball (0 : ℂ) 1 | f z = 0} = 0 :=
      hypMeasure_zero_set_weightedBergman hp hα hf
    have hdiff := measure_sdiff_null (s := ball (0 : ℂ) 1 \ closedBall (0 : ℂ) r') hZ0
    rw [hdiff, hypMeasure_ball_diff_closedBall_eq_top hr'0 hr'1]
  have hle : ∀ z ∈ A, ENNReal.ofReal (L / 2) ≤ ENNReal.ofReal (G (superlevelWeight f p α z)) := by
    intro z hz
    have hzb : z ∈ ball (0 : ℂ) 1 := hz.1.1
    have hzr : r ≤ ‖z‖ := by
      have hnot : ¬‖z‖ ≤ r' := by simpa [mem_closedBall_zero_iff] using hz.1.2
      exact (le_max_left r 0).trans (le_of_not_ge hnot)
    have hfz : f z ≠ 0 := fun h0 ↦ hz.2 ⟨hzb, h0⟩
    have h1z : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [_root_.norm_nonneg z, mem_ball_zero_iff.mp hzb]
    have hu_pos : 0 < superlevelWeight f p α z := by
      rw [superlevelWeight_def]
      exact mul_pos (Real.rpow_pos_of_pos (norm_pos_iff.mpr hfz) p) (Real.rpow_pos_of_pos h1z α)
    have hu_lt : superlevelWeight f p α z < δ := by
      rw [superlevelWeight_def]; exact hr z hzb hzr
    have hdist : dist (superlevelWeight f p α z) 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hu_pos]; exact hu_lt
    exact ENNReal.ofReal_le_ofReal (hδG hdist hu_pos).le
  have hA_m : MeasurableSet A := by
    have hopen : IsOpen (ball (0 : ℂ) 1 ∩ f ⁻¹' ({(0 : ℂ)}ᶜ)) :=
      f.continuousOn.isOpen_inter_preimage isOpen_ball isClosed_singleton.isOpen_compl
    have hZ_eq : {z ∈ ball (0 : ℂ) 1 | f z = 0} =
        ball (0 : ℂ) 1 \ (ball (0 : ℂ) 1 ∩ f ⁻¹' ({(0 : ℂ)}ᶜ)) := by
      ext z; simp only [mem_sep_iff, Set.mem_sdiff, mem_inter_iff, mem_preimage, mem_compl_iff,
        mem_singleton_iff]
      tauto
    have hZ_m : MeasurableSet {z ∈ ball (0 : ℂ) 1 | f z = 0} :=
      hZ_eq ▸ isOpen_ball.measurableSet.diff hopen.measurableSet
    exact (isOpen_ball.measurableSet.diff isClosed_closedBall.measurableSet).diff hZ_m
  rw [eq_top_iff]
  calc (⊤ : ℝ≥0∞)
      = ENNReal.ofReal (L / 2) * hypMeasure A := by
        rw [hA_meas, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by linarith)).ne']
    _ = ∫⁻ _ in A, ENNReal.ofReal (L / 2) ∂hypMeasure := by simp
    _ ≤ ∫⁻ z in A, ENNReal.ofReal (G (superlevelWeight f p α z)) ∂hypMeasure :=
        setLIntegral_mono_ae' hA_m (Eventually.of_forall hle)
    _ ≤ ∫⁻ z, ENNReal.ofReal (G (superlevelWeight f p α z)) ∂hypMeasure :=
        setLIntegral_le_lintegral A _

/-- **Divergence for negative limit (`main.tex:357`)**: if `Tendsto G (𝓝[>] 0) (𝓝 L)` with `L < 0`
and `f ≠ 0`, then `∫⁻ z, ENNReal.ofReal (-G (superlevelWeight f p α z)) ∂hypMeasure = ⊤`. -/
theorem bergman_lintegral_neg_eq_top_of_tendsto_neg {p α L : ℝ} {G : ℝ → ℝ} (hp : 0 < p)
    (hα : 1 < α) {f : WeightedBergman p α} (hf : f ≠ 0) (hL : L < 0)
    (hG : Tendsto G (𝓝[>] 0) (𝓝 L)) :
    ∫⁻ z, ENNReal.ofReal (-G (superlevelWeight f p α z)) ∂hypMeasure = ⊤ :=
  bergman_lintegral_eq_top_of_tendsto_pos hp hα hf (neg_pos.mpr hL) hG.neg

private lemma lintegral_intervalIntegral_eq_hypDistFun {p α : ℝ} (hp : 0 < p) (hα : 1 < α)
    {f : WeightedBergman p α} (hf : ‖f‖ = 1) {g : ℝ → ℝ}
    (hg_int : IntervalIntegrable g volume 0 1) (hg_nn : ∀ t ∈ Ioc (0 : ℝ) 1, 0 ≤ g t) :
    ∫⁻ z, ENNReal.ofReal (∫ r in (0 : ℝ)..(superlevelWeight f p α z), g r) ∂hypMeasure =
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (hypDistFun f p α t * g t) := by
  let g₀ : ℝ → ℝ := (Ioc (0 : ℝ) 1).indicator g
  have hg₀_int : ∀ t > (0 : ℝ), IntervalIntegrable g₀ volume 0 t := fun t ht ↦ by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le]
    have h1 : IntegrableOn g (Ioc 0 1) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hg_int
    have h2 : Integrable g₀ volume :=
      (integrable_indicator_iff measurableSet_Ioc).mpr h1
    exact h2.integrableOn
  have hg₀_nn : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), 0 ≤ g₀ t := by
    rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards with t _
    exact indicator_nonneg hg_nn t
  have hlc := lintegral_comp_eq_lintegral_meas_lt_mul hypMeasure (superlevelWeight_ae_nonneg f)
    (integrable_superlevelWeight hp hα f).aemeasurable hg₀_int hg₀_nn
  have hlhs :
      ∫⁻ z, ENNReal.ofReal (∫ r in (0 : ℝ)..(superlevelWeight f p α z), g r) ∂hypMeasure =
      ∫⁻ z, ENNReal.ofReal (∫ r in (0 : ℝ)..(superlevelWeight f p α z), g₀ r) ∂hypMeasure := by
    refine lintegral_congr_ae ?_
    filter_upwards [ae_superlevelWeight_mem_Ioc hp hα hf] with z hz
    congr 1
    rw [intervalIntegral.integral_of_le hz.1.le, intervalIntegral.integral_of_le hz.1.le]
    refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
    exact (indicator_of_mem (⟨hr.1, hr.2.trans hz.2⟩ : r ∈ Ioc (0 : ℝ) 1) g).symm
  rw [hlhs, hlc]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  have hdecay := WeightedBergman.tendsto_weightedBergman_weight_zero hp hα f
  rw [superlevelSet_eq_setOf_lt hp f ht]
  by_cases ht1 : t ≤ 1
  · have hmem : t ∈ Ioc (0 : ℝ) 1 := ⟨ht, ht1⟩
    rw [show g₀ t = g t from indicator_of_mem hmem g,
      ENNReal.ofReal_mul (hypDistFun_nonneg f p α t), hypDistFun_def, measureReal_def,
      ENNReal.ofReal_toReal (hypMeasure_superlevelSet_ne_top_of_decay ht hdecay)]
  · push Not at ht1
    have hnot : t ∉ Ioc (0 : ℝ) 1 := fun h ↦ not_le.mpr ht1 h.2
    have hμ0 : hypMeasure (superlevelSet f p α t) = 0 := by
      have hss := sSup_superlevelWeight_le_one hp hα hf
      have h0 := hypDistFun_eq_zero_of_sSup_le hp.le (zero_lt_one.trans hα).le
        f.differentiableOn hdecay (hss.trans ht1.le)
      rw [hypDistFun_def, measureReal_def,
        ENNReal.toReal_eq_zero_iff] at h0
      exact h0.resolve_right (hypMeasure_superlevelSet_ne_top_of_decay ht hdecay)
    have hμr0 : hypDistFun f p α t = 0 := by
      rw [hypDistFun_def, measureReal_def, hμ0]; simp
    simp [g₀, indicator_of_notMem hnot, hμr0]

private lemma integrable_intervalIntegral_of_nonneg {p α : ℝ} (hp : 0 < p) (hα : 1 < α)
    {f : WeightedBergman p α} (hf : ‖f‖ = 1) {g : ℝ → ℝ}
    (hg_int : IntervalIntegrable g volume 0 1) (hg_nn : ∀ t ∈ Ioc (0 : ℝ) 1, 0 ≤ g t)
    (hprod : IntegrableOn (fun t ↦ hypDistFun f p α t * g t) (Ioi (0 : ℝ))) :
    Integrable (fun z ↦ ∫ r in (0 : ℝ)..(superlevelWeight f p α z), g r) hypMeasure ∧
      ∫ z, (∫ r in (0 : ℝ)..(superlevelWeight f p α z), g r) ∂hypMeasure =
        ∫ t in Ioi (0 : ℝ), hypDistFun f p α t * g t := by
  have hcont : ContinuousOn (fun t ↦ ∫ r in (0 : ℝ)..t, g r) (Icc 0 1) := by
    have h := intervalIntegral.continuousOn_primitive_interval' hg_int left_mem_uIcc
    rwa [uIcc_of_le zero_le_one] at h
  have haesm : AEStronglyMeasurable
      (fun z ↦ ∫ r in (0 : ℝ)..(superlevelWeight f p α z), g r) hypMeasure := by
    have hu_cont : ContinuousOn (superlevelWeight f p α) (ball (0 : ℂ) 1) :=
      continuousOn_superlevelWeight hp.le (zero_lt_one.trans hα).le f.differentiableOn
    have hu_maps : MapsTo (superlevelWeight f p α) (ball (0 : ℂ) 1) (Icc 0 1) := fun z hz ↦ by
      refine ⟨superlevelWeight_nonneg hz, ?_⟩
      have h := WeightedBergman.weightedBergman_point_bound hp hα f hz
      rw [hf, Real.one_rpow] at h
      simpa [superlevelWeight_def] using h
    have hcomp : ContinuousOn (fun z ↦ ∫ r in (0 : ℝ)..(superlevelWeight f p α z), g r)
        (ball (0 : ℂ) 1) := hcont.comp hu_cont hu_maps
    have hres : AEStronglyMeasurable (fun z ↦ ∫ r in (0 : ℝ)..(superlevelWeight f p α z), g r)
        (hypMeasure.restrict (ball (0 : ℂ) 1)) :=
      hcomp.aestronglyMeasurable isOpen_ball.measurableSet
    rwa [Measure.restrict_eq_self_of_ae_mem ae_mem_ball_hypMeasure] at hres
  have hnn_lhs : 0 ≤ᵐ[hypMeasure] fun z ↦ ∫ r in (0 : ℝ)..(superlevelWeight f p α z), g r := by
    filter_upwards [ae_superlevelWeight_mem_Ioc hp hα hf] with z hz
    rw [intervalIntegral.integral_of_le hz.1.le]
    exact setIntegral_nonneg measurableSet_Ioc fun r hr ↦ hg_nn r ⟨hr.1, hr.2.trans hz.2⟩
  have hnn_rhs : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), 0 ≤ hypDistFun f p α t * g t := by
    rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards with t ht
    by_cases ht1 : t ≤ 1
    · exact mul_nonneg (hypDistFun_nonneg f p α t) (hg_nn t ⟨ht, ht1⟩)
    · push Not at ht1
      have h0 := hypDistFun_eq_zero_of_sSup_le hp.le (zero_lt_one.trans hα).le
        f.differentiableOn (WeightedBergman.tendsto_weightedBergman_weight_zero hp hα f)
        ((sSup_superlevelWeight_le_one hp hα hf).trans ht1.le)
      rw [h0, zero_mul]
  have hlin := lintegral_intervalIntegral_eq_hypDistFun hp hα hf hg_int hg_nn
  have hfin : HasFiniteIntegral (fun z ↦ ∫ r in (0 : ℝ)..(superlevelWeight f p α z), g r)
      hypMeasure := by
    rw [hasFiniteIntegral_iff_ofReal hnn_lhs, hlin,
      ← hasFiniteIntegral_iff_ofReal hnn_rhs]
    exact hprod.hasFiniteIntegral
  refine ⟨⟨haesm, hfin⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hnn_lhs haesm, hlin,
    ← integral_eq_lintegral_of_nonneg_ae hnn_rhs hprod.aestronglyMeasurable]

/-- **Signed layer-cake representation (`main.tex:358`)**: if `G t = ∫ r in 0..t, g r` on `(0, 1]`,
`g` is interval-integrable on `[0, 1]`, `‖f‖ = 1`, and `hypDistFun f p α * g` is integrable on
`Set.Ioi 0`, then `G ∘ superlevelWeight f p α` is `hypMeasure`-integrable and its integral equals
`∫ t in Set.Ioi 0, hypDistFun f p α t * g t`. -/
theorem bergman_integral_eq_integral_hypDistFun_mul {p α : ℝ} {G g : ℝ → ℝ} (hp : 0 < p)
    (hα : 1 < α) {f : WeightedBergman p α} (hf : ‖f‖ = 1)
    (hg_int : IntervalIntegrable g volume 0 1)
    (hG : ∀ t ∈ Ioc (0 : ℝ) 1, G t = ∫ r in (0 : ℝ)..t, g r)
    (hprod : IntegrableOn (fun t ↦ hypDistFun f p α t * g t) (Ioi (0 : ℝ))) :
    Integrable (fun z ↦ G (superlevelWeight f p α z)) hypMeasure ∧
      ∫ z, G (superlevelWeight f p α z) ∂hypMeasure =
        ∫ t in Ioi (0 : ℝ), hypDistFun f p α t * g t := by
  let gp : ℝ → ℝ := fun t ↦ max (g t) 0
  let gn : ℝ → ℝ := fun t ↦ max (-g t) 0
  have hgp_int : IntervalIntegrable gp volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at hg_int ⊢
    exact hg_int.pos_part
  have hgn_int : IntervalIntegrable gn volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at hg_int ⊢
    exact hg_int.neg.pos_part
  have hprod_p : IntegrableOn (fun t ↦ hypDistFun f p α t * gp t) (Ioi (0 : ℝ)) := by
    refine IntegrableOn.congr_fun hprod.pos_part (fun t _ ↦ ?_) measurableSet_Ioi
    simpa [gp] using (mul_max_of_nonneg (g t) 0 (hypDistFun_nonneg f p α t)).symm
  have hprod_n : IntegrableOn (fun t ↦ hypDistFun f p α t * gn t) (Ioi (0 : ℝ)) := by
    refine IntegrableOn.congr_fun hprod.neg.pos_part (fun t _ ↦ ?_) measurableSet_Ioi
    simpa [gn, mul_neg] using (mul_max_of_nonneg (-g t) 0 (hypDistFun_nonneg f p α t)).symm
  obtain ⟨hp_int, hp_eq⟩ := integrable_intervalIntegral_of_nonneg hp hα hf hgp_int
    (fun _ _ ↦ le_max_right _ _) hprod_p
  obtain ⟨hn_int, hn_eq⟩ := integrable_intervalIntegral_of_nonneg hp hα hf hgn_int
    (fun _ _ ↦ le_max_right _ _) hprod_n
  have hcongr :
      (fun z ↦ (∫ r in (0 : ℝ)..(superlevelWeight f p α z), gp r) -
        (∫ r in (0 : ℝ)..(superlevelWeight f p α z), gn r)) =ᵐ[hypMeasure]
      fun z ↦ G (superlevelWeight f p α z) := by
    filter_upwards [ae_superlevelWeight_mem_Ioc hp hα hf] with z hz
    rw [hG _ hz, ← intervalIntegral.integral_sub
      (hgp_int.mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le zero_le_one]; exact ⟨hz.1.le,
        hz.2⟩)))
      (hgn_int.mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le zero_le_one]; exact ⟨hz.1.le,
        hz.2⟩)))]
    refine intervalIntegral.integral_congr fun r _ ↦ ?_
    simp [gp, gn, max_def]; split_ifs <;> linarith
  refine ⟨(hp_int.sub hn_int).congr hcongr, ?_⟩
  rw [← integral_congr_ae hcongr, integral_sub hp_int hn_int, hp_eq, hn_eq,
    ← integral_sub hprod_p hprod_n]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  dsimp only [gp, gn]
  rcases le_total (g t) 0 with hle | hge
  · rw [max_eq_right hle, max_eq_left (neg_nonneg.mpr hle)]; ring
  · rw [max_eq_left hge, max_eq_right (neg_nonpos.mpr hge)]; ring

private lemma intervalIntegrable_of_rpow_intervalIntegrable {α : ℝ} {g : ℝ → ℝ} (hα : 1 < α)
    (hs : IntervalIntegrable (fun x ↦ g (x ^ (α / (α - 1)))) volume 0 1) :
    IntervalIntegrable g volume 0 1 := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  have hq : 0 < α / (α - 1) := div_pos hα0 hα1
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at hs ⊢
  let g₀ : ℝ → ℝ := (Ioc (0 : ℝ) 1).indicator g
  have hsub := MeasureTheory.integrableOn_Ioi_comp_rpow_iff (f := g₀) (p := α / (α - 1)) hq.ne'
  have h1 : IntegrableOn
      (fun x : ℝ ↦ (|α / (α - 1)| * x ^ (α / (α - 1) - 1)) • g₀ (x ^ (α / (α - 1))))
      (Ioi (0 : ℝ)) volume := by
    have hsupp : ∀ x ∈ Ioi (0 : ℝ) \ Ioc (0 : ℝ) 1,
        (|α / (α - 1)| * x ^ (α / (α - 1) - 1)) • g₀ (x ^ (α / (α - 1))) = 0 := fun x hx ↦ by
      have hx1 : 1 < x := lt_of_not_ge fun hle ↦ hx.2 ⟨hx.1, hle⟩
      have hpow1 : 1 < x ^ (α / (α - 1)) := Real.one_lt_rpow hx1 hq
      have hnot : x ^ (α / (α - 1)) ∉ Ioc (0 : ℝ) 1 := fun h ↦ not_le.mpr hpow1 h.2
      simp [g₀, indicator_of_notMem hnot]
    have hcont : ContinuousOn (fun x : ℝ ↦ |α / (α - 1)| * x ^ (α / (α - 1) - 1)) (uIcc 0 1) := by
      rw [uIcc_of_le zero_le_one]
      refine continuousOn_const.mul (continuousOn_id.rpow_const fun _ _ ↦ Or.inr ?_)
      rw [show α / (α - 1) - 1 = 1 / (α - 1) by field_simp [hα1.ne']; ring]
      exact (div_pos zero_lt_one hα1).le
    have hbdd : IntegrableOn (fun x : ℝ ↦ (|α / (α - 1)| * x ^ (α / (α - 1) - 1)) •
        g (x ^ (α / (α - 1)))) (Ioc (0 : ℝ) 1) volume := by
      have h' := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr hs
      have h'' := h'.continuousOn_mul hcont
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp h''
    have hIoc : IntegrableOn (fun x : ℝ ↦ (|α / (α - 1)| * x ^ (α / (α - 1) - 1)) •
        g₀ (x ^ (α / (α - 1)))) (Ioc (0 : ℝ) 1) volume := by
      refine hbdd.congr_fun (fun x hx ↦ ?_) measurableSet_Ioc
      have hmem : x ^ (α / (α - 1)) ∈ Ioc (0 : ℝ) 1 :=
        ⟨Real.rpow_pos_of_pos hx.1 _, Real.rpow_le_one hx.1.le hx.2 hq.le⟩
      simp [g₀, indicator_of_mem hmem]
    have hunion : Ioi (0 : ℝ) = Ioc (0 : ℝ) 1 ∪ (Ioi (0 : ℝ) \ Ioc (0 : ℝ) 1) :=
      (union_sdiff_cancel Ioc_subset_Ioi_self).symm
    rw [hunion]
    exact hIoc.union ((integrableOn_zero (μ := volume) (s := Ioi 0 \ Ioc 0 1)).congr_fun
      (fun x hx ↦ (hsupp x hx).symm) (measurableSet_Ioi.diff measurableSet_Ioc))
  have hg₀_Ioi : IntegrableOn g₀ (Ioi (0 : ℝ)) volume := hsub.mp h1
  exact (hg₀_Ioi.mono_set Ioc_subset_Ioi_self).congr_fun
    (fun t ht ↦ indicator_of_mem ht g) measurableSet_Ioc

/-- Value of the functional for `WeightedBergman.constOne p α`:
if `s x = g (x ^ (α / (α - 1)))` is interval-integrable on `[0, 1]` and
`G t = ∫ r in 0..t, g r` on `(0, 1]`, then `G ∘ superlevelWeight constOne` is integrable and its
integral equals `(α / (α - 1)) * bergmanMaxProfile α s 1`. -/
theorem bergman_integral_constOne_eq_maxProfile {p α : ℝ} {G g : ℝ → ℝ} (hp : 0 < p) (hα : 1 < α)
    (hs : IntervalIntegrable (fun x ↦ g (x ^ (α / (α - 1)))) volume 0 1)
    (hG : ∀ t ∈ Ioc (0 : ℝ) 1, G t = ∫ r in (0 : ℝ)..t, g r) :
    Integrable (fun z ↦ G (superlevelWeight (WeightedBergman.constOne p α) p α z)) hypMeasure ∧
      ∫ z, G (superlevelWeight (WeightedBergman.constOne p α) p α z) ∂hypMeasure =
        (α / (α - 1)) * bergmanMaxProfile α (fun x ↦ g (x ^ (α / (α - 1)))) 1 := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  have hq : 0 < α / (α - 1) := div_pos hα0 hα1
  have hg_int := intervalIntegrable_of_rpow_intervalIntegrable hα hs
  have hconst_μ : ∀ t ∈ Ioi (0 : ℝ),
      hypDistFun (WeightedBergman.constOne p α) p α t = max (t ^ (-1 / α) - 1) 0 := fun t ht ↦ by
    have hset : superlevelSet (WeightedBergman.constOne p α) p α t =
        superlevelSet (fun _ : ℂ ↦ (1 : ℂ)) p α t := by
      ext z; simp only [superlevelSet_def, superlevelWeight_def, mem_ofPred_eq]
      exact ⟨fun ⟨hz, hlt⟩ ↦ ⟨hz, by rwa [WeightedBergman.constOne_apply_of_mem p α hz] at hlt⟩,
        fun ⟨hz, hlt⟩ ↦ ⟨hz, by rwa [WeightedBergman.constOne_apply_of_mem p α hz]⟩⟩
    rw [hypDistFun_def, hset, ← hypDistFun_def]
    exact hypDistFun_const_one p hα0 ht
  have hprod : IntegrableOn (fun t ↦ hypDistFun (WeightedBergman.constOne p α) p α t * g t)
      (Ioi (0 : ℝ)) := by
    rw [← MeasureTheory.integrableOn_Ioi_comp_rpow_iff
      (f := fun t ↦ hypDistFun (WeightedBergman.constOne p α) p α t * g t)
      (p := α / (α - 1)) hq.ne']
    have hunion : Ioi (0 : ℝ) = Ioc (0 : ℝ) 1 ∪ (Ioi (0 : ℝ) \ Ioc (0 : ℝ) 1) :=
      (union_sdiff_cancel Ioc_subset_Ioi_self).symm
    rw [hunion]
    refine IntegrableOn.union ?_ ?_
    · have hcont : ContinuousOn (fun x : ℝ ↦ (α / (α - 1)) * (1 - x ^ (1 / (α -
      1)))) (uIcc 0 1) := by
        rw [uIcc_of_le zero_le_one]
        exact continuousOn_const.mul (continuousOn_const.sub
          (continuousOn_id.rpow_const fun _ _ ↦ Or.inr (div_pos zero_lt_one hα1).le))
      have hmul := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        (hs.continuousOn_mul hcont)
      refine hmul.congr_fun (fun x hx ↦ ?_) measurableSet_Ioc
      have hxpow_pos : 0 < x ^ (α / (α - 1)) := Real.rpow_pos_of_pos hx.1 _
      have hxpow_le : x ^ (α / (α - 1)) ≤ 1 := Real.rpow_le_one hx.1.le hx.2 hq.le
      rw [hconst_μ _ hxpow_pos, smul_eq_mul, abs_of_pos hq,
        show α / (α - 1) - 1 = 1 / (α - 1) by field_simp [hα1.ne']; ring]
      have hpow_neg : (x ^ (α / (α - 1))) ^ (-1 / α) = x ^ (-(1 / (α - 1))) := by
        rw [← Real.rpow_mul hx.1.le]; congr 1; field_simp [hα0.ne', hα1.ne']
      have hge1 : 1 ≤ x ^ (-(1 / (α - 1))) := by
        rw [Real.rpow_neg hx.1.le]
        exact (one_le_inv₀ (Real.rpow_pos_of_pos hx.1 _)).mpr
          (Real.rpow_le_one hx.1.le hx.2 (div_pos zero_lt_one hα1).le)
      rw [hpow_neg, max_eq_left (sub_nonneg.mpr hge1)]
      have hmul_inv : x ^ (1 / (α - 1)) * x ^ (-(1 / (α - 1))) = 1 := by
        rw [← Real.rpow_add hx.1, add_neg_cancel, Real.rpow_zero]
      calc (α / (α - 1)) * (1 - x ^ (1 / (α - 1))) * g (x ^ (α / (α - 1)))
          = (α / (α - 1)) * (x ^ (1 / (α - 1)) * (x ^ (-(1 / (α - 1))) - 1)) *
              g (x ^ (α / (α - 1))) := by
            rw [mul_sub (x ^ (1 / (α - 1))), hmul_inv, mul_one]
        _ = (α / (α - 1)) * x ^ (1 / (α - 1)) * ((x ^ (-(1 / (α - 1))) - 1) *
              g (x ^ (α / (α - 1)))) := by ring
    · refine (integrableOn_zero (μ := volume) (s := Ioi 0 \ Ioc 0 1)).congr_fun
        (fun x hx ↦ ?_) (measurableSet_Ioi.diff measurableSet_Ioc)
      have hx1 : 1 < x := lt_of_not_ge fun hle ↦ hx.2 ⟨hx.1, hle⟩
      have hxpow_gt : 1 < x ^ (α / (α - 1)) := Real.one_lt_rpow hx1 hq
      rw [hconst_μ _ (zero_lt_one.trans hxpow_gt)]
      have hle1 : (x ^ (α / (α - 1))) ^ (-1 / α) ≤ 1 := by
        have h1 := Real.rpow_le_rpow_of_nonpos zero_lt_one hxpow_gt.le
          (div_nonpos_of_nonpos_of_nonneg (by norm_num : (-1 : ℝ) ≤ 0) hα0.le)
        simpa using h1
      rw [max_eq_right (sub_nonpos.mpr hle1), zero_mul, smul_zero]
  obtain ⟨hint, heq⟩ := bergman_integral_eq_integral_hypDistFun_mul hp hα
    (WeightedBergman.norm_constOne hp hα) hg_int hG hprod
  refine ⟨hint, ?_⟩
  rw [heq, integral_Ioi_hypDistFun_mul_eq_changeOfVar hp hα (WeightedBergman.constOne p α) g]
  have ht₀ : sSup (superlevelWeight (WeightedBergman.constOne p α) p α '' ball (0 : ℂ) 1) = 1 := by
    refine le_antisymm (sSup_superlevelWeight_le_one hp hα (WeightedBergman.norm_constOne hp hα)) ?_
    have hbdd := bddAbove_superlevelWeight_of_decay hp.le hα0.le
      (WeightedBergman.constOne p α).differentiableOn
      (WeightedBergman.tendsto_weightedBergman_weight_zero hp hα _)
    have h0 : superlevelWeight (WeightedBergman.constOne p α) p α 0 = 1 := by
      simp [superlevelWeight_def,
        WeightedBergman.constOne_apply_of_mem p α (mem_ball_self zero_lt_one)]
    conv_lhs => rw [← h0]
    exact le_csSup hbdd ⟨(0 : ℂ), mem_ball_self zero_lt_one, rfl⟩
  rw [ht₀, Real.one_rpow, bergmanMaxProfile_one hα0.ne']
  congr 1
  have hmono_one : ∀ x ∈ Ioc (0 : ℝ) 1,
      monotoneFunc (WeightedBergman.constOne p α) p α (x ^ (α / (α - 1))) = 1 := fun x hx ↦ by
    have hxpow_mem : x ^ (α / (α - 1)) ∈ Ioc (0 : ℝ) 1 :=
      ⟨Real.rpow_pos_of_pos hx.1 _, Real.rpow_le_one hx.1.le hx.2 hq.le⟩
    rw [monotoneFunc_def, hconst_μ _ hxpow_mem.1, ← hypDistFun_const_one p hα0 hxpow_mem.1,
      ← monotoneFunc_def]
    exact monotoneFunc_const_one_eq_one p hα0 hxpow_mem
  have hrpow_s : IntervalIntegrable (fun x : ℝ ↦ x ^ (1 / (α - 1)) * g (x ^ (α / (α - 1))))
      volume 0 1 := hs.continuousOn_mul (continuousOn_id.rpow_const fun _ _ ↦
        Or.inr (div_pos zero_lt_one hα1).le)
  rw [← intervalIntegral.integral_sub hs hrpow_s,
    intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
  refine setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
  rw [hmono_one x hx]; ring

/-- If `g` is bounded above on `(0, 1]` and `G ∘ superlevelWeight f p α` is `hypMeasure`-integrable,
then `hypDistFun f p α * g` is automatically integrable on `Set.Ioi 0`. -/
theorem integrableOn_hypDistFun_mul_of_bddAbove {p α C : ℝ} {G g : ℝ → ℝ} (hp : 0 < p) (hα : 1 < α)
    {f : WeightedBergman p α} (hf : ‖f‖ = 1) (hg_int : IntervalIntegrable g volume 0 1)
    (hG : ∀ t ∈ Ioc (0 : ℝ) 1, G t = ∫ r in (0 : ℝ)..t, g r)
    (hC : ∀ t ∈ Ioc (0 : ℝ) 1, g t ≤ C)
    (hG_int : Integrable (fun z ↦ G (superlevelWeight f p α z)) hypMeasure) :
    IntegrableOn (fun t ↦ hypDistFun f p α t * g t) (Ioi (0 : ℝ)) := by
  let M : ℝ := max C 0
  have hM0 : 0 ≤ M := le_max_right C 0
  let gp : ℝ → ℝ := fun t ↦ max (g t) 0
  let gn : ℝ → ℝ := fun t ↦ max (-g t) 0
  have hgp_int : IntervalIntegrable gp volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at hg_int ⊢
    exact hg_int.pos_part
  have hgn_int : IntervalIntegrable gn volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at hg_int ⊢
    exact hg_int.neg.pos_part
  have hprod_p : IntegrableOn (fun t ↦ hypDistFun f p α t * gp t) (Ioi (0 : ℝ)) := by
    have hμ_int := (integrableOn_hypDistFun_weightedBergman hp hα f).const_mul M
    have hdecay := WeightedBergman.tendsto_weightedBergman_weight_zero hp hα f
    have haesm : AEStronglyMeasurable (fun t ↦ hypDistFun f p α t * gp t)
        (volume.restrict (Ioi (0 : ℝ))) := by
      have hunion : Ioi (0 : ℝ) = Ioc (0 : ℝ) 1 ∪ (Ioi (0 : ℝ) \ Ioc (0 : ℝ) 1) :=
        (union_sdiff_cancel Ioc_subset_Ioi_self).symm
      rw [hunion, Measure.restrict_union disjoint_sdiff_self_right
        (measurableSet_Ioi.diff measurableSet_Ioc)]
      refine AEStronglyMeasurable.add_measure ?_ ?_
      · have hμ_m : AEStronglyMeasurable (hypDistFun f p α) (volume.restrict (Ioi (0 : ℝ))) :=
          (continuousOn_hypDistFun hp.le (zero_lt_one.trans hα)
            f.differentiableOn hdecay).aestronglyMeasurable measurableSet_Ioi
        exact (hμ_m.mono_set Ioc_subset_Ioi_self).mul
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
            hgp_int).aestronglyMeasurable
      · refine aestronglyMeasurable_zero.congr ?_
        rw [Filter.EventuallyEq, ae_restrict_iff' (measurableSet_Ioi.diff measurableSet_Ioc)]
        filter_upwards with t ht
        have ht1 : 1 < t := lt_of_not_ge fun hle ↦ ht.2 ⟨ht.1, hle⟩
        have h0 := hypDistFun_eq_zero_of_sSup_le hp.le (zero_lt_one.trans hα).le
          f.differentiableOn hdecay ((sSup_superlevelWeight_le_one hp hα hf).trans ht1.le)
        simp [h0]
    refine hμ_int.mono' haesm ?_
    rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards with t ht
    by_cases ht1 : t ≤ 1
    · have hgp_nn : 0 ≤ gp t := le_max_right _ _
      have hgp_le : gp t ≤ M := max_le ((hC t ⟨ht, ht1⟩).trans (le_max_left C 0)) hM0
      rw [Real.norm_of_nonneg (mul_nonneg (hypDistFun_nonneg f p α t) hgp_nn)]
      calc hypDistFun f p α t * gp t ≤ hypDistFun f p α t * M :=
            mul_le_mul_of_nonneg_left hgp_le (hypDistFun_nonneg f p α t)
        _ = M * hypDistFun f p α t := mul_comm _ _
    · push Not at ht1
      have h0 := hypDistFun_eq_zero_of_sSup_le hp.le (zero_lt_one.trans hα).le
        f.differentiableOn hdecay ((sSup_superlevelWeight_le_one hp hα hf).trans ht1.le)
      simp [h0]
  obtain ⟨hp_int, _⟩ := integrable_intervalIntegral_of_nonneg hp hα hf hgp_int
    (fun _ _ ↦ le_max_right _ _) hprod_p
  have hgn_eq :
      (fun z ↦ (∫ r in (0 : ℝ)..(superlevelWeight f p α z), gp r) -
        G (superlevelWeight f p α z)) =ᵐ[
        hypMeasure]
      fun z ↦ ∫ r in (0 : ℝ)..(superlevelWeight f p α z), gn r := by
    filter_upwards [ae_superlevelWeight_mem_Ioc hp hα hf] with z hz
    rw [hG _ hz, ← intervalIntegral.integral_sub
      (hgp_int.mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le zero_le_one]; exact ⟨hz.1.le,
        hz.2⟩)))
      (hg_int.mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le zero_le_one]; exact ⟨hz.1.le,
        hz.2⟩)))]
    refine intervalIntegral.integral_congr fun r _ ↦ ?_
    simp [gp, gn, max_def]; split_ifs <;> linarith
  have hn_int : Integrable (fun z ↦ ∫ r in (0 : ℝ)..(superlevelWeight f p α z), gn r) hypMeasure :=
    (hp_int.sub hG_int).congr hgn_eq
  have hprod_n : IntegrableOn (fun t ↦ hypDistFun f p α t * gn t) (Ioi (0 : ℝ)) := by
    have hlin :=
      lintegral_intervalIntegral_eq_hypDistFun hp hα hf hgn_int (fun _ _ ↦ le_max_right _ _)
    have hlt : ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (hypDistFun f p α t * gn t) < ⊤ := by
      rw [← hlin]; exact hn_int.lintegral_lt_top
    have hnn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] fun t ↦ hypDistFun f p α t * gn t :=
      Eventually.of_forall fun t ↦ mul_nonneg (hypDistFun_nonneg f p α t) (le_max_right _ _)
    have hdecay := WeightedBergman.tendsto_weightedBergman_weight_zero hp hα f
    have haesm : AEStronglyMeasurable (fun t ↦ hypDistFun f p α t * gn t)
        (volume.restrict (Ioi (0 : ℝ))) := by
      have hunion : Ioi (0 : ℝ) = Ioc (0 : ℝ) 1 ∪ (Ioi (0 : ℝ) \ Ioc (0 : ℝ) 1) :=
        (union_sdiff_cancel Ioc_subset_Ioi_self).symm
      rw [hunion, Measure.restrict_union (disjoint_sdiff_self_right)
        (measurableSet_Ioi.diff measurableSet_Ioc)]
      refine AEStronglyMeasurable.add_measure ?_ ?_
      · have hμ_m : AEStronglyMeasurable (hypDistFun f p α) (volume.restrict (Ioi (0 : ℝ))) :=
          (continuousOn_hypDistFun hp.le (zero_lt_one.trans hα)
            f.differentiableOn hdecay).aestronglyMeasurable measurableSet_Ioi
        have hgn_m : AEStronglyMeasurable gn (volume.restrict (Ioc (0 : ℝ) 1)) :=
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
            hgn_int).aestronglyMeasurable
        exact (hμ_m.mono_set Ioc_subset_Ioi_self).mul hgn_m
      · refine aestronglyMeasurable_zero.congr ?_
        rw [Filter.EventuallyEq, ae_restrict_iff' (measurableSet_Ioi.diff measurableSet_Ioc)]
        filter_upwards with t ht
        have ht1 : 1 < t := lt_of_not_ge fun hle ↦ ht.2 ⟨ht.1, hle⟩
        have h0 := hypDistFun_eq_zero_of_sSup_le hp.le (zero_lt_one.trans hα).le
          f.differentiableOn hdecay ((sSup_superlevelWeight_le_one hp hα hf).trans ht1.le)
        simp [h0]
    exact ⟨haesm, (hasFiniteIntegral_iff_ofReal hnn).mpr hlt⟩
  refine IntegrableOn.congr_fun (hprod_p.sub hprod_n) (fun t _ ↦ ?_) measurableSet_Ioi
  change hypDistFun f p α t * gp t - hypDistFun f p α t * gn t = hypDistFun f p α t * g t
  dsimp only [gp, gn]
  rcases le_total (g t) 0 with hle | hge
  · rw [max_eq_right hle, max_eq_left (neg_nonneg.mpr hle)]; ring
  · rw [max_eq_left hge, max_eq_right (neg_nonpos.mpr hge)]; ring

/-- If `g` is bounded below on `(0, 1]` and `G ∘ superlevelWeight f p α` is `hypMeasure`-integrable,
then `hypDistFun f p α * g` is automatically integrable on `Set.Ioi 0`. -/
theorem integrableOn_hypDistFun_mul_of_bddBelow {p α C : ℝ} {G g : ℝ → ℝ} (hp : 0 < p) (hα : 1 < α)
    {f : WeightedBergman p α} (hf : ‖f‖ = 1) (hg_int : IntervalIntegrable g volume 0 1)
    (hG : ∀ t ∈ Ioc (0 : ℝ) 1, G t = ∫ r in (0 : ℝ)..t, g r)
    (hC : ∀ t ∈ Ioc (0 : ℝ) 1, C ≤ g t)
    (hG_int : Integrable (fun z ↦ G (superlevelWeight f p α z)) hypMeasure) :
    IntegrableOn (fun t ↦ hypDistFun f p α t * g t) (Ioi (0 : ℝ)) := by
  have hneg := integrableOn_hypDistFun_mul_of_bddAbove (G := fun t ↦ -G t) (g := fun t ↦ -g t)
    (C := -C) hp hα hf hg_int.neg
    (fun t ht ↦ by rw [hG t ht, intervalIntegral.integral_neg])
    (fun t ht ↦ neg_le_neg (hC t ht)) hG_int.neg
  simpa [mul_neg] using hneg.neg

/-- **Möbius invariance of the Bergman functional (`main.tex:249`)**:
every unimodular multiple of a normalized reproducing kernel achieves the same functional value
as `WeightedBergman.constOne p α`. -/
theorem bergman_integral_eq_reproKernel {p α : ℝ} (hp : 0 < p) (G : ℝ → ℝ) (w : ℂ) (hw : ‖w‖ < 1)
    {c : ℂ} (hc : ‖c‖ = 1) :
    ∫ z, G (superlevelWeight (c • WeightedBergman.reproKernel p α hp w hw) p α z) ∂hypMeasure =
      ∫ z, G (superlevelWeight (WeightedBergman.constOne p α) p α z) ∂hypMeasure := by
  classical
  let φ : ℂ ≃ᵐ ℂ :=
    { toFun := fun z ↦ if z ∈ ball (0 : ℂ) 1 then discMoebius w z else z
      invFun := fun z ↦ if z ∈ ball (0 : ℂ) 1 then discMoebius (-w) z else z
      left_inv := fun z ↦ by
        by_cases hz : z ∈ ball (0 : ℂ) 1
        · have hmem : discMoebius w z ∈ ball (0 : ℂ) 1 := mapsTo_ball_discMoebius hw hz
          simp only [hz, ↓reduceIte, hmem, discMoebius_neg_comp hw hz]
        · simp only [hz, ↓reduceIte]
      right_inv := fun z ↦ by
        have hnw : ‖-w‖ < 1 := by simpa using hw
        by_cases hz : z ∈ ball (0 : ℂ) 1
        · have hmem : discMoebius (-w) z ∈ ball (0 : ℂ) 1 := mapsTo_ball_discMoebius hnw hz
          have hcomp := discMoebius_neg_comp hnw hz
          rw [neg_neg] at hcomp
          simp only [hz, ↓reduceIte, hmem, hcomp]
        · simp only [hz, ↓reduceIte]
      measurable_toFun := by
        refine Measurable.ite isOpen_ball.measurableSet ?_ measurable_id
        exact (measurable_id.sub measurable_const).div
          (measurable_const.sub (measurable_const.mul measurable_id))
      measurable_invFun := by
        refine Measurable.ite isOpen_ball.measurableSet ?_ measurable_id
        exact (measurable_id.sub measurable_const).div
          (measurable_const.sub (measurable_const.mul measurable_id)) }
  have hmp : MeasurePreserving φ hypMeasure hypMeasure := by
    refine ⟨φ.measurable, ?_⟩
    have hae : (φ : ℂ → ℂ) =ᵐ[hypMeasure] discMoebius w := by
      filter_upwards [ae_mem_ball_hypMeasure] with z hz
      change (if z ∈ ball (0 : ℂ) 1 then discMoebius w z else z) = discMoebius w z
      split_ifs
      rfl
    rw [Measure.map_congr hae]
    exact (measurePreserving_discMoebius_hypMeasure hw).map_eq
  have hcongr :
      (fun z ↦ G (superlevelWeight (c • WeightedBergman.reproKernel p α hp w hw) p α z)) =ᵐ[
        hypMeasure]
      fun z ↦ G (superlevelWeight (WeightedBergman.constOne p α) p α (φ z)) := by
    filter_upwards [ae_mem_ball_hypMeasure] with z hz
    congr 1
    have hφz : φ z = discMoebius w z := by
      change (if z ∈ ball (0 : ℂ) 1 then discMoebius w z else z) = discMoebius w z
      split_ifs
      rfl
    rw [hφz, superlevelWeight_def, superlevelWeight_def]
    change ‖c * WeightedBergman.reproKernel p α hp w hw z‖ ^ p * (1 - ‖z‖ ^ 2) ^ α = _
    rw [norm_mul, hc, one_mul, WeightedBergman.reproKernel_def,
      WeightedBergman.norm_moebiusAct_rpow_mul_weight hp hw (WeightedBergman.constOne p α) hz]
  rw [integral_congr_ae hcongr]
  exact hmp.integral_comp' (fun z ↦ G (superlevelWeight (WeightedBergman.constOne p α) p α z))

end LayerCakeAndDivergence

/-! ### 3. Remark 4.2: General Star-Shaped Bergman Extremum (`main.tex:411-413`) -/

section StarShapedBergman

private lemma integral_sub_rpow_mul_le_bergmanMaxProfile_of_Ioc {α x₀ : ℝ} {s h : ℝ → ℝ}
    (hα : 1 < α) (hx₀ : x₀ ∈ Ioc (0 : ℝ) 1) (hh : AntitoneOn h (Ioc 0 x₀))
    (hh_nn : ∀ x ∈ Ioc 0 x₀, 0 ≤ h x)
    (hh_sub_int : IntervalIntegrable (fun x ↦ h x - x ^ (1 / (α - 1))) volume 0 x₀)
    (hnorm : ∫ x in (0 : ℝ)..x₀, (h x - x ^ (1 / (α - 1))) = 1 / α)
    (hs : IntervalIntegrable s volume 0 1)
    (hstar : ∀ X ∈ Icc (0 : ℝ) 1, ∫ x in (0 : ℝ)..X, s x ≤ X * s X)
    (hsh_int : IntervalIntegrable (fun x ↦ (h x - x ^ (1 / (α - 1))) * s x) volume 0 x₀) :
    ∫ x in (0 : ℝ)..x₀, (h x - x ^ (1 / (α - 1))) * s x ≤ bergmanMaxProfile α s x₀ := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  have hp_pos : 0 < 1 / (α - 1) := div_pos zero_lt_one hα1
  have hs_x₀ : IntervalIntegrable s volume 0 x₀ :=
    hs.mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le zero_le_one]; exact ⟨hx₀.1.le, hx₀.2⟩))
  have hrpow_int : IntervalIntegrable (fun x : ℝ ↦ x ^ (1 / (α - 1))) volume 0 x₀ :=
    (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hp_pos.le).intervalIntegrable
  have hrpow_s_int : IntervalIntegrable (fun x : ℝ ↦ x ^ (1 / (α - 1)) * s x) volume 0 x₀ :=
    hs_x₀.continuousOn_mul (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hp_pos.le)
  have hhs_int : IntervalIntegrable (fun x ↦ h x * s x) volume 0 x₀ := by
    have hadd := hsh_int.add hrpow_s_int
    exact hadd.congr (fun x _ ↦ by ring)
  have hrpow_val : ∫ x in (0 : ℝ)..x₀, x ^ (1 / (α - 1)) =
      ((α - 1) / α) * x₀ ^ (α / (α - 1)) := by
    rw [integral_rpow (Or.inl (by linarith))]
    have hexp : 1 / (α - 1) + 1 = α / (α - 1) := by field_simp [hα1.ne']; ring
    rw [hexp, Real.zero_rpow (div_pos hα0 hα1).ne', sub_zero]
    field_simp [hα0.ne', hα1.ne']
  let ε : ℕ → ℝ := fun n ↦ x₀ / ((n : ℝ) + 2)
  have hε_pos : ∀ n : ℕ, 0 < ε n := fun n ↦ div_pos hx₀.1 (by positivity)
  have hε_lt : ∀ n : ℕ, ε n < x₀ := fun n ↦ div_lt_self hx₀.1 (by linarith)
  have hε_lim : Tendsto ε atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_right _ (2 : ℝ) tendsto_natCast_atTop_atTop)
  let hseq : ℕ → ℝ → ℝ := fun n x ↦ if x ≤ ε n then h (ε n) else h x
  have hseq_anti : ∀ n : ℕ, AntitoneOn (hseq n) (Icc 0 x₀) := fun n x hx y hy hxy ↦ by
    dsimp [hseq]
    split_ifs with hyε hxε hxε
    · exact le_rfl
    · exact absurd (hxy.trans hyε) hxε
    · have hy_pos : 0 < y := (hε_pos n).trans (lt_of_not_ge hyε)
      exact hh ⟨hε_pos n, (hε_lt n).le⟩ ⟨hy_pos, hy.2⟩ (le_of_not_ge hyε)
    · have hx_pos : 0 < x := (hε_pos n).trans (lt_of_not_ge hxε)
      have hy_pos : 0 < y := (hε_pos n).trans (lt_of_not_ge hyε)
      exact hh ⟨hx_pos, hx.2⟩ ⟨hy_pos, hy.2⟩ hxy
  have hseq_nn : ∀ n : ℕ, ∀ x ∈ Ioc 0 x₀, 0 ≤ hseq n x := fun n x hx ↦ by
    dsimp [hseq]; split_ifs
    · exact hh_nn _ ⟨hε_pos n, (hε_lt n).le⟩
    · exact hh_nn x hx
  have hseq_le : ∀ n : ℕ, ∀ x ∈ Ioc 0 x₀, hseq n x ≤ h x := fun n x hx ↦ by
    dsimp [hseq]; split_ifs with hle
    · exact hh hx ⟨hε_pos n, (hε_lt n).le⟩ hle
    · exact le_rfl
  have hseq_tendsto : ∀ x ∈ Ioc 0 x₀, Tendsto (fun n ↦ hseq n x) atTop (𝓝 (h x)) := fun x hx ↦ by
    obtain ⟨N, hN⟩ := ((tendsto_order.mp hε_lim).2 x hx.1).exists_forall_of_atTop
    refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
    have hnot : ¬x ≤ ε n := not_le.mpr (hN n hn)
    simp [hseq, hnot]
  have hh_int : IntervalIntegrable h volume 0 x₀ :=
    (hh_sub_int.add hrpow_int).congr fun x _ ↦ by ring
  have hc_val : ∫ x in (0 : ℝ)..x₀, h x = (1 / α) + ((α - 1) / α) * x₀ ^ (α / (α - 1)) := by
    rw [intervalIntegral.integral_sub hh_int hrpow_int, hrpow_val] at hnorm; linarith
  have hbound_n : ∀ n : ℕ,
      ∫ x in (0 : ℝ)..x₀, s x * hseq n x ≤
        ((∫ x in (0 : ℝ)..x₀, hseq n x) / x₀) * (∫ x in (0 : ℝ)..x₀, s x) := fun n ↦ by
    have hle := integral_mul_le_const_of_intervalIntegrable hx₀.1 hs_x₀
      (fun X hX ↦ hstar X (Icc_subset_Icc_right hx₀.2 hX)) (hseq_anti n) rfl
    rwa [intervalIntegral.integral_mul_const, mul_comm] at hle
  have hc_lim : Tendsto (fun n ↦ ∫ x in (0 : ℝ)..x₀, hseq n x) atTop
      (𝓝 (∫ x in (0 : ℝ)..x₀, h x)) := by
    simp_rw [intervalIntegral.integral_of_le hx₀.1.le]
    refine tendsto_integral_of_dominated_convergence h ?_
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hx₀.1.le).mp hh_int) ?_ ?_
    · intro n
      exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hx₀.1.le).mp
        ((hseq_anti n).mono (by rw [uIcc_of_le hx₀.1.le])).intervalIntegrable).aestronglyMeasurable
    · intro n
      rw [ae_restrict_iff' measurableSet_Ioc]
      filter_upwards with x hx
      rw [Real.norm_of_nonneg (hseq_nn n x hx)]
      exact hseq_le n x hx
    · rw [ae_restrict_iff' measurableSet_Ioc]
      filter_upwards with x hx
      exact hseq_tendsto x hx
  have hsh_lim : Tendsto (fun n ↦ ∫ x in (0 : ℝ)..x₀, s x * hseq n x) atTop
      (𝓝 (∫ x in (0 : ℝ)..x₀, s x * h x)) := by
    simp_rw [intervalIntegral.integral_of_le hx₀.1.le]
    have hdom : IntegrableOn (fun x ↦ |s x| * h x) (Ioc 0 x₀) volume := by
      have h1 := ((intervalIntegrable_iff_integrableOn_Ioc_of_le hx₀.1.le).mp hhs_int).norm
      refine IntegrableOn.congr_fun h1 (fun x hx ↦ ?_) measurableSet_Ioc
      change ‖h x * s x‖ = |s x| * h x
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hh_nn x hx), mul_comm]
    refine tendsto_integral_of_dominated_convergence (fun x ↦ |s x| * h x) ?_ hdom ?_ ?_
    · intro n
      have hi : IntervalIntegrable (fun x ↦ s x * hseq n x) volume 0 x₀ :=
        intervalIntegrable_mul_of_antitoneOn hx₀.1.le hs_x₀ (hseq_anti n)
      exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hx₀.1.le).mp hi).aestronglyMeasurable
    · intro n
      rw [ae_restrict_iff' measurableSet_Ioc]
      filter_upwards with x hx
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hseq_nn n x hx)]
      exact mul_le_mul_of_nonneg_left (hseq_le n x hx) (abs_nonneg _)
    · rw [ae_restrict_iff' measurableSet_Ioc]
      filter_upwards with x hx
      exact tendsto_const_nhds.mul (hseq_tendsto x hx)
  have hrhs_lim :
      Tendsto (fun n ↦ ((∫ x in (0 : ℝ)..x₀, hseq n x) / x₀) * (∫ x in (0 : ℝ)..x₀, s x)) atTop
        (𝓝 (((∫ x in (0 : ℝ)..x₀, h x) / x₀) * (∫ x in (0 : ℝ)..x₀, s x))) :=
    (hc_lim.div_const x₀).mul tendsto_const_nhds
  have hlim_le : ∫ x in (0 : ℝ)..x₀, s x * h x ≤
      ((∫ x in (0 : ℝ)..x₀, h x) / x₀) * (∫ x in (0 : ℝ)..x₀, s x) :=
    le_of_tendsto_of_tendsto hsh_lim hrhs_lim (Eventually.of_forall hbound_n)
  have hsplit : ∫ x in (0 : ℝ)..x₀, (h x - x ^ (1 / (α - 1))) * s x =
      (∫ x in (0 : ℝ)..x₀, s x * h x) - ∫ x in (0 : ℝ)..x₀, x ^ (1 / (α - 1)) * s x := by
    simp_rw [sub_mul]
    rw [intervalIntegral.integral_sub hhs_int hrpow_s_int]
    congr 1; exact intervalIntegral.integral_congr fun x _ ↦ mul_comm _ _
  rw [hsplit, bergmanMaxProfile_def, bergmanConstProfile_def, ← hc_val]
  exact sub_le_sub_right hlim_le _

/-- **Remark 4.2 (`\label{rem}`, `main.tex:411-413`)**:
general Bergman extremal inequality for star-shaped derivatives `s(x) = g(x ^ (α / (α - 1)))`
satisfying `∫ x in 0..X, s x ≤ X * s X` on `[0, 1]`. Proves both the sharp `A(x₀)` bound and
the global `A(1)` bound (equal to the value at `WeightedBergman.constOne p α`). -/
theorem bergman_functional_le_maxProfile_of_starShaped {p α : ℝ} {G g : ℝ → ℝ} (hp : 0 < p)
    (hα : 1 < α) {f : WeightedBergman p α} (hf : ‖f‖ = 1)
    (hG : ∀ t ∈ Ioc (0 : ℝ) 1, G t = ∫ r in (0 : ℝ)..t, g r)
    (hs : IntervalIntegrable (fun x ↦ g (x ^ (α / (α - 1)))) volume 0 1)
    (hstar : ∀ X ∈ Icc (0 : ℝ) 1,
      ∫ x in (0 : ℝ)..X, g (x ^ (α / (α - 1))) ≤ X * g (X ^ (α / (α - 1))))
    (hprod : IntegrableOn (fun t ↦ hypDistFun f p α t * g t) (Ioi (0 : ℝ))) :
    ∫ z, G (superlevelWeight f p α z) ∂hypMeasure ≤
      (α / (α - 1)) * bergmanMaxProfile α (fun x ↦ g (x ^ (α / (α - 1))))
        ((sSup (superlevelWeight f p α '' ball (0 : ℂ) 1)) ^ ((α - 1) / α)) ∧
    (α / (α - 1)) * bergmanMaxProfile α (fun x ↦ g (x ^ (α / (α - 1))))
        ((sSup (superlevelWeight f p α '' ball (0 : ℂ) 1)) ^ ((α - 1) / α)) ≤
      ∫ z, G (superlevelWeight (WeightedBergman.constOne p α) p α z) ∂hypMeasure := by
  have : Fact (0 < p) := ⟨hp⟩
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  have hq : 0 < α / (α - 1) := div_pos hα0 hα1
  have hinvq : 0 < (α - 1) / α := div_pos hα1 hα0
  have hf_ne : f ≠ 0 := by
    intro h0; rw [h0, WeightedBergman.norm_zero] at hf; exact zero_ne_one hf
  set t₀ := sSup (superlevelWeight f p α '' ball (0 : ℂ) 1)
  set x₀ := t₀ ^ ((α - 1) / α)
  have ht₀_pos : 0 < t₀ := sSup_superlevelWeight_pos hp hα hf_ne
  have ht₀_le : t₀ ≤ 1 := sSup_superlevelWeight_le_one hp hα hf
  have hx₀_mem : x₀ ∈ Ioc (0 : ℝ) 1 :=
    ⟨Real.rpow_pos_of_pos ht₀_pos _, Real.rpow_le_one ht₀_pos.le ht₀_le hinvq.le⟩
  have hg_int := intervalIntegrable_of_rpow_intervalIntegrable hα hs
  have hlc := (bergman_integral_eq_integral_hypDistFun_mul hp hα hf hg_int hG hprod).2
  have hcv := integral_Ioi_hypDistFun_mul_eq_changeOfVar hp hα f g
  have h1 := (bergman_integral_constOne_eq_maxProfile hp hα hs hG).2
  let h : ℝ → ℝ := fun x ↦ monotoneFunc f p α (x ^ (α / (α - 1)))
  let s : ℝ → ℝ := fun x ↦ g (x ^ (α / (α - 1)))
  have hdecay := WeightedBergman.tendsto_weightedBergman_weight_zero hp hα f
  have hh_anti : AntitoneOn h (Ioc 0 x₀) := by
    have hanti := antitoneOn_monotoneFunc_Ioc hp.le hα0 f.differentiableOn hdecay
    intro x hx y hy hxy
    have hxpow : x ^ (α / (α - 1)) ∈ Ioc 0 t₀ := by
      refine ⟨Real.rpow_pos_of_pos hx.1 _, ?_⟩
      calc x ^ (α / (α - 1)) ≤ x₀ ^ (α / (α - 1)) := Real.rpow_le_rpow hx.1.le hx.2 hq.le
        _ = t₀ := by rw [← Real.rpow_mul ht₀_pos.le,
            show (α - 1) / α * (α / (α - 1)) = 1 by field_simp [hα0.ne', hα1.ne'], Real.rpow_one]
    have hypow : y ^ (α / (α - 1)) ∈ Ioc 0 t₀ := by
      refine ⟨Real.rpow_pos_of_pos hy.1 _, ?_⟩
      calc y ^ (α / (α - 1)) ≤ x₀ ^ (α / (α - 1)) := Real.rpow_le_rpow hy.1.le hy.2 hq.le
        _ = t₀ := by rw [← Real.rpow_mul ht₀_pos.le,
            show (α - 1) / α * (α / (α - 1)) = 1 by field_simp [hα0.ne', hα1.ne'], Real.rpow_one]
    exact hanti hxpow hypow (Real.rpow_le_rpow hx.1.le hxy hq.le)
  have hh_nn : ∀ x ∈ Ioc 0 x₀, 0 ≤ h x := fun x hx ↦ by
    rw [show h x = monotoneFunc f p α (x ^ (α / (α - 1))) from rfl, monotoneFunc_def]
    exact mul_nonneg (Real.rpow_nonneg (Real.rpow_nonneg hx.1.le _) _)
      (by linarith [hypDistFun_nonneg f p α (x ^ (α / (α - 1)))])
  have hnorm : ∫ x in (0 : ℝ)..x₀, (h x - x ^ (1 / (α - 1))) = 1 / α := by
    have hn := bergmanChangeOfVar_norm_identity hp hα f
    rwa [hf, Real.one_rpow] at hn
  have hsh_int : IntervalIntegrable (fun x ↦ (h x - x ^ (1 / (α - 1))) * s x) volume 0 x₀ := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hx₀_mem.1.le]
    have hsub := (MeasureTheory.integrableOn_Ioi_comp_rpow_iff
      (f := fun t ↦ hypDistFun f p α t * g t) (p := α / (α - 1)) hq.ne').mpr hprod
    have hmono := (hsub.mono_set (Ioc_subset_Ioi_self : Ioc (0 : ℝ) x₀ ⊆ Ioi 0)).const_mul
      (α / (α - 1))⁻¹
    refine IntegrableOn.congr_fun hmono (fun x hx ↦ ?_) measurableSet_Ioc
    calc (α / (α - 1))⁻¹ * ((|α / (α - 1)| * x ^ (α / (α - 1) - 1)) •
          (hypDistFun f p α (x ^ (α / (α - 1))) * g (x ^ (α / (α - 1)))))
        = ((α / (α - 1))⁻¹ * (α / (α - 1))) *
            (x ^ (1 / (α - 1)) * hypDistFun f p α (x ^ (α / (α - 1)))) *
            g (x ^ (α / (α - 1))) := by
          rw [smul_eq_mul, abs_of_pos hq,
            show α / (α - 1) - 1 = 1 / (α - 1) by field_simp [hα1.ne']; ring]
          ring
      _ = (h x - x ^ (1 / (α - 1))) * s x := by
          rw [inv_mul_cancel₀ hq.ne', one_mul,
            rpow_mul_hypDistFun_eq_monotoneFunc_sub hα f hx.1]
  have hh_sub_int : IntervalIntegrable (fun x ↦ h x - x ^ (1 / (α - 1))) volume 0 x₀ := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hx₀_mem.1.le]
    have hsub := (MeasureTheory.integrableOn_Ioi_comp_rpow_iff
      (f := hypDistFun f p α) (p := α / (α - 1)) hq.ne').mpr
      (integrableOn_hypDistFun_weightedBergman hp hα f)
    have hmono := (hsub.mono_set (Ioc_subset_Ioi_self : Ioc (0 : ℝ) x₀ ⊆ Ioi 0)).const_mul
      (α / (α - 1))⁻¹
    refine IntegrableOn.congr_fun hmono (fun x hx ↦ ?_) measurableSet_Ioc
    calc (α / (α - 1))⁻¹ * ((|α / (α - 1)| * x ^ (α / (α - 1) - 1)) •
          hypDistFun f p α (x ^ (α / (α - 1))))
        = ((α / (α - 1))⁻¹ * (α / (α - 1))) *
            (x ^ (1 / (α - 1)) * hypDistFun f p α (x ^ (α / (α - 1)))) := by
          rw [smul_eq_mul, abs_of_pos hq,
            show α / (α - 1) - 1 = 1 / (α - 1) by field_simp [hα1.ne']; ring]
          ring
      _ = h x - x ^ (1 / (α - 1)) := by
          rw [inv_mul_cancel₀ hq.ne', one_mul,
            rpow_mul_hypDistFun_eq_monotoneFunc_sub hα f hx.1]
  constructor
  · rw [hlc, hcv]
    refine mul_le_mul_of_nonneg_left ?_ hq.le
    exact integral_sub_rpow_mul_le_bergmanMaxProfile_of_Ioc hα hx₀_mem hh_anti hh_nn hh_sub_int
      hnorm hs hstar hsh_int
  · rw [h1]
    exact mul_le_mul_of_nonneg_left (bergmanMaxProfile_le_one hα hx₀_mem hs hstar) hq.le

/-- Corollary of Remark 4.2 when `g` is bounded above on `(0, 1]`: requires only integrability of
`G ∘ superlevelWeight f p α` with respect to `hypMeasure`. -/
theorem bergman_functional_le_constOne_of_starShaped_of_bddAbove {p α C : ℝ} {G g : ℝ → ℝ}
    (hp : 0 < p) (hα : 1 < α) {f : WeightedBergman p α} (hf : ‖f‖ = 1)
    (hG : ∀ t ∈ Ioc (0 : ℝ) 1, G t = ∫ r in (0 : ℝ)..t, g r)
    (hs : IntervalIntegrable (fun x ↦ g (x ^ (α / (α - 1)))) volume 0 1)
    (hstar : ∀ X ∈ Icc (0 : ℝ) 1,
      ∫ x in (0 : ℝ)..X, g (x ^ (α / (α - 1))) ≤ X * g (X ^ (α / (α - 1))))
    (hC : ∀ t ∈ Ioc (0 : ℝ) 1, g t ≤ C)
    (hG_int : Integrable (fun z ↦ G (superlevelWeight f p α z)) hypMeasure) :
    ∫ z, G (superlevelWeight f p α z) ∂hypMeasure ≤
      ∫ z, G (superlevelWeight (WeightedBergman.constOne p α) p α z) ∂hypMeasure := by
  have hg_int := intervalIntegrable_of_rpow_intervalIntegrable hα hs
  have hprod := integrableOn_hypDistFun_mul_of_bddAbove hp hα hf hg_int hG hC hG_int
  have h := bergman_functional_le_maxProfile_of_starShaped hp hα hf hG hs hstar hprod
  exact h.1.trans h.2

/-- Corollary of Remark 4.2 when `g` is bounded below on `(0, 1]`. -/
theorem bergman_functional_le_constOne_of_starShaped_of_bddBelow {p α C : ℝ} {G g : ℝ → ℝ}
    (hp : 0 < p) (hα : 1 < α) {f : WeightedBergman p α} (hf : ‖f‖ = 1)
    (hG : ∀ t ∈ Ioc (0 : ℝ) 1, G t = ∫ r in (0 : ℝ)..t, g r)
    (hs : IntervalIntegrable (fun x ↦ g (x ^ (α / (α - 1)))) volume 0 1)
    (hstar : ∀ X ∈ Icc (0 : ℝ) 1,
      ∫ x in (0 : ℝ)..X, g (x ^ (α / (α - 1))) ≤ X * g (X ^ (α / (α - 1))))
    (hC : ∀ t ∈ Ioc (0 : ℝ) 1, C ≤ g t)
    (hG_int : Integrable (fun z ↦ G (superlevelWeight f p α z)) hypMeasure) :
    ∫ z, G (superlevelWeight f p α z) ∂hypMeasure ≤
      ∫ z, G (superlevelWeight (WeightedBergman.constOne p α) p α z) ∂hypMeasure := by
  have hg_int := intervalIntegrable_of_rpow_intervalIntegrable hα hs
  have hprod := integrableOn_hypDistFun_mul_of_bddBelow hp hα hf hg_int hG hC hG_int
  have h := bergman_functional_le_maxProfile_of_starShaped hp hα hf hG hs hstar hprod
  exact h.1.trans h.2

end StarShapedBergman


end Papers.arxiv_2203_12349

end
