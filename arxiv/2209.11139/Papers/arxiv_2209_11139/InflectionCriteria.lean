module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yevgeniy Kovchegov, Alex Negrón, Clarice Pertel, and Christopher Wang,
"Extensions of True Skewness for Unimodal Distributions", arXiv:2209.11139 (v1),
https://arxiv.org/abs/2209.11139. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2209_11139.DominanceCriteria

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Order.IntermediateValue
import Papers.arxiv_2209_11139.Properties
import TauCeti.Probability.Density

/-!
# Two- and One-Inflection-Point Criteria for True Positive Skewness

Formalizes the inflection-point and logarithmic-derivative criteria for true positive skewness of
unimodal densities on $(0, \infty)$ from Sections 2.4 and 3.5 of `arXiv:2209.11139v1`.

## Main declarations

* `HasExactInflectionPoints`, `hasExactInflectionPoints_iff`, `densityDiff`, `crossingPoint`,
  `densityDiff_crossingPoint_eq_zero`, `deriv_densityDiff_crossingPoint_nonneg`.
* `unimodal_two_inflections_shape`, `unimodal_one_inflection_shape`: convexity/concavity and strict
  monotonicity around $\nu_0$.
* `deriv_densityDiff_crossingPoint_pos_of_bound`, `deriv_densityDiff_crossingPoint_pos`,
  `contDiffOn_crossingPoint`, `deriv_crossingPoint_eq`, `deriv_crossingPoint_same_sign_and_abs_gt`,
  `deriv_pMean_pos_of_slope_condition`.
* `isTrulyPositivelySkewed_of_two_inflectionPoints`,
  `isTrulyPositivelySkewed_of_two_inflectionPoints_relaxed`,
  `isTrulyPositivelySkewed_of_one_inflectionPoint`.

## Source correspondence

`SkewnessJournalARXIV.tex`: Section 2.4 (`\label{criteria}`, lines 427–467) and Section 3.5
(`\label{cp}`, `\label{criteria l1}`–`\label{criteria l5}`, lines 947–1160).

## Formalization notes

See `Papers/arxiv_2209_11139/README.md` (`## Formalization Notes`) for
`(interior (pMeanDomain μ)).Nonempty` on $(0, \infty)$.
-/

public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal ContDiff

namespace Papers.arxiv_2209_11139

/-! ### 1. Inflection-point predicate, density difference $h_p$, and crossing point $c_p$ -/

/-- Exact positive sign-changing inflection-point set $S \subseteq (0, \infty)$ of $f$. -/
def HasExactInflectionPoints (f : ℝ → ℝ) (S : Set ℝ) : Prop :=
  (∀ x ∈ Ioi (0 : ℝ) \ S, deriv (deriv f) x ≠ 0) ∧ ∀ θ ∈ S, 0 < θ ∧ deriv (deriv f) θ = 0 ∧
    ∀ δ > 0, (∃ x ∈ Ioo (θ - δ) (θ + δ) ∩ Ioi 0, 0 < deriv (deriv f) x) ∧
      ∃ x ∈ Ioo (θ - δ) (θ + δ) ∩ Ioi 0, deriv (deriv f) x < 0

@[simp, grind =]
theorem hasExactInflectionPoints_iff {f : ℝ → ℝ} {S : Set ℝ} :
    HasExactInflectionPoints f S ↔
      (∀ x ∈ Ioi (0 : ℝ) \ S, deriv (deriv f) x ≠ 0) ∧ ∀ θ ∈ S, 0 < θ ∧ deriv (deriv f) θ = 0 ∧
        ∀ δ > 0, (∃ x ∈ Ioo (θ - δ) (θ + δ) ∩ Ioi 0, 0 < deriv (deriv f) x) ∧
          ∃ x ∈ Ioo (θ - δ) (θ + δ) ∩ Ioi 0, deriv (deriv f) x < 0 := by rfl

/-- Symmetric density difference $h_p(c) = f(\nu_p(\mu) + c) - f(\nu_p(\mu) - c)$. -/
def densityDiff (μ : Measure ℝ) (f : ℝ → ℝ) (p c : ℝ) : ℝ :=
  f (pMean μ p + c) - f (pMean μ p - c)

theorem densityDiff_def (μ : Measure ℝ) (f : ℝ → ℝ) (p c : ℝ) :
    densityDiff μ f p c = f (pMean μ p + c) - f (pMean μ p - c) := by rfl

@[simp, grind =]
theorem densityDiff_zero (μ : Measure ℝ) (f : ℝ → ℝ) (p : ℝ) :
    densityDiff μ f p 0 = 0 := by simp [densityDiff]

/-- First positive crossing point $c_p = \inf \{c > 0 : f(\nu_p(\mu) + c) > f(\nu_p(\mu) - c)\}$. -/
def crossingPoint (μ : Measure ℝ) (f : ℝ → ℝ) (p : ℝ) : ℝ :=
  sInf {c : ℝ | 0 < c ∧ 0 < densityDiff μ f p c}

theorem crossingPoint_def (μ : Measure ℝ) (f : ℝ → ℝ) (p : ℝ) :
    crossingPoint μ f p = sInf {c : ℝ | 0 < c ∧ 0 < densityDiff μ f p c} := by rfl

private lemma meas_Ioi {f : ℝ → ℝ} (ho : ∀ x ≤ 0, f x = 0) (hc : ContinuousOn f (Ioi 0)) :
    Measurable f := by
  classical
  have h : f = (Ioi (0 : ℝ)).piecewise f (fun _ ↦ 0) := by
    ext x; by_cases hx : 0 < x
    · simp [hx]
    · simp [hx, ho x (not_lt.mp hx)]
  exact h ▸ hc.measurable_piecewise continuousOn_const measurableSet_Ioi

private lemma ae_nn_Ioi {f : ℝ → ℝ} (ho : ∀ x ≤ 0, f x = 0) (hp : ∀ x > 0, 0 < f x) :
    0 ≤ᵐ[volume] f :=
  ae_of_all _ fun x ↦ (le_or_gt x 0).elim (fun h ↦ (ho x h).ge) (fun h ↦ (hp x h).le)

private lemma c2_props {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (Ioi 0)) :
    ContinuousOn f (Ioi 0) ∧ DifferentiableOn ℝ f (Ioi 0) ∧
      ContDiffOn ℝ 1 (deriv f) (Ioi 0) ∧ ContinuousOn (deriv (deriv f)) (Ioi 0) :=
  let h1 := hf.deriv_of_isOpen isOpen_Ioi (by norm_num)
  ⟨hf.continuousOn, hf.differentiableOn (by norm_num), h1,
    h1.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl⟩

private lemma hd_diff {μ : Measure ℝ} {f : ℝ → ℝ} {p c : ℝ} (hd : DifferentiableOn ℝ f (Ioi 0))
    (h1 : 0 < pMean μ p + c) (h2 : 0 < pMean μ p - c) :
    HasDerivAt (densityDiff μ f p) (deriv f (pMean μ p + c) + deriv f (pMean μ p - c)) c := by
  change HasDerivAt (fun t ↦ f (pMean μ p + t) - f (pMean μ p - t)) _ c
  simpa only [sub_neg_eq_add] using
    ((hd.differentiableAt (Ioi_mem_nhds h1)).hasDerivAt.comp_const_add _ c).fun_sub
      ((hd.differentiableAt (Ioi_mem_nhds h2)).hasDerivAt.comp_const_sub _ c)

private lemma deriv_dd_nn {μ : Measure ℝ} {f : ℝ → ℝ} {p c : ℝ} (hd : DifferentiableOn ℝ f (Ioi 0))
    (hc0 : 0 < c) (hcν : c < pMean μ p) (hz : densityDiff μ f p c = 0)
    (hle : ∀ y ∈ Ioo 0 c, densityDiff μ f p y ≤ 0) :
    HasDerivAt (densityDiff μ f p) (deriv f (pMean μ p + c) + deriv f (pMean μ p - c)) c ∧
      0 ≤ deriv f (pMean μ p + c) + deriv f (pMean μ p - c) := by
  have hd0 := hd_diff hd (by linarith) (sub_pos.mpr hcν); refine ⟨hd0, le_of_not_gt fun hn ↦ ?_⟩
  obtain ⟨y, ⟨hsl, hy0⟩, hyl⟩ := ((((hasDerivAt_iff_tendsto_slope.mp hd0).eventually
    (Iio_mem_nhds hn)).filter_mono (nhdsWithin_mono c (s := Iio c) fun _ hy ↦ ne_of_lt hy)).and
    (nhdsWithin_le_nhds (Ioi_mem_nhds hc0)) |>.and (self_mem_nhdsWithin (s := Iio c))).exists
  have hyl' : y < c := hyl; rw [slope_def_field, hz, sub_zero, div_neg_iff] at hsl
  rcases hsl with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith [hle y ⟨hy0, hyl'⟩]

private lemma sign_convex {s : Set ℝ} (hs : Convex ℝ s) {g : ℝ → ℝ} (hg : ContinuousOn g s)
    (hne : ∀ x ∈ s, g x ≠ 0) {x₀ : ℝ} (hx₀ : x₀ ∈ s) :
    (0 < g x₀ → ∀ x ∈ s, 0 < g x) ∧ (g x₀ < 0 → ∀ x ∈ s, g x < 0) :=
  let hno : ∀ x ∈ s, ¬(g x₀ < 0 ∧ 0 < g x) ∧ ¬(0 < g x₀ ∧ g x < 0) := fun _ hx ↦
    let hsub := hs.ordConnected.uIcc_subset hx₀ hx
    let hiv := intermediate_value_uIcc (hg.mono hsub)
    ⟨fun ⟨h1, h2⟩ ↦ let ⟨z, hz, hz0⟩ := hiv (mem_uIcc.mpr (Or.inl ⟨h1.le, h2.le⟩))
        hne z (hsub hz) hz0,
      fun ⟨h1, h2⟩ ↦ let ⟨z, hz, hz0⟩ := hiv (mem_uIcc.mpr (Or.inr ⟨h2.le, h1.le⟩))
        hne z (hsub hz) hz0⟩
  ⟨fun hp x hx ↦ lt_of_le_of_ne (not_lt.mp fun h ↦ (hno x hx).2 ⟨hp, h⟩) (hne x hx).symm,
    fun hn x hx ↦ lt_of_le_of_ne (not_lt.mp fun h ↦ (hno x hx).1 ⟨hn, h⟩) (hne x hx)⟩

private lemma not_int_deriv_nn {f : ℝ → ℝ} {a : ℝ} (ha : 0 < a) (hp : ∀ x > 0, 0 < f x)
    (hc : ContinuousOn f (Ioi 0)) (hd : DifferentiableOn ℝ f (Ioi 0))
    (hnn : ∀ y > a, 0 ≤ deriv f y) (hint : Integrable f volume) : False := by
  have hm := monotoneOn_of_deriv_nonneg (convex_Ici a) (hc.mono fun _ hy ↦ ha.trans_le hy)
    (hd.mono fun _ hy ↦ ha.trans (by rwa [interior_Ici] at hy))
    fun y hy ↦ hnn y (by rwa [interior_Ici] at hy)
  have hci : IntegrableOn (fun _ : ℝ ↦ f a) (Ici a) volume := hint.integrableOn.mono'
    measurable_const.aestronglyMeasurable <| (ae_restrict_mem measurableSet_Ici).mono fun y hy ↦
    by rw [Real.norm_of_nonneg (hp a ha).le]; exact hm (mem_Ici.mpr le_rfl) hy hy
  rw [integrableOn_const_iff] at hci; rcases hci with h | h <;> simp_all [(hp a ha).ne']

private lemma not_zero_stat_d2 {μ : Measure ℝ} {f : ℝ → ℝ} {p c : ℝ}
    (hc2 : ContDiffOn ℝ 2 f (Ioi 0)) (hc0 : 0 < c) (hcν : c < pMean μ p)
    (hz : densityDiff μ f p c = 0) (hle : ∀ y ∈ Ioo 0 c, densityDiff μ f p y ≤ 0)
    (hd1 : deriv f (pMean μ p + c) + deriv f (pMean μ p - c) = 0)
    (hd2 : 0 < deriv (deriv f) (pMean μ p + c) - deriv (deriv f) (pMean μ p - c)) : False := by
  obtain ⟨_, hfd, hc1, _⟩ := c2_props hc2; have hdd := hc1.differentiableOn one_ne_zero
  set g : ℝ → ℝ := fun t ↦ deriv f (pMean μ p + t) + deriv f (pMean μ p - t)
  have hdg : HasDerivAt g
      (deriv (deriv f) (pMean μ p + c) - deriv (deriv f) (pMean μ p - c)) c := by
    simpa only [g, sub_eq_add_neg] using
      ((hdd.differentiableAt (Ioi_mem_nhds (by linarith))).hasDerivAt.comp_const_add _ c).fun_add
        ((hdd.differentiableAt (Ioi_mem_nhds (sub_pos.mpr hcν))).hasDerivAt.comp_const_sub _ c)
  obtain ⟨δ, _, hball⟩ := Metric.mem_nhdsWithin_iff.mp <| ((hasDerivAt_iff_tendsto_slope.mp
    hdg).mono_left (nhdsWithin_mono c (s := Iio c) fun _ ht ↦ ne_of_lt ht)).eventually
    (Ioi_mem_nhds hd2)
  set c₁ := max (c / 2) (c - δ / 2); have hc₁0 : 0 < c₁ := lt_max_of_lt_left (half_pos hc0)
  have hc₁c : c₁ < c := max_lt (by linarith) (by linarith)
  have hdon : ∀ t ∈ Icc c₁ c, HasDerivAt (densityDiff μ f p) (g t) t := fun t ht ↦ hd_diff hfd
    (by linarith [hc₁0.trans_le ht.1, ht.2.trans_lt hcν]) (sub_pos.mpr (ht.2.trans_lt hcν))
  obtain ⟨ξ, hξ, hsl⟩ := exists_deriv_eq_slope (densityDiff μ f p) hc₁c (fun t ht ↦
    (hdon t ht).continuousAt.continuousWithinAt) fun t ht ↦
    (hdon t ⟨ht.1.le, ht.2.le⟩).differentiableAt.differentiableWithinAt
  have hxsl : 0 < slope g c ξ := hball ⟨by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hξ.2)]
    linarith [le_max_right (c / 2) (c - δ / 2), hξ.1], hξ.2⟩
  have hgc : g c = 0 := hd1; rw [slope_def_field, hgc, sub_zero, div_pos_iff] at hxsl
  have hgξ : g ξ < 0 := by rcases hxsl with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith [hξ.2]
  rw [(hdon ξ ⟨hξ.1.le, hξ.2.le⟩).deriv, hz, zero_sub] at hsl
  rw [hsl, div_lt_iff₀ (sub_pos.mpr hc₁c), zero_mul] at hgξ; linarith [hle c₁ ⟨hc₁0, hc₁c⟩]

private lemma bound_disj_ld {f : ℝ → ℝ} {θ₁ B x y : ℝ} (hp : ∀ z > 0, 0 < f z) (hB : 0 < B)
    (hx : 0 < x) (hy : 0 < y) (h1 : x < θ₁ → 1 / B < deriv f x / f x)
    (h2 : -1 / B ≤ deriv f y / f y) :
    θ₁ ≤ x ∨ ∃ B' > 0, f x < B' * deriv f x ∧ -f y ≤ B' * deriv f y :=
  (le_or_gt θ₁ x).imp id fun hlt ↦ ⟨B, hB,
    by linarith [(div_lt_div_iff₀ hB (hp x hx)).mp (h1 hlt)],
    by linarith [(div_le_div_iff₀ hB (hp y hy)).mp h2]⟩

private lemma secant_lt_zero {f : ℝ → ℝ} {b u : ℝ} (hfc : Continuous f)
    (hfd : DifferentiableOn ℝ f (Ioi 0)) (hf0 : f 0 = 0)
    (hmdf : StrictMonoOn (deriv f) (Ioo 0 b)) (hu : u ∈ Ioo 0 b) : f u < (f b / b) * u := by
  obtain ⟨ξ₁, hξ₁, hsl₁⟩ := exists_deriv_eq_slope f hu.1 hfc.continuousOn (hfd.mono fun _ hy ↦ hy.1)
  obtain ⟨ξ₂, hξ₂, hsl₂⟩ := exists_deriv_eq_slope f hu.2 hfc.continuousOn
    (hfd.mono fun _ hy ↦ hu.1.trans hy.1)
  have hlt := hmdf ⟨hξ₁.1, hξ₁.2.trans hu.2⟩ ⟨hu.1.trans hξ₂.1, hξ₂.2⟩ (hξ₁.2.trans hξ₂.1)
  rw [hsl₁, hsl₂, hf0, sub_zero, sub_zero, div_lt_div_iff₀ hu.1 (sub_pos.mpr hu.2)] at hlt
  rw [div_mul_eq_mul_div, lt_div_iff₀ (hu.1.trans hu.2)]; nlinarith

private lemma conc_tangent_lt {f : ℝ → ℝ} {a w x₀ : ℝ} (ha : 0 ≤ a) (haw : a ≤ w) (hw : 0 < w)
    (hwx : w < x₀) (hfc : ContinuousOn f (Ioi 0)) (hfd : DifferentiableOn ℝ f (Ioi 0))
    (hc1 : ContDiffOn ℝ 1 (deriv f) (Ioi 0)) (hd2 : ∀ z ∈ Ioo a x₀, deriv (deriv f) z < 0) :
    f w < f x₀ - deriv f x₀ * (x₀ - w) := by
  have ham := strictAntiOn_of_deriv_neg (convex_Ioc a x₀)
    (hc1.continuousOn.mono fun _ hz ↦ ha.trans_lt hz.1)
    fun z hz ↦ hd2 z (by rwa [interior_Ioc] at hz)
  obtain ⟨ξ, hξ, hsl⟩ := exists_deriv_eq_slope f hwx
    (hfc.mono fun z (hz : z ∈ Icc w x₀) ↦ mem_Ioi.mpr (hw.trans_le hz.1))
    (hfd.mono fun z (hz : z ∈ Ioo w x₀) ↦ mem_Ioi.mpr (hw.trans hz.1))
  have hgt := ham ⟨haw.trans_lt hξ.1, hξ.2.le⟩ ⟨haw.trans_lt hwx, le_rfl⟩ hξ.2
  rw [hsl, lt_div_iff₀ (sub_pos.mpr hwx)] at hgt; linarith

private lemma single_crossing_cc {f : ℝ → ℝ} {ν cp : ℝ} (hfc : ContinuousOn f (Ioi 0))
    (hfd : DifferentiableOn ℝ f (Ioi 0)) (ho : ∀ x ≤ 0, f x = 0) (hp : ∀ x > 0, 0 < f x)
    (hcp0 : 0 ≤ cp) (hcpν : cp < ν) (hfeq : f (ν + cp) = f (ν - cp))
    (hmr : StrictMonoOn (deriv f) (Ici (ν + cp))) (hlb : ∀ u ∈ Ioo 0 (ν - cp),
      ∃ m : ℝ, -m ≤ deriv f (ν + cp) ∧ f u ≤ f (ν - cp) - m * ((ν - cp) - u)) :
    ∀ c > cp, f (ν - c) < f (ν + c) := by
  intro c hc; rcases le_or_gt ν c with hνc | hcν
  · rw [ho (ν - c) (sub_nonpos.mpr hνc)]; exact hp _ (by linarith)
  · obtain ⟨m, hm, hle⟩ := hlb (ν - c) ⟨sub_pos.mpr hcν, by linarith⟩
    have hy₀ : 0 < ν + cp := by linarith
    have hd : 0 < c - cp := sub_pos.mpr hc
    obtain ⟨ξ, hξ, hsl⟩ := exists_deriv_eq_slope f (lt_add_of_pos_right (ν + cp) hd)
      (hfc.mono fun _ hy ↦ hy₀.trans_le hy.1) (hfd.mono fun _ hy ↦ hy₀.trans hy.1)
    have hgt := hm.trans_lt (hmr (mem_Ici.mpr le_rfl) (mem_Ici.mpr hξ.1.le) hξ.1)
    rw [hsl, add_sub_cancel_left, lt_div_iff₀ hd] at hgt
    rw [show ν + c = ν + cp + (c - cp) by ring]; linarith [show (ν - cp) - (ν - c) = c - cp by ring]

private lemma skewed_boot {μ : Measure ℝ} {ν₀ C : ℝ} (hdom : (interior (pMeanDomain μ)).Nonempty)
    (hC : ν₀ ≤ C) (hb : (∀ p ∈ pMeanDomain μ, 1 ≤ p → C < pMean μ p) ∧
      StrictMonoOn (pMean μ) (pMeanDomain μ ∩ Ici 1)) : IsTrulyPositivelySkewed μ ν₀ :=
  isTrulyPositivelySkewed_iff.mpr ⟨isTrulyPositivelySkewedOnDomain_iff.mpr ⟨hdom,
    fun _ hp₁ _ hp₂ hp₁p₂ ↦ hb.2 ⟨hp₁, (mem_pMeanDomain_iff.mp hp₁).1⟩
      ⟨hp₂, (mem_pMeanDomain_iff.mp hp₂).1⟩ hp₁p₂⟩,
    fun p hp ↦ hC.trans_lt (hb.1 p hp (mem_pMeanDomain_iff.mp hp).1)⟩

private lemma deriv_dd_pos_zero {μ : Measure ℝ} {f : ℝ → ℝ} {ν₀ θ₁ θ₂ p c : ℝ}
    (hc2 : ContDiffOn ℝ 2 f (Ioi 0)) (hθ : 0 < θ₁ ∧ θ₁ < ν₀ ∧ ν₀ < θ₂)
    (hinf : HasExactInflectionPoints f {θ₁, θ₂})
    (hdm : ∀ x ∈ Ioo θ₁ θ₂, deriv (deriv f) x < 0) (hdr : ∀ x > θ₂, 0 < deriv (deriv f) x)
    (hc0 : 0 < c) (hcν : c < pMean μ p) (hsl : pMean μ p - c < ν₀) (hθ₂ : θ₂ < pMean μ p + c)
    (hz : densityDiff μ f p c = 0) (hle : ∀ y ∈ Ioo 0 c, densityDiff μ f p y ≤ 0)
    (hB : θ₁ ≤ pMean μ p - c ∨ ∃ B > 0, f (pMean μ p - c) < B * deriv f (pMean μ p - c) ∧
      -f (pMean μ p + c) ≤ B * deriv f (pMean μ p + c)) :
    0 < deriv f (pMean μ p + c) + deriv f (pMean μ p - c) := by
  obtain ⟨_, hnn⟩ := deriv_dd_nn (hc2.differentiableOn (by norm_num)) hc0 hcν hz hle
  rcases hB with hge | ⟨B, _, hBl, hBr⟩
  · refine lt_of_le_of_ne hnn fun heq0 ↦ ?_
    have hd2L : deriv (deriv f) (pMean μ p - c) ≤ 0 := (eq_or_lt_of_le hge).elim
      (fun h ↦ by rw [← h, (hinf.2 θ₁ (by simp)).2.1]) fun hgt ↦ (hdm _ ⟨hgt, hsl.trans hθ.2.2⟩).le
    exact not_zero_stat_d2 hc2 hc0 hcν hz hle heq0.symm (by linarith [hdr _ hθ₂])
  · have := sub_eq_zero.mp hz; nlinarith

section ProbabilityDensity

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ → ℝ}

private lemma cp_props {p : ℝ} (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x))
    (hfc : ContinuousOn f (Ioi 0)) (ho : ∀ x ≤ 0, f x = 0) (hp : ∀ x > 0, 0 < f x)
    (hpd : p ∈ pMeanDomain μ) :
    0 < pMean μ p ∧ 0 ≤ crossingPoint μ f p ∧ crossingPoint μ f p ≤ pMean μ p ∧
      (∀ c ∈ Ioo 0 (crossingPoint μ f p), densityDiff μ f p c ≤ 0) ∧
      (0 < crossingPoint μ f p → crossingPoint μ f p < pMean μ p →
        densityDiff μ f p (crossingPoint μ f p) = 0) := by
  have hsupp : μ (Ioi 0)ᶜ = 0 := by
    rw [hμ, withDensity_apply _ measurableSet_Ioi.compl,
      lintegral_eq_zero_iff' (meas_Ioi ho hfc).aemeasurable.ennreal_ofReal.restrict]
    filter_upwards [ae_restrict_mem measurableSet_Ioi.compl] with x hx using
      by simp [ho x (not_lt.mp hx)]
  have hν : 0 < pMean μ p := lt_pMean_of_Ioi hsupp hpd
  set S : Set ℝ := {c : ℝ | 0 < c ∧ 0 < densityDiff μ f p c}
  have hνm : pMean μ p ∈ S := ⟨hν, by
    rw [densityDiff_def, sub_self, ho 0 le_rfl, sub_zero]; exact hp _ (by linarith)⟩
  have hbdd : BddBelow S := ⟨0, fun _ hc ↦ hc.1.le⟩; set cp := crossingPoint μ f p
  refine ⟨hν, le_csInf ⟨_, hνm⟩ fun _ hc ↦ hc.1.le, csInf_le hbdd hνm,
    fun c hc ↦ not_lt.mp fun hgt ↦ not_lt.mpr (csInf_le hbdd ⟨hc.1, hgt⟩) hc.2, fun hc0 hcl ↦ ?_⟩
  have hccp : ContinuousAt (densityDiff μ f p) cp :=
    (ContinuousAt.comp (g := f) (hfc.continuousAt (Ioi_mem_nhds (by linarith)))
      (continuousAt_const.fun_add (continuousAt_id' cp))).sub (ContinuousAt.comp (g := f)
      (hfc.continuousAt (Ioi_mem_nhds (sub_pos.mpr hcl)))
      (continuousAt_const.fun_sub (continuousAt_id' cp)))
  refine le_antisymm (le_of_not_gt fun hgt ↦ ?_) (le_of_not_gt fun hlt ↦ ?_)
  · obtain ⟨c', ⟨hcg, hc'0⟩, hc'l⟩ := ((((hccp.eventually (Ioi_mem_nhds hgt)).and
      (Ioi_mem_nhds hc0)).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Iio cp))).exists
    exact not_lt.mpr (csInf_le hbdd ⟨hc'0, hcg⟩) hc'l
  · obtain ⟨δ, _, hball⟩ := Metric.eventually_nhds_iff.mp (hccp.eventually (Iio_mem_nhds hlt))
    have hge : cp + δ / 2 ≤ cp := le_csInf ⟨_, hνm⟩ fun c hc ↦ le_of_not_gt fun hlt_δ ↦ by
      have hcp_le : cp ≤ c := csInf_le hbdd hc
      have hdist : dist c cp < δ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hcp_le)]; linarith
      linarith [hc.2, hball hdist]
    linarith

private lemma dp_sc_pos {p ε : ℝ} (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x))
    (hfc : ContinuousOn f (Ioi 0)) (ho : ∀ x ≤ 0, f x = 0) (hp : ∀ x > 0, 0 < f x) (hp1 : 1 < p)
    (hε : 0 < ε) (hpε : p + ε ∈ pMeanDomain μ) (hloc : HasLocalBoundedDensity μ (pMean μ p))
    (hcp0 : 0 < crossingPoint μ f p)
    (hr : ∀ c > crossingPoint μ f p, f (pMean μ p - c) < f (pMean μ p + c)) :
    0 < deriv (pMean μ) p :=
  have hle := (cp_props hμ hfc ho hp (mem_pMeanDomain_of_le hp1.le (by linarith) hpε)).2.2.2.1
  (deriv_pMean_pos_of_single_crossing_relaxed hμ (meas_Ioi ho hfc).aemeasurable (ae_nn_Ioi ho hp)
    hp1 hε hpε hloc hcp0 (fun c hc ↦ sub_nonpos.mp (hle c hc)) (fun c hc ↦ (hr c hc).le)
    ⟨crossingPoint μ f p, crossingPoint μ f p + 1, by linarith,
      Or.inr ⟨le_rfl, fun c hc ↦ hr c hc.1⟩⟩).2

/-- For a continuous density $f$ supported and positive on $(0, \infty)$, $0 \le c_p < \nu_p(\mu)$,
$h_p(c_p) = 0$, and $h_p(c) \le 0$ on $(0, c_p)$. -/
theorem densityDiff_crossingPoint_eq_zero {p : ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (hf_cont : Continuous f)
    (hf_out : ∀ x ≤ 0, f x = 0) (hf_pos : ∀ x > 0, 0 < f x) (hp : p ∈ pMeanDomain μ) :
    0 ≤ crossingPoint μ f p ∧ crossingPoint μ f p < pMean μ p ∧
      densityDiff μ f p (crossingPoint μ f p) = 0 ∧
      ∀ c ∈ Ioo 0 (crossingPoint μ f p), densityDiff μ f p c ≤ 0 := by
  obtain ⟨hν, hnn, hle, hle_on, hzo⟩ := cp_props hμ hf_cont.continuousOn hf_out hf_pos hp
  have hch : Continuous (densityDiff μ f p) := (hf_cont.comp (continuous_const.add
    continuous_id)).sub (hf_cont.comp (continuous_const.sub continuous_id))
  have hlt : crossingPoint μ f p < pMean μ p := lt_of_le_of_ne hle fun heq ↦ by
    have hνp : 0 < densityDiff μ f p (pMean μ p) := by
      rw [densityDiff_def, sub_self, hf_out 0 le_rfl, sub_zero]; exact hf_pos _ (by linarith)
    obtain ⟨c', ⟨hcg, hc'0⟩, hc'l⟩ := ((((hch.continuousAt.eventually (Ioi_mem_nhds hνp)).and
      (Ioi_mem_nhds hν)).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Iio (pMean μ p)))).exists
    exact not_lt.mpr (heq ▸ csInf_le ⟨0, fun _ hc ↦ hc.1.le⟩ ⟨hc'0, hcg⟩) hc'l
  exact ⟨hnn, hlt, (eq_or_lt_of_le hnn).elim (fun h0 ↦ h0 ▸ densityDiff_zero μ f p)
    fun h0 ↦ hzo h0 hlt, hle_on⟩

/-- If $0 < c_p$ and $f$ is differentiable on $(0, \infty)$, then $h_p'(c_p) \ge 0$. -/
theorem deriv_densityDiff_crossingPoint_nonneg {p : ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (hf_cont : Continuous f)
    (hf_out : ∀ x ≤ 0, f x = 0) (hf_pos : ∀ x > 0, 0 < f x) (hf_diff : DifferentiableOn ℝ f (Ioi 0))
    (hp : p ∈ pMeanDomain μ) (hcp_pos : 0 < crossingPoint μ f p) :
    HasDerivAt (densityDiff μ f p)
        (deriv f (pMean μ p + crossingPoint μ f p) +
          deriv f (pMean μ p - crossingPoint μ f p)) (crossingPoint μ f p) ∧
      0 ≤ deriv (densityDiff μ f p) (crossingPoint μ f p) := by
  obtain ⟨_, hlt, hz, hle⟩ := densityDiff_crossingPoint_eq_zero hμ hf_cont hf_out hf_pos hp
  obtain ⟨hd, hnn⟩ := deriv_dd_nn hf_diff hcp_pos hlt hz hle; exact ⟨hd, hd.deriv ▸ hnn⟩

/-! ### 2. Convexity, concavity, and strict monotonicity from inflection points -/

private lemma tail_mode_signs {a ν₀ θ : ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (ho : ∀ x ≤ 0, f x = 0)
    (hp : ∀ x > 0, 0 < f x) (hc2 : ContDiffOn ℝ 2 f (Ioi 0))
    (huni : MonotoneOn f (Ioc 0 ν₀) ∧ AntitoneOn f (Ici ν₀)) (ha : 0 ≤ a) (haν : a < ν₀)
    (hνθ : ν₀ < θ) (hd2 : deriv (deriv f) θ = 0)
    (hneg : ∃ x ∈ Ioo (θ - (θ - a)) (θ + (θ - a)) ∩ Ioi 0, deriv (deriv f) x < 0)
    (hnm : ∀ x ∈ Ioo a θ, deriv (deriv f) x ≠ 0) (hnt : ∀ x > θ, deriv (deriv f) x ≠ 0) :
    (∀ x ∈ Ioo a θ, deriv (deriv f) x < 0) ∧ (∀ x > θ, 0 < deriv (deriv f) x) ∧
      (∀ x ∈ Ioo a ν₀, 0 < deriv f x) ∧ (∀ x > ν₀, deriv f x < 0) ∧
      StrictAntiOn f (Ici ν₀) := by
  obtain ⟨hc, hd, hc1, hc2'⟩ := c2_props hc2; have hθ : 0 < θ := ha.trans_lt (haν.trans hνθ)
  have hint := TauCeti.Probability.integrable_of_eq_withDensity hμ
    (meas_Ioi ho hc).aemeasurable (ae_nn_Ioi ho hp)
  have hpd2 : ∀ x > θ, 0 < deriv (deriv f) x := by
    by_contra hn; push Not at hn; obtain ⟨x₀, hx₀, hl₀⟩ := hn
    have hanti := strictAntiOn_of_deriv_neg (convex_Ioi θ)
      (hc1.continuousOn.mono fun _ hy ↦ hθ.trans hy) fun y hy ↦ (sign_convex (convex_Ioi θ)
      (hc2'.mono fun _ hz ↦ hθ.trans hz) hnt hx₀).2 (lt_of_le_of_ne hl₀ (hnt x₀ hx₀)) y
      (by rwa [interior_Ioi] at hy)
    by_cases hex : ∃ x₁ > θ, deriv f x₁ < 0
    · obtain ⟨x₁, hx₁, hdf₁⟩ := hex; set X := x₁ + (f x₁ + 1) / (-deriv f x₁)
      have hX : x₁ < X := lt_add_of_pos_right _ (div_pos (by linarith [hp x₁ (hθ.trans hx₁)])
        (by linarith))
      obtain ⟨c, hc', hce⟩ := exists_deriv_eq_slope f hX (hc.mono fun _ hy ↦ hθ.trans
        (hx₁.trans_le hy.1)) (hd.mono fun _ hy ↦ hθ.trans (hx₁.trans hy.1))
      have hdfc := hanti hx₁ (hx₁.trans hc'.1) hc'.1; rw [hce, div_lt_iff₀ (sub_pos.mpr hX)] at hdfc
      have : deriv f x₁ * (X - x₁) = -(f x₁ + 1) := by dsimp [X]; field_simp [hdf₁.ne]; ring
      linarith [hp X (hθ.trans (hx₁.trans hX))]
    · push Not at hex; exact not_int_deriv_nn (by linarith : 0 < θ + 1) hp hc hd
        (fun y hy ↦ hex y (by linarith)) hint
  have htail : ∀ x > θ, 0 < deriv (deriv f) x ∧ deriv f x < 0 := fun x hx ↦
    ⟨hpd2 x hx, lt_of_not_ge fun hnn ↦ not_int_deriv_nn (hθ.trans hx) hp hc hd (fun y hy ↦
      hnn.trans ((strictMonoOn_of_deriv_pos (convex_Ici x) (hc1.continuousOn.mono fun _ hy ↦
        hθ.trans (hx.trans_le hy)) fun z hz ↦ hpd2 z (hx.trans (by rwa [interior_Ici] at hz)))
        (mem_Ici.mpr le_rfl) (mem_Ici.mpr hy.le) hy).le) hint⟩
  obtain ⟨x₀, hm, hnx⟩ := hneg
  have hx₀ : x₀ ∈ Ioo a θ := ⟨by linarith [hm.1.1], lt_of_not_ge fun hge ↦ (eq_or_lt_of_le hge).elim
    (fun h ↦ by linarith [h ▸ hnx, hd2]) fun h ↦ by linarith [(htail x₀ h).1]⟩
  have hmd2 := (sign_convex (convex_Ioo a θ) (hc2'.mono fun _ hy ↦ ha.trans_lt hy.1)
    hnm hx₀).2 hnx
  have hdν := IsLocalMax.deriv_eq_zero <| Filter.mem_of_superset (Ioi_mem_nhds (ha.trans_lt haν))
    fun _ hx ↦ (le_total _ ν₀).elim (fun h ↦ huni.1 ⟨hx, h⟩ ⟨ha.trans_lt haν, le_rfl⟩ h)
      fun h ↦ huni.2 le_rfl h h
  have hadf := strictAntiOn_of_deriv_neg (convex_Ioc a θ)
    (hc1.continuousOn.mono fun _ hy ↦ ha.trans_lt hy.1)
    fun y hy ↦ hmd2 y (by rwa [interior_Ioc] at hy)
  have hdfr : ∀ x > ν₀, deriv f x < 0 := fun x hx ↦ (le_or_gt x θ).elim
    (fun h ↦ by linarith [hadf ⟨haν, hνθ.le⟩ ⟨haν.trans hx, h⟩ hx]) fun h ↦ (htail x h).2
  exact ⟨hmd2, fun x hx ↦ (htail x hx).1,
    fun x hx ↦ by linarith [hadf ⟨hx.1, hx.2.le.trans hνθ.le⟩ ⟨haν, hνθ.le⟩ hx.2],
    hdfr, strictAntiOn_of_deriv_neg (convex_Ici ν₀)
      (hc.mono fun _ hx ↦ (ha.trans_lt haν).trans_le hx)
      fun x hx ↦ hdfr x (by rwa [interior_Ici] at hx)⟩

private lemma two_inf_signs {ν₀ θ₁ θ₂ : ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (ho : ∀ x ≤ 0, f x = 0)
    (hp : ∀ x > 0, 0 < f x) (hc2 : ContDiffOn ℝ 2 f (Ioi 0))
    (huni : MonotoneOn f (Ioc 0 ν₀) ∧ AntitoneOn f (Ici ν₀)) (hθ : 0 < θ₁ ∧ θ₁ < ν₀ ∧ ν₀ < θ₂)
    (hinf : HasExactInflectionPoints f {θ₁, θ₂}) :
    (∀ x ∈ Ioo 0 θ₁, 0 < deriv (deriv f) x) ∧ (∀ x ∈ Ioo θ₁ θ₂, deriv (deriv f) x < 0) ∧
      (∀ x > θ₂, 0 < deriv (deriv f) x) ∧ (∀ x ∈ Ioo 0 ν₀, 0 < deriv f x) ∧
      (∀ x > ν₀, deriv f x < 0) ∧ StrictAntiOn f (Ici ν₀) := by
  obtain ⟨_, hfd, hc1, hc2'⟩ := c2_props hc2; obtain ⟨hθ₁, hθ₁ν, hνθ₂⟩ := hθ
  have hout : ∀ x > 0, x ≠ θ₁ → x ≠ θ₂ → deriv (deriv f) x ≠ 0 :=
    fun x hx h1 h2 ↦ hinf.1 x ⟨hx, by simp [h1, h2]⟩
  obtain ⟨hmd2, hd2r, hdmf, hdfr, hanti⟩ := tail_mode_signs hμ ho hp hc2 huni hθ₁.le hθ₁ν hνθ₂
    (hinf.2 θ₂ (by simp)).2.1 ((hinf.2 θ₂ (by simp)).2.2 (θ₂ - θ₁) (by linarith)).2
    (fun x hx ↦ hout x (hθ₁.trans hx.1) hx.1.ne' hx.2.ne)
    fun x hx ↦ hout x (hθ₁.trans (by linarith)) (by linarith) (by linarith)
  have hld2 : ∀ x ∈ Ioo 0 θ₁, 0 < deriv (deriv f) x := by
    obtain ⟨⟨x₀, hm, hx₀p⟩, _⟩ :=
      (hinf.2 θ₁ (by simp)).2.2 (min θ₁ (θ₂ - θ₁)) (lt_min hθ₁ (by linarith))
    have hx₀ : x₀ ∈ Ioo 0 θ₁ := ⟨hm.2, lt_of_not_ge fun hge ↦ (eq_or_lt_of_le hge).elim
      (fun h ↦ by linarith [h ▸ hx₀p, (hinf.2 θ₁ (by simp)).2.1]) fun h ↦
        by linarith [hmd2 x₀ ⟨h, lt_of_lt_of_le hm.1.2 (by linarith [min_le_right θ₁ (θ₂ - θ₁)])⟩]⟩
    exact (sign_convex (convex_Ioo 0 θ₁) (hc2'.mono fun _ hy ↦ hy.1)
      (fun x hx ↦ hout x hx.1 hx.2.ne (by linarith [hx.2])) hx₀).1 hx₀p
  have hml := strictMonoOn_of_deriv_pos (convex_Ioc 0 θ₁)
    (hc1.continuousOn.mono fun _ hy ↦ hy.1) fun y hy ↦ hld2 y (by rwa [interior_Ioc] at hy)
  have hdf_nn : ∀ x ∈ Ioo 0 θ₁, 0 ≤ deriv f x := fun x hx ↦ le_of_not_gt fun hn ↦ by
    obtain ⟨y, ⟨hsl, hyl⟩, hxy⟩ := ((((hasDerivAt_iff_tendsto_slope.mp (hfd.differentiableAt
      (Ioi_mem_nhds hx.1)).hasDerivAt).eventually (Iio_mem_nhds hn)).filter_mono (nhdsWithin_mono x
      (s := Ioi x) fun _ hy ↦ ne_of_gt hy)).and (nhdsWithin_le_nhds (Iio_mem_nhds hx.2))).and
      (self_mem_nhdsWithin (s := Ioi x)) |>.exists
    have hxy' : x < y := hxy; rw [slope_def_field, div_neg_iff] at hsl
    have := huni.1 ⟨hx.1, hx.2.le.trans hθ₁ν.le⟩ ⟨hx.1.trans hxy', hyl.le.trans hθ₁ν.le⟩ hxy'.le
    rcases hsl with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
  refine ⟨hld2, hmd2, hd2r, fun x hx ↦ (le_or_gt x θ₁).elim (fun hle ↦ (hdf_nn (x / 2)
    ⟨half_pos hx.1, by linarith [hx.1]⟩).trans_lt (hml ⟨half_pos hx.1, by linarith [hx.1]⟩
    ⟨hx.1, hle⟩ (by linarith [hx.1]))) fun hgt ↦ hdmf x ⟨hgt, hx.2⟩, hdfr, hanti⟩

private lemma one_inf_signs {ν₀ θ : ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (ho : ∀ x ≤ 0, f x = 0)
    (hp : ∀ x > 0, 0 < f x) (hc2 : ContDiffOn ℝ 2 f (Ioi 0))
    (huni : MonotoneOn f (Ioc 0 ν₀) ∧ AntitoneOn f (Ici ν₀)) (hθ : 0 < ν₀ ∧ ν₀ < θ)
    (hinf : HasExactInflectionPoints f {θ}) :
    (∀ x ∈ Ioo 0 θ, deriv (deriv f) x < 0) ∧ (∀ x > θ, 0 < deriv (deriv f) x) ∧
      (∀ x ∈ Ioo 0 ν₀, 0 < deriv f x) ∧ (∀ x > ν₀, deriv f x < 0) ∧ StrictAntiOn f (Ici ν₀) :=
  tail_mode_signs hμ ho hp hc2 huni le_rfl hθ.1 hθ.2 (hinf.2 θ (by simp)).2.1
    (by simpa only [sub_zero] using ((hinf.2 θ (by simp)).2.2 θ (hθ.1.trans hθ.2)).2)
    (fun x hx ↦ hinf.1 x ⟨hx.1, by simp [hx.2.ne]⟩)
    fun x hx ↦ hinf.1 x ⟨hθ.1.trans (hθ.2.trans hx), by simp [hx.ne']⟩

private lemma unique_mode_of_strict {ν₀ : ℝ} (hν₀ : 0 < ν₀) (hm : StrictMonoOn f (Ioc 0 ν₀))
    (ha : StrictAntiOn f (Ici ν₀)) : IsUniqueMode f (Ioi 0) ν₀ :=
  isUniqueMode_iff.mpr ⟨hν₀, fun _ hx hne ↦ (lt_or_gt_of_ne hne).elim
    (fun hlt ↦ hm ⟨hx, hlt.le⟩ ⟨hν₀, le_rfl⟩ hlt) fun hgt ↦ ha le_rfl hgt.le hgt⟩

/-- Shape characterization for a unimodal $C^2(0, \infty)$ continuous density on $(0, \infty)$ with
mode $\nu_0$ and exact inflection points $0 < \theta_1 < \nu_0 < \theta_2$. -/
theorem unimodal_two_inflections_shape {ν₀ θ₁ θ₂ : ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (hf_cont : Continuous f)
    (hf_out : ∀ x ≤ 0, f x = 0) (hf_pos : ∀ x > 0, 0 < f x) (hf_c2 : ContDiffOn ℝ 2 f (Ioi 0))
    (huni : MonotoneOn f (Ioc 0 ν₀) ∧ AntitoneOn f (Ici ν₀)) (hθ : 0 < θ₁ ∧ θ₁ < ν₀ ∧ ν₀ < θ₂)
    (hinf : HasExactInflectionPoints f {θ₁, θ₂}) :
    StrictConvexOn ℝ (Icc 0 θ₁) f ∧ StrictConcaveOn ℝ (Icc θ₁ θ₂) f ∧
      StrictConvexOn ℝ (Ici θ₂) f ∧ StrictMonoOn f (Icc 0 ν₀) ∧
      StrictAntiOn f (Ici ν₀) ∧ IsUniqueMode f (Ioi 0) ν₀ := by
  obtain ⟨hd2l, hd2m, hd2r, hdfl, _, hanti⟩ := two_inf_signs hμ hf_out hf_pos hf_c2 huni hθ hinf
  have hmono := strictMonoOn_of_deriv_pos (convex_Icc 0 ν₀) hf_cont.continuousOn
    fun x hx ↦ hdfl x (by rwa [interior_Icc] at hx)
  exact ⟨strictConvexOn_of_deriv2_pos (convex_Icc 0 θ₁) hf_cont.continuousOn fun x hx ↦
      hd2l x (by rwa [interior_Icc] at hx),
    strictConcaveOn_of_deriv2_neg (convex_Icc θ₁ θ₂) hf_cont.continuousOn fun x hx ↦
      hd2m x (by rwa [interior_Icc] at hx),
    strictConvexOn_of_deriv2_pos (convex_Ici θ₂) hf_cont.continuousOn fun x hx ↦
      hd2r x (by rwa [interior_Ici] at hx),
    hmono, hanti, unique_mode_of_strict (hθ.1.trans hθ.2.1) (hmono.mono Ioc_subset_Icc_self) hanti⟩

/-- Shape characterization for a unimodal $C^2(0, \infty)$ density on $(0, \infty)$ with mode
$\nu_0 > 0$ and a single positive inflection point $\theta > \nu_0$ (without $f(0^+) = 0$). -/
theorem unimodal_one_inflection_shape {ν₀ θ : ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (hf_out : ∀ x ≤ 0, f x = 0)
    (hf_pos : ∀ x > 0, 0 < f x) (hf_c2 : ContDiffOn ℝ 2 f (Ioi 0))
    (huni : MonotoneOn f (Ioc 0 ν₀) ∧ AntitoneOn f (Ici ν₀)) (hθ : 0 < ν₀ ∧ ν₀ < θ)
    (hinf : HasExactInflectionPoints f {θ}) :
    StrictConcaveOn ℝ (Ioc 0 θ) f ∧ StrictConvexOn ℝ (Ici θ) f ∧
      StrictMonoOn f (Ioc 0 ν₀) ∧ StrictAntiOn f (Ici ν₀) ∧ IsUniqueMode f (Ioi 0) ν₀ := by
  obtain ⟨hd2l, hd2r, hdfl, _, hanti⟩ := one_inf_signs hμ hf_out hf_pos hf_c2 huni hθ hinf
  have hfc := hf_c2.continuousOn
  have hmono := strictMonoOn_of_deriv_pos (convex_Ioc 0 ν₀) (hfc.mono fun _ hx ↦ hx.1)
    fun x hx ↦ hdfl x (by rwa [interior_Ioc] at hx)
  exact ⟨strictConcaveOn_of_deriv2_neg (convex_Ioc 0 θ) (hfc.mono fun _ hx ↦ hx.1) fun x hx ↦
      hd2l x (by rwa [interior_Ioc] at hx),
    strictConvexOn_of_deriv2_pos (convex_Ici θ) (hfc.mono fun _ hx ↦
      (hθ.1.trans hθ.2).trans_le hx) fun x hx ↦ hd2r x (by rwa [interior_Ici] at hx),
    hmono, hanti, unique_mode_of_strict hθ.1 hmono hanti⟩

/-! ### 3. Strict positivity of $h_p'(c_p)$, $C^1$ regularity of $c_p$, and derivative bounds -/

private lemma cp_sub_mode {ν₀ p : ℝ} (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x))
    (hfc : ContinuousOn f (Ioi 0)) (ho : ∀ x ≤ 0, f x = 0) (hp : ∀ x > 0, 0 < f x)
    (hanti : StrictAntiOn f (Ici ν₀)) (hpd : p ∈ pMeanDomain μ) (hν : ν₀ < pMean μ p) :
    (∀ c ∈ Ioc 0 (pMean μ p - ν₀), densityDiff μ f p c < 0) ∧
      pMean μ p - ν₀ ≤ crossingPoint μ f p ∧
      (crossingPoint μ f p < pMean μ p → pMean μ p - ν₀ < crossingPoint μ f p) := by
  obtain ⟨hν0, _, _, _, hzo⟩ := cp_props hμ hfc ho hp hpd
  have hneg : ∀ c ∈ Ioc 0 (pMean μ p - ν₀), densityDiff μ f p c < 0 := fun c hc ↦
    sub_neg.mpr (hanti (mem_Ici.mpr (by linarith [hc.2])) (mem_Ici.mpr (by linarith [hc.1, hν]))
      (by linarith [hc.1]))
  have hge : pMean μ p - ν₀ ≤ crossingPoint μ f p := le_csInf ⟨pMean μ p, hν0, by
      rw [densityDiff_def, sub_self, ho 0 le_rfl, sub_zero]; exact hp _ (by linarith)⟩
    fun c hc ↦ le_of_not_gt fun hlt ↦ by linarith [hc.2, hneg c ⟨hc.1, hlt.le⟩]
  exact ⟨hneg, hge, fun hlt ↦ lt_of_le_of_ne hge fun heq ↦ by
    linarith [heq ▸ hzo (by linarith) hlt, hneg (pMean μ p - ν₀) ⟨sub_pos.mpr hν, le_rfl⟩]⟩

/-- General form of $h_p'(c_p) > 0$ under $\theta_1 \le \nu_p - c_p$ or a common bound $B > 0$. -/
theorem deriv_densityDiff_crossingPoint_pos_of_bound {ν₀ θ₁ θ₂ p : ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (hf_cont : Continuous f)
    (hf_out : ∀ x ≤ 0, f x = 0) (hf_pos : ∀ x > 0, 0 < f x) (hf_c2 : ContDiffOn ℝ 2 f (Ioi 0))
    (huni : MonotoneOn f (Ioc 0 ν₀) ∧ AntitoneOn f (Ici ν₀)) (hθ : 0 < θ₁ ∧ θ₁ < ν₀ ∧ ν₀ < θ₂)
    (hinf : HasExactInflectionPoints f {θ₁, θ₂}) (hp : p ∈ pMeanDomain μ) (hν : ν₀ < pMean μ p)
    (hθ₂_lt : θ₂ < pMean μ p + crossingPoint μ f p)
    (hB : θ₁ ≤ pMean μ p - crossingPoint μ f p ∨ ∃ B > 0,
      f (pMean μ p - crossingPoint μ f p) < B * deriv f (pMean μ p - crossingPoint μ f p) ∧
      -f (pMean μ p + crossingPoint μ f p) ≤ B * deriv f (pMean μ p + crossingPoint μ f p)) :
    0 < pMean μ p - crossingPoint μ f p ∧ pMean μ p - crossingPoint μ f p < ν₀ ∧
      0 < deriv (densityDiff μ f p) (crossingPoint μ f p) := by
  obtain ⟨_, hdm, hdr, _, _, hanti⟩ := two_inf_signs hμ hf_out hf_pos hf_c2 huni hθ hinf
  obtain ⟨_, hlt, hz, hle⟩ := densityDiff_crossingPoint_eq_zero hμ hf_cont hf_out hf_pos hp
  obtain ⟨_, _, hgof⟩ := cp_sub_mode hμ hf_cont.continuousOn hf_out hf_pos hanti hp hν
  have hcp0 : 0 < crossingPoint μ f p := by linarith [hgof hlt]
  have hsl : pMean μ p - crossingPoint μ f p < ν₀ := by linarith [hgof hlt]
  obtain ⟨hdc, _⟩ := deriv_densityDiff_crossingPoint_nonneg hμ hf_cont hf_out hf_pos
    (hf_c2.differentiableOn (by norm_num)) hp hcp0
  exact ⟨sub_pos.mpr hlt, hsl, hdc.deriv.symm ▸
    deriv_dd_pos_zero hf_c2 hθ hinf hdm hdr hcp0 hlt hsl hθ₂_lt hz hle hB⟩

/-- Location bounds and $h_p'(c_p) > 0$ when $(\nu_0 + \theta_2) / 2 < \nu_p(\mu)$. -/
theorem deriv_densityDiff_crossingPoint_pos {ν₀ θ₁ θ₂ p : ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (hf_cont : Continuous f)
    (hf_out : ∀ x ≤ 0, f x = 0) (hf_pos : ∀ x > 0, 0 < f x) (hf_c2 : ContDiffOn ℝ 2 f (Ioi 0))
    (huni : MonotoneOn f (Ioc 0 ν₀) ∧ AntitoneOn f (Ici ν₀)) (hθ : 0 < θ₁ ∧ θ₁ < ν₀ ∧ ν₀ < θ₂)
    (hinf : HasExactInflectionPoints f {θ₁, θ₂}) (hcond1 : ∀ x ∈ Ioo 0 θ₁, 1 / ν₀ < deriv f x / f x)
    (hcond2 : ∀ x > θ₂, -1 / ν₀ < deriv f x / f x) (hp : p ∈ pMeanDomain μ)
    (hp_gt : (ν₀ + θ₂) / 2 < pMean μ p) :
    θ₂ < pMean μ p + crossingPoint μ f p ∧ 0 < pMean μ p - crossingPoint μ f p ∧
      pMean μ p - crossingPoint μ f p < ν₀ ∧
      (∀ c ∈ Ioo 0 (crossingPoint μ f p), densityDiff μ f p c < 0) ∧
      0 < deriv (densityDiff μ f p) (crossingPoint μ f p) := by
  have hν₀ : 0 < ν₀ := hθ.1.trans hθ.2.1; have hν : ν₀ < pMean μ p := by linarith [hθ.2.2]
  obtain ⟨_, hdm, hdr, _, _, hanti⟩ := two_inf_signs hμ hf_out hf_pos hf_c2 huni hθ hinf
  obtain ⟨_, hlt, _, hle⟩ := densityDiff_crossingPoint_eq_zero hμ hf_cont hf_out hf_pos hp
  obtain ⟨hns, _, hgof⟩ := cp_sub_mode hμ hf_cont.continuousOn hf_out hf_pos hanti hp hν
  have hθ₂ : θ₂ < pMean μ p + crossingPoint μ f p := by linarith [hgof hlt]
  obtain ⟨hsp, hsl, hdp⟩ := deriv_densityDiff_crossingPoint_pos_of_bound hμ hf_cont hf_out hf_pos
    hf_c2 huni hθ hinf hp hν hθ₂ (bound_disj_ld hf_pos hν₀ (sub_pos.mpr hlt) (by linarith)
      (fun h ↦ hcond1 _ ⟨sub_pos.mpr hlt, h⟩) (hcond2 _ hθ₂).le)
  refine ⟨hθ₂, hsp, hsl, fun c hc ↦ (le_or_gt c (pMean μ p - ν₀)).elim
    (fun hlec ↦ hns c ⟨hc.1, hlec⟩) fun hgtc ↦ lt_of_le_of_ne (hle c hc) fun hz ↦ ?_, hdp⟩
  have hcl := hc.2.trans hlt; have hcθ : θ₂ < pMean μ p + c := by linarith
  have hmc : IsLocalMax (densityDiff μ f p) c :=
    Filter.mem_of_superset (Ioo_mem_nhds hc.1 hc.2) fun y hy ↦ hz ▸ hle y hy
  have hdz := (hd_diff (hf_c2.differentiableOn (by norm_num))
    (by linarith) (sub_pos.mpr hcl)).deriv ▸ hmc.deriv_eq_zero
  linarith [deriv_dd_pos_zero hf_c2 hθ hinf hdm hdr hc.1 hcl (by linarith) hcθ hz
    (fun y hy ↦ hle y ⟨hy.1, hy.2.trans hc.2⟩) (bound_disj_ld hf_pos hν₀ (sub_pos.mpr hcl)
      (by linarith) (fun h ↦ hcond1 _ ⟨sub_pos.mpr hcl, h⟩) (hcond2 _ hcθ).le)]

private def cpDeriv (μ : Measure ℝ) (f : ℝ → ℝ) (p : ℝ) : ℝ :=
  deriv (pMean μ) p *
    ((deriv f (pMean μ p - crossingPoint μ f p) - deriv f (pMean μ p + crossingPoint μ f p)) /
      (deriv f (pMean μ p - crossingPoint μ f p) + deriv f (pMean μ p + crossingPoint μ f p)))

private lemma hd_cp_gt {ν₀ θ₁ θ₂ p₀ ε : ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (hfc : Continuous f)
    (ho : ∀ x ≤ 0, f x = 0) (hp : ∀ x > 0, 0 < f x) (hc2 : ContDiffOn ℝ 2 f (Ioi 0))
    (huni : MonotoneOn f (Ioc 0 ν₀) ∧ AntitoneOn f (Ici ν₀)) (hθ : 0 < θ₁ ∧ θ₁ < ν₀ ∧ ν₀ < θ₂)
    (hinf : HasExactInflectionPoints f {θ₁, θ₂}) (h1 : ∀ x ∈ Ioo 0 θ₁, 1 / ν₀ < deriv f x / f x)
    (h2 : ∀ x > θ₂, -1 / ν₀ < deriv f x / f x) (hp₀1 : 1 < p₀) (hε : 0 < ε)
    (hp₀ε : p₀ + ε ∈ pMeanDomain μ) (hpgt : (ν₀ + θ₂) / 2 < pMean μ p₀) :
    HasDerivAt (crossingPoint μ f) (cpDeriv μ f p₀) p₀ ∧
      0 < deriv f (pMean μ p₀ - crossingPoint μ f p₀) +
        deriv f (pMean μ p₀ + crossingPoint μ f p₀) := by
  have hp₀ := mem_pMeanDomain_of_le hp₀1.le (by linarith) hp₀ε
  obtain ⟨_, _, _, _, _, hanti⟩ := two_inf_signs hμ ho hp hc2 huni hθ hinf
  have hfd := hc2.differentiableOn (by norm_num)
  obtain ⟨_, _, _, hneg, hdp⟩ :=
    deriv_densityDiff_crossingPoint_pos hμ hfc ho hp hc2 huni hθ hinf h1 h2 hp₀ hpgt
  obtain ⟨_, hcpl, hz, _⟩ := densityDiff_crossingPoint_eq_zero hμ hfc ho hp hp₀
  obtain ⟨_, _, hgof⟩ := cp_sub_mode hμ hfc.continuousOn ho hp hanti hp₀ (by linarith [hθ.2.2])
  set a₀ := pMean μ p₀; set c₀ := crossingPoint μ f p₀
  obtain ⟨hdc₀, _⟩ := deriv_densityDiff_crossingPoint_nonneg hμ hfc ho hp hfd hp₀
    (by linarith [hgof hcpl])
  have hcp := continuousAt_pMean hp₀1 hε hp₀ε
  have hcc : ContinuousAt (crossingPoint μ f) p₀ := by
    rw [ContinuousAt, Metric.tendsto_nhds]; intro η hη
    obtain ⟨c_hi, ⟨hsl, hchil⟩, hchig⟩ := ((((hasDerivAt_iff_tendsto_slope.mp hdc₀).mono_left
      (nhdsWithin_mono c₀ (s := Ioi c₀) fun _ hc ↦ ne_of_gt hc)).eventually
      (Ioi_mem_nhds (hdc₀.deriv ▸ hdp))).and (nhdsWithin_le_nhds (Iio_mem_nhds (by linarith :
      c₀ < c₀ + η))) |>.and (self_mem_nhdsWithin (s := Ioi c₀))).exists
    have hchig' : c₀ < c_hi := hchig
    rw [slope_def_field, hz, sub_zero, div_pos_iff_of_pos_right (sub_pos.mpr hchig')] at hsl
    set r₀ := (a₀ - ν₀) / 2; set c_lo := max (c₀ - η / 2) r₀
    have hr₀ : 0 < r₀ := by dsimp [r₀]; linarith [hθ.2.2]
    have hclol : c_lo < c₀ := max_lt (by linarith) (by dsimp [r₀]; linarith [hgof hcpl])
    have hop : IsOpen {z : ℝ × ℝ | f (z.1 + z.2) - f (z.1 - z.2) < 0} :=
      isOpen_lt ((hfc.comp (continuous_fst.add continuous_snd)).sub
        (hfc.comp (continuous_fst.sub continuous_snd))) continuous_const
    obtain ⟨u, _, huo, _, ha₀u, hIv, huv⟩ := generalized_tube_lemma (s := {a₀}) isCompact_singleton
      (t := Icc r₀ c_lo) isCompact_Icc hop fun ⟨a, c⟩ ⟨ha, hc⟩ ↦ by
        have ha_eq : a = a₀ := mem_singleton_iff.mp ha
        change f (a + c) - f (a - c) < 0; rw [ha_eq]
        exact hneg c ⟨hr₀.trans_le hc.1, hc.2.trans_lt hclol⟩
    have hchi : ContinuousAt (fun q ↦ densityDiff μ f q c_hi) p₀ :=
      (hfc.continuousAt.comp (hcp.fun_add continuousAt_const)).sub
        (hfc.continuousAt.comp (hcp.fun_sub continuousAt_const))
    filter_upwards [hcp.eventually (huo.mem_nhds (ha₀u rfl)), hcp.eventually (Ioi_mem_nhds
      (by dsimp [r₀]; linarith [hθ.2.2] : ν₀ + r₀ < a₀)), hchi.eventually (Ioi_mem_nhds hsl),
      Ioo_mem_nhds hp₀1 (by linarith : p₀ < p₀ + ε)] with q hqu hqr hqhi hqdm
    have hqd := mem_pMeanDomain_of_le hqdm.1.le hqdm.2.le hp₀ε
    have hcm : c_hi ∈ {c : ℝ | 0 < c ∧ 0 < densityDiff μ f q c} :=
      ⟨by linarith [hgof hcpl, hchig'], hqhi⟩
    have hcplq : crossingPoint μ f q ≤ c_hi := csInf_le ⟨0, fun _ hc ↦ hc.1.le⟩ hcm
    obtain ⟨hnq, _, _⟩ :=
      cp_sub_mode hμ hfc.continuousOn ho hp hanti hqd (by linarith [mem_Ioi.mp hqr])
    have hcpgq : c_lo ≤ crossingPoint μ f q := le_csInf ⟨c_hi, hcm⟩ fun c hc ↦
      le_of_not_gt fun hlt ↦ (lt_or_ge c r₀).elim
        (fun _ ↦ by linarith [hc.2, hnq c ⟨hc.1, by linarith [mem_Ioi.mp hqr]⟩]) fun h ↦ by
        have hm := @huv (pMean μ q, c) ⟨hqu, hIv ⟨h, hlt.le⟩⟩
        change f (pMean μ q + c) - f (pMean μ q - c) < 0 at hm
        linarith [hc.2, densityDiff_def μ f q c]
    rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [le_max_left (c₀ - η / 2) r₀], by linarith⟩
  set den := deriv f (a₀ - c₀) + deriv f (a₀ + c₀)
  have hden : 0 < den := by dsimp [den]; linarith [hdc₀.deriv ▸ hdp]
  set R : ℝ → ℝ := fun q ↦ dslope f (a₀ + c₀) (pMean μ q + crossingPoint μ f q)
  set L : ℝ → ℝ := fun q ↦ dslope f (a₀ - c₀) (pMean μ q - crossingPoint μ f q)
  have hcR : ContinuousAt R p₀ := ContinuousAt.comp (g := dslope f (a₀ + c₀))
    (f := fun q ↦ pMean μ q + crossingPoint μ f q) (continuousAt_dslope_same.mpr
      (hfd.differentiableAt (Ioi_mem_nhds (by linarith [sub_pos.mpr hcpl])))) (hcp.fun_add hcc)
  have hcL : ContinuousAt L p₀ := ContinuousAt.comp (g := dslope f (a₀ - c₀))
    (f := fun q ↦ pMean μ q - crossingPoint μ f q) (continuousAt_dslope_same.mpr
      (hfd.differentiableAt (Ioi_mem_nhds (sub_pos.mpr hcpl)))) (hcp.fun_sub hcc)
  have hRL₀ : L p₀ + R p₀ = den := by simp [L, R, a₀, c₀, dslope_same, den]
  have hdp' := (hasStrictDerivAt_pMean hp₀1 hε hp₀ε
    (hasLocalBoundedDensity_of_continuousAt hμ hfc.continuousAt)).2.2.hasDerivAt
  refine ⟨hasDerivAt_iff_tendsto_slope.mpr ?_, hden⟩
  have hev : slope (crossingPoint μ f) p₀ =ᶠ[𝓝[≠] p₀]
      fun q ↦ ((L q - R q) / (L q + R q)) * slope (pMean μ) p₀ q := by
    filter_upwards [nhdsWithin_le_nhds ((hcL.fun_add hcR).eventually (Ioi_mem_nhds (hRL₀ ▸ hden))),
      nhdsWithin_le_nhds (Ioo_mem_nhds hp₀1 (by linarith : p₀ < p₀ + ε)),
      self_mem_nhdsWithin] with q hsp hq hne
    have hq0 := (densityDiff_crossingPoint_eq_zero hμ hfc ho hp
      (mem_pMeanDomain_of_le hq.1.le hq.2.le hp₀ε)).2.2.1
    have hRe := sub_smul_dslope f (a₀ + c₀) (pMean μ q + crossingPoint μ f q)
    have hLe := sub_smul_dslope f (a₀ - c₀) (pMean μ q - crossingPoint μ f q)
    simp only [smul_eq_mul] at hRe hLe
    have hlin : (L q + R q) * (crossingPoint μ f q - c₀) = (L q - R q) * (pMean μ q - a₀) := by
      dsimp only [R, L]; linarith [sub_eq_zero.mp hq0, sub_eq_zero.mp hz, hRe, hLe]
    have hnq := sub_ne_zero.mpr (mem_compl_singleton_iff.mp hne)
    simp only [slope_def_field]; rw [div_mul_div_comm,
      div_eq_div_iff hnq (mul_ne_zero (mem_Ioi.mp hsp).ne' hnq)]
    linear_combination (q - p₀) * hlin
  have hlim := (((hcL.fun_sub hcR).div (hcL.fun_add hcR) (hRL₀ ▸ hden.ne')).mono_left
    nhdsWithin_le_nhds |>.mul (hasDerivAt_iff_tendsto_slope.mp hdp')).congr' hev.symm
  have hval :
      ((fun i ↦ L i - R i) / fun i ↦ L i + R i) p₀ * deriv (pMean μ) p₀ = cpDeriv μ f p₀ := by
    simp only [Pi.div_apply, cpDeriv, L, R, a₀, c₀, dslope_same, mul_comm]
  rw [hdp'.deriv.symm] at hlim; exact hval ▸ hlim

/-- Continuous differentiability (`ContDiffOn ℝ 1`) of $p \mapsto c_p$ on any open subset
$U \subseteq (1, \infty)$ inside $\mathrm{int}(\mathcal{D}_\mu)$ where
$(\nu_0 + \theta_2) / 2 < \nu_p(\mu)$. -/
theorem contDiffOn_crossingPoint {ν₀ θ₁ θ₂ : ℝ} {U : Set ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (hf_cont : Continuous f)
    (hf_out : ∀ x ≤ 0, f x = 0) (hf_pos : ∀ x > 0, 0 < f x) (hf_c2 : ContDiffOn ℝ 2 f (Ioi 0))
    (huni : MonotoneOn f (Ioc 0 ν₀) ∧ AntitoneOn f (Ici ν₀)) (hθ : 0 < θ₁ ∧ θ₁ < ν₀ ∧ ν₀ < θ₂)
    (hinf : HasExactInflectionPoints f {θ₁, θ₂}) (hcond1 : ∀ x ∈ Ioo 0 θ₁, 1 / ν₀ < deriv f x / f x)
    (hcond2 : ∀ x > θ₂, -1 / ν₀ < deriv f x / f x) (hU : IsOpen U) (hU1 : U ⊆ Ioi 1)
    (hU_dom : ∀ p ∈ U, ∃ ε > 0, p + ε ∈ pMeanDomain μ)
    (hU_gt : ∀ p ∈ U, (ν₀ + θ₂) / 2 < pMean μ p) : ContDiffOn ℝ 1 (crossingPoint μ f) U := by
  obtain ⟨_, _, hc1d, _⟩ := c2_props hf_c2
  have hcd := (contDiffOn_pMean hU hU1 hU_dom fun _ _ ↦
    hasLocalBoundedDensity_of_continuousAt hμ hf_cont.continuousAt).continuousOn_deriv_of_isOpen
    hU le_rfl
  have hdU := fun p (hpU : p ∈ U) ↦ let ⟨ε, hε, hpε⟩ := hU_dom p hpU
    hd_cp_gt hμ hf_cont hf_out hf_pos hf_c2 huni hθ hinf hcond1 hcond2 (hU1 hpU) hε hpε
      (hU_gt p hpU)
  rw [contDiffOn_one_iff_derivWithin hU.uniqueDiffOn]
  refine ⟨fun p hpU ↦ (hdU p hpU).1.differentiableAt.differentiableWithinAt, fun p hpU ↦ ?_⟩
  obtain ⟨ε, hε, hpε⟩ := hU_dom p hpU
  obtain ⟨hθ₂, hsp, _, _, _⟩ := deriv_densityDiff_crossingPoint_pos hμ hf_cont hf_out hf_pos hf_c2
    huni hθ hinf hcond1 hcond2 (mem_pMeanDomain_of_le (hU1 hpU).le (by linarith) hpε) (hU_gt p hpU)
  have hcc := (hdU p hpU).1.continuousAt; have hcp := continuousAt_pMean (hU1 hpU) hε hpε
  have hdL : ContinuousAt (fun q ↦ deriv f (pMean μ q - crossingPoint μ f q)) p :=
    ContinuousAt.comp (g := deriv f) (f := fun q ↦ pMean μ q - crossingPoint μ f q)
      (hc1d.continuousOn.continuousAt (Ioi_mem_nhds hsp)) (hcp.fun_sub hcc)
  have hdR : ContinuousAt (fun q ↦ deriv f (pMean μ q + crossingPoint μ f q)) p :=
    ContinuousAt.comp (g := deriv f) (f := fun q ↦ pMean μ q + crossingPoint μ f q)
      (hc1d.continuousOn.continuousAt (Ioi_mem_nhds (by linarith [hθ₂, hθ.1, hθ.2.1, hθ.2.2])))
      (hcp.fun_add hcc)
  have heq : derivWithin (crossingPoint μ f) U =ᶠ[𝓝 p] cpDeriv μ f := by
    filter_upwards [hU.mem_nhds hpU] with q hqU
    rw [derivWithin_of_isOpen hU hqU, (hdU q hqU).1.deriv]
  exact (((hcd.continuousAt (hU.mem_nhds hpU)).mul
    ((hdL.fun_sub hdR).div (hdL.fun_add hdR) (hdU p hpU).2.ne')).congr heq.symm).continuousWithinAt

/-- Explicit derivative formula for $p \mapsto c_p$ when $(\nu_0 + \theta_2) / 2 < \nu_p(\mu)$. -/
theorem deriv_crossingPoint_eq {ν₀ θ₁ θ₂ p ε : ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (hf_cont : Continuous f)
    (hf_out : ∀ x ≤ 0, f x = 0) (hf_pos : ∀ x > 0, 0 < f x) (hf_c2 : ContDiffOn ℝ 2 f (Ioi 0))
    (huni : MonotoneOn f (Ioc 0 ν₀) ∧ AntitoneOn f (Ici ν₀)) (hθ : 0 < θ₁ ∧ θ₁ < ν₀ ∧ ν₀ < θ₂)
    (hinf : HasExactInflectionPoints f {θ₁, θ₂}) (hcond1 : ∀ x ∈ Ioo 0 θ₁, 1 / ν₀ < deriv f x / f x)
    (hcond2 : ∀ x > θ₂, -1 / ν₀ < deriv f x / f x) (hp1 : 1 < p) (hε : 0 < ε)
    (hpε : p + ε ∈ pMeanDomain μ) (hp_gt : (ν₀ + θ₂) / 2 < pMean μ p) :
    deriv (crossingPoint μ f) p = deriv (pMean μ) p *
      ((deriv f (pMean μ p - crossingPoint μ f p) - deriv f (pMean μ p + crossingPoint μ f p)) /
        (deriv f (pMean μ p - crossingPoint μ f p) + deriv f (pMean μ p + crossingPoint μ f p))) :=
  (hd_cp_gt hμ hf_cont hf_out hf_pos hf_c2 huni hθ hinf hcond1 hcond2 hp1 hε hpε hp_gt).1.deriv

/-- Same-sign and strict magnitude comparison between $\frac{dc_p}{dp}$ and $\frac{d\nu_p}{dp}$. -/
theorem deriv_crossingPoint_same_sign_and_abs_gt {ν₀ θ₁ θ₂ p ε : ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (hf_cont : Continuous f)
    (hf_out : ∀ x ≤ 0, f x = 0) (hf_pos : ∀ x > 0, 0 < f x) (hf_c2 : ContDiffOn ℝ 2 f (Ioi 0))
    (huni : MonotoneOn f (Ioc 0 ν₀) ∧ AntitoneOn f (Ici ν₀)) (hθ : 0 < θ₁ ∧ θ₁ < ν₀ ∧ ν₀ < θ₂)
    (hinf : HasExactInflectionPoints f {θ₁, θ₂}) (hcond1 : ∀ x ∈ Ioo 0 θ₁, 1 / ν₀ < deriv f x / f x)
    (hcond2 : ∀ x > θ₂, -1 / ν₀ < deriv f x / f x) (hp1 : 1 < p) (hε : 0 < ε)
    (hpε : p + ε ∈ pMeanDomain μ) (hp_gt : (ν₀ + θ₂) / 2 < pMean μ p) :
    (0 < deriv (pMean μ) p ↔ 0 < deriv (crossingPoint μ f) p) ∧
      (deriv (pMean μ) p < 0 ↔ deriv (crossingPoint μ f) p < 0) ∧
      (deriv (pMean μ) p ≠ 0 → |deriv (pMean μ) p| < |deriv (crossingPoint μ f) p|) := by
  obtain ⟨_, _, _, hdfl, hdfr, _⟩ := two_inf_signs hμ hf_out hf_pos hf_c2 huni hθ hinf
  obtain ⟨hθ₂, hsp, hsl, _, _⟩ := deriv_densityDiff_crossingPoint_pos hμ hf_cont hf_out hf_pos hf_c2
    huni hθ hinf hcond1 hcond2 (mem_pMeanDomain_of_le hp1.le (by linarith) hpε) hp_gt
  obtain ⟨hd, hdp⟩ :=
    hd_cp_gt hμ hf_cont hf_out hf_pos hf_c2 huni hθ hinf hcond1 hcond2 hp1 hε hpε hp_gt
  set A := deriv f (pMean μ p - crossingPoint μ f p)
  set B := deriv f (pMean μ p + crossingPoint μ f p)
  have hr1 : 1 < (A - B) / (A + B) :=
    (lt_div_iff₀ hdp).mpr (by linarith [hdfl _ ⟨hsp, hsl⟩, hdfr _ (hθ.2.2.trans hθ₂)])
  have hrp := zero_lt_one.trans hr1; rw [hd.deriv, cpDeriv]
  refine ⟨⟨fun h ↦ mul_pos h hrp, fun h ↦ pos_of_mul_pos_left h hrp.le⟩,
    ⟨fun h ↦ mul_neg_of_neg_of_pos h hrp, fun h ↦ neg_of_mul_neg_left h hrp.le⟩, fun hne ↦ ?_⟩
  rw [abs_mul, abs_of_pos hrp]; exact lt_mul_of_one_lt_right (abs_pos.mpr hne) hr1

/-! ### 4. Pointwise positivity of $\frac{d\nu_p}{dp}$ under the slope condition -/

private lemma right_slope_ge {ν₀ θ₁ θ₂ p : ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (hfc : Continuous f)
    (ho : ∀ x ≤ 0, f x = 0) (hp : ∀ x > 0, 0 < f x) (hc2 : ContDiffOn ℝ 2 f (Ioi 0))
    (huni : MonotoneOn f (Ioc 0 ν₀) ∧ AntitoneOn f (Ici ν₀)) (hθ : 0 < θ₁ ∧ θ₁ < ν₀ ∧ ν₀ < θ₂)
    (hinf : HasExactInflectionPoints f {θ₁, θ₂}) (hpd : p ∈ pMeanDomain μ) (hν : ν₀ < pMean μ p)
    (hθ₂ : θ₂ < pMean μ p + crossingPoint μ f p)
    (hdp : 0 < deriv (densityDiff μ f p) (crossingPoint μ f p))
    (hsg : -1 ≤ (pMean μ p - crossingPoint μ f p) *
      (deriv f (pMean μ p + crossingPoint μ f p) / f (pMean μ p + crossingPoint μ f p))) :
    ∀ c > crossingPoint μ f p, f (pMean μ p - c) < f (pMean μ p + c) := by
  obtain ⟨hd2l, hd2m, hd2r, _, _, hanti⟩ := two_inf_signs hμ ho hp hc2 huni hθ hinf
  obtain ⟨_, hfd, hc1, _⟩ := c2_props hc2
  obtain ⟨_, hlt, hz, _⟩ := densityDiff_crossingPoint_eq_zero hμ hfc ho hp hpd
  obtain ⟨_, _, hgof⟩ := cp_sub_mode hμ hfc.continuousOn ho hp hanti hpd hν
  set ν := pMean μ p; set cp := crossingPoint μ f p; set x₀ := ν - cp; set y₀ := ν + cp
  have hcp0 : 0 < cp := by linarith [hgof hlt]
  have hx₀0 : 0 < x₀ := sub_pos.mpr hlt; have hx₀l : x₀ < ν₀ := by dsimp [x₀]; linarith [hgof hlt]
  have hy₀0 : 0 < y₀ := by linarith [hθ.1, hθ.2.1, hθ.2.2]
  have hfeq : f y₀ = f x₀ := sub_eq_zero.mp hz
  obtain ⟨hdc, _⟩ := deriv_densityDiff_crossingPoint_nonneg hμ hfc ho hp hfd hpd hcp0
  have hsum : 0 < deriv f y₀ + deriv f x₀ := hdc.deriv ▸ hdp
  have hsdf : -(f x₀ / x₀) ≤ deriv f y₀ := by
    have h1 := mul_le_mul_of_nonneg_right hsg (hp y₀ hy₀0).le
    rw [mul_assoc, div_mul_cancel₀ _ (hp y₀ hy₀0).ne', neg_one_mul, hfeq] at h1
    rw [← neg_div, div_le_iff₀ hx₀0]; linarith
  have hmr := strictMonoOn_of_deriv_pos (convex_Ici y₀) (hc1.continuousOn.mono fun _ hy ↦
    hy₀0.trans_le hy) fun z hz ↦ hd2r z (hθ₂.trans (by rwa [interior_Ici] at hz))
  have hml := strictMonoOn_of_deriv_pos (convex_Ioo 0 θ₁) (hc1.continuousOn.mono fun _ hy ↦ hy.1)
    fun z hz ↦ hd2l z (by rwa [interior_Ioo] at hz)
  refine single_crossing_cc hfc.continuousOn hfd ho hp hcp0.le hlt hfeq hmr fun u hu ↦ ?_
  have hseq : f x₀ - (f x₀ / x₀) * (x₀ - u) = (f x₀ / x₀) * u := by field_simp [hx₀0.ne']; ring
  rcases le_or_gt x₀ θ₁ with hle | hθ₁
  · exact ⟨f x₀ / x₀, hsdf, (secant_lt_zero hfc hfd (ho 0 le_rfl) (hml.mono fun _ hz ↦
      ⟨hz.1, hz.2.trans_le hle⟩) hu).le.trans_eq hseq.symm⟩
  · have hconc : ∀ w, θ₁ ≤ w → w < x₀ → f w < f x₀ - deriv f x₀ * (x₀ - w) := fun w hw hwx ↦
      conc_tangent_lt hθ.1.le hw (hθ.1.trans_le hw) hwx hfc.continuousOn hfd hc1
        fun z hz ↦ hd2m z ⟨hz.1, hz.2.trans (hx₀l.trans hθ.2.2)⟩
    rcases le_or_gt (f x₀ / x₀) (deriv f x₀) with hsle | hsgt
    · refine ⟨f x₀ / x₀, hsdf, le_of_lt <| hseq ▸ ?_⟩
      have hcs : ∀ w, θ₁ ≤ w → w < x₀ → f w < (f x₀ / x₀) * w := fun w hw hwx ↦ by
        have := mul_le_mul_of_nonneg_right hsle (sub_pos.mpr hwx).le
        have : f x₀ - (f x₀ / x₀) * (x₀ - w) = (f x₀ / x₀) * w := by field_simp [hx₀0.ne']; ring
        linarith [hconc w hw hwx]
      exact (le_or_gt θ₁ u).elim (fun h ↦ hcs u h hu.2) fun h ↦
        (secant_lt_zero hfc hfd (ho 0 le_rfl) hml ⟨hu.1, h⟩).trans
          (mul_lt_mul_of_pos_right ((div_lt_iff₀ hθ.1).mpr (hcs θ₁ le_rfl hθ₁)) hu.1)
    · refine ⟨deriv f x₀, by linarith, ?_⟩
      rcases le_or_gt θ₁ u with huge | hult
      · exact (hconc u huge hu.2).le
      · have hsec := secant_lt_zero hfc hfd (ho 0 le_rfl) hml ⟨hu.1, hult⟩
        have h0p : 0 < f x₀ - deriv f x₀ * x₀ := by have := (lt_div_iff₀ hx₀0).mp hsgt; linarith
        have hid : (u / θ₁) * (f x₀ - deriv f x₀ * (x₀ - θ₁)) +
            (1 - u / θ₁) * (f x₀ - deriv f x₀ * x₀) = f x₀ - deriv f x₀ * (x₀ - u) := by
          have := hθ.1.ne'; field_simp; ring
        have : (f θ₁ / θ₁) * u = (u / θ₁) * f θ₁ := by ring
        nlinarith [div_pos hu.1 hθ.1, (div_lt_one hθ.1).mpr hult, hconc θ₁ le_rfl hθ₁]

/-- Positivity $\frac{d}{dp}\nu_p(\mu) > 0$ under
$(\nu_p - c_p) \frac{f'(\nu_p + c_p)}{f(\nu_p + c_p)} > -1$. -/
theorem deriv_pMean_pos_of_slope_condition {ν₀ θ₁ θ₂ p ε : ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (hf_cont : Continuous f)
    (hf_out : ∀ x ≤ 0, f x = 0) (hf_pos : ∀ x > 0, 0 < f x) (hf_c2 : ContDiffOn ℝ 2 f (Ioi 0))
    (huni : MonotoneOn f (Ioc 0 ν₀) ∧ AntitoneOn f (Ici ν₀)) (hθ : 0 < θ₁ ∧ θ₁ < ν₀ ∧ ν₀ < θ₂)
    (hinf : HasExactInflectionPoints f {θ₁, θ₂}) (hp1 : 1 < p) (hε : 0 < ε)
    (hpε : p + ε ∈ pMeanDomain μ) (hν : ν₀ < pMean μ p)
    (hθ₂_lt : θ₂ < pMean μ p + crossingPoint μ f p)
    (hderiv_pos : 0 < deriv (densityDiff μ f p) (crossingPoint μ f p))
    (hslope : -1 < (pMean μ p - crossingPoint μ f p) *
      (deriv f (pMean μ p + crossingPoint μ f p) / f (pMean μ p + crossingPoint μ f p))) :
    0 < deriv (pMean μ) p := by
  have hpd := mem_pMeanDomain_of_le hp1.le (by linarith) hpε
  obtain ⟨_, _, _, _, _, hanti⟩ := two_inf_signs hμ hf_out hf_pos hf_c2 huni hθ hinf
  obtain ⟨_, hlt, _, _⟩ := densityDiff_crossingPoint_eq_zero hμ hf_cont hf_out hf_pos hpd
  obtain ⟨_, _, hgof⟩ := cp_sub_mode hμ hf_cont.continuousOn hf_out hf_pos hanti hpd hν
  exact dp_sc_pos hμ hf_cont.continuousOn hf_out hf_pos hp1 hε hpε
    (hasLocalBoundedDensity_of_continuousAt hμ hf_cont.continuousAt) (by linarith [hgof hlt])
    (right_slope_ge hμ hf_cont hf_out hf_pos hf_c2 huni hθ hinf hpd hν hθ₂_lt hderiv_pos hslope.le)

/-! ### 5. Main inflection-point skewness criteria -/

private lemma deriv_pMean_logDeriv {ν₀ θ₁ θ₂ B p ε : ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (hfc : Continuous f)
    (ho : ∀ x ≤ 0, f x = 0) (hp : ∀ x > 0, 0 < f x) (hc2 : ContDiffOn ℝ 2 f (Ioi 0))
    (huni : MonotoneOn f (Ioc 0 ν₀) ∧ AntitoneOn f (Ici ν₀)) (hθ : 0 < θ₁ ∧ θ₁ < ν₀ ∧ ν₀ < θ₂)
    (hinf : HasExactInflectionPoints f {θ₁, θ₂}) (hB : 0 < B)
    (h1 : ∀ x ∈ Ioo 0 θ₁, 1 / B < deriv f x / f x) (hp1 : 1 < p) (hε : 0 < ε)
    (hpε : p + ε ∈ pMeanDomain μ) (hν : ν₀ < pMean μ p) (hxB : pMean μ p - crossingPoint μ f p < B)
    (hyθ : θ₂ < pMean μ p + crossingPoint μ f p) (h2y :
      -1 / B < deriv f (pMean μ p + crossingPoint μ f p) / f (pMean μ p + crossingPoint μ f p)) :
    DifferentiableAt ℝ (pMean μ) p ∧ 0 < deriv (pMean μ) p := by
  obtain ⟨_, _, _, _, hdfr, _⟩ := two_inf_signs hμ ho hp hc2 huni hθ hinf
  have hpd := mem_pMeanDomain_of_le hp1.le (by linarith) hpε
  obtain ⟨_, hlt, _, _⟩ := densityDiff_crossingPoint_eq_zero hμ hfc ho hp hpd
  set xp := pMean μ p - crossingPoint μ f p; set yp := pMean μ p + crossingPoint μ f p
  have hyp : 0 < yp := by linarith [hθ.1, hθ.2.1, hθ.2.2]
  obtain ⟨_, _, hdp⟩ := deriv_densityDiff_crossingPoint_pos_of_bound hμ hfc ho hp hc2 huni hθ hinf
    hpd hν hyθ (bound_disj_ld hp hB (sub_pos.mpr hlt) hyp
      (fun h ↦ h1 xp ⟨sub_pos.mpr hlt, h⟩) h2y.le)
  have hb1 := mul_lt_mul_of_pos_left h2y hB; rw [mul_div_cancel₀ _ hB.ne'] at hb1
  exact ⟨(hasStrictDerivAt_pMean hp1 hε hpε (hasLocalBoundedDensity_of_continuousAt hμ
      hfc.continuousAt)).2.2.hasDerivAt.differentiableAt,
    deriv_pMean_pos_of_slope_condition hμ hfc ho hp hc2 huni hθ hinf hp1 hε hpε hν hyθ hdp
      (hb1.trans (mul_lt_mul_of_neg_right hxB (div_neg_of_neg_of_pos (hdfr yp (hθ.2.2.trans hyθ))
        (hp yp hyp))))⟩

/-- Two-inflection-point criterion for true positive skewness under $f'/f > 1/\nu_0$ on
$(0, \theta_1)$, $f'/f > -1/\nu_0$ on $(\theta_2, \infty)$, and
$\nu_1(\mu) > (\nu_0 + \theta_2) / 2$. -/
theorem isTrulyPositivelySkewed_of_two_inflectionPoints {ν₀ θ₁ θ₂ : ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (hf_cont : Continuous f)
    (hf_out : ∀ x ≤ 0, f x = 0) (hf_pos : ∀ x > 0, 0 < f x) (hf_c2 : ContDiffOn ℝ 2 f (Ioi 0))
    (huni : MonotoneOn f (Ioc 0 ν₀) ∧ AntitoneOn f (Ici ν₀)) (hθ : 0 < θ₁ ∧ θ₁ < ν₀ ∧ ν₀ < θ₂)
    (hinf : HasExactInflectionPoints f {θ₁, θ₂}) (hdom_int : (interior (pMeanDomain μ)).Nonempty)
    (hcond1 : ∀ x ∈ Ioo 0 θ₁, 1 / ν₀ < deriv f x / f x)
    (hcond2 : ∀ x > θ₂, -1 / ν₀ < deriv f x / f x) (hmed : (ν₀ + θ₂) / 2 < pMean μ 1) :
    IsTrulyPositivelySkewed μ ν₀ := by
  obtain ⟨_, _, hm⟩ := hasUniqueMedian_of_withDensity_pos_Ioi hμ hf_cont.measurable.aemeasurable
    hf_out hf_pos
  refine skewed_boot hdom_int (by linarith [hθ.2.2]) (strictMonoOn_pMeanDomain_of_gt_threshold hm
    (one_mem_pMeanDomain μ) hmed fun p hp1 ⟨ε, hε, hpε⟩ hp_gt ↦ ?_)
  obtain ⟨hθ₂, _, hsl, _, _⟩ := deriv_densityDiff_crossingPoint_pos hμ hf_cont hf_out hf_pos hf_c2
    huni hθ hinf hcond1 hcond2 (mem_pMeanDomain_of_le hp1.le (by linarith) hpε) hp_gt
  exact deriv_pMean_logDeriv hμ hf_cont hf_out hf_pos hf_c2 huni hθ hinf (hθ.1.trans hθ.2.1)
    hcond1 hp1 hε hpε (by linarith [hθ.2.2]) hsl hθ₂ (hcond2 _ hθ₂)

private lemma pMean_one_lt_sc {c₁ p : ℝ} (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x))
    (hfc : Continuous f) (ho : ∀ x ≤ 0, f x = 0) (hp : ∀ x > 0, 0 < f x)
    (hm : HasUniqueMedian μ (pMean μ 1)) (hc₁ : 0 < c₁)
    (hle : ∀ y ∈ Ioo 0 c₁, f (pMean μ 1 + y) ≤ f (pMean μ 1 - y))
    (hgt : ∀ y > c₁, f (pMean μ 1 - y) < f (pMean μ 1 + y)) (hp1 : 1 < p)
    (hpd : p ∈ pMeanDomain μ) : pMean μ 1 < pMean μ p := by
  set ν₁ := pMean μ 1; have hfm : AEMeasurable f volume := hfc.measurable.aemeasurable
  have hf_nn := ae_nn_Ioi ho hp
  set ψ : ℝ → ℝ := fun y ↦ (max y 0) ^ (p - 1) - (Ioi (0 : ℝ)).indicator (fun _ ↦ c₁ ^ (p - 1)) y
  have hψv : ∀ y, ψ y = if 0 < y then y ^ (p - 1) - c₁ ^ (p - 1) else 0 := fun y ↦ by
    dsimp [ψ]; split_ifs with hy
    · simp [hy, max_eq_left hy.le]
    · simp [hy, max_eq_right (not_lt.mp hy), Real.zero_rpow (sub_pos.mpr hp1).ne']
  have hψe : ∀ {g : ℝ → ℝ}, Measurable g → Integrable (fun x ↦ (max (g x) 0) ^ (p - 1)) μ →
      Integrable (fun x ↦ f x * ψ (g x)) volume ∧ ∫ x, ψ (g x) ∂μ =
        (∫ x, (max (g x) 0) ^ (p - 1) ∂μ) - μ.real (g ⁻¹' Ioi 0) * c₁ ^ (p - 1) := by
    intro g hgm hgi
    have hind : Integrable ((g ⁻¹' Ioi (0 : ℝ)).indicator (fun _ ↦ c₁ ^ (p - 1))) μ :=
      (integrable_const _).indicator (measurableSet_Ioi.preimage hgm)
    refine ⟨((TauCeti.Probability.integrable_withDensity_ofReal_iff hfm hf_nn).mp
        (hμ ▸ hgi.sub hind)).congr (ae_of_all _ fun x ↦ by
          change f x * ((max (g x) 0) ^ (p - 1) -
            (g ⁻¹' Ioi (0 : ℝ)).indicator (fun _ ↦ c₁ ^ (p - 1)) x) = f x * ψ (g x); rfl), ?_⟩
    change ∫ x, ((max (g x) 0) ^ (p - 1) -
      (g ⁻¹' Ioi (0 : ℝ)).indicator (fun _ ↦ c₁ ^ (p - 1)) x) ∂μ = _
    rw [integral_sub hgi hind, integral_indicator_const _ (measurableSet_Ioi.preimage hgm),
      smul_eq_mul]
  obtain ⟨hRv, hRe⟩ := hψe (g := fun x ↦ x - ν₁) (by fun_prop) (integrable_posPart_sub_rpow hpd ν₁)
  obtain ⟨hLv, hLe⟩ :=
    hψe (g := fun x ↦ ν₁ - x) (by fun_prop) (integrable_posPart_sub_left_rpow hpd ν₁)
  have hceq : μ.real ((fun x ↦ x - ν₁) ⁻¹' Ioi 0) = μ.real ((fun x ↦ ν₁ - x) ⁻¹' Ioi 0) := by
    rw [show (fun x ↦ x - ν₁) ⁻¹' Ioi 0 = Ioi ν₁ by ext; simp,
      show (fun x ↦ ν₁ - x) ⁻¹' Ioi 0 = Iio ν₁ by ext; simp]
    have hs : μ.real {ν₁} = 0 := by
      simp [Measure.real, hμ, withDensity_apply _ (measurableSet_singleton ν₁)]
    have h1 : μ.real (Iic ν₁) = 1 / 2 := cdf_eq_real μ ν₁ ▸ (hasUniqueMedian_iff.mp hm).1
    have h2 : μ.real (Iic ν₁) + μ.real (Ioi ν₁) = 1 := by
      rw [← measureReal_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi,
        Iic_union_Ioi, probReal_univ]
    have h3 : μ.real (Iio ν₁) + μ.real {ν₁} = μ.real (Iic ν₁) := by
      rw [← measureReal_union (by simp) (measurableSet_singleton ν₁), Iio_union_right]
    linarith
  have hmps : MeasurePreserving (fun y : ℝ ↦ ν₁ - y) volume volume := by
    simpa only [Function.comp_def, sub_eq_add_neg] using
      (measurePreserving_add_left volume ν₁).comp (Measure.measurePreserving_neg volume)
  have hyR : Integrable (fun y ↦ f (ν₁ + y) * ψ y) volume := by
    simpa only [Function.comp_def, add_sub_cancel_left] using
      (measurePreserving_add_left volume ν₁).integrable_comp_of_integrable hRv
  have hyL : Integrable (fun y ↦ f (ν₁ - y) * ψ y) volume := by
    simpa only [Function.comp_def, sub_sub_cancel] using hmps.integrable_comp_of_integrable hLv
  have hbal : -pMeanBalance μ p ν₁ = ∫ y, ψ y * (f (ν₁ + y) - f (ν₁ - y)) := by
    rw [show -pMeanBalance μ p ν₁ = (∫ x, ψ (x - ν₁) ∂μ) - ∫ x, ψ (ν₁ - x) ∂μ by
        rw [pMeanBalance_def, hRe, hLe, hceq]; ring,
      hμ, TauCeti.Probability.integral_withDensity_ofReal hfm hf_nn,
      TauCeti.Probability.integral_withDensity_ofReal hfm hf_nn]
    simp_rw [smul_eq_mul]; rw [← integral_add_left_eq_self (fun x ↦ f x * ψ (x - ν₁)) ν₁,
      ← integral_sub_left_eq_self (fun x ↦ f x * ψ (ν₁ - x)) volume ν₁]
    simp_rw [add_sub_cancel_left, sub_sub_cancel]; rw [← integral_sub hyR hyL]
    exact integral_congr_ae (ae_of_all _ fun y ↦ by dsimp only [Pi.sub_apply]; ring)
  rw [lt_pMean_iff hp1 hpd, ← neg_pos, hbal]
  have hnn : ∀ y, 0 ≤ ψ y * (f (ν₁ + y) - f (ν₁ - y)) := fun y ↦ by
    rw [hψv]; split_ifs with hy
    · rcases lt_trichotomy y c₁ with hlt | rfl | hg
      · exact mul_nonneg_of_nonpos_of_nonpos
          (sub_nonpos.mpr (Real.rpow_le_rpow hy.le hlt.le (sub_pos.mpr hp1).le))
          (sub_nonpos.mpr (hle y ⟨hy, hlt⟩))
      · simp
      · exact mul_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow hc₁.le hg.le (sub_pos.mpr hp1).le))
          (sub_nonneg.mpr (hgt y hg).le)
    · simp
  rw [integral_pos_iff_support_of_nonneg hnn
    ((hyR.sub hyL).congr (ae_of_all _ fun y ↦ by dsimp only [Pi.sub_apply]; ring))]
  refine lt_of_lt_of_le (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (by linarith) :
    0 < volume (Ioo c₁ (c₁ + 1))) (measure_mono fun y hy ↦ ?_)
  rw [Function.mem_support, hψv]; simp only [hc₁.trans hy.1, ↓reduceIte]
  exact (mul_pos (sub_pos.mpr (Real.rpow_lt_rpow hc₁.le hy.1 (sub_pos.mpr hp1)))
    (sub_pos.mpr (hgt y hy.1))).ne'

private lemma cp_gt_add_sub {ν₀ p : ℝ} (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x))
    (hfc : Continuous f) (ho : ∀ x ≤ 0, f x = 0) (hp : ∀ x > 0, 0 < f x)
    (hanti : StrictAntiOn f (Ici ν₀)) (hmm : ν₀ < pMean μ 1) (hpd : p ∈ pMeanDomain μ)
    (h1p : pMean μ 1 < pMean μ p) :
    crossingPoint μ f 1 + (pMean μ p - pMean μ 1) < crossingPoint μ f p := by
  obtain ⟨hc1n, hc1l, hz1, hle1⟩ :=
    densityDiff_crossingPoint_eq_zero hμ hfc ho hp (one_mem_pMeanDomain μ)
  obtain ⟨hnn, hlt, hzp, _⟩ := densityDiff_crossingPoint_eq_zero hμ hfc ho hp hpd
  set c₁ := crossingPoint μ f 1; set Δ := pMean μ p - pMean μ 1
  have hneg : ∀ c ∈ Ioc 0 (c₁ + Δ), densityDiff μ f p c < 0 := fun c hc ↦ by
    rw [densityDiff_def, sub_neg]; rcases le_or_gt c Δ with hcΔ | hcΔ
    · exact hanti (mem_Ici.mpr (by dsimp [Δ] at hcΔ; linarith))
        (mem_Ici.mpr (by linarith [hc.1])) (by linarith [hc.1])
    · set t := c - Δ
      have htl : f (pMean μ 1 + t) ≤ f (pMean μ 1 - t) :=
        (eq_or_lt_of_le (by dsimp [t]; linarith [hc.2] : t ≤ c₁)).elim
          (fun heq ↦ heq ▸ (sub_eq_zero.mp hz1).le)
          fun h ↦ sub_nonpos.mp (hle1 t ⟨sub_pos.mpr hcΔ, h⟩)
      have hst : f (pMean μ p + c) < f (pMean μ 1 + t) := by
        rw [show pMean μ p + c = pMean μ 1 + t + 2 * Δ by dsimp [t, Δ]; ring]
        exact hanti (mem_Ici.mpr (by dsimp [t]; linarith))
          (mem_Ici.mpr (by dsimp [t]; linarith)) (by dsimp [Δ]; linarith)
      rw [show pMean μ p - c = pMean μ 1 - t by dsimp [t, Δ]; ring]; exact hst.trans_le htl
  have hge : c₁ + Δ ≤ crossingPoint μ f p := le_csInf ⟨pMean μ p, hnn.trans_lt hlt, by
      rw [densityDiff_def, sub_self, ho 0 le_rfl, sub_zero]; exact hp _ (by linarith)⟩
    fun c hc ↦ le_of_not_gt fun h ↦ by linarith [hc.2, hneg c ⟨hc.1, h.le⟩]
  exact lt_of_le_of_ne hge fun heq ↦
    by linarith [heq ▸ hzp, hneg (c₁ + Δ) ⟨by dsimp [Δ]; linarith, le_rfl⟩]

/-- Relaxed two-inflection-point criterion via the median crossing point $c_1$. -/
theorem isTrulyPositivelySkewed_of_two_inflectionPoints_relaxed {ν₀ θ₁ θ₂ : ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (hf_cont : Continuous f)
    (hf_out : ∀ x ≤ 0, f x = 0) (hf_pos : ∀ x > 0, 0 < f x) (hf_c2 : ContDiffOn ℝ 2 f (Ioi 0))
    (huni : MonotoneOn f (Ioc 0 ν₀) ∧ AntitoneOn f (Ici ν₀)) (hθ : 0 < θ₁ ∧ θ₁ < ν₀ ∧ ν₀ < θ₂)
    (hinf : HasExactInflectionPoints f {θ₁, θ₂}) (hdom_int : (interior (pMeanDomain μ)).Nonempty)
    (hmed_mode : ν₀ < pMean μ 1) (hmed_conv : θ₂ < pMean μ 1 + crossingPoint μ f 1)
    (hcond1 : ∀ x ∈ Ioo 0 θ₁, 1 / (pMean μ 1 - crossingPoint μ f 1) < deriv f x / f x)
    (hcond2 : ∀ x > pMean μ 1 + crossingPoint μ f 1,
      -1 / (pMean μ 1 - crossingPoint μ f 1) < deriv f x / f x) :
    IsTrulyPositivelySkewed μ ν₀ := by
  obtain ⟨_, _, hm⟩ := hasUniqueMedian_of_withDensity_pos_Ioi hμ hf_cont.measurable.aemeasurable
    hf_out hf_pos
  have hm1 : HasUniqueMedian μ (pMean μ 1) := (pMean_one_eq_of_hasUniqueMedian hm).symm ▸ hm
  obtain ⟨_, _, hc1d, _⟩ := c2_props hf_c2
  obtain ⟨_, _, _, _, _, hanti⟩ := two_inf_signs hμ hf_out hf_pos hf_c2 huni hθ hinf
  obtain ⟨_, hc1l, _, hle1⟩ :=
    densityDiff_crossingPoint_eq_zero hμ hf_cont hf_out hf_pos (one_mem_pMeanDomain μ)
  obtain ⟨_, _, hgof⟩ := cp_sub_mode hμ hf_cont.continuousOn hf_out hf_pos hanti
    (one_mem_pMeanDomain μ) hmed_mode
  set B := pMean μ 1 - crossingPoint μ f 1; set R₁ := pMean μ 1 + crossingPoint μ f 1
  have hB : 0 < B := sub_pos.mpr hc1l; have hR₁ : 0 < R₁ := by linarith [hθ.1, hθ.2.1, hθ.2.2]
  have h2R : -1 / B ≤ deriv f R₁ / f R₁ :=
    ge_of_tendsto (((hc1d.continuousOn.continuousAt (Ioi_mem_nhds hR₁)).div hf_cont.continuousAt
      (hf_pos R₁ hR₁).ne').continuousWithinAt (s := Ioi R₁))
      (eventually_nhdsWithin_of_forall fun x hx ↦ (hcond2 x hx).le)
  obtain ⟨_, _, hd1p⟩ := deriv_densityDiff_crossingPoint_pos_of_bound hμ hf_cont hf_out hf_pos hf_c2
    huni hθ hinf (one_mem_pMeanDomain μ) hmed_mode hmed_conv
    (bound_disj_ld hf_pos hB hB hR₁ (fun h ↦ hcond1 B ⟨hB, h⟩) h2R)
  have hsl1 : -1 ≤ B * (deriv f R₁ / f R₁) := by
    have := mul_le_mul_of_nonneg_left h2R hB.le; rwa [mul_div_cancel₀ _ hB.ne'] at this
  have hr1 := right_slope_ge hμ hf_cont hf_out hf_pos hf_c2 huni hθ hinf (one_mem_pMeanDomain μ)
    hmed_mode hmed_conv hd1p hsl1
  refine skewed_boot hdom_int le_rfl (strictMonoOn_pMeanDomain_of_gt_threshold hm
    (one_mem_pMeanDomain μ) hmed_mode fun p hp1 ⟨ε, hε, hpε⟩ _ ↦ ?_)
  have hpd := mem_pMeanDomain_of_le hp1.le (by linarith) hpε
  have h1p := pMean_one_lt_sc hμ hf_cont hf_out hf_pos hm1 (by linarith [hgof hc1l])
    (fun y hy ↦ sub_nonpos.mp (hle1 y hy)) hr1 hp1 hpd
  have hcps := cp_gt_add_sub hμ hf_cont hf_out hf_pos hanti hmed_mode hpd h1p
  have hyR : R₁ < pMean μ p + crossingPoint μ f p := by dsimp [R₁]; linarith
  exact deriv_pMean_logDeriv hμ hf_cont hf_out hf_pos hf_c2 huni hθ hinf hB hcond1 hp1 hε hpε
    (hmed_mode.trans h1p) (by dsimp [B]; linarith) (hmed_conv.trans hyR) (hcond2 _ hyR)

/-- One-inflection-point criterion for true positive skewness (requiring no logarithmic-derivative
bounds and no continuity condition $f(0^+) = 0$ at $0$). -/
theorem isTrulyPositivelySkewed_of_one_inflectionPoint {ν₀ θ : ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (hf_out : ∀ x ≤ 0, f x = 0)
    (hf_pos : ∀ x > 0, 0 < f x) (hf_c2 : ContDiffOn ℝ 2 f (Ioi 0))
    (huni : MonotoneOn f (Ioc 0 ν₀) ∧ AntitoneOn f (Ici ν₀)) (hθ : 0 < ν₀ ∧ ν₀ < θ)
    (hinf : HasExactInflectionPoints f {θ}) (hdom_int : (interior (pMeanDomain μ)).Nonempty)
    (hmed : (ν₀ + θ) / 2 < pMean μ 1) : IsTrulyPositivelySkewed μ ν₀ := by
  obtain ⟨hf_c, hfd, hc1, _⟩ := c2_props hf_c2
  have hfm : AEMeasurable f volume := (meas_Ioi hf_out hf_c).aemeasurable
  have hf_nn := ae_nn_Ioi hf_out hf_pos
  obtain ⟨_, _, hm⟩ := hasUniqueMedian_of_withDensity_pos_Ioi hμ hfm hf_out hf_pos
  obtain ⟨hd2l, hd2r, _, _, hanti⟩ := one_inf_signs hμ hf_out hf_pos hf_c2 huni hθ hinf
  refine skewed_boot hdom_int (by linarith [hθ.2]) (strictMonoOn_pMeanDomain_of_gt_threshold hm
    (one_mem_pMeanDomain μ) hmed fun p hp1 ⟨ε, hε, hpε⟩ hpgt ↦ ?_)
  have hpd := mem_pMeanDomain_of_le hp1.le (by linarith) hpε
  obtain ⟨hν0, _, hleν, hle, hzo⟩ := cp_props hμ hf_c hf_out hf_pos hpd
  have hνgt : ν₀ < pMean μ p := by linarith [hθ.2]
  obtain ⟨hns, _, hgof⟩ := cp_sub_mode hμ hf_c hf_out hf_pos hanti hpd hνgt
  have hloc := hasLocalBoundedDensity_of_continuousAt hμ (hf_c.continuousAt (Ioi_mem_nhds hν0))
  refine ⟨(hasStrictDerivAt_pMean hp1 hε hpε hloc).2.2.hasDerivAt.differentiableAt, ?_⟩
  set ν := pMean μ p; set cp := crossingPoint μ f p; have hcp0 : 0 < cp := by linarith
  rcases eq_or_lt_of_le hleν with heq | hlt
  · exact (deriv_pMean_pos_of_single_crossing_relaxed hμ hfm hf_nn hp1 hε hpε hloc hcp0
      (fun c hc ↦ sub_nonpos.mp (hle c ⟨hc.1, by linarith [hc.2]⟩))
      (fun c hc ↦ by
        rw [hf_out (ν - c) (sub_nonpos.mpr (heq ▸ (mem_Ioi.mp hc).le))]
        exact (hf_pos _ (by have := mem_Ioi.mp hc; linarith)).le)
      ⟨0, ν - ν₀, sub_pos.mpr hνgt, Or.inl ⟨le_rfl, by linarith [hθ.1],
        fun c hc ↦ sub_neg.mp (hns c ⟨hc.1, hc.2.le⟩)⟩⟩).2
  · have hz := hzo hcp0 hlt; set x₀ := ν - cp; set y₀ := ν + cp
    have hx₀0 : 0 < x₀ := sub_pos.mpr hlt; have hx₀l : x₀ < ν₀ := by dsimp [x₀]; linarith [hgof hlt]
    have hy₀θ : θ < y₀ := by dsimp [y₀]; linarith [hgof hlt]
    have hy₀0 : 0 < y₀ := hθ.1.trans (hθ.2.trans hy₀θ)
    obtain ⟨_, hnnd⟩ := deriv_dd_nn hfd hcp0 hlt hz hle
    have hdp : 0 < deriv f y₀ + deriv f x₀ := lt_of_le_of_ne hnnd fun heq0 ↦
      not_zero_stat_d2 hf_c2 hcp0 hlt hz hle heq0.symm
        (by linarith [hd2r y₀ hy₀θ, hd2l x₀ ⟨hx₀0, hx₀l.trans hθ.2⟩])
    have hmr := strictMonoOn_of_deriv_pos (convex_Ici y₀)
      (hc1.continuousOn.mono fun _ hz ↦ hy₀0.trans_le hz)
      fun z hz ↦ hd2r z (hy₀θ.trans (by rwa [interior_Ici] at hz))
    exact dp_sc_pos hμ hf_c hf_out hf_pos hp1 hε hpε hloc hcp0
      (single_crossing_cc hf_c hfd hf_out hf_pos hcp0.le hlt (sub_eq_zero.mp hz) hmr fun u hu ↦
        have := conc_tangent_lt le_rfl hu.1.le hu.1 hu.2 hf_c hfd hc1
          fun z hz ↦ hd2l z ⟨hz.1, hz.2.trans (hx₀l.trans hθ.2)⟩
        ⟨deriv f x₀, by linarith, by linarith⟩)

end ProbabilityDensity

end Papers.arxiv_2209_11139

end
