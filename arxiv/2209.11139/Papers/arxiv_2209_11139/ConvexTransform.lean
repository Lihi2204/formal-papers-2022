module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yevgeniy Kovchegov, Alex Negrón, Clarice Pertel, and Christopher Wang,
"Extensions of True Skewness for Unimodal Distributions", arXiv:2209.11139 (v1),
https://arxiv.org/abs/2209.11139. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Pareto
public import Papers.arxiv_2209_11139.DominanceCriteria
public import TauCeti.Probability.Distributions.Weibull.Basic

import PaperLib.Analysis.Real.DiniIntegral
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Papers.arxiv_2209_11139.Properties
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Pareto.Basic

/-!
# Convex-Transform Criterion for True Positive Skewness and Applications

This module formalizes Theorem 2.16 and its immediate Pareto and Weibull($1/2$)
applications from Kovchegov, Negrón, Pertel, and Wang (`arXiv:2209.11139v1`) under standard Lean
axioms, without extra $C^1$ assumptions on $u$, via countable non-differentiability of the concave
inverse $w = u^{-1}$ and the one-dimensional monotone Jacobian formula.

## Main declarations

* `isTrulyPositivelySkewed_map_of_convexOn_Ioi_of_bddAbove`,
  `isTrulyPositivelySkewed_map_of_convexOn_Ioi`,
  `isTrulyPositivelySkewed_map_of_strictAntiOn_convexOn_Ioi`: convex-transform skewness criteria on
  $(L, \infty)$.
* `isTrulyPositivelySkewed_map_of_convexOn_Ioo_of_bddAbove`,
  `isTrulyPositivelySkewed_map_of_convexOn_Ioo`,
  `isTrulyPositivelySkewed_map_of_strictAntiOn_convexOn_Ioo_of_bddAbove`,
  `isTrulyPositivelySkewed_map_of_strictAntiOn_convexOn_Ioo`,
  `isTrulyPositivelySkewed_map_of_strictAntiOn_convexOn_univ_Ioo`: convex-transform skewness
  criteria on $(L, R)$.
* `expMeasure_map_mul_exp_eq_paretoMeasure`, `pMeanDomain_paretoMeasure`,
  `isTrulyPositivelySkewed_paretoMeasure`: Pareto pushforward identity, moment domain, and true
  positive skewness.
* `expMeasure_map_sq_eq_weibullMeasure_half`, `isTrulyPositivelySkewed_weibullMeasure_half`:
  Weibull($1/2$) pushforward identity and true positive skewness.

## Source correspondence

`SkewnessJournalARXIV.tex`: Section 2.4, Theorem 2.16
(`\label{u(X)}`, lines 417–424) and Section 3.5 (`\eqref{oneroot}`, `\eqref{LHSRHS}`,
lines 904–943).

## Formalization notes

In `SkewnessJournalARXIV.tex:905`, the proof states $\mathcal{D}_X = \mathcal{D}_Y = [1, \infty)$,
whereas even for $Y = k e^X \sim \mathrm{Pareto}(k, \lambda)$ (`line 423`),
$\mathcal{D}_Y = [1, 1 + \lambda)$, and for $u(x) = e^{e^x}$ on $\mathrm{Exp}(1)$,
$\mathcal{D}_Y = \{1\}$ has empty interior. Requiring
`(interior (pMeanDomain (μ.map u))).Nonempty` (automatic when `BddAbove (u '' I)`) handles all
moment domains; see `Papers/arxiv_2209_11139/README.md` (`## Formalization Notes`).
-/

public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2209_11139

/-! ### 1. Convex-transform image geometry and monotone Jacobian pushforward density -/

/-- Any convex strictly increasing function on a nonempty bounded-below open set without maximum is
bounded below on that set. -/
private lemma bddBelow_image_of_convexOn {I : Set ℝ} {u : ℝ → ℝ}
    (hI_ne : I.Nonempty) (hI_bdd : BddBelow I) (hI_no_max : ∀ x ∈ I, ∃ x' ∈ I, x < x')
    (hu_conv : ConvexOn ℝ I u) (hu_mono : StrictMonoOn u I) :
    BddBelow (u '' I) := by
  obtain ⟨B, hB⟩ := hI_bdd
  obtain ⟨x₁, hx₁⟩ := hI_ne
  obtain ⟨x₂, hx₂, hx₁₂⟩ := hI_no_max x₁ hx₁
  set s : ℝ := (u x₂ - u x₁) / (x₂ - x₁)
  have hs_pos : 0 < s := div_pos (sub_pos.mpr (hu_mono hx₁ hx₂ hx₁₂)) (sub_pos.mpr hx₁₂)
  refine ⟨u x₁ - s * (x₁ - B), ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hBx : B ≤ x := hB hx
  rcases le_or_gt x₁ x with hge | hlt
  · linarith [hu_mono.monotoneOn hx₁ hx hge, mul_nonneg hs_pos.le (sub_nonneg.mpr (hB hx₁))]
  · have hx₂x : 0 < x₂ - x := by linarith
    set a : ℝ := (x₂ - x₁) / (x₂ - x)
    set b : ℝ := (x₁ - x) / (x₂ - x)
    have hab : a + b = 1 := by dsimp [a, b]; field_simp [hx₂x.ne']; ring
    have hcomb : a • x + b • x₂ = x₁ := by
      simp only [smul_eq_mul]; dsimp [a, b]; field_simp [hx₂x.ne']; ring
    have hconv_ineq := hu_conv.2 hx hx₂ (div_nonneg (by linarith) hx₂x.le)
      (div_nonneg (by linarith) hx₂x.le) hab
    rw [hcomb] at hconv_ineq
    simp only [smul_eq_mul] at hconv_ineq
    have hclear : (x₂ - x) * u x₁ ≤ (x₂ - x₁) * u x + (x₁ - x) * u x₂ := by
      have hmul := mul_le_mul_of_nonneg_left hconv_ineq hx₂x.le
      have h1 : (x₂ - x) * (a * u x + b * u x₂) = (x₂ - x₁) * u x + (x₁ - x) * u x₂ := by
        dsimp [a, b]; field_simp [hx₂x.ne']
      linarith
    have hdiv : u x₁ - u x ≤ s * (x₁ - x) := by
      dsimp [s]; rw [div_mul_eq_mul_div, le_div_iff₀ (sub_pos.mpr hx₁₂)]; linarith
    linarith [mul_le_mul_of_nonneg_left (show x₁ - x ≤ x₁ - B by linarith) hs_pos.le]

/-- Image of a convex open set without extrema under a convex strictly increasing function: bounded
case $u(I) = (\inf u(I), \sup u(I))$. -/
private lemma image_eq_Ioo_of_bddAbove_of_convexOn {I : Set ℝ} {u : ℝ → ℝ}
    (hI_open : IsOpen I) (hI_conv : Convex ℝ I) (hI_ne : I.Nonempty) (hI_bdd : BddBelow I)
    (hI_no_min : ∀ x ∈ I, ∃ x' ∈ I, x' < x) (hI_no_max : ∀ x ∈ I, ∃ x' ∈ I, x < x')
    (hu_conv : ConvexOn ℝ I u) (hu_mono : StrictMonoOn u I) (hbdd : BddAbove (u '' I)) :
    sInf (u '' I) < sSup (u '' I) ∧ u '' I = Ioo (sInf (u '' I)) (sSup (u '' I)) := by
  have hu_cont : ContinuousOn u I := hu_conv.locallySemiconvexOn.continuousOn hI_open
  have hS_ne : (u '' I).Nonempty := hI_ne.image u
  have hS_bdd_below : BddBelow (u '' I) :=
    bddBelow_image_of_convexOn hI_ne hI_bdd hI_no_max hu_conv hu_mono
  have hsub : u '' I ⊆ Ioo (sInf (u '' I)) (sSup (u '' I)) := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨x', hx', hx'x⟩ := hI_no_min x hx
    obtain ⟨x'', hx'', hxx''⟩ := hI_no_max x hx
    exact ⟨lt_of_le_of_lt (csInf_le hS_bdd_below ⟨x', hx', rfl⟩) (hu_mono hx' hx hx'x),
      lt_of_lt_of_le (hu_mono hx hx'' hxx'') (le_csSup hbdd ⟨x'', hx'', rfl⟩)⟩
  have ⟨y₀, hy₀⟩ := hS_ne
  refine ⟨(hsub hy₀).1.trans (hsub hy₀).2, Subset.antisymm hsub fun z hz ↦ ?_⟩
  obtain ⟨_, ⟨x₁, hx₁, rfl⟩, hzx₁⟩ := exists_lt_of_csInf_lt hS_ne hz.1
  obtain ⟨_, ⟨x₂, hx₂, rfl⟩, hzx₂⟩ := (lt_csSup_iff hbdd hS_ne).mp hz.2
  have hx₁₂ : x₁ ≤ x₂ := by by_contra h; push Not at h; linarith [hu_mono hx₂ hx₁ h]
  have hIcc_sub : Icc x₁ x₂ ⊆ I := hI_conv.ordConnected.out hx₁ hx₂
  obtain ⟨x, hx_Icc, rfl⟩ := intermediate_value_Icc hx₁₂ (hu_cont.mono hIcc_sub) ⟨hzx₁.le, hzx₂.le⟩
  exact ⟨x, hIcc_sub hx_Icc, rfl⟩

/-- Image of a convex open set without extrema under a convex strictly increasing function:
unbounded case $u(I) = (\inf u(I), \infty)$. -/
private lemma image_eq_Ioi_of_not_bddAbove_of_convexOn {I : Set ℝ} {u : ℝ → ℝ}
    (hI_open : IsOpen I) (hI_conv : Convex ℝ I) (hI_ne : I.Nonempty) (hI_bdd : BddBelow I)
    (hI_no_min : ∀ x ∈ I, ∃ x' ∈ I, x' < x) (hI_no_max : ∀ x ∈ I, ∃ x' ∈ I, x < x')
    (hu_conv : ConvexOn ℝ I u) (hu_mono : StrictMonoOn u I) (hnbdd : ¬ BddAbove (u '' I)) :
    u '' I = Ioi (sInf (u '' I)) := by
  have hu_cont : ContinuousOn u I := hu_conv.locallySemiconvexOn.continuousOn hI_open
  have hS_ne : (u '' I).Nonempty := hI_ne.image u
  have hS_bdd_below : BddBelow (u '' I) :=
    bddBelow_image_of_convexOn hI_ne hI_bdd hI_no_max hu_conv hu_mono
  refine Subset.antisymm ?_ fun z hz ↦ ?_
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨x', hx', hx'x⟩ := hI_no_min x hx
    exact lt_of_le_of_lt (csInf_le hS_bdd_below ⟨x', hx', rfl⟩) (hu_mono hx' hx hx'x)
  · obtain ⟨_, ⟨x₁, hx₁, rfl⟩, hzx₁⟩ := exists_lt_of_csInf_lt hS_ne hz
    obtain ⟨_, ⟨x₂, hx₂, rfl⟩, hzx₂⟩ := not_bddAbove_iff.mp hnbdd z
    have hx₁₂ : x₁ ≤ x₂ := by by_contra h; push Not at h; linarith [hu_mono hx₂ hx₁ h]
    have hIcc_sub : Icc x₁ x₂ ⊆ I := hI_conv.ordConnected.out hx₁ hx₂
    obtain ⟨x, hx_Icc, rfl⟩ :=
      intermediate_value_Icc hx₁₂ (hu_cont.mono hIcc_sub) ⟨hzx₁.le, hzx₂.le⟩
    exact ⟨x, hIcc_sub hx_Icc, rfl⟩

/-- Core pushforward-density lemma: if $\mu$ is a probability measure with positive non-increasing
Lebesgue density $f$ on an open convex set $I$ and $u$ is convex and strictly increasing on $I$,
then $\mu \circ u^{-1}$ is a probability measure with a positive non-increasing Lebesgue density
$f_Y$ supported on the open convex set $J = u(I)$. -/
private lemma exists_antitoneOn_withDensity_map_of_convexOn
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {I : Set ℝ} {f u : ℝ → ℝ}
    (hI_open : IsOpen I) (hI_conv : Convex ℝ I)
    (hJ_open : IsOpen (u '' I)) (hJ_conv : Convex ℝ (u '' I))
    (hJ_no_max : ∀ y ∈ u '' I, ∃ y' ∈ u '' I, y < y')
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x))
    (hf_out : ∀ x ∉ I, f x = 0) (hf_pos : ∀ x ∈ I, 0 < f x) (hanti : AntitoneOn f I)
    (hu_conv : ConvexOn ℝ I u) (hu_mono : StrictMonoOn u I) :
    ∃ f_Y : ℝ → ℝ,
      IsProbabilityMeasure (μ.map u) ∧
      μ.map u = volume.withDensity (fun y ↦ ENNReal.ofReal (f_Y y)) ∧
      AEMeasurable f_Y volume ∧
      (∀ y ∉ u '' I, f_Y y = 0) ∧
      (∀ y ∈ u '' I, 0 < f_Y y) ∧
      AntitoneOn f_Y (u '' I) ∧
      ∀ x₁ ∈ I, ∀ x₂ ∈ I, x₁ < x₂ → f x₂ < f x₁ →
        u x₁ ∈ u '' I ∧ u x₂ ∈ u '' I ∧ u x₁ < u x₂ ∧ f_Y (u x₂) < f_Y (u x₁) := by
  classical
  set J : Set ℝ := u '' I
  have hu_cont : ContinuousOn u I := hu_conv.locallySemiconvexOn.continuousOn hI_open
  let u₁ : ℝ → ℝ := I.piecewise u (fun _ ↦ 0)
  have hu₁_meas : Measurable u₁ :=
    hu_cont.measurable_piecewise continuousOn_const hI_open.measurableSet
  have hμ_compl : μ Iᶜ = 0 := by
    rw [hμ, withDensity_apply _ hI_open.measurableSet.compl]
    have hzero : ∀ x ∈ Iᶜ, ENNReal.ofReal (f x) = 0 := fun x hx ↦ by simp [hf_out x hx]
    rw [setLIntegral_congr_fun hI_open.measurableSet.compl hzero, lintegral_zero]
  have hu_ae_eq : u =ᵐ[μ] u₁ := by
    rw [EventuallyEq, ae_iff]
    refine measure_mono_null (fun x hx ↦ ?_) hμ_compl
    intro hxI
    exact hx (by simp [u₁, Set.piecewise_eq_of_mem _ _ _ hxI])
  have hu_ae : AEMeasurable u μ := hu₁_meas.aemeasurable.congr hu_ae_eq.symm
  have hprob_map : IsProbabilityMeasure (μ.map u) :=
    Measure.isProbabilityMeasure_map_iff hu_ae |>.mpr inferInstance
  have hmap_eq_u₁ : μ.map u = μ.map u₁ := Measure.map_congr hu_ae_eq
  -- Inverse w : ℝ → ℝ of u on J = u '' I
  let w : ℝ → ℝ := fun y ↦ if hy : y ∈ J then Classical.choose hy else 0
  have hw_spec : ∀ y ∈ J, w y ∈ I ∧ u (w y) = y := fun y hy ↦ by
    simpa only [w, dite_eq_left hy] using Classical.choose_spec hy
  have hw_left : ∀ x ∈ I, w (u x) = x := fun x hx ↦
    hu_mono.injOn (hw_spec (u x) ⟨x, hx, rfl⟩).1 hx (hw_spec (u x) ⟨x, hx, rfl⟩).2
  have hw_mono : StrictMonoOn w J := by
    intro y₁ hy₁ y₂ hy₂ hy₁₂
    by_contra hle; push Not at hle
    have hle_u := hu_mono.monotoneOn (hw_spec y₂ hy₂).1 (hw_spec y₁ hy₁).1 hle
    rw [(hw_spec y₁ hy₁).2, (hw_spec y₂ hy₂).2] at hle_u
    linarith
  have hw_neg_conv : ConvexOn ℝ J (fun y ↦ -w y) := by
    refine ⟨hJ_conv, fun y₁ hy₁ y₂ hy₂ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul]
    have hy_comb : a * y₁ + b * y₂ ∈ J := by
      simpa only [smul_eq_mul] using hJ_conv hy₁ hy₂ ha hb hab
    have hx_comb : a * w y₁ + b * w y₂ ∈ I := by
      simpa only [smul_eq_mul] using hI_conv (hw_spec y₁ hy₁).1 (hw_spec y₂ hy₂).1 ha hb hab
    have hu_comb : u (a * w y₁ + b * w y₂) ≤ u (w (a * y₁ + b * y₂)) := by
      have h1 := hu_conv.2 (hw_spec y₁ hy₁).1 (hw_spec y₂ hy₂).1 ha hb hab
      simp only [smul_eq_mul] at h1
      rwa [(hw_spec y₁ hy₁).2, (hw_spec y₂ hy₂).2, ← (hw_spec _ hy_comb).2] at h1
    have hw_le : a * w y₁ + b * w y₂ ≤ w (a * y₁ + b * y₂) := by
      by_contra hlt; push Not at hlt; linarith [hu_mono (hw_spec _ hy_comb).1 hx_comb hlt]
    linarith
  -- Right-derivative d(y) of w on J via right-derivative of convex (-w)
  let d : ℝ → ℝ := fun y ↦ -derivWithin (fun z ↦ -w z) (Ioi y) y
  have hd_anti : AntitoneOn d J := by
    have hmono := hw_neg_conv.monotoneOn_rightDeriv
    rw [hJ_open.interior_eq] at hmono
    exact hmono.neg
  have hd_pos : ∀ y ∈ J, 0 < d y := by
    intro y hy
    obtain ⟨z, hz, hyz⟩ := hJ_no_max y hy
    have hle := hw_neg_conv.rightDeriv_le_slope_of_mem_interior
      (by rwa [hJ_open.interior_eq]) hz hyz
    rw [slope_def_field, show (-w z - -w y) / (z - y) = -((w z - w y) / (z - y)) by ring] at hle
    dsimp only [d]
    linarith [div_pos (sub_pos.mpr (hw_mono hy hz hyz)) (sub_pos.mpr hyz)]
  -- Countable non-differentiability set N in J
  let N : Set ℝ := {y ∈ J | ¬ DifferentiableAt ℝ (fun z ↦ -w z) y}
  have hN_count : N.Countable := Real.countable_not_differentiableAt_of_convexOn hw_neg_conv hJ_open
  let G : Set ℝ := J \ N
  have hG_meas : MeasurableSet G := hJ_open.measurableSet.diff hN_count.measurableSet
  have hN_null : volume N = 0 := hN_count.measure_zero volume
  have hwN_null : volume (w '' N) = 0 := (hN_count.image w).measure_zero volume
  have hw_deriv_G : ∀ y ∈ G, HasDerivWithinAt w (d y) G y := by
    intro y hy
    have hyJ : y ∈ J := hy.1
    have hy_diff : DifferentiableAt ℝ (fun z ↦ -w z) y := not_not.mp fun h ↦ hy.2 ⟨hyJ, h⟩
    have hd1 : HasDerivWithinAt (fun z ↦ -w z) (deriv (fun z ↦ -w z) y) (Ioi y) y :=
      hy_diff.hasDerivAt.hasDerivWithinAt
    have hd2 : HasDerivWithinAt (fun z ↦ -w z) (-d y) (Ioi y) y := by
      simpa only [d, neg_neg] using
        hw_neg_conv.hasDerivWithinAt_rightDeriv_of_mem_interior (by rwa [hJ_open.interior_eq])
    have heq_val : deriv (fun z ↦ -w z) y = -d y := by
      simpa using DFunLike.congr_fun ((uniqueDiffWithinAt_Ioi y).eq hd1 hd2) (1 : ℝ)
    have hda_neg : HasDerivAt (fun z ↦ -w z) (-d y) y := heq_val ▸ hy_diff.hasDerivAt
    have hda_w : HasDerivAt w (d y) y := by
      have hn := hda_neg.neg; rw [neg_neg] at hn
      exact hn.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ (neg_neg (w z)).symm)
    exact hda_w.hasDerivWithinAt
  -- Pushforward density f_Y on J
  let f_Y : ℝ → ℝ := J.indicator fun y ↦ f (w y) * d y
  have hfY_out : ∀ y ∉ J, f_Y y = 0 := fun y hy ↦ indicator_of_notMem hy _
  have hfY_pos : ∀ y ∈ J, 0 < f_Y y := fun y hy ↦ by
    dsimp only [f_Y]; rw [indicator_of_mem hy]
    exact mul_pos (hf_pos (w y) (hw_spec y hy).1) (hd_pos y hy)
  have hfY_anti : AntitoneOn f_Y J := fun y₁ hy₁ y₂ hy₂ hy₁₂ ↦ by
    dsimp only [f_Y]; rw [indicator_of_mem hy₁, indicator_of_mem hy₂]
    exact mul_le_mul
      (hanti (hw_spec y₁ hy₁).1 (hw_spec y₂ hy₂).1 (hw_mono.monotoneOn hy₁ hy₂ hy₁₂))
      (hd_anti hy₁ hy₂ hy₁₂) (hd_pos y₂ hy₂).le (hf_pos (w y₁) (hw_spec y₁ hy₁).1).le
  have hfY_meas : AEMeasurable f_Y volume := by
    have h_ind : J.indicator f_Y = f_Y := by
      ext y; dsimp only [f_Y]; by_cases hy : y ∈ J <;> simp [hy]
    rw [← h_ind, aemeasurable_indicator_iff hJ_open.measurableSet]
    exact aemeasurable_restrict_of_antitoneOn hJ_open.measurableSet hfY_anti
  -- Image identity w '' G = I \ (w '' N)
  have hwG_eq : w '' G = I \ (w '' N) := by
    ext x; simp only [mem_image, Set.mem_sdiff, G]
    refine ⟨?_, fun ⟨hxI, hxN⟩ ↦
      ⟨u x, ⟨⟨x, hxI, rfl⟩, fun huN ↦ hxN ⟨u x, huN, hw_left x hxI⟩⟩, hw_left x hxI⟩⟩
    rintro ⟨y, ⟨hyJ, hyN⟩, rfl⟩
    exact ⟨(hw_spec y hyJ).1, fun ⟨y', hy'N, hwy⟩ ↦ hyN (hw_mono.injOn hy'N.1 hyJ hwy ▸ hy'N)⟩
  have hwG_ae : (w '' G : Set ℝ) =ᵐ[volume] I := by
    rw [hwG_eq]; exact sdiff_ae_eq_self.mpr (measure_mono_null inter_subset_right hwN_null)
  have hG_ae : (G : Set ℝ) =ᵐ[volume] J :=
    sdiff_ae_eq_self.mpr (measure_mono_null inter_subset_right hN_null)
  -- Verify μ.map u = volume.withDensity (ofReal ∘ f_Y) on every measurable set E
  have hmap_density : μ.map u = volume.withDensity (fun y ↦ ENNReal.ofReal (f_Y y)) := by
    rw [hmap_eq_u₁]
    refine Measure.ext fun E hE ↦ ?_
    rw [Measure.map_apply hu₁_meas hE, hμ, withDensity_apply _ (hu₁_meas hE),
      withDensity_apply _ hE]
    set A : Set ℝ := u₁ ⁻¹' E
    have hlhs_I : ∫⁻ x in A, ENNReal.ofReal (f x) =
        ∫⁻ x in I, A.indicator (fun x ↦ ENNReal.ofReal (f x)) x := by
      rw [← lintegral_indicator (hu₁_meas hE), ← lintegral_indicator hI_open.measurableSet]
      refine lintegral_congr fun x ↦ ?_
      by_cases hxI : x ∈ I <;> by_cases hxA : x ∈ A
      · rw [indicator_of_mem hxA, indicator_of_mem hxI, indicator_of_mem hxA]
      · rw [indicator_of_notMem hxA, indicator_of_mem hxI, indicator_of_notMem hxA]
      · rw [indicator_of_mem hxA, indicator_of_notMem hxI, hf_out x hxI, ENNReal.ofReal_zero]
      · rw [indicator_of_notMem hxA, indicator_of_notMem hxI]
    have hrhs_J : ∫⁻ y in E, ENNReal.ofReal (f_Y y) =
        ∫⁻ y in J, E.indicator (fun y ↦ ENNReal.ofReal (f_Y y)) y := by
      rw [← lintegral_indicator hE, ← lintegral_indicator hJ_open.measurableSet]
      refine lintegral_congr fun y ↦ ?_
      by_cases hyJ : y ∈ J <;> by_cases hyE : y ∈ E
      · rw [indicator_of_mem hyE, indicator_of_mem hyJ, indicator_of_mem hyE]
      · rw [indicator_of_notMem hyE, indicator_of_mem hyJ, indicator_of_notMem hyE]
      · rw [indicator_of_mem hyE, indicator_of_notMem hyJ, hfY_out y hyJ, ENNReal.ofReal_zero]
      · rw [indicator_of_notMem hyE, indicator_of_notMem hyJ]
    rw [hlhs_I, hrhs_J, ← setLIntegral_congr hwG_ae, ← setLIntegral_congr hG_ae]
    rw [MeasureTheory.lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn hG_meas hw_deriv_G
      (hw_mono.monotoneOn.mono sdiff_subset)]
    refine setLIntegral_congr_fun hG_meas fun y hy ↦ ?_
    have hyJ : y ∈ J := hy.1
    have hu₁_wy : u₁ (w y) = y := by
      change I.piecewise u (fun _ ↦ 0) (w y) = y
      rw [Set.piecewise_eq_of_mem _ _ _ (hw_spec y hyJ).1, (hw_spec y hyJ).2]
    have hmem_iff : w y ∈ A ↔ y ∈ E := by simp [A, hu₁_wy]
    by_cases hyE : y ∈ E
    · rw [indicator_of_mem (hmem_iff.mpr hyE), indicator_of_mem hyE,
        ← ENNReal.ofReal_mul (hd_pos y hyJ).le]
      congr 1; dsimp only [f_Y]; rw [indicator_of_mem hyJ, mul_comm]
    · rw [indicator_of_notMem (mt hmem_iff.mp hyE), indicator_of_notMem hyE, mul_zero]
  refine ⟨f_Y, hprob_map, hmap_density, hfY_meas, hfY_out, hfY_pos, hfY_anti,
    fun x₁ hx₁ x₂ hx₂ hx₁₂ hdrop ↦ ?_⟩
  have hy₁ : u x₁ ∈ J := ⟨x₁, hx₁, rfl⟩
  have hy₂ : u x₂ ∈ J := ⟨x₂, hx₂, rfl⟩
  have hy₁₂ : u x₁ < u x₂ := hu_mono hx₁ hx₂ hx₁₂
  have hfY₁ : f_Y (u x₁) = f x₁ * d (u x₁) := by
    dsimp only [f_Y]; rw [indicator_of_mem hy₁, hw_left x₁ hx₁]
  have hfY₂ : f_Y (u x₂) = f x₂ * d (u x₂) := by
    dsimp only [f_Y]; rw [indicator_of_mem hy₂, hw_left x₂ hx₂]
  refine ⟨hy₁, hy₂, hy₁₂, ?_⟩
  rw [hfY₁, hfY₂]
  exact lt_of_le_of_lt
    (mul_le_mul_of_nonneg_left (hd_anti hy₁ hy₂ hy₁₂.le) (hf_pos x₂ hx₂).le)
    (mul_lt_mul_of_pos_right hdrop (hd_pos (u x₁) hy₁))

/-- Unified bounded-image convex-transform helper on an open convex set without extrema. -/
private lemma isTrulyPositivelySkewed_map_of_convexOn_interval_of_bddAbove
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {I : Set ℝ} {f u : ℝ → ℝ}
    (hI_open : IsOpen I) (hI_conv : Convex ℝ I) (hI_ne : I.Nonempty) (hI_bdd : BddBelow I)
    (hI_no_min : ∀ x ∈ I, ∃ x' ∈ I, x' < x) (hI_no_max : ∀ x ∈ I, ∃ x' ∈ I, x < x')
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x))
    (hf_out : ∀ x ∉ I, f x = 0) (hf_pos : ∀ x ∈ I, 0 < f x) (hanti : AntitoneOn f I)
    (hdrop : ∃ x₁ ∈ I, ∃ x₂ ∈ I, x₁ < x₂ ∧ f x₂ < f x₁)
    (hu_conv : ConvexOn ℝ I u) (hu_mono : StrictMonoOn u I) (hbdd : BddAbove (u '' I)) :
    pMeanDomain (μ.map u) = Ici 1 ∧ IsTrulyPositivelySkewed (μ.map u) (sInf (u '' I)) := by
  obtain ⟨hLR, hJ_eq⟩ := image_eq_Ioo_of_bddAbove_of_convexOn hI_open hI_conv hI_ne hI_bdd
    hI_no_min hI_no_max hu_conv hu_mono hbdd
  have hJ_no_max : ∀ y ∈ u '' I, ∃ y' ∈ u '' I, y < y' := fun y hy ↦ by
    rw [hJ_eq] at hy ⊢
    exact ⟨(y + sSup (u '' I)) / 2, ⟨by linarith [hy.1, hy.2], by linarith [hy.2]⟩,
      by linarith [hy.2]⟩
  obtain ⟨f_Y, hprob, hmap, hfY_meas, hfY_out, hfY_pos, hfY_anti, hfY_drop⟩ :=
    exists_antitoneOn_withDensity_map_of_convexOn hI_open hI_conv (hJ_eq ▸ isOpen_Ioo)
      (hJ_eq ▸ convex_Ioo _ _) hJ_no_max hμ hf_out hf_pos hanti hu_conv hu_mono
  obtain ⟨x₁, hx₁, x₂, hx₂, hx₁₂, hfx⟩ := hdrop
  obtain ⟨hy₁, hy₂, hy₁₂, hy_drop⟩ := hfY_drop x₁ hx₁ x₂ hx₂ hx₁₂ hfx
  rw [hJ_eq] at hfY_out hfY_pos hfY_anti hy₁ hy₂
  exact isTrulyPositivelySkewed_of_antitoneOn_Ioo hLR hmap hfY_meas hfY_out hfY_pos hfY_anti
    ⟨u x₁, hy₁, u x₂, hy₂, hy₁₂, hy_drop⟩

/-- Unified convex-transform helper on an open convex set without extrema. -/
private lemma isTrulyPositivelySkewed_map_of_convexOn_interval
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {I : Set ℝ} {f u : ℝ → ℝ}
    (hI_open : IsOpen I) (hI_conv : Convex ℝ I) (hI_ne : I.Nonempty) (hI_bdd : BddBelow I)
    (hI_no_min : ∀ x ∈ I, ∃ x' ∈ I, x' < x) (hI_no_max : ∀ x ∈ I, ∃ x' ∈ I, x < x')
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x))
    (hf_out : ∀ x ∉ I, f x = 0) (hf_pos : ∀ x ∈ I, 0 < f x) (hanti : AntitoneOn f I)
    (hdrop : ∃ x₁ ∈ I, ∃ x₂ ∈ I, x₁ < x₂ ∧ f x₂ < f x₁)
    (hu_conv : ConvexOn ℝ I u) (hu_mono : StrictMonoOn u I)
    (hdom_int : (interior (pMeanDomain (μ.map u))).Nonempty) :
    IsTrulyPositivelySkewed (μ.map u) (sInf (u '' I)) := by
  by_cases hbdd : BddAbove (u '' I)
  · exact (isTrulyPositivelySkewed_map_of_convexOn_interval_of_bddAbove hI_open hI_conv hI_ne
      hI_bdd hI_no_min hI_no_max hμ hf_out hf_pos hanti hdrop hu_conv hu_mono hbdd).2
  · have hJ_eq := image_eq_Ioi_of_not_bddAbove_of_convexOn hI_open hI_conv hI_ne hI_bdd
      hI_no_min hI_no_max hu_conv hu_mono hbdd
    have hJ_no_max : ∀ y ∈ u '' I, ∃ y' ∈ u '' I, y < y' := fun y hy ↦ by
      rw [hJ_eq] at hy ⊢
      exact ⟨y + 1, mem_Ioi.mpr (by linarith [mem_Ioi.mp hy]), by linarith⟩
    obtain ⟨f_Y, hprob, hmap, hfY_meas, hfY_out, hfY_pos, hfY_anti, _⟩ :=
      exists_antitoneOn_withDensity_map_of_convexOn hI_open hI_conv (hJ_eq ▸ isOpen_Ioi)
        (hJ_eq ▸ convex_Ioi _) hJ_no_max hμ hf_out hf_pos hanti hu_conv hu_mono
    rw [hJ_eq] at hfY_out hfY_pos hfY_anti
    exact isTrulyPositivelySkewed_of_antitoneOn_Ioi hmap hfY_meas
      (fun y hy ↦ hfY_out y fun h ↦ not_lt.mpr hy (mem_Ioi.mp h))
      (fun y hy ↦ hfY_pos y hy) hfY_anti hdom_int

/-- Any probability density that is strictly positive and non-increasing on an unbounded upper
half-line $(L, \infty)$ cannot be constant, so it admits a strict drop $f(x_2) < f(x_1)$ for some
$L < x_1 < x_2$. -/
private lemma exists_strict_drop_of_antitoneOn_Ioi {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} {L : ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x))
    (hf_pos : ∀ x > L, 0 < f x) (hanti : AntitoneOn f (Ioi L)) :
    ∃ x₁ ∈ Ioi L, ∃ x₂ ∈ Ioi L, x₁ < x₂ ∧ f x₂ < f x₁ := by
  set x₁ : ℝ := L + 1
  have hx₁ : L < x₁ := by dsimp [x₁]; linarith
  set c : ℝ := f x₁
  have hc : 0 < c := hf_pos x₁ hx₁
  set x₂ : ℝ := x₁ + 2 / c
  have hx₁₂ : x₁ < x₂ := by dsimp [x₂]; linarith [div_pos zero_lt_two hc]
  have hx₂ : L < x₂ := hx₁.trans hx₁₂
  refine ⟨x₁, hx₁, x₂, hx₂, hx₁₂, ?_⟩
  by_contra hge; push Not at hge
  have h1 : μ (Ioo x₁ x₂) ≤ 1 := by
    simpa only [measure_univ] using measure_mono (subset_univ (Ioo x₁ x₂)) (μ := μ)
  have h2 : (2 : ℝ≥0∞) ≤ μ (Ioo x₁ x₂) := by
    rw [hμ, withDensity_apply _ measurableSet_Ioo]
    calc (2 : ℝ≥0∞)
        = ENNReal.ofReal c * ENNReal.ofReal (2 / c) := by
          rw [← ENNReal.ofReal_mul hc.le, mul_div_cancel₀ _ hc.ne', ENNReal.ofReal_ofNat]
      _ = ∫⁻ _ in Ioo x₁ x₂, ENNReal.ofReal c := by
          rw [setLIntegral_const, Real.volume_Ioo, show x₂ - x₁ = 2 / c by dsimp [x₂]; ring]
      _ ≤ ∫⁻ x in Ioo x₁ x₂, ENNReal.ofReal (f x) := by
          refine setLIntegral_mono' measurableSet_Ioo fun x hx ↦ ENNReal.ofReal_le_ofReal ?_
          exact hge.trans (hanti (mem_Ioi.mpr (hx₁.trans hx.1)) (mem_Ioi.mpr hx₂) hx.2.le)
  exact absurd (h2.trans h1) (by norm_num)

/-! ### 2. Convex-transform criteria for true positive skewness -/

/-- Relaxed convex-transform criterion on a half-line $(L, \infty)$ when $u((L, \infty))$ is bounded
above: if $\mu$ has density strictly positive and non-increasing on $(L, \infty)$ (vanishing on
$(-\infty, L]$) and $u$ is convex, strictly increasing, and bounded above on $(L, \infty)$, then
$\mathcal{D}_{\mu \circ u^{-1}} = [1, \infty)$ and $\mu \circ u^{-1}$ is truly positively skewed
with boundary mode $\inf u((L, \infty))$. -/
theorem isTrulyPositivelySkewed_map_of_convexOn_Ioi_of_bddAbove
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {f u : ℝ → ℝ} {L : ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x))
    (hf_out : ∀ x ≤ L, f x = 0) (hf_pos : ∀ x > L, 0 < f x) (hanti : AntitoneOn f (Ioi L))
    (hu_conv : ConvexOn ℝ (Ioi L) u) (hu_mono : StrictMonoOn u (Ioi L))
    (hbdd : BddAbove (u '' Ioi L)) :
    pMeanDomain (μ.map u) = Ici 1 ∧ IsTrulyPositivelySkewed (μ.map u) (sInf (u '' Ioi L)) :=
  isTrulyPositivelySkewed_map_of_convexOn_interval_of_bddAbove isOpen_Ioi (convex_Ioi L)
    ⟨L + 1, mem_Ioi.mpr (by linarith)⟩ ⟨L, fun _ hx ↦ (mem_Ioi.mp hx).le⟩
    (fun x hx ↦ ⟨(L + x) / 2, mem_Ioi.mpr (by linarith [mem_Ioi.mp hx]),
      by linarith [mem_Ioi.mp hx]⟩)
    (fun x hx ↦ ⟨x + 1, mem_Ioi.mpr (by linarith [mem_Ioi.mp hx]), by linarith⟩)
    hμ (fun x hx ↦ hf_out x (not_lt.mp hx)) (fun x hx ↦ hf_pos x hx) hanti
    (exists_strict_drop_of_antitoneOn_Ioi hμ hf_pos hanti) hu_conv hu_mono hbdd

/-- Relaxed convex-transform criterion on a half-line $(L, \infty)$: if $\mu$ has density strictly
positive and non-increasing on $(L, \infty)$ (vanishing on $(-\infty, L]$), $u$ is convex and
strictly increasing on $(L, \infty)$, and $\mathcal{D}_{\mu \circ u^{-1}}$ has nonempty interior,
then $\mu \circ u^{-1}$ is truly positively skewed with boundary mode $\inf u((L, \infty))$. -/
theorem isTrulyPositivelySkewed_map_of_convexOn_Ioi
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {f u : ℝ → ℝ} {L : ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x))
    (hf_out : ∀ x ≤ L, f x = 0) (hf_pos : ∀ x > L, 0 < f x) (hanti : AntitoneOn f (Ioi L))
    (hu_conv : ConvexOn ℝ (Ioi L) u) (hu_mono : StrictMonoOn u (Ioi L))
    (hdom_int : (interior (pMeanDomain (μ.map u))).Nonempty) :
    IsTrulyPositivelySkewed (μ.map u) (sInf (u '' Ioi L)) :=
  isTrulyPositivelySkewed_map_of_convexOn_interval isOpen_Ioi (convex_Ioi L)
    ⟨L + 1, mem_Ioi.mpr (by linarith)⟩ ⟨L, fun _ hx ↦ (mem_Ioi.mp hx).le⟩
    (fun x hx ↦ ⟨(L + x) / 2, mem_Ioi.mpr (by linarith [mem_Ioi.mp hx]),
      by linarith [mem_Ioi.mp hx]⟩)
    (fun x hx ↦ ⟨x + 1, mem_Ioi.mpr (by linarith [mem_Ioi.mp hx]), by linarith⟩)
    hμ (fun x hx ↦ hf_out x (not_lt.mp hx)) (fun x hx ↦ hf_pos x hx) hanti
    (exists_strict_drop_of_antitoneOn_Ioi hμ hf_pos hanti) hu_conv hu_mono hdom_int

/-- Strict decreasing-density convex-transform criterion on a half-line $(L, \infty)$: if $\mu$ has
density strictly positive and strictly decreasing on $(L, \infty)$ (vanishing on $(-\infty, L]$),
$u$ is convex and strictly increasing on $(L, \infty)$, and $\mathcal{D}_{\mu \circ u^{-1}}$ has
nonempty interior, then $\mu \circ u^{-1}$ is truly positively skewed with boundary mode
$\inf u((L, \infty))$. -/
theorem isTrulyPositivelySkewed_map_of_strictAntiOn_convexOn_Ioi
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {f u : ℝ → ℝ} {L : ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x))
    (hf_out : ∀ x ≤ L, f x = 0) (hf_pos : ∀ x > L, 0 < f x) (hstrict : StrictAntiOn f (Ioi L))
    (hu_conv : ConvexOn ℝ (Ioi L) u) (hu_mono : StrictMonoOn u (Ioi L))
    (hdom_int : (interior (pMeanDomain (μ.map u))).Nonempty) :
    IsTrulyPositivelySkewed (μ.map u) (sInf (u '' Ioi L)) :=
  isTrulyPositivelySkewed_map_of_convexOn_Ioi hμ hf_out hf_pos hstrict.antitoneOn
    hu_conv hu_mono hdom_int

/-- Relaxed convex-transform criterion on a bounded open interval $(L, R)$ when $u((L, R))$ is
bounded above: if $\mu$ has density strictly positive and non-increasing on $(L, R)$ (vanishing
outside $(L, R)$) with a strict drop $f(x_2) < f(x_1)$ for some $L < x_1 < x_2 < R$, and $u$ is
convex, strictly increasing, and bounded above on $(L, R)$, then
$\mathcal{D}_{\mu \circ u^{-1}} = [1, \infty)$ and $\mu \circ u^{-1}$ is truly positively skewed
with boundary mode $\inf u((L, R))$. -/
theorem isTrulyPositivelySkewed_map_of_convexOn_Ioo_of_bddAbove
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {f u : ℝ → ℝ} {L R : ℝ} (hLR : L < R)
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x))
    (hf_out : ∀ x ∉ Ioo L R, f x = 0) (hf_pos : ∀ x ∈ Ioo L R, 0 < f x)
    (hanti : AntitoneOn f (Ioo L R))
    (hdrop : ∃ x₁ ∈ Ioo L R, ∃ x₂ ∈ Ioo L R, x₁ < x₂ ∧ f x₂ < f x₁)
    (hu_conv : ConvexOn ℝ (Ioo L R) u) (hu_mono : StrictMonoOn u (Ioo L R))
    (hbdd : BddAbove (u '' Ioo L R)) :
    pMeanDomain (μ.map u) = Ici 1 ∧ IsTrulyPositivelySkewed (μ.map u) (sInf (u '' Ioo L R)) :=
  isTrulyPositivelySkewed_map_of_convexOn_interval_of_bddAbove isOpen_Ioo (convex_Ioo L R)
    ⟨(L + R) / 2, by linarith, by linarith⟩ ⟨L, fun _ hx ↦ hx.1.le⟩
    (fun x hx ↦ ⟨(L + x) / 2, ⟨by linarith [hx.1], by linarith [hx.1, hx.2]⟩, by linarith [hx.1]⟩)
    (fun x hx ↦ ⟨(x + R) / 2, ⟨by linarith [hx.1, hx.2], by linarith [hx.2]⟩, by linarith [hx.2]⟩)
    hμ hf_out hf_pos hanti hdrop hu_conv hu_mono hbdd

/-- Relaxed convex-transform criterion on a bounded open interval $(L, R)$: if $\mu$ has density
strictly positive and non-increasing on $(L, R)$ (vanishing outside $(L, R)$) with a strict drop,
$u$ is convex and strictly increasing on $(L, R)$, and $\mathcal{D}_{\mu \circ u^{-1}}$ has nonempty
interior, then $\mu \circ u^{-1}$ is truly positively skewed with boundary mode
$\inf u((L, R))$. -/
theorem isTrulyPositivelySkewed_map_of_convexOn_Ioo
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {f u : ℝ → ℝ} {L R : ℝ} (hLR : L < R)
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x))
    (hf_out : ∀ x ∉ Ioo L R, f x = 0) (hf_pos : ∀ x ∈ Ioo L R, 0 < f x)
    (hanti : AntitoneOn f (Ioo L R))
    (hdrop : ∃ x₁ ∈ Ioo L R, ∃ x₂ ∈ Ioo L R, x₁ < x₂ ∧ f x₂ < f x₁)
    (hu_conv : ConvexOn ℝ (Ioo L R) u) (hu_mono : StrictMonoOn u (Ioo L R))
    (hdom_int : (interior (pMeanDomain (μ.map u))).Nonempty) :
    IsTrulyPositivelySkewed (μ.map u) (sInf (u '' Ioo L R)) :=
  isTrulyPositivelySkewed_map_of_convexOn_interval isOpen_Ioo (convex_Ioo L R)
    ⟨(L + R) / 2, by linarith, by linarith⟩ ⟨L, fun _ hx ↦ hx.1.le⟩
    (fun x hx ↦ ⟨(L + x) / 2, ⟨by linarith [hx.1], by linarith [hx.1, hx.2]⟩, by linarith [hx.1]⟩)
    (fun x hx ↦ ⟨(x + R) / 2, ⟨by linarith [hx.1, hx.2], by linarith [hx.2]⟩, by linarith [hx.2]⟩)
    hμ hf_out hf_pos hanti hdrop hu_conv hu_mono hdom_int

/-- Strict decreasing-density convex-transform criterion on a bounded open interval $(L, R)$ when
$u((L, R))$ is bounded above: $\mathcal{D}_{\mu \circ u^{-1}} = [1, \infty)$ and $\mu \circ u^{-1}$
is truly positively skewed with boundary mode $\inf u((L, R))$. -/
theorem isTrulyPositivelySkewed_map_of_strictAntiOn_convexOn_Ioo_of_bddAbove
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {f u : ℝ → ℝ} {L R : ℝ} (hLR : L < R)
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x))
    (hf_out : ∀ x ∉ Ioo L R, f x = 0) (hf_pos : ∀ x ∈ Ioo L R, 0 < f x)
    (hstrict : StrictAntiOn f (Ioo L R))
    (hu_conv : ConvexOn ℝ (Ioo L R) u) (hu_mono : StrictMonoOn u (Ioo L R))
    (hbdd : BddAbove (u '' Ioo L R)) :
    pMeanDomain (μ.map u) = Ici 1 ∧ IsTrulyPositivelySkewed (μ.map u) (sInf (u '' Ioo L R)) := by
  have hx₁ : L + (R - L) / 3 ∈ Ioo L R := ⟨by linarith, by linarith⟩
  have hx₂ : L + 2 * (R - L) / 3 ∈ Ioo L R := ⟨by linarith, by linarith⟩
  have hx₁₂ : L + (R - L) / 3 < L + 2 * (R - L) / 3 := by linarith
  exact isTrulyPositivelySkewed_map_of_convexOn_Ioo_of_bddAbove hLR hμ hf_out hf_pos
    hstrict.antitoneOn ⟨_, hx₁, _, hx₂, hx₁₂, hstrict hx₁ hx₂ hx₁₂⟩ hu_conv hu_mono hbdd

/-- Strict decreasing-density convex-transform criterion on a bounded open interval $(L, R)$: if
$\mu$ has density strictly positive and strictly decreasing on $(L, R)$ (vanishing outside
$(L, R)$), $u$ is convex and strictly increasing on $(L, R)$, and $\mathcal{D}_{\mu \circ u^{-1}}$
has nonempty interior, then $\mu \circ u^{-1}$ is truly positively skewed with boundary mode
$\inf u((L, R))$. -/
theorem isTrulyPositivelySkewed_map_of_strictAntiOn_convexOn_Ioo
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {f u : ℝ → ℝ} {L R : ℝ} (hLR : L < R)
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x))
    (hf_out : ∀ x ∉ Ioo L R, f x = 0) (hf_pos : ∀ x ∈ Ioo L R, 0 < f x)
    (hstrict : StrictAntiOn f (Ioo L R))
    (hu_conv : ConvexOn ℝ (Ioo L R) u) (hu_mono : StrictMonoOn u (Ioo L R))
    (hdom_int : (interior (pMeanDomain (μ.map u))).Nonempty) :
    IsTrulyPositivelySkewed (μ.map u) (sInf (u '' Ioo L R)) := by
  have hx₁ : L + (R - L) / 3 ∈ Ioo L R := ⟨by linarith, by linarith⟩
  have hx₂ : L + 2 * (R - L) / 3 ∈ Ioo L R := ⟨by linarith, by linarith⟩
  have hx₁₂ : L + (R - L) / 3 < L + 2 * (R - L) / 3 := by linarith
  exact isTrulyPositivelySkewed_map_of_convexOn_Ioo hLR hμ hf_out hf_pos
    hstrict.antitoneOn ⟨_, hx₁, _, hx₂, hx₁₂, hstrict hx₁ hx₂ hx₁₂⟩ hu_conv hu_mono hdom_int

/-- Infimum of $u(I)$ equals $u(L)$ for any continuous $u$ strictly increasing on an interval
$I \subseteq (L, \infty)$ that is a right-neighborhood of $L$. -/
private lemma csInf_image_of_continuous_strictMonoOn {I : Set ℝ} {u : ℝ → ℝ} {L : ℝ}
    (hI_ne : I.Nonempty) (hI_sub : I ⊆ Ioi L) (hI_nhds : I ∈ 𝓝[>] L)
    (hu_cont : Continuous u) (hu_mono : StrictMonoOn u I) :
    sInf (u '' I) = u L := by
  refine IsGLB.csInf_eq ⟨?_, ?_⟩ (hI_ne.image u)
  · rintro _ ⟨x, hx, rfl⟩
    have hev : ∀ᶠ t in 𝓝[>] L, u t ≤ u x := by
      filter_upwards [hI_nhds, Ioo_mem_nhdsGT (hI_sub hx)] with t htI htL
      exact (hu_mono htI hx htL.2).le
    exact le_of_tendsto ((hu_cont.tendsto L).mono_left nhdsWithin_le_nhds) hev
  · intro b hb
    have hev : ∀ᶠ t in 𝓝[>] L, b ≤ u t := by
      filter_upwards [hI_nhds] with t htI
      exact hb ⟨t, htI, rfl⟩
    exact ge_of_tendsto ((hu_cont.tendsto L).mono_left nhdsWithin_le_nhds) hev

/-- Globally convex specialization on a bounded open interval $(L, R)$: if $u : \mathbb{R} \to
\mathbb{R}$ is convex on $\mathbb{R}$ and strictly increasing on $(L, R)$, then $u((L, R))$ is
automatically bounded above with $\inf u((L, R)) = u(L)$, so $\mathcal{D}_{\mu \circ u^{-1}} =
[1, \infty)$ and $\mu \circ u^{-1}$ is truly positively skewed with boundary mode $u(L)$. -/
theorem isTrulyPositivelySkewed_map_of_strictAntiOn_convexOn_univ_Ioo
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {f u : ℝ → ℝ} {L R : ℝ} (hLR : L < R)
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x))
    (hf_out : ∀ x ∉ Ioo L R, f x = 0) (hf_pos : ∀ x ∈ Ioo L R, 0 < f x)
    (hstrict : StrictAntiOn f (Ioo L R))
    (hu_conv : ConvexOn ℝ univ u) (hu_mono : StrictMonoOn u (Ioo L R)) :
    pMeanDomain (μ.map u) = Ici 1 ∧ IsTrulyPositivelySkewed (μ.map u) (u L) := by
  have hu_cont : Continuous u :=
    continuousOn_univ.mp (hu_conv.locallySemiconvexOn.continuousOn isOpen_univ)
  have hbdd : BddAbove (u '' Ioo L R) :=
    (isCompact_Icc.image hu_cont).bddAbove.mono (image_mono Ioo_subset_Icc_self)
  rw [← csInf_image_of_continuous_strictMonoOn (I := Ioo L R)
    ⟨(L + R) / 2, by linarith, by linarith⟩
    Ioo_subset_Ioi_self (Ioo_mem_nhdsGT hLR) hu_cont hu_mono]
  exact isTrulyPositivelySkewed_map_of_strictAntiOn_convexOn_Ioo_of_bddAbove hLR hμ hf_out hf_pos
    hstrict (hu_conv.subset (subset_univ _) (convex_Ioo L R)) hu_mono hbdd

/-! ### 3. Immediate applications: Pareto and Weibull($1/2$) distributions -/

/-- Density representation of `ProbabilityTheory.expMeasure lam` with density vanishing on
$(-\infty, 0]$ and strictly positive and strictly decreasing on $(0, \infty)$ for $\lambda > 0$. -/
private lemma expMeasure_eq_withDensity_Ioi (lam : ℝ) :
    ProbabilityTheory.expMeasure lam =
      volume.withDensity fun x ↦
        ENNReal.ofReal (if 0 < x then lam * Real.exp (-(lam * x)) else 0) := by
  rw [TauCeti.Probability.expMeasure_eq_withDensity lam]
  refine withDensity_congr_ae ?_
  have h0 : ({(0 : ℝ)} : Set ℝ)ᶜ ∈ ae volume := by
    rw [mem_ae_iff, compl_compl, Real.volume_singleton]
  filter_upwards [h0] with x hx
  rw [mem_compl_iff, mem_singleton_iff] at hx
  rw [ProbabilityTheory.exponentialPDF_eq]
  rcases lt_or_gt_of_ne hx with hneg | hpos
  · simp [hneg.not_ge, hneg.not_gt]
  · simp [hpos, hpos.le]

/-- Strict monotonicity of the open-support exponential density on $(0, \infty)$. -/
private lemma strictAntiOn_expDensity_Ioi {lam : ℝ} (hlam : 0 < lam) :
    StrictAntiOn (fun x : ℝ ↦ if 0 < x then lam * Real.exp (-(lam * x)) else 0) (Ioi 0) := by
  intro x hx y hy hxy
  dsimp only; rw [ite_eq_left (mem_Ioi.mp hy), ite_eq_left (mem_Ioi.mp hx)]
  exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by nlinarith)) hlam

/-- For $k > 0$ and $\lambda > 0$, pushing forward $\mathrm{Exp}(\lambda)$ under $x \mapsto k e^x$
yields $\mathrm{Pareto}(k, \lambda)$. -/
theorem expMeasure_map_mul_exp_eq_paretoMeasure {k lam : ℝ} (hk : 0 < k) (hlam : 0 < lam) :
    (ProbabilityTheory.expMeasure lam).map (fun x ↦ k * Real.exp x) =
      ProbabilityTheory.paretoMeasure k lam := by
  have : IsProbabilityMeasure (ProbabilityTheory.expMeasure lam) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure hlam
  have : IsProbabilityMeasure (ProbabilityTheory.paretoMeasure k lam) :=
    ProbabilityTheory.isProbabilityMeasure_paretoMeasure hk hlam
  have hmeas : Measurable (fun x : ℝ ↦ k * Real.exp x) := by fun_prop
  have : IsProbabilityMeasure ((ProbabilityTheory.expMeasure lam).map (fun x ↦ k * Real.exp x)) :=
    Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable |>.mpr inferInstance
  have hpre : ∀ {y : ℝ}, 0 < y →
      (fun x : ℝ ↦ k * Real.exp x) ⁻¹' Iic y = Iic (Real.log (y / k)) := by
    intro y hy0; ext x; simp only [mem_preimage, mem_Iic, ← le_div_iff₀' hk]
    exact ⟨fun h ↦ by simpa using Real.log_le_log (Real.exp_pos x) h,
      fun h ↦ by simpa [Real.exp_log (div_pos hy0 hk)] using Real.exp_le_exp.mpr h⟩
  refine Measure.eq_of_cdf _ _ (StieltjesFunction.ext fun y ↦ ?_)
  rw [TauCeti.Probability.cdf_paretoMeasure_eq hk hlam y, cdf_eq_real,
    Measure.real, Measure.map_apply hmeas measurableSet_Iic]
  by_cases hyk : y < k
  · rw [ite_eq_left hyk]
    rcases le_or_gt y 0 with hy0 | hy0
    · have hempty : (fun x : ℝ ↦ k * Real.exp x) ⁻¹' Iic y = ∅ := by
        ext x; simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_le]
        exact hy0.trans_lt (mul_pos hk (Real.exp_pos x))
      simp [hempty]
    · have hlog_neg : Real.log (y / k) < 0 :=
        Real.log_neg (div_pos hy0 hk) ((div_lt_one hk).mpr hyk)
      have hcdf := ProbabilityTheory.cdf_expMeasure_eq hlam (Real.log (y / k))
      rw [ite_eq_right (not_le.mpr hlog_neg), cdf_eq_real, Measure.real] at hcdf
      rw [hpre hy0, hcdf]
  · rw [ite_eq_right hyk]; push Not at hyk
    have hy0 : 0 < y := hk.trans_le hyk
    have hcdf := ProbabilityTheory.cdf_expMeasure_eq hlam (Real.log (y / k))
    rw [ite_eq_left (Real.log_nonneg ((one_le_div hk).mpr hyk)), cdf_eq_real, Measure.real] at hcdf
    rw [hpre hy0, hcdf, Real.rpow_def_of_pos (div_pos hk hy0),
      show k / y = (y / k)⁻¹ from (inv_div y k).symm, Real.log_inv]
    ring_nf

/-- The $p$-mean moment domain of $\mathrm{Pareto}(k, \lambda)$ ($k > 0$, $\lambda > 0$) is
$[1, 1 + \lambda)$. -/
theorem pMeanDomain_paretoMeasure {k lam : ℝ} (hk : 0 < k) (hlam : 0 < lam) :
    pMeanDomain (ProbabilityTheory.paretoMeasure k lam) = Ico 1 (1 + lam) := by
  ext p; rw [mem_pMeanDomain_iff, mem_Ico]
  refine and_congr_right fun _ ↦ ?_
  have hae : (fun x : ℝ ↦ |x| ^ (p - 1)) =ᵐ[ProbabilityTheory.paretoMeasure k lam]
      fun x : ℝ ↦ x ^ (p - 1) := by
    filter_upwards [TauCeti.Probability.ae_paretoMeasure_mem_Ici k lam] with x hx
    rw [abs_of_pos (hk.trans_le hx)]
  rw [integrable_congr hae, TauCeti.Probability.integrable_rpow_paretoMeasure_iff hk hlam]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- For all $k > 0$ and $\lambda > 0$, $\mathrm{Pareto}(k, \lambda)$ is truly positively skewed
with boundary mode $k$, obtained directly as the convex pushforward $k e^X$ of
$X \sim \mathrm{Exp}(\lambda)$. -/
theorem isTrulyPositivelySkewed_paretoMeasure {k lam : ℝ} (hk : 0 < k) (hlam : 0 < lam) :
    IsTrulyPositivelySkewed (ProbabilityTheory.paretoMeasure k lam) k := by
  have : IsProbabilityMeasure (ProbabilityTheory.expMeasure lam) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure hlam
  let u : ℝ → ℝ := fun x ↦ k * Real.exp x
  have hu_conv : ConvexOn ℝ (Ioi 0) u :=
    (convexOn_exp.subset (subset_univ _) (convex_Ioi 0)).smul hk.le
  have hu_mono : StrictMonoOn u (Ioi 0) :=
    (Real.exp_strictMono.const_mul hk).strictMonoOn (Ioi 0)
  have hmap := expMeasure_map_mul_exp_eq_paretoMeasure hk hlam
  have hdom_int : (interior (pMeanDomain ((ProbabilityTheory.expMeasure lam).map u))).Nonempty := by
    rw [hmap, pMeanDomain_paretoMeasure hk hlam, interior_Ico]
    exact ⟨1 + lam / 2, by linarith, by linarith⟩
  have hsInf : sInf (u '' Ioi 0) = k := by
    simpa [u] using csInf_image_of_continuous_strictMonoOn nonempty_Ioi Subset.rfl
      self_mem_nhdsWithin (by fun_prop) hu_mono
  have hres := isTrulyPositivelySkewed_map_of_strictAntiOn_convexOn_Ioi
    (expMeasure_eq_withDensity_Ioi lam)
    (fun x hx ↦ ite_eq_right (not_lt.mpr hx))
    (fun x hx ↦ by rw [ite_eq_left hx]; positivity)
    (strictAntiOn_expDensity_Ioi hlam) hu_conv hu_mono hdom_int
  rwa [hmap, hsInf] at hres

/-- For $\lambda > 0$, pushing forward $\mathrm{Exp}(\lambda)$ under $x \mapsto x^2$ yields
$\mathrm{Weibull}(1/2, 1/\lambda^2)$. -/
theorem expMeasure_map_sq_eq_weibullMeasure_half {lam : ℝ} (hlam : 0 < lam) :
    (ProbabilityTheory.expMeasure lam).map (fun x ↦ x ^ 2) =
      TauCeti.Probability.weibullMeasure (1 / 2) (1 / lam ^ 2) := by
  have : IsProbabilityMeasure (ProbabilityTheory.expMeasure lam) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure hlam
  have hscale : 0 < 1 / lam ^ 2 := by positivity
  have : IsProbabilityMeasure (TauCeti.Probability.weibullMeasure (1 / 2) (1 / lam ^ 2)) :=
    TauCeti.Probability.isProbabilityMeasure_weibullMeasure (by norm_num) hscale
  have hmeas : Measurable (fun x : ℝ ↦ x ^ 2) := by fun_prop
  have : IsProbabilityMeasure ((ProbabilityTheory.expMeasure lam).map (fun x ↦ x ^ 2)) :=
    Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable |>.mpr inferInstance
  have hae_pos : ∀ᵐ x ∂ProbabilityTheory.expMeasure lam, 0 < x :=
    TauCeti.Probability.ae_pos_expMeasure lam
  refine Measure.eq_of_cdf _ _ (StieltjesFunction.ext fun y ↦ ?_)
  rw [TauCeti.Probability.cdf_weibullMeasure_eq (by norm_num) hscale y, cdf_eq_real,
    Measure.real, Measure.map_apply hmeas measurableSet_Iic]
  by_cases hy0 : y ≤ 0
  · rw [ite_eq_left hy0]
    have hnull : ProbabilityTheory.expMeasure lam ((fun x : ℝ ↦ x ^ 2) ⁻¹' Iic y) = 0 := by
      refine measure_mono_null (fun x hx ↦ ?_) (ae_iff.mp hae_pos)
      simp only [mem_preimage, mem_Iic] at hx
      simp only [Set.mem_ofPred_eq, not_lt]
      by_contra hx_pos; push Not at hx_pos; nlinarith [sq_pos_of_pos hx_pos]
    simp [hnull]
  · rw [ite_eq_right hy0]; push Not at hy0
    have hpre_ae : ((fun x : ℝ ↦ x ^ 2) ⁻¹' Iic y : Set ℝ) =ᵐ[ProbabilityTheory.expMeasure lam]
        Iic (Real.sqrt y) := by
      filter_upwards [hae_pos] with x hx
      simp only [mem_preimage, mem_Iic]
      exact ⟨Real.le_sqrt_of_sq_le, fun h ↦ by
        simpa [sq, Real.mul_self_sqrt hy0.le] using mul_self_le_mul_self hx.le h⟩
    rw [measure_congr hpre_ae]
    have hcdf := ProbabilityTheory.cdf_expMeasure_eq hlam (Real.sqrt y)
    rw [ite_eq_left (Real.sqrt_nonneg y), cdf_eq_real, Measure.real] at hcdf
    rw [hcdf]; congr 1; congr 1; rw [neg_inj]
    rw [show y / (1 / lam ^ 2) = y * lam ^ 2 by field_simp,
      Real.mul_rpow hy0.le (sq_nonneg lam), ← Real.sqrt_eq_rpow,
      show (lam ^ 2) ^ (1 / 2 : ℝ) = lam by rw [← Real.sqrt_eq_rpow, Real.sqrt_sq hlam.le],
      mul_comm]

/-- For every $\lambda > 0$, $\mathrm{Weibull}(1/2, 1/\lambda^2)$ is truly positively skewed with
boundary mode $0$, obtained directly as the convex pushforward $X^2$ of
$X \sim \mathrm{Exp}(\lambda)$. -/
theorem isTrulyPositivelySkewed_weibullMeasure_half {lam : ℝ} (hlam : 0 < lam) :
    IsTrulyPositivelySkewed (TauCeti.Probability.weibullMeasure (1 / 2) (1 / lam ^ 2)) 0 := by
  have : IsProbabilityMeasure (ProbabilityTheory.expMeasure lam) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure hlam
  let u : ℝ → ℝ := fun x ↦ x ^ 2
  have hu_conv : ConvexOn ℝ (Ioi 0) u :=
    (convexOn_pow 2).subset Ioi_subset_Ici_self (convex_Ioi 0)
  have hu_mono : StrictMonoOn u (Ioi 0) := fun x hx y _ hxy ↦
    pow_lt_pow_left₀ hxy (mem_Ioi.mp hx).le (by norm_num)
  have hmap := expMeasure_map_sq_eq_weibullMeasure_half hlam
  have hscale : 0 < 1 / lam ^ 2 := by positivity
  have hdom_eq : pMeanDomain (TauCeti.Probability.weibullMeasure (1 / 2) (1 / lam ^ 2)) =
      Ici 1 := by
    ext p; rw [mem_pMeanDomain_iff, mem_Ici]
    refine ⟨And.left, fun hp1 ↦ ⟨hp1, ?_⟩⟩
    have hae : (fun x : ℝ ↦ |x| ^ (p - 1)) =ᵐ[TauCeti.Probability.weibullMeasure (1 / 2)
        (1 / lam ^ 2)] fun x : ℝ ↦ x ^ (p - 1) := by
      filter_upwards [TauCeti.Probability.ae_pos_weibullMeasure (1 / 2) (1 / lam ^ 2)] with x hx
      rw [abs_of_pos hx]
    rw [integrable_congr hae,
      TauCeti.Probability.integrable_rpow_weibullMeasure_iff (by norm_num) hscale]
    linarith
  have hdom_int : (interior (pMeanDomain ((ProbabilityTheory.expMeasure lam).map u))).Nonempty := by
    rw [hmap, hdom_eq, interior_Ici]; exact ⟨2, by norm_num⟩
  have hsInf : sInf (u '' Ioi 0) = 0 := by
    simpa [u] using csInf_image_of_continuous_strictMonoOn nonempty_Ioi Subset.rfl
      self_mem_nhdsWithin (by fun_prop) hu_mono
  have hres := isTrulyPositivelySkewed_map_of_strictAntiOn_convexOn_Ioi
    (expMeasure_eq_withDensity_Ioi lam)
    (fun x hx ↦ ite_eq_right (not_lt.mpr hx))
    (fun x hx ↦ by rw [ite_eq_left hx]; positivity)
    (strictAntiOn_expDensity_Ioi hlam) hu_conv hu_mono hdom_int
  rwa [hmap, hsInf] at hres

end Papers.arxiv_2209_11139

end
