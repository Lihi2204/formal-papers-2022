/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Behr, Georg Dolzmann, Klaus Hackl,
   Ghina Jezdan, "Analytical and numerical relaxation results for models in soil mechanics",
   arXiv:2212.11783 (arXiv:2212.11783v1), https://arxiv.org/abs/2212.11783, DOI:
   https://doi.org/10.1007/s00161-023-01225-9. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.LocalConvexity

import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Convex Analysis Appendix (`arXiv:2212.11783`)

Formalization of Appendix A (Convex analysis) from Behr, Dolzmann, Hackl, and Jezdan,
*Analytical and numerical relaxation results for models in soil mechanics* (`arXiv:2212.11783v1`,
lines 873--918):

1. **Local convexity and local subdifferential** (Definition 1 and surrounding remarks, lines
   879--883): Euclidean specialization of `Convex.IsLocallyConvexOn` and
   `Convex.localInnerSubdifferential`, embedding of the global Fenchel--Rockafellar subdifferential
   `TauCeti.subdifferential (innerₗ E) _ x ⊆ Convex.localInnerSubdifferential f Ω x`, gradient
   singleton containment `Convex.localInnerSubdifferential f Ω x ⊆ {g}`, and a concrete witness
   showing `f y = -‖y‖ ^ 2` on `EuclideanSpace ℝ (Fin 2)` has gradient `0` at `0` yet empty local
   subdifferential at `0`.
2. **One-dimensional `C¹` transition gluing** (`\label{lem:C1TranstionsConvex}`, lines 888--890):
   `Set.indicator (Ico a 0) f_a + Set.indicator (Icc 0 b) f_b` is `C¹` and convex on `[a, b]` when
   `f_a` and `f_b` are convex and `C¹` on `[a, 0]` and `[0, b]` with matching values and one-sided
   derivatives at `0`.
3. **Differentiable union across a convex closure** (`\label{lem:ConvexUnionSets}`, lines 893--895):
   if `B` and `C` are open with `C` convex, `f` is locally convex on `B ∪ C`, and `f` is `C¹`
   (or merely admits a gradient) on `interior (B ∪ closure C)`, then `f` is locally convex on
   `interior (B ∪ closure C)` (generalizing `Disjoint B C` and `ℝ^d`).
4. **Local convexity vs. local subgradients** (`\label{lem:LocallyConvexLocalSubgradient}`,
   lines 897--904): equivalence of local convexity at `x ∈ Ω` and local nonemptiness of
   `Convex.localInnerSubdifferential` on a neighborhood ball around `x`, generalized from `d ≥ 2` to
   any real Hilbert space.
5. **Overlapping-interval and local-to-global gluing** (`\label{lem:GlueingConvexFunctions}` and
   `\label{lem:LocallyConvexIsGloballyConvex}`, lines 907--913): convexity on `[a₁, b₂]` from
   convexity on overlapping closed subintervals `[a₁, a₂]` and `[b₁, b₂]`, convexity along
   segments inside `Ω`, and global convexity on convex domains.
6. **Global convex minorant extension and non-vacuity witness**
   (`\label{lem:ConvexityOnConvexSubsetSufficient}`, lines 915--917): convexity on a convex subset
   `Ω` extends to `Set.univ` in the presence of a global convex minorant `g ≤ f` agreeing with `f`
   outside `Ω`, illustrated on `EuclideanSpace ℝ (Fin 2)` by the `C¹` radially truncated quadratic
   `VariationalPlasticity.radiallyTruncatedQuad`.

## Main declarations

* `VariationalPlasticity.isLocallyConvexOn_euclidean_iff`,
  `VariationalPlasticity.mem_localInnerSubdifferential_euclidean_iff`.
* `VariationalPlasticity.subdifferential_subset_localInnerSubdifferential`,
  `VariationalPlasticity.localInnerSubdifferential_subset_singleton_gradient`,
  `VariationalPlasticity.empty_localInnerSubdifferential_negNormSq_zero`.
* `VariationalPlasticity.indicator_Ico_add_Icc_eqOn_Icc`,
  `VariationalPlasticity.contDiffOn_one_Icc_c1_transition`,
  `VariationalPlasticity.convexOn_Icc_c1_transition`.
* `VariationalPlasticity.isLocallyConvexOn_interior_union_closure_c1`,
  `VariationalPlasticity.isLocallyConvexOn_interior_union_closure_hasGradientAt`.
* `VariationalPlasticity.isLocallyConvexAt_iff_ball_nonempty_localInnerSubdifferential`.
* `VariationalPlasticity.convexOn_Icc_of_overlap`.
* `VariationalPlasticity.convexOn_segment_of_isLocallyConvexOn_euclid`,
  `VariationalPlasticity.convexOn_of_convex_isLocallyConvexOn`.
* `VariationalPlasticity.convexOn_univ_of_convexOn_minorant`.
* `VariationalPlasticity.radiallyTruncatedQuad`,
  `VariationalPlasticity.radiallyTruncatedQuad_def`,
  `VariationalPlasticity.radiallyTruncatedQuad_eq_zero_of_norm_le_one`,
  `VariationalPlasticity.radiallyTruncatedQuad_eq_sq_of_one_lt_norm_le_two`,
  `VariationalPlasticity.radiallyTruncatedQuad_eq_linear_of_two_lt_norm`,
  `VariationalPlasticity.contDiff_one_radiallyTruncatedQuad`,
  `VariationalPlasticity.convexOn_univ_radiallyTruncatedQuad`.

## Source correspondence

Read against `Behr_ea_2022.tex` (`arXiv:2212.11783v1`, Appendix A,
lines 873--918):
* Definition 1 (lines 879--881): `isLocallyConvexOn_euclidean_iff`,
  `mem_localInnerSubdifferential_euclidean_iff`.
* Line 883 remark: `subdifferential_subset_localInnerSubdifferential`,
  `localInnerSubdifferential_subset_singleton_gradient`,
  `empty_localInnerSubdifferential_negNormSq_zero`.
* `\label{lem:C1TranstionsConvex}` (lines 888--890): `indicator_Ico_add_Icc_eqOn_Icc`,
  `contDiffOn_one_Icc_c1_transition`, `convexOn_Icc_c1_transition`. Note that `C¹` gluing
  (`contDiffOn_one_Icc_c1_transition`) does not require convexity of `f_a` and `f_b`.
* `\label{lem:ConvexUnionSets}` (lines 893--895): `isLocallyConvexOn_interior_union_closure_c1`,
  `isLocallyConvexOn_interior_union_closure_hasGradientAt`. Generalizes the paper's `ℝ^d`
  setting and drops the unused `Disjoint B C` hypothesis.
* `\label{lem:LocallyConvexLocalSubgradient}` (lines 897--904):
  `isLocallyConvexAt_iff_ball_nonempty_localInnerSubdifferential`. Generalizes `d ≥ 2` on `ℝ^d` to
  any real Hilbert space (without requiring an unused `2 ≤ d` or `IsOpen Ω` hypothesis).
* `\label{lem:GlueingConvexFunctions}` (lines 907--909): `convexOn_Icc_of_overlap`.
* `\label{lem:LocallyConvexIsGloballyConvex}` (lines 911--913):
  `convexOn_segment_of_isLocallyConvexOn_euclid`, `convexOn_of_convex_isLocallyConvexOn` (omitting
  the redundant `IsOpen Ω` hypothesis since `Convex.IsLocallyConvexOn` already provides open
  balls inside `Ω`).
* `\label{lem:ConvexityOnConvexSubsetSufficient}` (lines 915--917):
  `convexOn_univ_of_convexOn_minorant`, together with the concrete non-vacuity witness
  `radiallyTruncatedQuad`, `contDiff_one_radiallyTruncatedQuad`, and
  `convexOn_univ_radiallyTruncatedQuad`.
-/

@[expose] public section

namespace Papers.arxiv_2212_11783.VariationalPlasticity

open Filter Set Topology
open scoped InnerProductSpace

/-! ### 1. Local Convexity and Local Subdifferentials -/

section DefinitionAndRemarks

/-- Euclidean characterization of local convexity on `Ω ⊆ EuclideanSpace ℝ (Fin d)`: every `x ∈ Ω`
admits an open ball `Metric.ball x r ⊆ Ω` on which `f` is convex. -/
theorem isLocallyConvexOn_euclidean_iff {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {f : EuclideanSpace ℝ (Fin d) → ℝ} :
    Convex.IsLocallyConvexOn Ω f ↔
      ∀ x ∈ Ω, ∃ r > 0, Metric.ball x r ⊆ Ω ∧ ConvexOn ℝ (Metric.ball x r) f :=
  Convex.isLocallyConvexOn_iff

/-- Euclidean characterization of the local subdifferential `∂_loc f(x)`: `v` belongs to
`Convex.localInnerSubdifferential f Ω x` iff `f y ≥ f x + ⟪v, y - x⟫_ℝ` on some ball
`Metric.ball x r ⊆ Ω`. -/
theorem mem_localInnerSubdifferential_euclidean_iff {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {x v : EuclideanSpace ℝ (Fin d)} :
    v ∈ Convex.localInnerSubdifferential f Ω x ↔
      ∃ r > 0, Metric.ball x r ⊆ Ω ∧ ∀ y ∈ Metric.ball x r, f x + ⟪v, y - x⟫_ℝ ≤ f y :=
  Convex.mem_localInnerSubdifferential_iff

/-- Every global subgradient in `TauCeti.subdifferential (innerₗ E) _ x` lies in
`Convex.localInnerSubdifferential f Ω x` when `Ω` is open at `x ∈ Ω`. -/
theorem subdifferential_subset_localInnerSubdifferential {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → ℝ} {Ω : Set E} (hΩ : IsOpen Ω) {x : E} (hx : x ∈ Ω) :
    TauCeti.subdifferential (innerₗ E) (fun y ↦ (f y : EReal)) x ⊆
      Convex.localInnerSubdifferential f Ω x :=
  Convex.subset_localInnerSubdifferential hΩ hx

/-- If `f` has gradient `g` at `x` on a real Hilbert space, then every local subgradient of `f`
at `x` equals `g`. -/
theorem localInnerSubdifferential_subset_singleton_gradient {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} {Ω : Set E} {x g : E} (hg : HasGradientAt f g x) :
    Convex.localInnerSubdifferential f Ω x ⊆ {g} :=
  Convex.localInnerSubdifferential_subset_singleton_gradient hg

/-- Witness showing that differentiability does not prevent an empty local subdifferential:
`f y = -‖y‖ ^ 2` on `EuclideanSpace ℝ (Fin 2)` has gradient `0` at `0`, yet its local
subdifferential at `0` on `Set.univ` is empty. -/
theorem empty_localInnerSubdifferential_negNormSq_zero :
    HasGradientAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ -‖y‖ ^ 2) 0 0 ∧
      Convex.localInnerSubdifferential
        (fun y : EuclideanSpace ℝ (Fin 2) ↦ -‖y‖ ^ 2) Set.univ 0 = ∅ := by
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ -‖y‖ ^ 2
  have hf_fderiv : HasFDerivAt f (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) 0 := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    refine Asymptotics.IsLittleO.of_bound fun ε hε ↦ ?_
    filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin 2)) hε] with h hh
    rw [Metric.mem_ball, dist_zero_right] at hh
    have hbd : ‖f (0 + h) - f 0 - (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) h‖ ≤ ε * ‖h‖ := by
      simp only [f, zero_add, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        neg_zero, sub_zero, zero_apply, Real.norm_eq_abs, abs_neg, abs_pow, abs_norm]
      calc ‖h‖ ^ 2 = ‖h‖ * ‖h‖ := sq ‖h‖
        _ ≤ ε * ‖h‖ := mul_le_mul_of_nonneg_right hh.le (norm_nonneg h)
    exact hbd
  have hg : HasGradientAt f 0 0 := by
    rw [hasGradientAt_iff_hasFDerivAt, map_zero]
    exact hf_fderiv
  refine ⟨hg, Set.eq_empty_iff_forall_notMem.mpr fun v hv ↦ ?_⟩
  have hv0 : v = 0 := by
    have hsub := localInnerSubdifferential_subset_singleton_gradient hg hv
    rwa [Set.mem_singleton_iff] at hsub
  subst hv0
  rw [Convex.mem_localInnerSubdifferential_iff] at hv
  obtain ⟨r, hr, _, hsub⟩ := hv
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  let y : EuclideanSpace ℝ (Fin 2) := (r / 2) • e₀
  have hy_norm : ‖y‖ = r / 2 := by
    simp [y, norm_smul, he₀_norm, Real.norm_of_nonneg (half_pos hr).le]
  have hy_ball : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r := by
    rw [Metric.mem_ball, dist_zero_right, hy_norm]
    exact half_lt_self hr
  have hineq := hsub y hy_ball
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero,
    inner_zero_left, add_zero, hy_norm] at hineq
  have hr2 : 0 < (r / 2) ^ 2 := sq_pos_of_pos (half_pos hr)
  linarith

end DefinitionAndRemarks

/-! ### 2. One-Dimensional `C¹` Transition Gluing -/

section OneDimTransition

/-- On `[a, b]`, the indicator combination `f_a χ_{[a,0)} + f_b χ_{[0,b]}` agrees with the
piecewise function `if x ≤ 0 then f_a x else f_b x` whenever `f_a 0 = f_b 0`. -/
theorem indicator_Ico_add_Icc_eqOn_Icc {a b : ℝ} {f_a f_b : ℝ → ℝ} (hval : f_a 0 = f_b 0) :
    Set.EqOn (Set.indicator (Ico a 0) f_a + Set.indicator (Icc 0 b) f_b)
      (fun x ↦ if x ≤ 0 then f_a x else f_b x) (Icc a b) := by
  intro x hx
  simp only [Pi.add_apply]
  rcases lt_trichotomy x 0 with hx0 | rfl | hx0
  · have hxL : x ∈ Ico a 0 := ⟨hx.1, hx0⟩
    have hxR : x ∉ Icc 0 b := fun h ↦ not_le.mpr hx0 h.1
    rw [Set.indicator_of_mem hxL, Set.indicator_of_notMem hxR, add_zero]
    simp [hx0.le]
  · have hxL : (0 : ℝ) ∉ Ico a 0 := fun h ↦ lt_irrefl (0 : ℝ) h.2
    have hxR : (0 : ℝ) ∈ Icc 0 b := ⟨le_rfl, hx.2⟩
    rw [Set.indicator_of_notMem hxL, Set.indicator_of_mem hxR, zero_add]
    simp [hval]
  · have hxL : x ∉ Ico a 0 := fun h ↦ not_lt.mpr hx0.le h.2
    have hxR : x ∈ Icc 0 b := ⟨hx0.le, hx.2⟩
    rw [Set.indicator_of_notMem hxL, Set.indicator_of_mem hxR, zero_add]
    simp [not_le.mpr hx0]

/-- `C¹` gluing across `0`: if `f_a` is `C¹` on `[a, 0]` and `f_b` is `C¹` on `[0, b]` (`a < 0 < b`)
with `f_a 0 = f_b 0` and matching one-sided derivatives at `0`, then
`f_a χ_{[a,0)} + f_b χ_{[0,b]}` is `C¹` on `[a, b]` (without requiring convexity). -/
theorem contDiffOn_one_Icc_c1_transition {a b : ℝ} {f_a f_b : ℝ → ℝ}
    (ha : a < 0) (hb : 0 < b)
    (hfa_c1 : ContDiffOn ℝ 1 f_a (Icc a 0)) (hfb_c1 : ContDiffOn ℝ 1 f_b (Icc 0 b))
    (hval : f_a 0 = f_b 0)
    (hder : derivWithin f_a (Icc a 0) 0 = derivWithin f_b (Icc 0 b) 0) :
    ContDiffOn ℝ 1 (Set.indicator (Ico a 0) f_a + Set.indicator (Icc 0 b) f_b) (Icc a b) := by
  have hpiece := Convex.contDiffOn_one_Icc_piecewise ha hb hfa_c1 hfb_c1 hval hder
  exact hpiece.congr (indicator_Ico_add_Icc_eqOn_Icc hval)

/-- Convex gluing across `0`: if `f_a` is `C¹` and convex on `[a, 0]` and `f_b` is `C¹` and convex
on `[0, b]` (`a < 0 < b`) with `f_a 0 = f_b 0` and matching one-sided derivatives at `0`, then
`f_a χ_{[a,0)} + f_b χ_{[0,b]}` is convex on `[a, b]`. -/
theorem convexOn_Icc_c1_transition {a b : ℝ} {f_a f_b : ℝ → ℝ}
    (ha : a < 0) (hb : 0 < b)
    (hfa_c1 : ContDiffOn ℝ 1 f_a (Icc a 0)) (hfb_c1 : ContDiffOn ℝ 1 f_b (Icc 0 b))
    (hfa_conv : ConvexOn ℝ (Icc a 0) f_a) (hfb_conv : ConvexOn ℝ (Icc 0 b) f_b)
    (hval : f_a 0 = f_b 0)
    (hder : derivWithin f_a (Icc a 0) 0 = derivWithin f_b (Icc 0 b) 0) :
    ConvexOn ℝ (Icc a b) (Set.indicator (Ico a 0) f_a + Set.indicator (Icc 0 b) f_b) := by
  have hda : HasDerivWithinAt f_a (derivWithin f_a (Icc a 0) 0) (Icc a 0) 0 :=
    ((hfa_c1.differentiableOn one_ne_zero) 0 (right_mem_Icc.mpr ha.le)).hasDerivWithinAt
  have hdb : HasDerivWithinAt f_b (derivWithin f_b (Icc 0 b) 0) (Icc 0 b) 0 :=
    ((hfb_c1.differentiableOn one_ne_zero) 0 (left_mem_Icc.mpr hb.le)).hasDerivWithinAt
  have hpiece := Convex.convexOn_Icc_piecewise ha hb hfa_conv hfb_conv hval hda hdb hder.le
  exact hpiece.congr (indicator_Ico_add_Icc_eqOn_Icc hval).symm

end OneDimTransition

/-! ### 3. Union Across a Convex Closure and Local Subdifferential Criterion -/

section UnionAndSubgradientCriterion

/-- **Differentiable union across a convex closure**: if `B` and `C` are open sets in a real
normed space with `C` convex, `f` is continuous and locally convex on `B ∪ C`, and `f` is `C¹` on
`interior (B ∪ closure C)`, then `f` is locally convex on `interior (B ∪ closure C)`. -/
theorem isLocallyConvexOn_interior_union_closure_c1 {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {B C : Set E} {f : E → ℝ}
    (hB : IsOpen B) (hC : IsOpen C) (hCconv : Convex ℝ C)
    (hcont : Continuous f) (hloc : Convex.IsLocallyConvexOn (B ∪ C) f)
    (hc1 : ContDiffOn ℝ 1 f (interior (B ∪ closure C))) :
    Convex.IsLocallyConvexOn (interior (B ∪ closure C)) f :=
  Convex.isLocallyConvexOn_interior_union_closure_of_contDiffOn hB hC hCconv hcont hloc hc1

/-- Hilbert-space gradient version of the differentiable union across a convex closure: if `B` and
`C` are open sets with `C` convex, `f` is locally convex on `B ∪ C`, and `f` has gradient `g x` at
every `x ∈ interior (B ∪ closure C)`, then `f` is locally convex on
`interior (B ∪ closure C)`. -/
theorem isLocallyConvexOn_interior_union_closure_hasGradientAt {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {B C : Set E} {f : E → ℝ} {g : E → E}
    (hB : IsOpen B) (hC : IsOpen C) (hCconv : Convex ℝ C)
    (hloc : Convex.IsLocallyConvexOn (B ∪ C) f)
    (hg : ∀ x ∈ interior (B ∪ closure C), HasGradientAt f (g x) x) :
    Convex.IsLocallyConvexOn (interior (B ∪ closure C)) f :=
  Convex.isLocallyConvexOn_interior_union_closure hB hC hCconv
    (fun x hx ↦ (hg x hx).differentiableAt.continuousAt.continuousWithinAt)
    hloc (fun x hx ↦ (hg x hx).differentiableAt)

/-- **Local convexity vs. local subgradients**: on any real Hilbert space, a continuous function `f`
on `Ω` is convex on a ball `Metric.ball x r ⊆ Ω` iff `Convex.localInnerSubdifferential f Ω` is
nonempty at every point of some ball `Metric.ball x r ⊆ Ω`. -/
theorem isLocallyConvexAt_iff_ball_nonempty_localInnerSubdifferential {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {Ω : Set E} {f : E → ℝ} (hcont : ContinuousOn f Ω) {x : E} :
    (∃ r > 0, Metric.ball x r ⊆ Ω ∧ ConvexOn ℝ (Metric.ball x r) f) ↔
      ∃ r > 0, Metric.ball x r ⊆ Ω ∧
        ∀ y ∈ Metric.ball x r, (Convex.localInnerSubdifferential f Ω y).Nonempty :=
  Convex.isLocallyConvexAt_iff_ball_nonempty_localInnerSubdifferential hcont

end UnionAndSubgradientCriterion

/-! ### 4. Overlapping Intervals, Local-to-Global Convexity, and Minorant Extension -/

section GluingAndMinorant

/-- **Overlapping-interval convex gluing**: if `a₁ < b₁ < a₂ < b₂` and `f` is continuous on
`[a₁, b₂]` and convex on `[a₁, a₂]` and `[b₁, b₂]`, then `f` is convex on `[a₁, b₂]`. -/
theorem convexOn_Icc_of_overlap {f : ℝ → ℝ} {a₁ b₁ a₂ b₂ : ℝ}
    (ha₁b₁ : a₁ < b₁) (hb₁a₂ : b₁ < a₂) (ha₂b₂ : a₂ < b₂)
    (hcont : ContinuousOn f (Icc a₁ b₂))
    (h₁ : ConvexOn ℝ (Icc a₁ a₂) f) (h₂ : ConvexOn ℝ (Icc b₁ b₂) f) :
    ConvexOn ℝ (Icc a₁ b₂) f :=
  Convex.convexOn_Icc_of_convexOn_Icc_overlap ha₁b₁ hb₁a₂ ha₂b₂ hcont h₁ h₂

/-- **Local convexity implies convexity along segments**: if `f` is continuous and locally convex
on `Ω ⊆ EuclideanSpace ℝ (Fin d)` and `segment ℝ a b ⊆ Ω`, then `f` is convex on `segment ℝ a b`
and satisfies `f (t • a + (1 - t) • b) ≤ t * f a + (1 - t) * f b` for all `t ∈ [0, 1]`. -/
theorem convexOn_segment_of_isLocallyConvexOn_euclid {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hcont : ContinuousOn f Ω) (hloc : Convex.IsLocallyConvexOn Ω f)
    {a b : EuclideanSpace ℝ (Fin d)} (hseg : segment ℝ a b ⊆ Ω) :
    ConvexOn ℝ (segment ℝ a b) f ∧
      ∀ t ∈ Icc (0 : ℝ) 1, f (t • a + (1 - t) • b) ≤ t * f a + (1 - t) * f b := by
  have hconv := Convex.convexOn_segment_of_isLocallyConvexOn hcont hloc hseg
  refine ⟨hconv, fun t ht ↦ ?_⟩
  simpa [smul_eq_mul] using hconv.2 (left_mem_segment ℝ a b) (right_mem_segment ℝ a b)
    ht.1 (sub_nonneg.mpr ht.2) (add_sub_cancel t 1)

/-- **Local convexity implies global convexity on a convex domain**: if `Ω` is convex and `f` is
continuous and locally convex on `Ω`, then `f` is convex on `Ω`. -/
theorem convexOn_of_convex_isLocallyConvexOn {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {Ω : Set E} {f : E → ℝ}
    (hconv : Convex ℝ Ω) (hcont : ContinuousOn f Ω) (hloc : Convex.IsLocallyConvexOn Ω f) :
    ConvexOn ℝ Ω f :=
  Convex.convexOn_of_isLocallyConvexOn hconv hcont hloc

/-- **Convexity on a convex subset via a global convex minorant**: if `Ω` is convex, `f` is
continuous and convex on `Ω`, and `g` is globally convex with `g ≤ f` everywhere and `g = f`
outside `Ω`, then `f` is convex on `Set.univ`. -/
theorem convexOn_univ_of_convexOn_minorant {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {Ω : Set E} {f g : E → ℝ}
    (hΩ : Convex ℝ Ω) (hf_cont : Continuous f) (hf_conv : ConvexOn ℝ Ω f)
    (hg_conv : ConvexOn ℝ Set.univ g) (hle : ∀ x, g x ≤ f x) (heq : ∀ x ∉ Ω, g x = f x) :
    ConvexOn ℝ Set.univ f :=
  Convex.convexOn_univ_of_convexOn_of_minorant hΩ hf_cont hf_conv hg_conv hle heq

end GluingAndMinorant

/-! ### 5. Non-Vacuity Witness via Union Across Closure and Minorant Extension -/

section NonVacuityWitness

private noncomputable def radialC1Profile (t : ℝ) : ℝ :=
  if t ≤ 1 then 0 else if t ≤ 2 then (t - 1) ^ 2 else 2 * t - 3

private lemma contDiff_one_radialC1Profile : ContDiff ℝ 1 radialC1Profile := by
  let φ' : ℝ → ℝ := fun t ↦ min 2 (2 * max 0 (t - 1))
  have hderiv : ∀ t : ℝ, HasDerivAt radialC1Profile (φ' t) t := by
    intro t
    rcases lt_trichotomy t 1 with ht1 | rfl | ht1
    · have hev : radialC1Profile =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
        filter_upwards [eventually_lt_nhds ht1] with u hu
        simp [radialC1Profile, hu.le]
      have hφ : φ' t = 0 := by simp [φ', max_eq_left (sub_nonpos.mpr ht1.le)]
      rw [hφ]
      exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
    · have hL : HasDerivWithinAt radialC1Profile 0 (Iic 1) 1 := by
        refine (hasDerivAt_const (1 : ℝ) (0 : ℝ)).hasDerivWithinAt.congr ?_
          (by simp [radialC1Profile])
        intro u hu
        simp [radialC1Profile, mem_Iic.mp hu]
      have hR : HasDerivWithinAt radialC1Profile 0 (Icc 1 2) 1 := by
        have hsq : HasDerivAt (fun u : ℝ ↦ (u - 1) ^ 2) (2 * (1 - 1)) 1 := by
          simpa using ((hasDerivAt_id (1 : ℝ)).sub_const 1).fun_pow 2
        rw [sub_self, mul_zero] at hsq
        refine hsq.hasDerivWithinAt.congr ?_ (by simp [radialC1Profile])
        intro u hu
        rcases eq_or_lt_of_le hu.1 with rfl | hu1
        · simp [radialC1Profile]
        · simp [radialC1Profile, not_le.mpr hu1, hu.2]
      have hun : HasDerivWithinAt radialC1Profile 0 (Iic 1 ∪ Icc 1 2) 1 := hL.union hR
      have hsub : Iic (1 : ℝ) ∪ Icc 1 2 = Iic 2 := by
        ext u
        simp only [mem_union, mem_Iic, mem_Icc]
        constructor
        · rintro (h | ⟨_, h⟩) <;> linarith
        · intro h
          rcases le_or_gt u 1 with h1 | h1
          · exact Or.inl h1
          · exact Or.inr ⟨h1.le, h⟩
      rw [hsub] at hun
      have hnhds : Iic (2 : ℝ) ∈ 𝓝 (1 : ℝ) := Iic_mem_nhds (by norm_num)
      have hφ : φ' 1 = 0 := by norm_num [φ']
      rw [hφ]
      exact hun.hasDerivAt hnhds
    · rcases lt_trichotomy t 2 with ht2 | rfl | ht2
      · have hev : radialC1Profile =ᶠ[𝓝 t] fun u ↦ (u - 1) ^ 2 := by
          filter_upwards [Ioo_mem_nhds ht1 ht2] with u hu
          simp [radialC1Profile, not_le.mpr hu.1, hu.2.le]
        have hsq : HasDerivAt (fun u : ℝ ↦ (u - 1) ^ 2) (2 * (t - 1)) t := by
          simpa using ((hasDerivAt_id t).sub_const 1).fun_pow 2
        have hφ : φ' t = 2 * (t - 1) := by
          have h1 : 0 ≤ t - 1 := sub_nonneg.mpr ht1.le
          have h2 : 2 * (t - 1) ≤ 2 := by linarith
          simp [φ', max_eq_right h1, min_eq_right h2]
        rw [hφ]
        exact hsq.congr_of_eventuallyEq hev
      · have hL : HasDerivWithinAt radialC1Profile 2 (Icc 1 2) 2 := by
          have hsq : HasDerivAt (fun u : ℝ ↦ (u - 1) ^ 2) (2 * (2 - 1)) 2 := by
            simpa using ((hasDerivAt_id (2 : ℝ)).sub_const 1).fun_pow 2
          rw [show (2 : ℝ) * (2 - 1) = 2 by norm_num] at hsq
          refine hsq.hasDerivWithinAt.congr ?_ (by norm_num [radialC1Profile])
          intro u hu
          rcases eq_or_lt_of_le hu.1 with rfl | hu1
          · norm_num [radialC1Profile]
          · simp [radialC1Profile, not_le.mpr hu1, hu.2]
        have hR : HasDerivWithinAt radialC1Profile 2 (Ici 2) 2 := by
          have hlin : HasDerivAt (fun u : ℝ ↦ 2 * u - 3) 2 2 := by
            simpa using ((hasDerivAt_id (2 : ℝ)).const_mul 2).sub_const 3
          refine hlin.hasDerivWithinAt.congr ?_ (by norm_num [radialC1Profile])
          intro u hu
          rcases eq_or_lt_of_le hu with rfl | hu2
          · norm_num [radialC1Profile]
          · have hu1 : ¬ u ≤ 1 := by linarith
            simp [radialC1Profile, hu1, not_le.mpr hu2]
        have hun : HasDerivWithinAt radialC1Profile 2 (Icc 1 2 ∪ Ici 2) 2 := hL.union hR
        have hsub : Icc (1 : ℝ) 2 ∪ Ici 2 = Ici 1 := by
          ext u
          simp only [mem_union, mem_Icc, mem_Ici]
          constructor
          · rintro (⟨h, _⟩ | h) <;> linarith
          · intro h
            rcases le_or_gt u 2 with h2 | h2
            · exact Or.inl ⟨h, h2⟩
            · exact Or.inr h2.le
        rw [hsub] at hun
        have hnhds : Ici (1 : ℝ) ∈ 𝓝 (2 : ℝ) := Ici_mem_nhds (by norm_num)
        have hφ : φ' 2 = 2 := by norm_num [φ']
        rw [hφ]
        exact hun.hasDerivAt hnhds
      · have hev : radialC1Profile =ᶠ[𝓝 t] fun u ↦ 2 * u - 3 := by
          filter_upwards [eventually_gt_nhds ht2] with u hu
          have hu1 : ¬ u ≤ 1 := by linarith
          simp [radialC1Profile, hu1, not_le.mpr hu]
        have hlin : HasDerivAt (fun u : ℝ ↦ 2 * u - 3) 2 t := by
          simpa using ((hasDerivAt_id t).const_mul 2).sub_const 3
        have hφ : φ' t = 2 := by
          have h1 : 2 ≤ 2 * max 0 (t - 1) := by
            have h0 : 1 ≤ t - 1 := by linarith
            rw [max_eq_right (by linarith)]
            linarith
          simp [φ', min_eq_left h1]
        rw [hφ]
        exact hlin.congr_of_eventuallyEq hev
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t ↦ (hderiv t).differentiableAt, ?_⟩
  have hderiv_eq : deriv radialC1Profile = φ' := funext fun t ↦ (hderiv t).deriv
  rw [hderiv_eq]
  fun_prop

/-- Concrete radially truncated `C¹` quadratic on `EuclideanSpace ℝ (Fin 2)`: vanishes on the
closed unit ball, equals `(‖y‖ - 1) ^ 2` on the annulus `1 < ‖y‖ ≤ 2`, and equals the conical
tangent extension `2 * ‖y‖ - 3` outside the ball of radius `2`. -/
noncomputable def radiallyTruncatedQuad (y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if ‖y‖ ≤ 1 then 0 else if ‖y‖ ≤ 2 then (‖y‖ - 1) ^ 2 else 2 * ‖y‖ - 3

theorem radiallyTruncatedQuad_def (y : EuclideanSpace ℝ (Fin 2)) :
    radiallyTruncatedQuad y =
      if ‖y‖ ≤ 1 then 0 else if ‖y‖ ≤ 2 then (‖y‖ - 1) ^ 2 else 2 * ‖y‖ - 3 := rfl

theorem radiallyTruncatedQuad_eq_zero_of_norm_le_one {y : EuclideanSpace ℝ (Fin 2)}
    (hy : ‖y‖ ≤ 1) : radiallyTruncatedQuad y = 0 := by
  simp [radiallyTruncatedQuad_def, hy]

theorem radiallyTruncatedQuad_eq_sq_of_one_lt_norm_le_two {y : EuclideanSpace ℝ (Fin 2)}
    (hy1 : 1 < ‖y‖) (hy2 : ‖y‖ ≤ 2) :
    radiallyTruncatedQuad y = (‖y‖ - 1) ^ 2 := by
  simp [radiallyTruncatedQuad_def, not_le.mpr hy1, hy2]

theorem radiallyTruncatedQuad_eq_linear_of_two_lt_norm {y : EuclideanSpace ℝ (Fin 2)}
    (hy : 2 < ‖y‖) : radiallyTruncatedQuad y = 2 * ‖y‖ - 3 := by
  have hy1 : ¬ ‖y‖ ≤ 1 := by linarith
  simp [radiallyTruncatedQuad_def, hy1, not_le.mpr hy]

private lemma radiallyTruncatedQuad_eq_profile :
    radiallyTruncatedQuad = fun y ↦ radialC1Profile ‖y‖ := rfl

/-- `radiallyTruncatedQuad` is `C¹` globally on `EuclideanSpace ℝ (Fin 2)`. -/
theorem contDiff_one_radiallyTruncatedQuad :
    ContDiff ℝ 1 radiallyTruncatedQuad := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : ‖y‖ < 1
  · have hev : radiallyTruncatedQuad =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) := by
      filter_upwards [(continuous_norm.continuousAt (x := y)).eventually (eventually_lt_nhds hy)]
        with z hz
      exact radiallyTruncatedQuad_eq_zero_of_norm_le_one hz.le
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · have hy0 : y ≠ 0 := by
      rintro rfl
      norm_num at hy
    rw [radiallyTruncatedQuad_eq_profile]
    exact (contDiff_one_radialC1Profile.contDiffAt).comp y (contDiffAt_norm ℝ (n := 1) hy0)

/-- Non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` combining
`isLocallyConvexOn_interior_union_closure_c1`, `convexOn_of_convex_isLocallyConvexOn`, and
`convexOn_univ_of_convexOn_minorant`: `radiallyTruncatedQuad` is locally convex on `Metric.ball 0 2`
across the boundary of `Metric.ball 0 1`, and extends to global convexity on `Set.univ` via the
strictly smaller global convex minorant `g y = 2 * ‖y‖ - 3`. -/
theorem convexOn_univ_radiallyTruncatedQuad :
    ConvexOn ℝ Set.univ radiallyTruncatedQuad := by
  let Ω : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 2
  let C : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 1
  let B : Set (EuclideanSpace ℝ (Fin 2)) := {y | 1 < ‖y‖ ∧ ‖y‖ < 2}
  have hC : IsOpen C := Metric.isOpen_ball
  have hCconv : Convex ℝ C := convex_ball 0 1
  have hB : IsOpen B := isOpen_Ioo.preimage continuous_norm
  have h_union : interior (B ∪ closure C) = Ω := by
    have hbc : B ∪ closure C = Ω := by
      ext y
      rw [closure_ball (0 : EuclideanSpace ℝ (Fin 2)) one_ne_zero]
      simp only [B, Ω, mem_union, mem_ofPred_eq, Metric.mem_closedBall, Metric.mem_ball,
        dist_zero_right]
      constructor
      · rintro (⟨_, h2⟩ | h1)
        · exact h2
        · linarith
      · intro h2
        rcases le_or_gt ‖y‖ 1 with h1 | h1
        · exact Or.inr h1
        · exact Or.inl ⟨h1, h2⟩
    rw [hbc, Metric.isOpen_ball.interior_eq]
  have hf_c1 : ContDiff ℝ 1 radiallyTruncatedQuad := contDiff_one_radiallyTruncatedQuad
  have hf_cont : Continuous radiallyTruncatedQuad := hf_c1.continuous
  have hloc_BC : Convex.IsLocallyConvexOn (B ∪ C) radiallyTruncatedQuad := by
    intro x hx
    rcases hx with hxB | hxC
    · have h1 : 1 < ‖x‖ := hxB.1
      have h2 : ‖x‖ < 2 := hxB.2
      let r : ℝ := min (‖x‖ - 1) (2 - ‖x‖)
      have hr : 0 < r := lt_min (sub_pos.mpr h1) (sub_pos.mpr h2)
      have hball_B : Metric.ball x r ⊆ B := by
        intro y hy
        rw [Metric.mem_ball, dist_eq_norm] at hy
        have h_sub : ‖x‖ - ‖y‖ ≤ ‖y - x‖ := by
          have htri : ‖x‖ ≤ ‖y‖ + ‖y - x‖ := by
            calc ‖x‖ = ‖y - (y - x)‖ := by congr 1; abel
              _ ≤ ‖y‖ + ‖y - x‖ := norm_sub_le _ _
          linarith
        have h_add : ‖y‖ - ‖x‖ ≤ ‖y - x‖ := by
          have htri : ‖y‖ ≤ ‖x‖ + ‖y - x‖ := by
            calc ‖y‖ = ‖x + (y - x)‖ := by congr 1; abel
              _ ≤ ‖x‖ + ‖y - x‖ := norm_add_le _ _
          linarith
        have hr1 : r ≤ ‖x‖ - 1 := min_le_left _ _
        have hr2 : r ≤ 2 - ‖x‖ := min_le_right _ _
        exact ⟨by linarith, by linarith⟩
      refine ⟨r, hr, hball_B.trans subset_union_left, convex_ball x r, ?_⟩
      intro u hu v hv a b ha hb hab
      have huB := hball_B hu
      have hvB := hball_B hv
      have huvB := hball_B ((convex_ball x r) hu hv ha hb hab)
      rw [radiallyTruncatedQuad_eq_sq_of_one_lt_norm_le_two huB.1 huB.2.le,
        radiallyTruncatedQuad_eq_sq_of_one_lt_norm_le_two hvB.1 hvB.2.le,
        radiallyTruncatedQuad_eq_sq_of_one_lt_norm_le_two huvB.1 huvB.2.le]
      have hnorm : ‖a • u + b • v‖ - 1 ≤ a * (‖u‖ - 1) + b * (‖v‖ - 1) := by
        have htri := norm_add_le (a • u) (b • v)
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb] at htri
        nlinarith [hab]
      have hsq : (a * (‖u‖ - 1) + b * (‖v‖ - 1)) ^ 2 ≤
          a * (‖u‖ - 1) ^ 2 + b * (‖v‖ - 1) ^ 2 := by
        have hpow := (strictConvexOn_pow (by norm_num : 2 ≤ 2)).convexOn
        simpa [smul_eq_mul] using hpow.2 (mem_Ici.mpr (sub_nonneg.mpr huB.1.le))
          (mem_Ici.mpr (sub_nonneg.mpr hvB.1.le)) ha hb hab
      exact (pow_le_pow_left₀ (sub_nonneg.mpr huvB.1.le) hnorm 2).trans hsq
    · obtain ⟨r, hr, hball_C⟩ := Metric.isOpen_iff.mp hC x hxC
      refine ⟨r, hr, hball_C.trans subset_union_right, convex_ball x r, ?_⟩
      intro u hu v hv a b ha hb hab
      have huC : ‖u‖ ≤ 1 := by
        have := hball_C hu
        rw [Metric.mem_ball, dist_zero_right] at this
        exact this.le
      have hvC : ‖v‖ ≤ 1 := by
        have := hball_C hv
        rw [Metric.mem_ball, dist_zero_right] at this
        exact this.le
      have huvC : ‖a • u + b • v‖ ≤ 1 := by
        have := hball_C ((convex_ball x r) hu hv ha hb hab)
        rw [Metric.mem_ball, dist_zero_right] at this
        exact this.le
      rw [radiallyTruncatedQuad_eq_zero_of_norm_le_one huC,
        radiallyTruncatedQuad_eq_zero_of_norm_le_one hvC,
        radiallyTruncatedQuad_eq_zero_of_norm_le_one huvC]
      simp
  have hloc_Ω : Convex.IsLocallyConvexOn Ω radiallyTruncatedQuad := by
    rw [← h_union]
    exact isLocallyConvexOn_interior_union_closure_c1 hB hC hCconv hf_cont hloc_BC hf_c1.contDiffOn
  have hconv_Ω : ConvexOn ℝ Ω radiallyTruncatedQuad :=
    convexOn_of_convex_isLocallyConvexOn (convex_ball 0 2) hf_cont.continuousOn hloc_Ω
  let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ 2 * ‖y‖ - 3
  have hg_conv : ConvexOn ℝ Set.univ g := by
    refine ⟨convex_univ, fun u _ v _ a b ha hb _ ↦ ?_⟩
    have htri := norm_add_le (a • u) (b • v)
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb] at htri
    simp only [g, smul_eq_mul]
    linarith
  have hle : ∀ y, g y ≤ radiallyTruncatedQuad y := by
    intro y
    rcases le_or_gt ‖y‖ 1 with hy1 | hy1
    · rw [radiallyTruncatedQuad_eq_zero_of_norm_le_one hy1]
      dsimp only [g]
      linarith
    · rcases le_or_gt ‖y‖ 2 with hy2 | hy2
      · rw [radiallyTruncatedQuad_eq_sq_of_one_lt_norm_le_two hy1 hy2]
        dsimp only [g]
        nlinarith [sq_nonneg (‖y‖ - 2)]
      · rw [radiallyTruncatedQuad_eq_linear_of_two_lt_norm hy2]
  have heq : ∀ y ∉ Ω, g y = radiallyTruncatedQuad y := by
    intro y hyΩ
    have hy2 : 2 ≤ ‖y‖ := by
      simpa [Ω, Metric.mem_ball, dist_zero_right] using hyΩ
    rcases eq_or_lt_of_le hy2 with h2 | h2
    · dsimp only [g]
      rw [radiallyTruncatedQuad_def, ← h2]
      norm_num
    · rw [radiallyTruncatedQuad_eq_linear_of_two_lt_norm h2]
  exact convexOn_univ_of_convexOn_minorant (convex_ball 0 2) hf_cont hconv_Ω hg_conv hle heq

end NonVacuityWitness

end Papers.arxiv_2212_11783.VariationalPlasticity
