/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Spyridon Pougkakiotis, Dionysis Kalogerias,
   "A Zeroth-Order Proximal Stochastic Gradient Method for Weakly Convex Stochastic
   Optimization", arXiv:2205.01633, https://arxiv.org/abs/2205.01633, DOI:
   https://doi.org/10.1137/22m1494270. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.NonsmoothOptimization.CompositeWeakMoreau
public import PaperLib.Optimization.NonsmoothOptimization.GaussianSmoothing
public import PaperLib.Optimization.Stochastic.StochasticRecourse.Basic
public import PaperLib.Optimization.VariationalAnalysis.ClarkeRegularity

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Preliminaries for Zeroth-Order Proximal Stochastic Weakly Convex Optimization

Expected and composite objectives, weak convexity, Fréchet subdifferentials, Clarke regularity,
smooth sufficient conditions, and local lower boundedness (with global lower-boundedness
counterexamples) for Spyridon Pougkakiotis and Dionysios S. Kalogerias, *A Zeroth-order Proximal
Stochastic Gradient Method for Weakly Convex Stochastic Optimization* (`arXiv:2205.01633`).

## Main declarations

* **Expected & composite objectives**:
  `Optimization.expectedObjective`, `Papers.«arxiv-2205.01633».expectedObjective_eq_integral_map`,
  `Papers.«arxiv-2205.01633».expectedObjective_congr_map`,
  `Papers.«arxiv-2205.01633».expectedObjective_congr_identDistrib`,
  `Papers.«arxiv-2205.01633».compositeObj_gaussianSmoothedFun_zero`,
  `Papers.«arxiv-2205.01633».abs_toReal_compositeObj_gaussianSmoothedFun_sub_le`.
* **Weak convexity, Fréchet subdifferentials, Clarke regularity & smooth sufficient conditions**:
  `Papers.«arxiv-2205.01633».isWeaklyConvex_iff_secant_Icc`,
  `Papers.«arxiv-2205.01633».innerFrechetSubdiff_eq_empty_of_eq_top_or_eq_bot`,
  `Papers.«arxiv-2205.01633».mem_innerFrechetSubdiff_coe_iff_isLittleO`,
  `Papers.«arxiv-2205.01633».innerFrechetSubdiff_coe_eq_strongSubdifferential_of_isWeaklyConvex`,
  `Papers.«arxiv-2205.01633».innerFrechetSubdiff_coe_eq_clarkeGradSet_of_isWeaklyConvex`,
  `Papers.«arxiv-2205.01633».mem_innerFrechetSubdiff_coe_iff_quadratic_support_of_isWeaklyConvex`,
  `Papers.«arxiv-2205.01633».IsWeaklyConvex.convexOn_add_half_norm_sq`,
  `Papers.«arxiv-2205.01633».IsWeaklyConvex.inner_sub_ge_of_mem_innerFrechetSubdiff`,
  `Papers.«arxiv-2205.01633».IsWeaklyConvex.locallyLipschitz`,
  `Papers.«arxiv-2205.01633».IsWeaklyConvex.continuous`,
  `Papers.«arxiv-2205.01633».innerFrechetSubdiff_coe_eq_clarkeGradSet_of_finiteDimensional`,
  `Papers.«arxiv-2205.01633».IsWeaklyConvex.coe_toReal_clarkeDirDeriv`,
  `Papers.«arxiv-2205.01633».IsWeaklyConvex.tendsto_dirDeriv_clarkeDirDeriv`,
  `Papers.«arxiv-2205.01633».IsWeaklyConvex.isClarkeRegularAt`,
  `Papers.«arxiv-2205.01633».IsWeaklyConvex.nonempty_innerFrechetSubdiff`,
  `Papers.«arxiv-2205.01633».IsWeaklyConvex.exists_mem_innerFrechetSubdiff_quadratic_support`,
  `Papers.«arxiv-2205.01633».IsWeaklyConvex.bddBelow_image_of_isBounded`,
  `Papers.«arxiv-2205.01633».isWeaklyConvex_of_differentiable_of_lipschitzWith_gradient`,
  `Papers.«arxiv-2205.01633».isWeaklyConvex_of_differentiable_of_norm_gradient_sub_le`,
  `Papers.«arxiv-2205.01633».isWeaklyConvex_of_contDiff_one_of_norm_gradient_sub_le`.
* **Source erratum #1 counterexamples**:
  `Papers.«arxiv-2205.01633».isWeaklyConvex_and_not_bddBelow_coord`,
  `Papers.«arxiv-2205.01633».isWeaklyConvex_and_not_bddBelow_neg_quad`.

## Source correspondence

Anchored to `arXiv:2205.01633`:
* `\label{primal problem}` (Section 1, lines 88–95) & `\label{primal surrogate problem}` (lines
  223–227): `Optimization.expectedObjective`, `expectedObjective_eq_integral_map`,
  `expectedObjective_congr_map`, `expectedObjective_congr_identDistrib`,
  `compositeObj_gaussianSmoothedFun_zero`, `abs_toReal_compositeObj_gaussianSmoothedFun_sub_le`
  (combining `Optimization.expectedObjective` and `gaussianSmoothedFun` with `compositeObj`).
* `\label{sec: Preliminaries}`, Subsection 2.1 (Definition 1, lines 113–116, & Fréchet
  subdifferential, lines 117–119): `isWeaklyConvex_iff_secant_Icc`,
  `innerFrechetSubdiff_eq_empty_of_eq_top_or_eq_bot`, `mem_innerFrechetSubdiff_coe_iff_isLittleO`,
  `innerFrechetSubdiff_coe_eq_strongSubdifferential_of_isWeaklyConvex`,
  `innerFrechetSubdiff_coe_eq_clarkeGradSet_of_isWeaklyConvex`,
  `innerFrechetSubdiff_coe_eq_clarkeGradSet_of_finiteDimensional`.
* `\label{Proposition: weak convexity properties}` (lines 121–127):
  `IsWeaklyConvex.locallyLipschitz`, `IsWeaklyConvex.continuous`,
  `IsWeaklyConvex.coe_toReal_clarkeDirDeriv`, `IsWeaklyConvex.tendsto_dirDeriv_clarkeDirDeriv`,
  `IsWeaklyConvex.isClarkeRegularAt`, `IsWeaklyConvex.nonempty_innerFrechetSubdiff`,
  `IsWeaklyConvex.exists_mem_innerFrechetSubdiff_quadratic_support`,
  `mem_innerFrechetSubdiff_coe_iff_quadratic_support_of_isWeaklyConvex`,
  `IsWeaklyConvex.convexOn_add_half_norm_sq`,
  `IsWeaklyConvex.inner_sub_ge_of_mem_innerFrechetSubdiff`,
  `IsWeaklyConvex.bddBelow_image_of_isBounded`.
* `\label{Proposition: weak convexity of smooth functions}` (lines 131–136):
  `isWeaklyConvex_of_differentiable_of_lipschitzWith_gradient`,
  `isWeaklyConvex_of_differentiable_of_norm_gradient_sub_le`,
  `isWeaklyConvex_of_contDiff_one_of_norm_gradient_sub_le`.

## Formalization notes

1. **Global lower boundedness in `\label{Proposition: weak convexity properties}` (line 122)**:
   The statement claims that every $\rho$-weakly convex function $f \colon \mathbb{R}^n \to
   \mathbb{R}$ ($\rho > 0$) is globally bounded below. This is false on $\mathbb{R}^n$ for every
   $n \ge 1$ and $\rho > 0$: both the linear coordinate functional $x \mapsto x_0$ and the pure
   concave quadratic $x \mapsto -(\rho / 2) \|x\|_2^2$ are $\rho$-weakly convex yet unbounded below
   on $\mathbb{R}^n$, as certified in `isWeaklyConvex_and_not_bddBelow_coord` and
   `isWeaklyConvex_and_not_bddBelow_neg_quad` (citing Vial 1983, Proposition 4.4, which asserts
   boundedness on bounded subsets rather than global lower boundedness). The sharp repaired claim
   that $f$ is bounded below on every bounded subset $B$ is proved in
   `IsWeaklyConvex.bddBelow_image_of_isBounded`.
-/

@[expose] public section
noncomputable section

open Filter InnerProductSpace MeasureTheory Metric NonsmoothOptimization ProbabilityTheory Real Set
  TauCeti.Probability Topology
open scoped ENNReal Gradient NNReal RealInnerProductSpace

namespace Papers.arxiv_2205_01633

namespace Optimization

/-- Expected objective `x ↦ ∫ ω, F x (ξ ω) ∂P`. -/
def expectedObjective {E Ω Ξ : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (F : E → Ξ → ℝ) (ξ : Ω → Ξ) (x : E) : ℝ :=
  ∫ ω, F x (ξ ω) ∂P

/-- Pointwise evaluation formula for `Optimization.expectedObjective`. -/
@[simp, grind =]
theorem expectedObjective_apply {E Ω Ξ : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (F : E → Ξ → ℝ) (ξ : Ω → Ξ) (x : E) :
    expectedObjective P F ξ x = ∫ ω, F x (ξ ω) ∂P := rfl

end Optimization

/-! ### 1. Expected Objective and Surrogate Composite Bridge -/

section ExpectedObjective

/-- Pushforward-measure representation
`Optimization.expectedObjective P F ξ x = ∫ z, F x z ∂(P.map ξ)` when `F x` is measurable and `ξ`
is `P`-almost everywhere measurable. -/
theorem expectedObjective_eq_integral_map {E Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} {F : E → Ξ → ℝ} {ξ : Ω → Ξ}
    (hξ : AEMeasurable ξ P) (x : E) (hFx : Measurable (F x)) :
    Optimization.expectedObjective P F ξ x = ∫ z, F x z ∂P.map ξ := by
  rw [Optimization.expectedObjective_apply]
  exact (integral_map hξ hFx.aestronglyMeasurable).symm

/-- Law invariance of `Optimization.expectedObjective`: if `ξ'` under `P'` and `ξ` under `P` have
the same pushforward measure and each slice `F x` is measurable, then
`Optimization.expectedObjective P' F ξ' = Optimization.expectedObjective P F ξ`. -/
theorem expectedObjective_congr_map {E Ω Ω' Ξ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace Ξ]
    {P : Measure Ω} {P' : Measure Ω'} {F : E → Ξ → ℝ} {ξ : Ω → Ξ} {ξ' : Ω' → Ξ}
    (hF : ∀ x : E, Measurable (F x)) (hξ : AEMeasurable ξ P) (hξ' : AEMeasurable ξ' P')
    (hmap : P'.map ξ' = P.map ξ) :
    Optimization.expectedObjective P' F ξ' = Optimization.expectedObjective P F ξ := by
  ext x
  rw [expectedObjective_eq_integral_map hξ' x (hF x),
    expectedObjective_eq_integral_map hξ x (hF x), hmap]

/-- Identical-distribution invariance of `Optimization.expectedObjective` under
`ProbabilityTheory.IdentDistrib`. -/
theorem expectedObjective_congr_identDistrib {E Ω Ω' Ξ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace Ξ]
    {P : Measure Ω} {P' : Measure Ω'} {F : E → Ξ → ℝ} {ξ : Ω → Ξ} {ξ' : Ω' → Ξ}
    (hF : ∀ x : E, Measurable (F x)) (hid : IdentDistrib ξ' ξ P' P) :
    Optimization.expectedObjective P' F ξ' = Optimization.expectedObjective P F ξ :=
  expectedObjective_congr_map hF hid.aemeasurable_snd hid.aemeasurable_fst hid.map_eq

/-- At zero smoothing scale `μ = 0`, the Gaussian-smoothed composite objective coincides with the
original composite objective. -/
@[simp]
theorem compositeObj_gaussianSmoothedFun_zero {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    (f : E → ℝ) (r : E → EReal) :
    compositeObj (gaussianSmoothedFun 0 f) r = compositeObj f r := by
  ext x
  simp

/-- Uniform real-valued approximation bound between the Gaussian-smoothed composite surrogate
`compositeObj (gaussianSmoothedFun μ f) r` and `compositeObj f r` on the finite effective domain of
`r`. -/
theorem abs_toReal_compositeObj_gaussianSmoothedFun_sub_le {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {f : E → ℝ} {r : E → EReal} {L : ℝ≥0} (hf : LipschitzWith L f)
    {μ : ℝ} (hμ : 0 ≤ μ) {x : E} (hb : r x ≠ ⊥) (ht : r x ≠ ⊤) :
    |(compositeObj (gaussianSmoothedFun μ f) r x).toReal - (compositeObj f r x).toReal| ≤
      μ * (L : ℝ) * Real.sqrt (Module.finrank ℝ E) := by
  rw [toReal_compositeObj hb ht, toReal_compositeObj hb ht, add_sub_add_right_eq_sub]
  exact abs_gaussianSmoothedFun_sub_le_of_nonneg hf hμ x

end ExpectedObjective

/-! ### 2. Weak Convexity, Fréchet Subdifferential, Clarke Regularity, and Smoothness -/

section WeakConvexityGeneral

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Unit-interval secant characterization of global `ρ`-weak convexity: `f : E → ℝ` is `ρ`-weakly
convex if and only if for all `x₁, x₂ : E` and `t ∈ [0, 1]`,
`f (t • x₁ + (1 - t) • x₂) ≤ t * f x₁ + (1 - t) * f x₂ + (t * (1 - t) * ρ / 2) * ‖x₁ - x₂‖ ^ 2`. -/
theorem isWeaklyConvex_iff_secant_Icc {ρ : ℝ} {f : E → ℝ} :
    IsWeaklyConvex ρ f ↔
      ∀ x₁ x₂ : E, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        f (t • x₁ + (1 - t) • x₂) ≤
          t * f x₁ + (1 - t) * f x₂ + (t * (1 - t) * ρ / 2) * ‖x₁ - x₂‖ ^ 2 := by
  rw [isWeaklyConvex_iff_secant]
  refine ⟨fun h x₁ x₂ t ht ↦ ?_, fun h x₁ x₂ a b ha hb hab ↦ ?_⟩
  · have hc := h x₁ x₂ ht.1 (sub_nonneg.2 ht.2) (add_sub_cancel t 1)
    linarith [show (ρ / 2) * t * (1 - t) * ‖x₁ - x₂‖ ^ 2 =
      (t * (1 - t) * ρ / 2) * ‖x₁ - x₂‖ ^ 2 by ring]
  · have hb_eq : b = 1 - a := by linarith
    subst hb_eq
    have hc := h x₁ x₂ a ⟨ha, by linarith⟩
    linarith [show (a * (1 - a) * ρ / 2) * ‖x₁ - x₂‖ ^ 2 =
      (ρ / 2) * a * (1 - a) * ‖x₁ - x₂‖ ^ 2 by ring]

/-- Outside the finite effective domain (`g x = ⊤` or `g x = ⊥`), the Riesz-identified Fréchet
subdifferential `VariationalAnalysis.innerFrechetSubdiff g x` is empty. -/
theorem innerFrechetSubdiff_eq_empty_of_eq_top_or_eq_bot {g : E → EReal} {x : E}
    (hx : g x = ⊤ ∨ g x = ⊥) :
    VariationalAnalysis.innerFrechetSubdiff g x = ∅ := by
  ext v
  rw [VariationalAnalysis.mem_innerFrechetSubdiff_iff_exists_pos]
  rcases hx with htop | hbot
  · simp [htop]
  · simp [hbot]

/-- First-order little-`o` Taylor under-estimator characterization of the Fréchet subdifferential
of a finite-valued function `f : E → ℝ` at `x : E`. -/
theorem mem_innerFrechetSubdiff_coe_iff_isLittleO {f : E → ℝ} {x v : E} :
    v ∈ VariationalAnalysis.innerFrechetSubdiff (fun y ↦ (f y : EReal)) x ↔
      ∃ r : E → ℝ, r =o[𝓝 x] (fun y ↦ y - x) ∧ ∀ y : E, f x + ⟪v, y - x⟫ + r y ≤ f y := by
  rw [VariationalAnalysis.mem_innerFrechetSubdiff_iff_exists_pos]
  simp only [ne_eq, EReal.coe_ne_bot, not_false_eq_true, EReal.coe_ne_top, EReal.toReal_coe,
    EReal.coe_le_coe_iff, true_and]
  refine ⟨fun h ↦ ?_, fun ⟨r, hr_o, hle⟩ ε hε ↦ ?_⟩
  · refine ⟨fun y ↦ min 0 (f y - f x - ⟪v, y - x⟫), ?_, fun y ↦ ?_⟩
    · rw [Asymptotics.isLittleO_iff]
      intro ε hε
      obtain ⟨δ, hδ, hball⟩ := h ε hε
      filter_upwards [Metric.ball_mem_nhds x hδ] with y hy
      rw [Metric.mem_ball, dist_eq_norm] at hy
      have hbd := hball y hy
      rw [Real.norm_eq_abs, abs_of_nonpos (min_le_left _ _)]
      exact neg_le.2 (le_min (neg_nonpos.2 (by positivity)) (by linarith))
    · dsimp only
      linarith [min_le_right 0 (f y - f x - ⟪v, y - x⟫)]
  · obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (hr_o.bound hε)
    refine ⟨δ, hδ, fun y hy ↦ ?_⟩
    have hry := hball (by simpa [dist_eq_norm] using hy)
    rw [Real.norm_eq_abs] at hry
    linarith [(abs_le.1 hry).1, hle y]

private lemma isClosedConvexProper_zero_ereal :
    IsClosedConvexProper (fun _ : E ↦ (0 : EReal)) := by
  have h := isClosedConvexProper_charIndicator (Set.univ_nonempty (α := E)) isClosed_univ
    convex_univ
  rwa [show VariationalAnalysis.charIndicator (Set.univ : Set E) = fun _ ↦ (0 : EReal) by
    ext x; simp] at h

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
private lemma compositeObj_zero_eq_coe (f : E → ℝ) :
    compositeObj f (fun _ : E ↦ (0 : EReal)) = fun y ↦ (f y : EReal) := by
  ext y
  simp

/-- For any `ρ`-weakly convex function `f : E → ℝ` on a real inner product space `E`, the Fréchet
subdifferential of `y ↦ (f y : EReal)` coincides with `TauCeti.strongSubdifferential (-ρ)`. -/
theorem innerFrechetSubdiff_coe_eq_strongSubdifferential_of_isWeaklyConvex
    {ρ : ℝ} {f : E → ℝ} (hf : IsWeaklyConvex ρ f) (x : E) :
    VariationalAnalysis.innerFrechetSubdiff (fun y ↦ (f y : EReal)) x =
      TauCeti.strongSubdifferential (-ρ) (fun y ↦ (f y : EReal)) x := by
  simpa only [compositeObj_zero_eq_coe] using
    innerFrechetSubdiff_compositeObj_eq_strongSubdifferential hf isClosedConvexProper_zero_ereal x

/-- Global concave quadratic under-estimator characterization of the Fréchet subdifferential of a
`ρ`-weakly convex function `f : E → ℝ`. -/
theorem mem_innerFrechetSubdiff_coe_iff_quadratic_support_of_isWeaklyConvex
    {ρ : ℝ} {f : E → ℝ} (hf : IsWeaklyConvex ρ f) {x₁ z : E} :
    z ∈ VariationalAnalysis.innerFrechetSubdiff (fun y ↦ (f y : EReal)) x₁ ↔
      ∀ x₂ : E, f x₁ + ⟪z, x₂ - x₁⟫ - (ρ / 2) * ‖x₂ - x₁‖ ^ 2 ≤ f x₂ := by
  rw [innerFrechetSubdiff_coe_eq_strongSubdifferential_of_isWeaklyConvex hf x₁,
    TauCeti.mem_strongSubdifferential_iff]
  simp only [ne_eq, EReal.coe_ne_bot, not_false_eq_true, EReal.coe_ne_top, true_and,
    ← EReal.coe_add, EReal.coe_le_coe_iff]
  exact forall_congr' fun x₂ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- If `f : E → ℝ` is `ρ`-weakly convex, then `x ↦ f x + (ρ / 2) * ‖x‖ ^ 2` is globally convex on
`E`. -/
theorem IsWeaklyConvex.convexOn_add_half_norm_sq {ρ : ℝ} {f : E → ℝ} (hf : IsWeaklyConvex ρ f) :
    ConvexOn ℝ Set.univ (fun x : E ↦ f x + (ρ / 2) * ‖x‖ ^ 2) :=
  isWeaklyConvex_iff.1 hf

/-- `ρ`-hypomonotonicity of the Fréchet subdifferential of a `ρ`-weakly convex function `f : E → ℝ`:
for `z₁ ∈ ∂f(x₁)` and `z₂ ∈ ∂f(x₂)`, `-ρ * ‖x₁ - x₂‖ ^ 2 ≤ ⟪z₁ - z₂, x₁ - x₂⟫`. -/
theorem IsWeaklyConvex.inner_sub_ge_of_mem_innerFrechetSubdiff {ρ : ℝ} {f : E → ℝ}
    (hf : IsWeaklyConvex ρ f) {x₁ x₂ z₁ z₂ : E}
    (hz₁ : z₁ ∈ VariationalAnalysis.innerFrechetSubdiff (fun y ↦ (f y : EReal)) x₁)
    (hz₂ : z₂ ∈ VariationalAnalysis.innerFrechetSubdiff (fun y ↦ (f y : EReal)) x₂) :
    -ρ * ‖x₁ - x₂‖ ^ 2 ≤ ⟪z₁ - z₂, x₁ - x₂⟫ := by
  have h₁ := (mem_innerFrechetSubdiff_coe_iff_quadratic_support_of_isWeaklyConvex hf).1 hz₁ x₂
  have h₂ := (mem_innerFrechetSubdiff_coe_iff_quadratic_support_of_isWeaklyConvex hf).1 hz₂ x₁
  rw [norm_sub_rev x₂ x₁] at h₁
  linarith [show ⟪z₁, x₂ - x₁⟫ + ⟪z₂, x₁ - x₂⟫ = -⟪z₁ - z₂, x₁ - x₂⟫ by
    rw [show x₂ - x₁ = -(x₁ - x₂) by abel, inner_neg_right, inner_sub_left]; ring]

end WeakConvexityGeneral

section WeakConvexityHilbert

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- On a real Hilbert space `E`, for any continuous `ρ`-weakly convex function `f : E → ℝ`, the
Fréchet subdifferential of `y ↦ (f y : EReal)` coincides with the Riesz-identified Clarke
generalized gradient `clarkeGradSet f x`. -/
theorem innerFrechetSubdiff_coe_eq_clarkeGradSet_of_isWeaklyConvex
    {ρ : ℝ} {f : E → ℝ} (hf : IsWeaklyConvex ρ f) (hcont : Continuous f) (x : E) :
    VariationalAnalysis.innerFrechetSubdiff (fun y ↦ (f y : EReal)) x = clarkeGradSet f x := by
  rw [innerFrechetSubdiff_coe_eq_strongSubdifferential_of_isWeaklyConvex hf x,
    clarkeGradSet_eq_strongSubdifferential_of_isWeaklyConvex hf hcont x]

/-- Any Fréchet differentiable function `f : E → ℝ` on a real Hilbert space whose gradient is
globally `L`-Lipschitz (`L : ℝ≥0`) is `(L : ℝ)`-weakly convex. -/
theorem isWeaklyConvex_of_differentiable_of_lipschitzWith_gradient {f : E → ℝ} {L : ℝ≥0}
    (hf : Differentiable ℝ f) (hlip : LipschitzWith L (∇ f)) :
    IsWeaklyConvex (L : ℝ) f :=
  isWeaklyConvex_of_lipschitz_grad (fun x ↦ (hf x).hasGradientAt) fun x y ↦ by
    simpa only [dist_eq_norm] using hlip.dist_le_mul x y

/-- Any Fréchet differentiable function `f : E → ℝ` on a real Hilbert space satisfying
`‖∇ f x - ∇ f y‖ ≤ ρ * ‖x - y‖` for all `x, y : E` is `ρ`-weakly convex. -/
theorem isWeaklyConvex_of_differentiable_of_norm_gradient_sub_le {f : E → ℝ} {ρ : ℝ}
    (hf : Differentiable ℝ f) (hlip : ∀ x y : E, ‖∇ f x - ∇ f y‖ ≤ ρ * ‖x - y‖) :
    IsWeaklyConvex ρ f :=
  isWeaklyConvex_of_lipschitz_grad (fun x ↦ (hf x).hasGradientAt) hlip

/-- Any continuously differentiable (`C^1`) function `f : E → ℝ` on a real Hilbert space satisfying
`‖∇ f x - ∇ f y‖ ≤ ρ * ‖x - y‖` for all `x, y : E` is `ρ`-weakly convex. -/
theorem isWeaklyConvex_of_contDiff_one_of_norm_gradient_sub_le {f : E → ℝ} {ρ : ℝ}
    (hf : ContDiff ℝ 1 f) (hlip : ∀ x y : E, ‖∇ f x - ∇ f y‖ ≤ ρ * ‖x - y‖) :
    IsWeaklyConvex ρ f :=
  isWeaklyConvex_of_differentiable_of_norm_gradient_sub_le (hf.differentiable one_ne_zero) hlip

end WeakConvexityHilbert

section WeakConvexityFiniteDim

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- On a finite-dimensional real inner product space `E`, every `ρ`-weakly convex function
`f : E → ℝ` is locally Lipschitz everywhere. -/
theorem IsWeaklyConvex.locallyLipschitz {ρ : ℝ} {f : E → ℝ} (hf : IsWeaklyConvex ρ f) :
    LocallyLipschitz f := by
  have hg_lip : LocallyLipschitz (fun x : E ↦ f x + (ρ / 2) * ‖x‖ ^ 2) :=
    (isWeaklyConvex_iff.1 hf).locallyLipschitz
  rw [VariationalAnalysis.locallyLipschitz_iff_forall_isLocallyLipschitzAt] at hg_lip ⊢
  intro x
  obtain ⟨K, U, hU, hlip⟩ :=
    ((hasStrictFDerivAt_norm_sq x).const_mul (-(ρ / 2))).exists_lipschitzOnWith
  have hq_lip : VariationalAnalysis.IsLocallyLipschitzAt (fun z : E ↦ -((ρ / 2) * ‖z‖ ^ 2)) x :=
    ⟨(K : ℝ), VariationalAnalysis.isLocallyLipschitzWithAt_coe_iff_exists_lipschitzOnWith.2
      ⟨U, hU, by simpa only [neg_div, neg_mul] using hlip⟩⟩
  convert (hg_lip x).add hq_lip using 1
  ext z
  simp only [Pi.add_apply]
  ring

/-- On a finite-dimensional real inner product space `E`, every `ρ`-weakly convex function
`f : E → ℝ` is continuous. -/
theorem IsWeaklyConvex.continuous {ρ : ℝ} {f : E → ℝ} (hf : IsWeaklyConvex ρ f) :
    Continuous f :=
  (IsWeaklyConvex.locallyLipschitz hf).continuous

/-- On a finite-dimensional real inner product space `E`, for every `ρ`-weakly convex function
`f : E → ℝ`, the Fréchet subdifferential of `y ↦ (f y : EReal)` equals `clarkeGradSet f x` at every
point `x : E`. -/
theorem innerFrechetSubdiff_coe_eq_clarkeGradSet_of_finiteDimensional
    {ρ : ℝ} {f : E → ℝ} (hf : IsWeaklyConvex ρ f) (x : E) :
    VariationalAnalysis.innerFrechetSubdiff (fun y ↦ (f y : EReal)) x = clarkeGradSet f x :=
  innerFrechetSubdiff_coe_eq_clarkeGradSet_of_isWeaklyConvex hf (IsWeaklyConvex.continuous hf) x

/-- Finiteness of the Clarke generalized directional derivative for any `ρ`-weakly convex function
on a finite-dimensional real inner product space. -/
theorem IsWeaklyConvex.coe_toReal_clarkeDirDeriv {ρ : ℝ} {f : E → ℝ} (hf : IsWeaklyConvex ρ f)
    (x v : E) :
    ((VariationalAnalysis.clarkeDirDeriv f x v).toReal : EReal) =
      VariationalAnalysis.clarkeDirDeriv f x v := by
  obtain ⟨K, hK⟩ := hf.isLocallyLipschitzAt (IsWeaklyConvex.continuous hf) x
  exact hK.coe_toReal_clarkeDirDeriv v

private lemma tendsto_dirDeriv_clarkeDirDeriv_of_convexOn {g : E → ℝ}
    (hg : ConvexOn ℝ Set.univ g) (x v : E) :
    Tendsto (fun t : ℝ ↦ t⁻¹ * (g (x + t • v) - g x)) (𝓝[>] 0)
      (𝓝 (VariationalAnalysis.clarkeDirDeriv g x v).toReal) := by
  have hg_cont : Continuous g := hg.locallyLipschitz.continuous
  obtain ⟨K, hK⟩ := VariationalAnalysis.isLocallyLipschitzAt_of_convexOn_of_continuousAt hg
    hg_cont.continuousAt (x := x)
  set q : ℝ → ℝ := fun t ↦ t⁻¹ * (g (x + t • v) - g x)
  have hmono : MonotoneOn q (Set.Ioi (0 : ℝ)) := by
    intro s hs t ht hst
    rcases eq_or_lt_of_le hst with rfl | hlt
    · exact le_rfl
    have hs0 : (0 : ℝ) < s := hs
    have ht0 : (0 : ℝ) < t := ht
    have ha : 0 ≤ s / t := div_nonneg hs0.le ht0.le
    have hb : 0 ≤ 1 - s / t := sub_nonneg.2 ((div_le_one ht0).2 hst)
    have hcomb : (s / t) • (x + t • v) + (1 - s / t) • x = x + s • v := by
      rw [smul_add, smul_smul, div_mul_cancel₀ _ ht0.ne', sub_smul, one_smul]
      abel
    have hcvx := hg.2 (mem_univ (x + t • v)) (mem_univ x) ha hb (add_sub_cancel (s / t) 1)
    rw [hcomb, smul_eq_mul, smul_eq_mul] at hcvx
    dsimp only [q]
    rw [inv_mul_eq_div, inv_mul_eq_div, div_le_div_iff₀ hs0 ht0]
    have hmul := mul_le_mul_of_nonneg_left hcvx ht0.le
    have h1 : t * (s / t * g (x + t • v) + (1 - s / t) * g x) =
        s * g (x + t • v) + (t - s) * g x := by
      field_simp [ht0.ne']
    linarith
  obtain ⟨ξ₀, hξ₀, hξ₀_eq⟩ := hK.exists_mem_clarkeSubdiff_apply_eq v
  have hξ₀_sub : ξ₀ ∈ TauCeti.subdifferential (VariationalAnalysis.evalPairing E)
      (fun z ↦ (g z : EReal)) x := by
    rwa [← VariationalAnalysis.clarkeSubdiff_eq_subdifferential_of_convexOn hg hg_cont.continuousAt]
  have hlow : ∀ t ∈ Set.Ioi (0 : ℝ), (VariationalAnalysis.clarkeDirDeriv g x v).toReal ≤ q t := by
    intro t ht
    have ht0 : (0 : ℝ) < t := ht
    have hsub := (TauCeti.mem_subdifferential_coe_iff (VariationalAnalysis.evalPairing E) g).1
      hξ₀_sub (x + t • v)
    rw [VariationalAnalysis.evalPairing_apply, add_sub_cancel_left, map_smul, smul_eq_mul] at hsub
    have hξv : ξ₀ v = (VariationalAnalysis.clarkeDirDeriv g x v).toReal := by
      rw [← EReal.toReal_coe (ξ₀ v), hξ₀_eq]
    dsimp only [q]
    rw [← hξv, inv_mul_eq_div, le_div_iff₀ ht0]
    linarith
  have hbdd : BddBelow (q '' Set.Ioi (0 : ℝ)) :=
    ⟨(VariationalAnalysis.clarkeDirDeriv g x v).toReal, forall_mem_image.2 hlow⟩
  have htend := hmono.tendsto_nhdsGT hbdd
  set L : ℝ := sInf (q '' Set.Ioi (0 : ℝ))
  have hge : (VariationalAnalysis.clarkeDirDeriv g x v).toReal ≤ L :=
    le_csInf (Set.Nonempty.image q ⟨1, zero_lt_one⟩) (forall_mem_image.2 hlow)
  have hle : L ≤ (VariationalAnalysis.clarkeDirDeriv g x v).toReal := by
    have hlim_ereal : Tendsto (fun t : ℝ ↦ ((q t : ℝ) : EReal)) (𝓝[>] (0 : ℝ)) (𝓝 (L : EReal)) :=
      (continuous_coe_real_ereal.tendsto L).comp htend
    have hslice : Filter.limsup (fun t : ℝ ↦ (((g (x + t • v) - g x) / t : ℝ) : EReal))
        (𝓝[>] (0 : ℝ)) ≤ VariationalAnalysis.clarkeDirDeriv g x v := by
      rw [VariationalAnalysis.clarkeDirDeriv_def]
      have hprod : Tendsto (fun t : ℝ ↦ (x, t)) (𝓝[>] (0 : ℝ)) (𝓝 x ×ˢ 𝓝[>] (0 : ℝ)) :=
        tendsto_const_nhds.prodMk tendsto_id
      rw [Filter.limsup_eq, Filter.limsup_eq]
      exact sInf_le_sInf fun a ha ↦ hprod.eventually ha
    have heq_fn : (fun t : ℝ ↦ (((g (x + t • v) - g x) / t : ℝ) : EReal)) =
        fun t : ℝ ↦ ((q t : ℝ) : EReal) := by
      ext t; dsimp only [q]; rw [inv_mul_eq_div]
    rw [heq_fn, hlim_ereal.limsup_eq, ← hK.coe_toReal_clarkeDirDeriv v, EReal.coe_le_coe_iff]
      at hslice
    exact hslice
  rwa [le_antisymm hle hge] at htend

/-- **Clarke regularity and directional differentiability of weakly convex functions**: on a
finite-dimensional real inner product space `E`, every `ρ`-weakly convex function `f : E → ℝ` has a
one-sided directional derivative at every `x : E` in every direction `v : E` equal to the real
Clarke generalized directional derivative `(VariationalAnalysis.clarkeDirDeriv f x v).toReal`. -/
theorem IsWeaklyConvex.tendsto_dirDeriv_clarkeDirDeriv {ρ : ℝ} {f : E → ℝ}
    (hf : IsWeaklyConvex ρ f) (x v : E) :
    Tendsto (fun t : ℝ ↦ t⁻¹ * (f (x + t • v) - f x)) (𝓝[>] 0)
      (𝓝 (VariationalAnalysis.clarkeDirDeriv f x v).toReal) := by
  set g : E → ℝ := fun z ↦ f z + (ρ / 2) * ‖z‖ ^ 2
  have hg_cvx : ConvexOn ℝ Set.univ g := isWeaklyConvex_iff.1 hf
  have hg_lim := tendsto_dirDeriv_clarkeDirDeriv_of_convexOn hg_cvx x v
  have hq_strict : HasStrictFDerivAt (fun z : E ↦ (ρ / 2) * ‖z‖ ^ 2)
      (InnerProductSpace.toDual ℝ E (ρ • x)) x := by
    convert (hasStrictFDerivAt_norm_sq x).const_mul (ρ / 2) using 1
    ext u
    simp only [InnerProductSpace.toDual_apply_apply, smul_apply,
      innerSL_apply_apply, real_inner_smul_left, smul_eq_mul]
    ring
  have hq_lim : Tendsto (fun t : ℝ ↦ t⁻¹ * ((ρ / 2) * ‖x + t • v‖ ^ 2 - (ρ / 2) * ‖x‖ ^ 2))
      (𝓝[>] 0) (𝓝 (ρ * ⟪x, v⟫)) := by
    have hlin : Tendsto (fun t : ℝ ↦ ρ * ⟪x, v⟫ + (ρ / 2 * ‖v‖ ^ 2) * t) (𝓝[>] 0)
        (𝓝 (ρ * ⟪x, v⟫)) := by
      have h0 : Tendsto (fun t : ℝ ↦ ρ * ⟪x, v⟫ + (ρ / 2 * ‖v‖ ^ 2) * t) (𝓝 0)
          (𝓝 (ρ * ⟪x, v⟫ + (ρ / 2 * ‖v‖ ^ 2) * 0)) :=
        (continuous_const.add (continuous_const.mul continuous_id)).tendsto 0
      rw [mul_zero, add_zero] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    refine hlin.congr' ?_
    filter_upwards [self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))] with t ht
    have ht_ne : t ≠ 0 := ne_of_gt ht
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg (le_of_lt ht)]
    field_simp [ht_ne]
    ring
  obtain ⟨Kf, hKf⟩ := hf.isLocallyLipschitzAt (IsWeaklyConvex.continuous hf) x
  obtain ⟨Kq, Uq, hUq, hlip_q⟩ := hq_strict.exists_lipschitzOnWith
  have hKq : VariationalAnalysis.IsLocallyLipschitzWithAt (Kq : ℝ)
      (fun z : E ↦ (ρ / 2) * ‖z‖ ^ 2) x :=
    VariationalAnalysis.isLocallyLipschitzWithAt_coe_iff_exists_lipschitzOnWith.2 ⟨Uq, hUq, hlip_q⟩
  have hdir_eq : (VariationalAnalysis.clarkeDirDeriv g x v).toReal - ρ * ⟪x, v⟫ =
      (VariationalAnalysis.clarkeDirDeriv f x v).toReal := by
    have hle₁ : VariationalAnalysis.clarkeDirDeriv g x v ≤
        VariationalAnalysis.clarkeDirDeriv f x v + ((ρ * ⟪x, v⟫ : ℝ) : EReal) := by
      have h1 := VariationalAnalysis.clarkeDirDeriv_add_le
        (g := fun z : E ↦ (ρ / 2) * ‖z‖ ^ 2) (.inl ⟨Kf, hKf⟩) v
      rwa [hq_strict.clarkeDirDeriv_eq v, InnerProductSpace.toDual_apply_apply,
        real_inner_smul_left] at h1
    have hle₂ : VariationalAnalysis.clarkeDirDeriv f x v ≤
        VariationalAnalysis.clarkeDirDeriv g x v + ((-(ρ * ⟪x, v⟫) : ℝ) : EReal) := by
      have hsub_fn : f = g + -(fun z : E ↦ (ρ / 2) * ‖z‖ ^ 2) := by
        ext z; simp [g]
      conv_lhs => rw [hsub_fn]
      have h2 := VariationalAnalysis.clarkeDirDeriv_add_le
        (f := g) (g := -(fun z : E ↦ (ρ / 2) * ‖z‖ ^ 2)) (.inl ⟨Kf + Kq, hKf.add hKq⟩) v
      rwa [hq_strict.neg.clarkeDirDeriv_eq v, neg_apply,
        InnerProductSpace.toDual_apply_apply, real_inner_smul_left] at h2
    have hKg : VariationalAnalysis.IsLocallyLipschitzWithAt (Kf + Kq) g x := hKf.add hKq
    rw [← hKg.coe_toReal_clarkeDirDeriv v, ← hKf.coe_toReal_clarkeDirDeriv v,
      ← EReal.coe_add, EReal.coe_le_coe_iff] at hle₁ hle₂
    linarith
  rw [← hdir_eq]
  refine (hg_lim.sub hq_lim).congr fun t ↦ ?_
  dsimp only [g]
  ring

/-- **Clarke regularity of weakly convex functions**: on a finite-dimensional real inner product
space `E`, every `ρ`-weakly convex function `f : E → ℝ` is Clarke regular at every point `x : E`. -/
theorem IsWeaklyConvex.isClarkeRegularAt {ρ : ℝ} {f : E → ℝ}
    (hf : IsWeaklyConvex ρ f) (x : E) :
    VariationalAnalysis.IsClarkeRegularAt f x := by
  rw [VariationalAnalysis.isClarkeRegularAt_iff]
  intro v
  rw [← IsWeaklyConvex.coe_toReal_clarkeDirDeriv hf x v]
  have hlim := (continuous_coe_real_ereal.tendsto
    (VariationalAnalysis.clarkeDirDeriv f x v).toReal).comp
    (IsWeaklyConvex.tendsto_dirDeriv_clarkeDirDeriv hf x v)
  refine hlim.congr fun t ↦ ?_
  simp only [Function.comp_def, div_eq_inv_mul]

/-- Nonemptiness of the Fréchet subdifferential at every point for any `ρ`-weakly convex function
on a finite-dimensional real inner product space. -/
theorem IsWeaklyConvex.nonempty_innerFrechetSubdiff {ρ : ℝ} {f : E → ℝ}
    (hf : IsWeaklyConvex ρ f) (x₁ : E) :
    (VariationalAnalysis.innerFrechetSubdiff (fun y ↦ (f y : EReal)) x₁).Nonempty := by
  rw [innerFrechetSubdiff_coe_eq_clarkeGradSet_of_finiteDimensional hf x₁]
  exact nonempty_clarkeGradSet_of_isLocallyLipschitzAt
    (hf.isLocallyLipschitzAt (IsWeaklyConvex.continuous hf) x₁)

/-- Existence of a Fréchet subgradient yielding a global concave quadratic under-estimator at any
point `x₁ : E` for a `ρ`-weakly convex function on a finite-dimensional real inner product space. -/
theorem IsWeaklyConvex.exists_mem_innerFrechetSubdiff_quadratic_support {ρ : ℝ} {f : E → ℝ}
    (hf : IsWeaklyConvex ρ f) (x₁ : E) :
    ∃ z ∈ VariationalAnalysis.innerFrechetSubdiff (fun y ↦ (f y : EReal)) x₁,
      ∀ x₂ : E, f x₁ + ⟪z, x₂ - x₁⟫ - (ρ / 2) * ‖x₂ - x₁‖ ^ 2 ≤ f x₂ := by
  obtain ⟨z, hz⟩ := IsWeaklyConvex.nonempty_innerFrechetSubdiff hf x₁
  exact ⟨z, hz, (mem_innerFrechetSubdiff_coe_iff_quadratic_support_of_isWeaklyConvex hf).1 hz⟩

/-- Every `ρ`-weakly convex function on a finite-dimensional real inner product space is bounded
below on every bounded subset `B ⊆ E`. -/
theorem IsWeaklyConvex.bddBelow_image_of_isBounded {ρ : ℝ} {f : E → ℝ}
    (hf : IsWeaklyConvex ρ f) {B : Set E} (hB : Bornology.IsBounded B) :
    BddBelow (f '' B) :=
  (hB.isCompact_closure.bddBelow_image (IsWeaklyConvex.continuous hf).continuousOn).mono
    (Set.image_mono subset_closure)

end WeakConvexityFiniteDim

/-! #### Weakly Convex Functions Unbounded Below -/

section Erratum1Counterexamples

/-- **Linear coordinate functional unboundedness**: for every `n ≥ 1` (`[NeZero n]`) and every
`ρ > 0`, the coordinate projection `x ↦ x 0` on `EuclideanSpace ℝ (Fin n)` is `ρ`-weakly convex yet
not bounded below on `EuclideanSpace ℝ (Fin n)`. -/
theorem isWeaklyConvex_and_not_bddBelow_coord (n : ℕ) [NeZero n] {ρ : ℝ} (hρ : 0 < ρ) :
    IsWeaklyConvex ρ (fun x : EuclideanSpace ℝ (Fin n) ↦ x 0) ∧
      ¬ BddBelow (Set.range fun x : EuclideanSpace ℝ (Fin n) ↦ x 0) := by
  refine ⟨?_, ?_⟩
  · have hcvx : ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin n) ↦ x 0) :=
      ⟨convex_univ, fun x _ y _ a b _ _ _ ↦ by
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; linarith⟩
    exact hcvx.isWeaklyConvexOn hρ.le
  · rintro ⟨m, hm⟩
    let x : EuclideanSpace ℝ (Fin n) := (m - 1) • EuclideanSpace.single (0 : Fin n) (1 : ℝ)
    have hx : x 0 = m - 1 := by simp [x]
    have hle : m ≤ x 0 := hm ⟨x, rfl⟩
    linarith

/-- **Pure concave quadratic unboundedness**: for every `n ≥ 1` (`[NeZero n]`) and every `ρ > 0`,
the concave quadratic `x ↦ -(ρ / 2) * ‖x‖ ^ 2` on `EuclideanSpace ℝ (Fin n)` is `ρ`-weakly convex
yet not bounded below on `EuclideanSpace ℝ (Fin n)`. -/
theorem isWeaklyConvex_and_not_bddBelow_neg_quad (n : ℕ) [NeZero n] {ρ : ℝ} (hρ : 0 < ρ) :
    IsWeaklyConvex ρ (fun x : EuclideanSpace ℝ (Fin n) ↦ -(ρ / 2) * ‖x‖ ^ 2) ∧
      ¬ BddBelow (Set.range fun x : EuclideanSpace ℝ (Fin n) ↦ -(ρ / 2) * ‖x‖ ^ 2) := by
  refine ⟨?_, ?_⟩
  · rw [isWeaklyConvex_iff]
    convert convexOn_const (0 : ℝ)
      (convex_univ : Convex ℝ (Set.univ : Set (EuclideanSpace ℝ (Fin n)))) using 1
    ext x
    ring
  · rintro ⟨m, hm⟩
    let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single (0 : Fin n) (1 : ℝ)
    have he₀ : ‖e₀‖ = 1 := by simp [e₀]
    let t : ℝ := max 1 (2 * (|m| + 1) / ρ)
    have ht_ge_one : 1 ≤ t := le_max_left _ _
    have ht_nonneg : 0 ≤ t := zero_le_one.trans ht_ge_one
    have ht_bound : 2 * (|m| + 1) / ρ ≤ t := le_max_right _ _
    have ht_sq : t ≤ t ^ 2 := by nlinarith
    have hval : -(ρ / 2) * ‖t • e₀‖ ^ 2 = -(ρ / 2) * t ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg ht_nonneg, he₀, mul_one]
    have hle : m ≤ -(ρ / 2) * ‖t • e₀‖ ^ 2 := hm ⟨t • e₀, rfl⟩
    have hm_abs : -|m| ≤ m := neg_abs_le m
    have hmul : 2 * (|m| + 1) ≤ ρ * t := mul_comm t ρ ▸ (div_le_iff₀ hρ).1 ht_bound
    have hmul2 : ρ * t ≤ ρ * t ^ 2 := mul_le_mul_of_nonneg_left ht_sq hρ.le
    linarith

end Erratum1Counterexamples

end Papers.arxiv_2205_01633
