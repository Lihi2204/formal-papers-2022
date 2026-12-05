/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pham Duy Khanh, Boris S. Mordukhovich, Dat
   Ba Tran, "Inexact reduced gradient methods in nonconvex optimization", arXiv:2204.01806,
   https://arxiv.org/abs/2204.01806. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2204_01806.Defs

import PaperLib.Optimization.FirstOrder.RelativeSmoothness
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.Calculus.Gradient

/-!
# Preliminaries for Inexact Reduced Gradient Methods (`arXiv:2204.01806v1`)

This module formalizes the Section 2 and Section 4.1 preliminaries of:

- Pham Duy Khanh, Boris S. Mordukhovich, Dat Ba Tran,
  *Inexact reduced gradient methods in nonconvex optimization*, `arXiv:2204.01806v1` (2022).

## Main declarations

- `descentCondition_iff_convexOn` — equivalence of the `L`-descent condition and convexity of
  `x ↦ (L / 2) * ‖x‖ ^ 2 - f x` (`Section 2`).
- `descentCondition_of_lipschitz_gradient` — `L`-Lipschitz gradients satisfy `L`-descent.
- `lipschitz_gradient_of_descentCondition_of_convexOn` — convex converse (`Section 2`).
- `descentCondition_quad_sub_convex` and `differentiable_and_convexOn_norm_pow_four` —
  quadratic-minus-convex class `f x = (1 / 2) * ⟪A x, x⟫ + ⟪b, x⟫ + c - h x` and `‖C x - d‖ ^ 4`.
- `piecewiseDescentFn`, `piecewiseDescentFn_descentCondition_three_halves`,
  `piecewiseDescentFn_grad_lipschitz_sharp`, and `piecewiseDescent_displayed_grad_counterexample`
  — the Section 2 univariate `C¹` function (`L̃ = 3/2`-descent with optimal gradient Lipschitz
  constant `L = 3`, plus counterexample for the displayed gradient typo in `main.tex:236`).
- `isGradientAssociated_of_tendsto_sub_zero`, `isGradientAssociated_of_norm_le_mul` — gradient
  association criteria `\eqref{dk grad 0}` and `\eqref{d grad}`.
- `AttouchKLAt.absilKLAt`, `AbsilPowerKLAt.absilKLAt`, `absilKLAt_of_grad_ne_zero` — Remark
  `\ref{KL-attouch}` bridging Attouch-type, power-type, nonstationary, and Absil-type KL.
- `frechetEpsSubdiff_eq_closedBall` — Proposition `\eqref{ef-smooth}` showing
  `frechetEpsSubdiff f xBar ε = Metric.closedBall (∇ f xBar) ε` for differentiable functions.
- `exists_irgTrace_nonvacuity` — intended-domain inhabitation check for `IRGTrace`.

## Source correspondence

Compiled `main.tex` (`arXiv:2204.01806v1`), Section 2 (lines
210–310) and Section 4.1 (Proposition `\eqref{ef-smooth}`, lines 707–735).

## Formalization Notes

In `main.tex:233–239`, the displayed formula for `∇ f` in the Section 2 univariate example has
two typos (`3x - 3` instead of `-3x - 3` on `-1 ≤ x ≤ -2/3`, and `x < 1` instead of `x < -1`);
the underlying piecewise function `f` itself (lines 228–232) is `C¹` and satisfies `(3/2)`-descent
with optimal gradient Lipschitz constant `3`. See `README.md#formalization-notes`.
-/

public section

open Filter MeasureTheory Set
open scoped Gradient RealInnerProductSpace Topology

namespace Papers.arxiv_2204_01806

/-! ### `L`-descent condition, convexity characterization, and examples (Section 2) -/

section DescentCondition

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Equivalence between the `L`-descent condition and global convexity of
`x ↦ (L / 2) * ‖x‖ ^ 2 - f x` (`Section 2`, `main.tex:216`). -/
theorem descentCondition_iff_convexOn {L : ℝ} {f : E → ℝ} (hL : 0 < L)
    (hf : Differentiable ℝ f) :
    DescentCondition L f ↔ ConvexOn ℝ Set.univ (fun x : E ↦ (L / 2) * ‖x‖ ^ 2 - f x) := by
  have hphi : ∀ x : E,
      HasFDerivAt (fun y : E ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2)
        (InnerProductSpace.toDual ℝ E x) x := fun x ↦ by
    have hgrad := TauCeti.hasGradientAt_mul_norm_sq_add (E := E) 1 0 x
    have hgrad' : HasGradientAt (fun y : E ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) x x := by
      simpa [add_zero, one_smul] using hgrad
    exact hasGradientAt_iff_hasFDerivAt.mp hgrad'
  have hf_fderiv : ∀ x : E,
      HasFDerivAt f (InnerProductSpace.toDual ℝ E (∇ f x)) x := fun x ↦
    hasGradientAt_iff_hasFDerivAt.mp (hf x).hasGradientAt
  have hrel := Optimization.isRelativelySmoothOn_iff_convexOn_sub
    (s := (Set.univ : Set E)) convex_univ (L := L)
    (φ := fun y : E ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) (f := f)
    (fun x _ ↦ hphi x) (fun x _ ↦ hf_fderiv x)
  have hrel' := Optimization.isRelativelySmoothOn_iff_of_hasGradientAt
    (s := (Set.univ : Set E)) (L := L)
    (φ := fun y : E ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) (f := f)
    (fun x _ ↦ by simpa [add_zero, one_smul] using
      TauCeti.hasGradientAt_mul_norm_sq_add (E := E) 1 0 x)
    (fun x _ ↦ (hf x).hasGradientAt)
  have hfun_eq : (fun x : E ↦ L * ((1 / 2 : ℝ) * ‖x‖ ^ 2) - f x) =
      (fun x : E ↦ (L / 2) * ‖x‖ ^ 2 - f x) := by
    ext x; ring
  rw [hfun_eq] at hrel
  rw [descentCondition_iff, ← hrel, hrel']
  simp only [hL, hf, Set.mem_univ, forall_true_left, true_and]
  have hsq : ∀ x y : E,
      (1 / 2 : ℝ) * ‖y‖ ^ 2 - (1 / 2 : ℝ) * ‖x‖ ^ 2 - ⟪x, y - x⟫ =
        (1 / 2 : ℝ) * ‖y - x‖ ^ 2 := fun x y ↦ by
    have hnorm : ‖y - x‖ ^ 2 = ‖y‖ ^ 2 - 2 * ⟪y, x⟫ + ‖x‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
        ← real_inner_self_eq_norm_sq]
      exact real_inner_sub_sub_self y x
    rw [hnorm, inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm x y]
    ring
  constructor
  · intro h y x
    have hxy := h x y
    rw [hsq x y]
    linarith
  · intro h x y
    have hxy := h y x
    rw [hsq x y] at hxy
    linarith

/-- Any differentiable function with `L`-Lipschitz gradient (`L > 0`) satisfies the `L`-descent
condition (`Section 2`, `main.tex:216`). -/
theorem descentCondition_of_lipschitz_gradient {L : ℝ} {f : E → ℝ} (hL : 0 < L)
    (hf : Differentiable ℝ f) (hlip : ∀ x y : E, ‖∇ f x - ∇ f y‖ ≤ L * ‖x - y‖) :
    DescentCondition L f := by
  rw [descentCondition_iff]
  refine ⟨hL, hf, fun x y ↦ ?_⟩
  have hlip_grad : TauCeti.HasLipschitzGrad L f (∇ f) :=
    ⟨hL.le, fun z ↦ by
      rw [show innerSL ℝ (∇ f z) = InnerProductSpace.toDual ℝ E (∇ f z) by
        ext w; rfl]
      exact hasGradientAt_iff_hasFDerivAt.mp (hf z).hasGradientAt, hlip⟩
  exact hlip_grad.apply_le_add_inner_add_div_norm_sq x y

/-- Converse of the descent lemma for convex functions (`Section 2`, `main.tex:216`): if `f` is
convex and satisfies the `L`-descent condition, then `∇ f` is `L`-Lipschitz continuous. -/
theorem lipschitz_gradient_of_descentCondition_of_convexOn {L : ℝ} {f : E → ℝ}
    (hdesc : DescentCondition L f) (hconv : ConvexOn ℝ Set.univ f) :
    ∀ x y : E, ‖∇ f x - ∇ f y‖ ≤ L * ‖x - y‖ := by
  rcases (descentCondition_iff.1 hdesc) with ⟨hL, hf, hquad⟩
  have hsubgrad : ∀ a b : E, f a + ⟪∇ f a, b - a⟫ ≤ f b := by
    intro a b
    have hle : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        (f (a + t • (b - a)) - f a) / t ≤ f b - f a := by
      intro t ht
      have hcomb : a + t • (b - a) = (1 - t) • a + t • b := by
        rw [smul_sub, sub_smul, one_smul]; abel
      have hc := hconv.2 (Set.mem_univ a) (Set.mem_univ b) (sub_nonneg.2 ht.2.le) ht.1.le
        (by ring)
      rw [← hcomb, smul_eq_mul, smul_eq_mul] at hc
      rw [div_le_iff₀ ht.1]
      linarith
    have hderiv : HasDerivAt (fun t : ℝ ↦ f (a + t • (b - a))) ⟪∇ f a, b - a⟫ 0 := by
      have hline : HasDerivAt (fun t : ℝ ↦ a + t • (b - a)) (b - a) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const (b - a) |>.const_add a
      have hf0 : HasFDerivAt f (InnerProductSpace.toDual ℝ E (∇ f a))
          (a + (0 : ℝ) • (b - a)) := by
        simpa using hasGradientAt_iff_hasFDerivAt.mp (hf a).hasGradientAt
      have hcomp := hf0.comp_hasDerivAt 0 hline
      change HasDerivAt (f ∘ fun t : ℝ ↦ a + t • (b - a)) ⟪∇ f a, b - a⟫ 0
      exact hcomp
    have hlim : Tendsto (fun t : ℝ ↦ (f (a + t • (b - a)) - f a) / t)
        (𝓝[>] (0 : ℝ)) (𝓝 ⟪∇ f a, b - a⟫) := by
      have hd := hasDerivAt_iff_tendsto_slope.1 hderiv
      have hsub : Set.Ioi (0 : ℝ) ⊆ ({0}ᶜ : Set ℝ) := fun t ht ↦ ne_of_gt ht
      have hd' := hd.mono_left (nhdsWithin_mono (0 : ℝ) hsub)
      refine hd'.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t _
      simp [slope_def_field]
    have hev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), (f (a + t • (b - a)) - f a) / t ≤ f b - f a := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      exact hle t ht
    have hres : ⟪∇ f a, b - a⟫ ≤ f b - f a := le_of_tendsto hlim hev
    linarith
  have hco : ∀ a b : E, (1 / (2 * L)) * ‖∇ f b - ∇ f a‖ ^ 2 ≤ f b - f a - ⟪∇ f a, b - a⟫ := by
    intro a b
    let z : E := b - (1 / L) • (∇ f b - ∇ f a)
    have hmin : f a - ⟪∇ f a, a⟫ ≤ f z - ⟪∇ f a, z⟫ := by
      have h1 := hsubgrad a z
      rw [inner_sub_right] at h1
      linarith
    have hq := hquad b z
    have hzb : z - b = -((1 / L) • (∇ f b - ∇ f a)) := by dsimp [z]; abel
    have hzb_norm : ‖z - b‖ ^ 2 = (1 / L) ^ 2 * ‖∇ f b - ∇ f a‖ ^ 2 := by
      rw [hzb, norm_neg, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]
    have hzb_in1 : ⟪∇ f b, z - b⟫ = -(1 / L) * ⟪∇ f b, ∇ f b - ∇ f a⟫ := by
      rw [hzb, inner_neg_right, real_inner_smul_right]; ring
    have hzb_in2 : ⟪∇ f a, z - b⟫ = -(1 / L) * ⟪∇ f a, ∇ f b - ∇ f a⟫ := by
      rw [hzb, inner_neg_right, real_inner_smul_right]; ring
    have hdiff_in : ⟪∇ f b, ∇ f b - ∇ f a⟫ - ⟪∇ f a, ∇ f b - ∇ f a⟫ = ‖∇ f b - ∇ f a‖ ^ 2 := by
      rw [← inner_sub_left, real_inner_self_eq_norm_sq]
    have hsub_z : ⟪∇ f a, z⟫ = ⟪∇ f a, b⟫ + ⟪∇ f a, z - b⟫ := by
      calc ⟪∇ f a, z⟫ = ⟪∇ f a, b + (z - b)⟫ := by rw [add_sub_cancel]
        _ = ⟪∇ f a, b⟫ + ⟪∇ f a, z - b⟫ := inner_add_right _ _ _
    have hsub_ba : ⟪∇ f a, b - a⟫ = ⟪∇ f a, b⟫ - ⟪∇ f a, a⟫ := inner_sub_right _ _ _
    have hLne : L ≠ 0 := hL.ne'
    have hcomb : f z - ⟪∇ f a, z⟫ ≤ f b - ⟪∇ f a, b⟫ - (1 / (2 * L)) * ‖∇ f b - ∇ f a‖ ^ 2 := by
      rw [hsub_z, hzb_in2]
      rw [hzb_norm, hzb_in1] at hq
      have hstep : -(1 / L) * ⟪∇ f b, ∇ f b - ∇ f a⟫ - -(1 / L) * ⟪∇ f a, ∇ f b - ∇ f a⟫ =
          -(1 / L) * ‖∇ f b - ∇ f a‖ ^ 2 := by
        rw [← hdiff_in]; ring
      have hstep2 : (L / 2) * ((1 / L) ^ 2 * ‖∇ f b - ∇ f a‖ ^ 2) =
          (1 / (2 * L)) * ‖∇ f b - ∇ f a‖ ^ 2 := by
        field_simp [hLne]
      have hcoef : -(1 / L) * ‖∇ f b - ∇ f a‖ ^ 2 + (1 / (2 * L)) * ‖∇ f b - ∇ f a‖ ^ 2 =
          -(1 / (2 * L)) * ‖∇ f b - ∇ f a‖ ^ 2 := by
        field_simp [hLne]; ring
      linarith
    linarith
  intro x y
  have h1 := hco x y
  have h2 := hco y x
  have hsum : (1 / L) * ‖∇ f x - ∇ f y‖ ^ 2 ≤ ⟪∇ f x - ∇ f y, x - y⟫ := by
    have hsym : ‖∇ f y - ∇ f x‖ = ‖∇ f x - ∇ f y‖ := norm_sub_rev _ _
    rw [hsym] at h1
    have hin : -⟪∇ f x, y - x⟫ - ⟪∇ f y, x - y⟫ = ⟪∇ f x - ∇ f y, x - y⟫ := by
      rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_sub_right]; ring
    have hLne : L ≠ 0 := hL.ne'
    have hcoef : (1 / (2 * L)) * ‖∇ f x - ∇ f y‖ ^ 2 + (1 / (2 * L)) * ‖∇ f x - ∇ f y‖ ^ 2 =
        (1 / L) * ‖∇ f x - ∇ f y‖ ^ 2 := by
      field_simp [hLne]; ring
    linarith
  have hcs : ⟪∇ f x - ∇ f y, x - y⟫ ≤ ‖∇ f x - ∇ f y‖ * ‖x - y‖ :=
    real_inner_le_norm _ _
  have hsq : ‖∇ f x - ∇ f y‖ ^ 2 ≤ (L * ‖x - y‖) * ‖∇ f x - ∇ f y‖ := by
    have hmul := mul_le_mul_of_nonneg_left (hsum.trans hcs) hL.le
    have hLne : L ≠ 0 := hL.ne'
    have hlhs : L * ((1 / L) * ‖∇ f x - ∇ f y‖ ^ 2) = ‖∇ f x - ∇ f y‖ ^ 2 := by
      field_simp [hLne]
    linarith
  by_cases h0 : ‖∇ f x - ∇ f y‖ = 0
  · rw [h0]; positivity
  · have hpos : 0 < ‖∇ f x - ∇ f y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    nlinarith

/-- Quadratic-minus-convex class (`main.tex:218–224`): for any continuous linear operator `A` on
`E`, vector `b : E`, constant `c : ℝ`, and differentiable convex function `h : E → ℝ`, the
function `f x := (1 / 2) * ⟪A x, x⟫ + ⟪b, x⟫ + c - h x` satisfies the `L`-descent condition for
any `L > 0` such that `L * ‖x‖ ^ 2 - ⟪A x, x⟫ ≥ 0` for all `x : E`. -/
theorem descentCondition_quad_sub_convex (A : E →L[ℝ] E) (b : E) (c : ℝ) {h : E → ℝ}
    (hh_diff : Differentiable ℝ h) (hh_conv : ConvexOn ℝ Set.univ h)
    {L : ℝ} (hL : 0 < L) (hL_psd : ∀ x : E, ⟪A x, x⟫ ≤ L * ‖x‖ ^ 2) :
    DescentCondition L (fun x : E ↦ (1 / 2 : ℝ) * ⟪A x, x⟫ + ⟪b, x⟫ + c - h x) := by
  let q : E → ℝ := fun x ↦ (L / 2) * ‖x‖ ^ 2 - ((1 / 2 : ℝ) * ⟪A x, x⟫ + ⟪b, x⟫ + c)
  have hq_conv : ConvexOn ℝ Set.univ q := by
    refine ⟨convex_univ, fun x _ y _ a b' ha hb' hab ↦ ?_⟩
    have hlin_b : ⟪b, a • x + b' • y⟫ = a * ⟪b, x⟫ + b' * ⟪b, y⟫ := by
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    have hdiff_id : ‖x - y‖ ^ 2 = ‖x‖ ^ 2 - 2 * ⟪x, y⟫ + ‖y‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
        ← real_inner_self_eq_norm_sq]
      exact real_inner_sub_sub_self x y
    have ha_sq : a ^ 2 = a * (1 - b') := by
      have : 1 - b' = a := by linarith
      rw [this, sq]
    have hb_sq : b' ^ 2 = b' * (1 - a) := by
      have : 1 - a = b' := by linarith
      rw [this, sq]
    have hnorm_comb : ‖a • x + b' • y‖ ^ 2 =
        a * ‖x‖ ^ 2 + b' * ‖y‖ ^ 2 - a * b' * ‖x - y‖ ^ 2 := by
      have h1 : ⟪a • x + b' • y, a • x + b' • y⟫ =
          a ^ 2 * ⟪x, x⟫ + 2 * a * b' * ⟪x, y⟫ + b' ^ 2 * ⟪y, y⟫ := by
        simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
          real_inner_comm y x]
        ring
      rw [← real_inner_self_eq_norm_sq, h1, real_inner_self_eq_norm_sq,
        real_inner_self_eq_norm_sq, hdiff_id, ha_sq, hb_sq]
      ring
    have hA_comb : ⟪A (a • x + b' • y), a • x + b' • y⟫ =
        a * ⟪A x, x⟫ + b' * ⟪A y, y⟫ - a * b' * ⟪A (x - y), x - y⟫ := by
      have h1 : ⟪A (a • x + b' • y), a • x + b' • y⟫ =
          a ^ 2 * ⟪A x, x⟫ + a * b' * (⟪A x, y⟫ + ⟪A y, x⟫) + b' ^ 2 * ⟪A y, y⟫ := by
        simp only [map_add, map_smul, inner_add_left, inner_add_right,
          real_inner_smul_left, real_inner_smul_right]
        ring
      rw [h1, map_sub, inner_sub_left, inner_sub_right, inner_sub_right, ha_sq, hb_sq]
      ring
    have hpsd := hL_psd (x - y)
    have hgap : 0 ≤ a * b' * ((L / 2) * ‖x - y‖ ^ 2 - (1 / 2 : ℝ) * ⟪A (x - y), x - y⟫) := by
      exact mul_nonneg (mul_nonneg ha hb') (by linarith)
    have hc_eq : c = a * c + b' * c := by rw [← add_mul, hab, one_mul]
    dsimp [q]
    rw [hnorm_comb, hA_comb, hlin_b]
    linarith
  have hdiff_f : Differentiable ℝ (fun x : E ↦ (1 / 2 : ℝ) * ⟪A x, x⟫ + ⟪b, x⟫ + c - h x) := by
    intro x
    have h1 : DifferentiableAt ℝ (fun y : E ↦ (1 / 2 : ℝ) * ⟪A y, y⟫) x :=
      ((A.differentiableAt (x := x)).inner ℝ (differentiableAt_id (𝕜 := ℝ))).const_mul (1 / 2 : ℝ)
    have h2 : DifferentiableAt ℝ (fun y : E ↦ ⟪b, y⟫) x :=
      (innerSL ℝ b : E →L[ℝ] ℝ).differentiableAt (x := x)
    exact ((h1.add h2).add (differentiableAt_const c)).sub (hh_diff x)
  rw [descentCondition_iff_convexOn hL hdiff_f]
  have hfun_eq : (fun x : E ↦ (L / 2) * ‖x‖ ^ 2 -
      ((1 / 2 : ℝ) * ⟪A x, x⟫ + ⟪b, x⟫ + c - h x)) = fun x ↦ q x + h x := by
    ext x; dsimp [q]; ring
  rw [hfun_eq]
  exact hq_conv.add hh_conv

omit [CompleteSpace E] in
/-- The Section 2 quartic example `h x = ‖C x - d‖ ^ 4` (`main.tex:220`) is everywhere
differentiable and convex. -/
theorem differentiable_and_convexOn_norm_pow_four {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (C : E →L[ℝ] F) (d : F) :
    Differentiable ℝ (fun x : E ↦ ‖C x - d‖ ^ 4) ∧
      ConvexOn ℝ Set.univ (fun x : E ↦ ‖C x - d‖ ^ 4) := by
  have hsq_eq : (fun x : E ↦ ‖C x - d‖ ^ 4) = fun x : E ↦ ⟪C x - d, C x - d⟫ ^ 2 := by
    ext x
    rw [real_inner_self_eq_norm_sq, ← pow_mul]
  constructor
  · rw [hsq_eq]
    intro x
    have hlin : DifferentiableAt ℝ (fun y : E ↦ C y - d) x :=
      (C.differentiableAt (x := x)).sub (differentiableAt_const d)
    exact (hlin.inner ℝ hlin).pow 2
  · refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have hcomb : C (a • x + b • y) - d = a • (C x - d) + b • (C y - d) := by
      rw [map_add, map_smul, map_smul, smul_sub, smul_sub]
      have hd : a • d + b • d = d := by rw [← add_smul, hab, one_smul]
      calc a • C x + b • C y - d = a • C x + b • C y - (a • d + b • d) := by rw [hd]
        _ = (a • C x - a • d) + (b • C y - b • d) := by abel
    have htri : ‖C (a • x + b • y) - d‖ ≤ a * ‖C x - d‖ + b * ‖C y - d‖ := by
      rw [hcomb]
      calc ‖a • (C x - d) + b • (C y - d)‖
          ≤ ‖a • (C x - d)‖ + ‖b • (C y - d)‖ := norm_add_le _ _
        _ = a * ‖C x - d‖ + b * ‖C y - d‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    have hpow4 : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun t : ℝ ↦ t ^ 4) := convexOn_pow 4
    have hstep : (a * ‖C x - d‖ + b * ‖C y - d‖) ^ 4 ≤
        a * ‖C x - d‖ ^ 4 + b * ‖C y - d‖ ^ 4 := by
      simpa [smul_eq_mul] using
        hpow4.2 (norm_nonneg (C x - d)) (norm_nonneg (C y - d)) ha hb hab
    exact (pow_le_pow_left₀ (norm_nonneg _) htri 4).trans (by simpa [smul_eq_mul] using hstep)

end DescentCondition

/-! ### Section 2 univariate example: `(3/2)`-descent vs `3`-Lipschitz gradient -/

section UnivariateExample

/-- The Section 2 piecewise `C¹` univariate function `f : ℝ → ℝ` (`main.tex:228–232`). -/
noncomputable def piecewiseDescentFn (x : ℝ) : ℝ :=
  if |x| < 2 / 3 then (3 / 4 : ℝ) * x ^ 2
  else if |x| ≤ 1 then -(3 / 2 : ℝ) * x ^ 2 + 3 * |x| - 1
  else |x| - x ^ 2 / 2

/-- Definitional equality unfolding `piecewiseDescentFn`. -/
theorem piecewiseDescentFn_def (x : ℝ) :
    piecewiseDescentFn x =
      if |x| < 2 / 3 then (3 / 4 : ℝ) * x ^ 2
      else if |x| ≤ 1 then -(3 / 2 : ℝ) * x ^ 2 + 3 * |x| - 1
      else |x| - x ^ 2 / 2 := by
  rfl

/-- Closed-form derivative of `piecewiseDescentFn` (`main.tex:233–239`, with corrected sign
`-3x - 3` on `[-1, -2/3]` and `x < -1`). -/
noncomputable def piecewiseDescentDeriv (x : ℝ) : ℝ :=
  if |x| < 2 / 3 then (3 / 2 : ℝ) * x
  else if x ∈ Set.Icc (2 / 3 : ℝ) 1 then -3 * x + 3
  else if x ∈ Set.Icc (-1 : ℝ) (-2 / 3 : ℝ) then -3 * x - 3
  else if 1 < x then 1 - x
  else -1 - x

/-- Definitional equality unfolding `piecewiseDescentDeriv`. -/
theorem piecewiseDescentDeriv_def (x : ℝ) :
    piecewiseDescentDeriv x =
      if |x| < 2 / 3 then (3 / 2 : ℝ) * x
      else if x ∈ Set.Icc (2 / 3 : ℝ) 1 then -3 * x + 3
      else if x ∈ Set.Icc (-1 : ℝ) (-2 / 3 : ℝ) then -3 * x - 3
      else if 1 < x then 1 - x
      else -1 - x := by
  rfl

private lemma piecewiseDescentFn_eq_mid {x : ℝ} (hx : x ∈ Set.Icc (2 / 3 : ℝ) 1) :
    piecewiseDescentFn x = -(3 / 2 : ℝ) * x ^ 2 + 3 * x - 1 := by
  have hx_pos : 0 ≤ x := le_trans (by norm_num) hx.1
  have hnot : ¬ x < 2 / 3 := not_lt.2 hx.1
  simp [piecewiseDescentFn, abs_of_nonneg hx_pos, hnot, hx.2]

private lemma piecewiseDescentFn_eq_mid_neg {x : ℝ}
    (hx : x ∈ Set.Icc (-1 : ℝ) (-2 / 3 : ℝ)) :
    piecewiseDescentFn x = -(3 / 2 : ℝ) * x ^ 2 - 3 * x - 1 := by
  have hx_nonpos : x ≤ 0 := le_trans hx.2 (by norm_num)
  have hnot : ¬ -x < 2 / 3 := by linarith [hx.2]
  have hle : -x ≤ 1 := by linarith [hx.1]
  simp only [piecewiseDescentFn, abs_of_nonpos hx_nonpos, hnot, hle, ↓reduceIte]
  ring

private lemma piecewiseDescentFn_eq_top {x : ℝ} (hx : 1 < x) :
    piecewiseDescentFn x = x - x ^ 2 / 2 := by
  have hx0 : 0 ≤ x := le_trans (by norm_num) hx.le
  have h1 : ¬ x < 2 / 3 := by linarith
  have h2 : ¬ x ≤ 1 := not_le.2 hx
  simp [piecewiseDescentFn, abs_of_nonneg hx0, h1, h2]

private lemma piecewiseDescentFn_eq_bot {x : ℝ} (hx : x < -1) :
    piecewiseDescentFn x = -x - x ^ 2 / 2 := by
  have hx0 : x ≤ 0 := by linarith
  have h1 : ¬ -x < 2 / 3 := by linarith
  have h2 : ¬ -x ≤ 1 := by linarith
  simp [piecewiseDescentFn, abs_of_nonpos hx0, h1, h2]

private lemma hasDerivAt_join {f p q : ℝ → ℝ} {x d : ℝ}
    (hp : f x = p x) (hq : p x = q x)
    (hleft : ∀ᶠ y in 𝓝[<] x, f y = p y)
    (hright : ∀ᶠ y in 𝓝[>] x, f y = q y)
    (hdp : HasDerivAt p d x) (hdq : HasDerivAt q d x) :
    HasDerivAt f d x := by
  have hL : HasDerivWithinAt f d (Set.Iic x) x := by
    refine hdp.hasDerivWithinAt.congr_of_eventuallyEq ?_ hp
    change ∀ᶠ y in 𝓝[≤] x, f y = p y
    rw [eventually_nhdsWithin_iff] at hleft ⊢
    filter_upwards [hleft] with y hy hyx
    rcases eq_or_lt_of_le hyx with rfl | hlt
    · exact hp
    · exact hy hlt
  have hR : HasDerivWithinAt f d (Set.Ici x) x := by
    refine hdq.hasDerivWithinAt.congr_of_eventuallyEq ?_ (hp.trans hq)
    change ∀ᶠ y in 𝓝[≥] x, f y = q y
    rw [eventually_nhdsWithin_iff] at hright ⊢
    filter_upwards [hright] with y hy hxy
    rcases eq_or_lt_of_le hxy with rfl | hlt
    · exact hp.trans hq
    · exact hy hlt
  rw [← hasDerivWithinAt_univ]
  convert hL.union hR using 1
  exact (Set.Iic_union_Ici (a := x)).symm

/-- `piecewiseDescentFn` is differentiable everywhere with derivative `piecewiseDescentDeriv`. -/
theorem hasDerivAt_piecewiseDescentFn (x : ℝ) :
    HasDerivAt piecewiseDescentFn (piecewiseDescentDeriv x) x := by
  have hquad1 : ∀ y : ℝ, HasDerivAt (fun t : ℝ ↦ (3 / 4 : ℝ) * t ^ 2) ((3 / 2 : ℝ) * y) y := by
    intro y
    convert (hasDerivAt_pow 2 y).const_mul (3 / 4 : ℝ) using 1
    ring
  have hquadPos : ∀ y : ℝ,
      HasDerivAt (fun t : ℝ ↦ -(3 / 2 : ℝ) * t ^ 2 + 3 * t - 1) (-3 * y + 3) y := by
    intro y
    have h1 : HasDerivAt (fun t : ℝ ↦ -(3 / 2 : ℝ) * t ^ 2) (-3 * y) y := by
      convert (hasDerivAt_pow 2 y).const_mul (-(3 / 2 : ℝ)) using 1; ring
    have h2 : HasDerivAt (fun t : ℝ ↦ (3 : ℝ) * t) 3 y := by
      simpa using (hasDerivAt_id' y).const_mul (3 : ℝ)
    convert (h1.add h2).sub (hasDerivAt_const y (1 : ℝ)) using 1
    ring
  have hquadNeg : ∀ y : ℝ,
      HasDerivAt (fun t : ℝ ↦ -(3 / 2 : ℝ) * t ^ 2 - 3 * t - 1) (-3 * y - 3) y := by
    intro y
    have h1 : HasDerivAt (fun t : ℝ ↦ -(3 / 2 : ℝ) * t ^ 2) (-3 * y) y := by
      convert (hasDerivAt_pow 2 y).const_mul (-(3 / 2 : ℝ)) using 1; ring
    have h2 : HasDerivAt (fun t : ℝ ↦ (3 : ℝ) * t) 3 y := by
      simpa using (hasDerivAt_id' y).const_mul (3 : ℝ)
    convert (h1.sub h2).sub (hasDerivAt_const y (1 : ℝ)) using 1
    ring
  have htailPos : ∀ y : ℝ, HasDerivAt (fun t : ℝ ↦ t - t ^ 2 / 2) (1 - y) y := by
    intro y
    have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) y y := by
      convert (hasDerivAt_pow 2 y).div_const (2 : ℝ) using 1; ring
    exact (hasDerivAt_id y).sub h2
  have htailNeg : ∀ y : ℝ, HasDerivAt (fun t : ℝ ↦ -t - t ^ 2 / 2) (-1 - y) y := by
    intro y
    have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) y y := by
      convert (hasDerivAt_pow 2 y).div_const (2 : ℝ) using 1; ring
    exact (hasDerivAt_id y).neg.sub h2
  rcases lt_trichotomy x (-1 : ℝ) with hx1 | rfl | hx1
  · have hnhd : ∀ᶠ y in 𝓝 x, piecewiseDescentFn y = -y - y ^ 2 / 2 := by
      filter_upwards [Iio_mem_nhds hx1] with y hy
      exact piecewiseDescentFn_eq_bot hy
    have hder : piecewiseDescentDeriv x = -1 - x := by
      have hnot1 : ¬ |x| < 2 / 3 := by rw [abs_of_neg (by linarith), not_lt]; linarith
      have hnot2 : x ∉ Set.Icc (2 / 3 : ℝ) 1 := fun h ↦ by linarith [h.1]
      have hnot3 : x ∉ Set.Icc (-1 : ℝ) (-2 / 3 : ℝ) := fun h ↦ by linarith [h.1]
      have hnot4 : ¬ 1 < x := by linarith
      simp [piecewiseDescentDeriv, hnot1, hnot2, hnot3, hnot4]
    rw [hder]
    exact (htailNeg x).congr_of_eventuallyEq hnhd
  · have hder : piecewiseDescentDeriv (-1 : ℝ) = 0 := by norm_num [piecewiseDescentDeriv]
    rw [hder]
    refine hasDerivAt_join (f := piecewiseDescentFn)
      (p := fun t : ℝ ↦ -t - t ^ 2 / 2)
      (q := fun t : ℝ ↦ -(3 / 2 : ℝ) * t ^ 2 - 3 * t - 1) ?_ (by norm_num) ?_ ?_ ?_ ?_
    · exact (piecewiseDescentFn_eq_mid_neg (by norm_num)).trans (by norm_num)
    · rw [eventually_nhdsWithin_iff]
      exact Eventually.of_forall fun y hy ↦ piecewiseDescentFn_eq_bot hy
    · rw [eventually_nhdsWithin_iff]
      filter_upwards [Iio_mem_nhds (by norm_num : (-1 : ℝ) < -2 / 3)] with y hy hy_gt
      exact piecewiseDescentFn_eq_mid_neg ⟨le_of_lt hy_gt, le_of_lt hy⟩
    · convert htailNeg (-1) using 1; norm_num
    · convert hquadNeg (-1) using 1; norm_num
  · rcases lt_trichotomy x (-2 / 3 : ℝ) with hx2 | rfl | hx2
    · have hnhd : ∀ᶠ y in 𝓝 x,
          piecewiseDescentFn y = -(3 / 2 : ℝ) * y ^ 2 - 3 * y - 1 := by
        filter_upwards [Ioo_mem_nhds hx1 hx2] with y hy
        exact piecewiseDescentFn_eq_mid_neg ⟨hy.1.le, hy.2.le⟩
      have hder : piecewiseDescentDeriv x = -3 * x - 3 := by
        have hnot1 : ¬ |x| < 2 / 3 := by rw [abs_of_neg (by linarith), not_lt]; linarith
        have hnot2 : x ∉ Set.Icc (2 / 3 : ℝ) 1 := fun h ↦ by linarith [h.1]
        have hmem3 : x ∈ Set.Icc (-1 : ℝ) (-2 / 3 : ℝ) := ⟨hx1.le, hx2.le⟩
        simp [piecewiseDescentDeriv, hnot1, hnot2, hmem3]
      rw [hder]
      exact (hquadNeg x).congr_of_eventuallyEq hnhd
    · have hder : piecewiseDescentDeriv (-2 / 3 : ℝ) = -1 := by
        norm_num [piecewiseDescentDeriv, abs_of_neg]
      rw [hder]
      refine hasDerivAt_join (f := piecewiseDescentFn)
        (p := fun t : ℝ ↦ -(3 / 2 : ℝ) * t ^ 2 - 3 * t - 1)
        (q := fun t : ℝ ↦ (3 / 4 : ℝ) * t ^ 2) ?_ (by norm_num) ?_ ?_ ?_ ?_
      · exact piecewiseDescentFn_eq_mid_neg ⟨by norm_num, le_rfl⟩
      · rw [eventually_nhdsWithin_iff]
        filter_upwards [Ioi_mem_nhds (by norm_num : (-1 : ℝ) < -2 / 3)] with y hy hy_lt
        exact piecewiseDescentFn_eq_mid_neg ⟨hy.le, hy_lt.le⟩
      · rw [eventually_nhdsWithin_iff]
        filter_upwards [Iio_mem_nhds (by norm_num : (-2 / 3 : ℝ) < 2 / 3)] with y hy hy_gt
        have habs : |y| < 2 / 3 := abs_lt.2 ⟨by linarith [Set.mem_Ioi.1 hy_gt], hy⟩
        simp [piecewiseDescentFn, habs]
      · convert hquadNeg (-2 / 3) using 1; norm_num
      · convert hquad1 (-2 / 3) using 1; norm_num
    · rcases lt_trichotomy x (2 / 3 : ℝ) with hx3 | rfl | hx3
      · have hlt_abs : |x| < 2 / 3 := abs_lt.2 ⟨by linarith, hx3⟩
        have hnhd : ∀ᶠ y in 𝓝 x, piecewiseDescentFn y = (3 / 4 : ℝ) * y ^ 2 := by
          filter_upwards [Ioo_mem_nhds hx2 hx3] with y hy
          have habs : |y| < 2 / 3 := abs_lt.2 ⟨by linarith [hy.1], hy.2⟩
          simp [piecewiseDescentFn, habs]
        have hder : piecewiseDescentDeriv x = (3 / 2 : ℝ) * x := by
          simp [piecewiseDescentDeriv, hlt_abs]
        rw [hder]
        exact (hquad1 x).congr_of_eventuallyEq hnhd
      · have hder : piecewiseDescentDeriv (2 / 3 : ℝ) = 1 := by
          norm_num [piecewiseDescentDeriv, abs_of_pos]
        rw [hder]
        refine hasDerivAt_join (f := piecewiseDescentFn)
          (p := fun t : ℝ ↦ (3 / 4 : ℝ) * t ^ 2)
          (q := fun t : ℝ ↦ -(3 / 2 : ℝ) * t ^ 2 + 3 * t - 1) ?_ (by norm_num) ?_ ?_ ?_ ?_
        · exact (piecewiseDescentFn_eq_mid ⟨le_rfl, by norm_num⟩).trans (by norm_num)
        · rw [eventually_nhdsWithin_iff]
          filter_upwards [Ioi_mem_nhds (by norm_num : (-2 / 3 : ℝ) < 2 / 3)] with y hy hy_lt
          have habs : |y| < 2 / 3 := abs_lt.2 ⟨by linarith [Set.mem_Ioi.1 hy], hy_lt⟩
          simp [piecewiseDescentFn, habs]
        · rw [eventually_nhdsWithin_iff]
          filter_upwards [Iio_mem_nhds (by norm_num : (2 / 3 : ℝ) < 1)] with y hy hy_gt
          exact piecewiseDescentFn_eq_mid ⟨hy_gt.le, hy.le⟩
        · convert hquad1 (2 / 3) using 1; norm_num
        · convert hquadPos (2 / 3) using 1; norm_num
      · rcases lt_trichotomy x 1 with hx4 | rfl | hx4
        · have hnhd : ∀ᶠ y in 𝓝 x,
              piecewiseDescentFn y = -(3 / 2 : ℝ) * y ^ 2 + 3 * y - 1 := by
            filter_upwards [Ioo_mem_nhds hx3 hx4] with y hy
            exact piecewiseDescentFn_eq_mid ⟨hy.1.le, hy.2.le⟩
          have hder : piecewiseDescentDeriv x = -3 * x + 3 := by
            have hnot1 : ¬ |x| < 2 / 3 := by rw [abs_of_pos (by linarith), not_lt]; linarith
            have hmem2 : x ∈ Set.Icc (2 / 3 : ℝ) 1 := ⟨hx3.le, hx4.le⟩
            simp [piecewiseDescentDeriv, hnot1, hmem2]
          rw [hder]
          exact (hquadPos x).congr_of_eventuallyEq hnhd
        · have hder : piecewiseDescentDeriv (1 : ℝ) = 0 := by norm_num [piecewiseDescentDeriv]
          rw [hder]
          refine hasDerivAt_join (f := piecewiseDescentFn)
            (p := fun t : ℝ ↦ -(3 / 2 : ℝ) * t ^ 2 + 3 * t - 1)
            (q := fun t : ℝ ↦ t - t ^ 2 / 2) ?_ (by norm_num) ?_ ?_ ?_ ?_
          · exact piecewiseDescentFn_eq_mid (by norm_num)
          · rw [eventually_nhdsWithin_iff]
            filter_upwards [Ioi_mem_nhds (by norm_num : (2 / 3 : ℝ) < 1)] with y hy hy_lt
            exact piecewiseDescentFn_eq_mid ⟨hy.le, hy_lt.le⟩
          · rw [eventually_nhdsWithin_iff]
            exact Eventually.of_forall fun y hy ↦ piecewiseDescentFn_eq_top hy
          · convert hquadPos 1 using 1; norm_num
          · convert htailPos 1 using 1; norm_num
        · have hnhd : ∀ᶠ y in 𝓝 x, piecewiseDescentFn y = y - y ^ 2 / 2 := by
            filter_upwards [Ioi_mem_nhds hx4] with y hy
            exact piecewiseDescentFn_eq_top hy
          have hder : piecewiseDescentDeriv x = 1 - x := by
            have hnot1 : ¬ |x| < 2 / 3 := by rw [abs_of_pos (by linarith), not_lt]; linarith
            have hnot2 : x ∉ Set.Icc (2 / 3 : ℝ) 1 := fun h ↦ by linarith [h.2]
            have hnot3 : x ∉ Set.Icc (-1 : ℝ) (-2 / 3 : ℝ) := fun h ↦ by linarith [h.2]
            simp [piecewiseDescentDeriv, hnot1, hnot2, hnot3, hx4]
          rw [hder]
          exact (htailPos x).congr_of_eventuallyEq hnhd

private lemma piecewiseDescentDeriv_eq_five_branch (x : ℝ) :
    piecewiseDescentDeriv x =
      if x ≤ -1 then -1 - x
      else if x ≤ -2 / 3 then -3 * x - 3
      else if x < 2 / 3 then (3 / 2 : ℝ) * x
      else if x ≤ 1 then -3 * x + 3
      else 1 - x := by
  dsimp [piecewiseDescentDeriv]
  by_cases h1 : x ≤ -1
  · rcases eq_or_lt_of_le h1 with rfl | hlt
    · norm_num
    · have ha : ¬ |x| < 2 / 3 := by rw [abs_of_neg (by linarith), not_lt]; linarith
      have hb : x ∉ Set.Icc (2 / 3 : ℝ) 1 := fun h ↦ by linarith [h.1]
      have hc : x ∉ Set.Icc (-1 : ℝ) (-2 / 3 : ℝ) := fun h ↦ by linarith [h.1]
      have hd : ¬ 1 < x := by linarith
      simp [h1, ha, hb, hc, hd]
  · by_cases h2 : x ≤ -2 / 3
    · have ha : ¬ |x| < 2 / 3 := by rw [abs_of_neg (by linarith), not_lt]; linarith
      have hb : x ∉ Set.Icc (2 / 3 : ℝ) 1 := fun h ↦ by linarith [h.1]
      have hc : x ∈ Set.Icc (-1 : ℝ) (-2 / 3 : ℝ) := ⟨by linarith, h2⟩
      simp [h1, h2, ha, hb, hc]
    · by_cases h3 : x < 2 / 3
      · have ha : |x| < 2 / 3 := abs_lt.2 ⟨by linarith, h3⟩
        simp [h1, h2, h3, ha]
      · by_cases h4 : x ≤ 1
        · have ha : ¬ |x| < 2 / 3 := by rw [abs_of_nonneg (by linarith), not_lt]; linarith
          have hb : x ∈ Set.Icc (2 / 3 : ℝ) 1 := ⟨by linarith, h4⟩
          simp [h1, h2, h3, h4, ha, hb]
        · have ha : ¬ |x| < 2 / 3 := by rw [abs_of_nonneg (by linarith), not_lt]; linarith
          have hb : x ∉ Set.Icc (2 / 3 : ℝ) 1 := fun h ↦ by linarith [h.2]
          have hc : x ∉ Set.Icc (-1 : ℝ) (-2 / 3 : ℝ) := fun h ↦ by linarith [h.2]
          have hd : 1 < x := by linarith
          simp [h1, h2, h3, h4, ha, hb, hc, hd]

/-- The Section 2 univariate example `piecewiseDescentFn` satisfies the `(3 / 2)`-descent
condition (`main.tex:241`, `L̃ = 3/2`). -/
theorem piecewiseDescentFn_descentCondition_three_halves :
    DescentCondition (3 / 2) piecewiseDescentFn := by
  have hdiff : Differentiable ℝ piecewiseDescentFn := fun x ↦
    (hasDerivAt_piecewiseDescentFn x).differentiableAt
  rw [descentCondition_iff_convexOn (by norm_num) hdiff]
  let g : ℝ → ℝ := fun x ↦ ((3 / 2 : ℝ) / 2) * ‖x‖ ^ 2 - piecewiseDescentFn x
  have hg_deriv : ∀ x : ℝ, HasDerivAt g ((3 / 2 : ℝ) * x - piecewiseDescentDeriv x) x := by
    intro x
    have hq : HasDerivAt (fun t : ℝ ↦ ((3 / 2 : ℝ) / 2) * ‖t‖ ^ 2) ((3 / 2 : ℝ) * x) x := by
      have heq : (fun t : ℝ ↦ ((3 / 2 : ℝ) / 2) * ‖t‖ ^ 2) =
          fun t : ℝ ↦ (3 / 4 : ℝ) * t ^ 2 := by
        ext t
        rw [Real.norm_eq_abs, sq_abs]
        ring
      rw [heq]
      convert (hasDerivAt_pow 2 x).const_mul (3 / 4 : ℝ) using 1
      ring
    exact hq.sub (hasDerivAt_piecewiseDescentFn x)
  have hderiv_mono : Monotone (fun x : ℝ ↦ (3 / 2 : ℝ) * x - piecewiseDescentDeriv x) := by
    intro x y hxy
    simp only [piecewiseDescentDeriv_eq_five_branch]
    split_ifs <;> linarith
  refine convexOn_of_slope_mono_adjacent convex_univ ?_
  intro x y z _ _ hxy hyz
  obtain ⟨c₁, hc₁, hmv₁⟩ := exists_hasDerivAt_eq_slope g
    (fun t ↦ (3 / 2 : ℝ) * t - piecewiseDescentDeriv t) hxy
    (fun t _ ↦ (hg_deriv t).continuousAt.continuousWithinAt)
    (fun t _ ↦ hg_deriv t)
  obtain ⟨c₂, hc₂, hmv₂⟩ := exists_hasDerivAt_eq_slope g
    (fun t ↦ (3 / 2 : ℝ) * t - piecewiseDescentDeriv t) hyz
    (fun t _ ↦ (hg_deriv t).continuousAt.continuousWithinAt)
    (fun t _ ↦ hg_deriv t)
  rw [← hmv₁, ← hmv₂]
  exact hderiv_mono (hc₁.2.trans hc₂.1).le

/-- The gradient of `piecewiseDescentFn` has Lipschitz constant `3` (`main.tex:241`), and
no smaller Lipschitz constant works (sharp at `[2/3, 1]`). -/
theorem piecewiseDescentFn_grad_lipschitz_sharp :
    (∀ x y : ℝ, ‖∇ piecewiseDescentFn x - ∇ piecewiseDescentFn y‖ ≤ 3 * ‖x - y‖) ∧
      (∀ L : ℝ,
        (∀ x y : ℝ, ‖∇ piecewiseDescentFn x - ∇ piecewiseDescentFn y‖ ≤ L * ‖x - y‖) →
        3 ≤ L) := by
  have hgrad : ∀ x : ℝ, ∇ piecewiseDescentFn x = piecewiseDescentDeriv x := fun x ↦
    (hasDerivAt_piecewiseDescentFn x).hasGradientAt'.gradient
  have hmono_add : Monotone (fun x : ℝ ↦ 3 * x + piecewiseDescentDeriv x) := by
    intro x y hxy
    simp only [piecewiseDescentDeriv_eq_five_branch]
    split_ifs <;> linarith
  have hmono_sub : Monotone (fun x : ℝ ↦ 3 * x - piecewiseDescentDeriv x) := by
    intro x y hxy
    simp only [piecewiseDescentDeriv_eq_five_branch]
    split_ifs <;> linarith
  have hlip : ∀ x y : ℝ, x ≤ y →
      |piecewiseDescentDeriv x - piecewiseDescentDeriv y| ≤ 3 * (y - x) := by
    intro x y hxy
    have h1 := hmono_add hxy
    have h2 := hmono_sub hxy
    exact abs_le.2 ⟨by linarith, by linarith⟩
  constructor
  · intro x y
    rw [hgrad x, hgrad y, Real.norm_eq_abs, Real.norm_eq_abs]
    rcases le_total x y with hxy | hyx
    · rw [abs_sub_comm x y, abs_of_nonneg (sub_nonneg.2 hxy)]
      exact hlip x y hxy
    · rw [abs_sub_comm (piecewiseDescentDeriv x), abs_of_nonneg (sub_nonneg.2 hyx)]
      exact hlip y x hyx
  · intro L hL
    have h := hL (2 / 3 : ℝ) 1
    rw [hgrad (2 / 3), hgrad 1] at h
    have h1 : piecewiseDescentDeriv (2 / 3 : ℝ) = 1 := by
      norm_num [piecewiseDescentDeriv, abs_of_pos]
    have h2 : piecewiseDescentDeriv (1 : ℝ) = 0 := by
      norm_num [piecewiseDescentDeriv]
    rw [h1, h2, Real.norm_eq_abs, Real.norm_eq_abs] at h
    norm_num at h
    linarith

/-- Counterexample for the displayed gradient formula in `main.tex:236`: at `x = -5 / 6` (which
lies in `[-1, -2/3]`), the actual derivative of `piecewiseDescentFn` is `-1 / 2`, whereas the
printed expression `3 * x - 3` equals `-11 / 2`. -/
theorem piecewiseDescent_displayed_grad_counterexample :
    ∃ x ∈ Set.Icc (-1 : ℝ) (-2 / 3 : ℝ),
      deriv piecewiseDescentFn x = -(1 / 2 : ℝ) ∧
        deriv piecewiseDescentFn x ≠ 3 * x - 3 := by
  refine ⟨-(5 / 6 : ℝ), by norm_num, ?_, ?_⟩
  · rw [(hasDerivAt_piecewiseDescentFn (-(5 / 6 : ℝ))).deriv,
      piecewiseDescentDeriv_eq_five_branch]
    norm_num
  · rw [(hasDerivAt_piecewiseDescentFn (-(5 / 6 : ℝ))).deriv,
      piecewiseDescentDeriv_eq_five_branch]
    norm_num

end UnivariateExample

/-! ### Gradient-association criteria and KL equivalence (Section 2) -/

section GradientAssociationAndKL

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Sufficient criterion `\eqref{dk grad 0}`: if `‖d k - ∇ f (x k)‖ → 0`, then `d` is gradient
associated with `x`. -/
theorem isGradientAssociated_of_tendsto_sub_zero (f : E → ℝ) (x d : ℕ → E)
    (hlim : Tendsto (fun k ↦ ‖d k - ∇ f (x k)‖) atTop (𝓝 0)) :
    IsGradientAssociated f x d := by
  rw [isGradientAssociated_iff]
  intro J _ hd
  have hsub : Tendsto (fun k ↦ d k - ∇ f (x k)) (atTop ⊓ 𝓟 J) (𝓝 0) :=
    (tendsto_zero_iff_norm_tendsto_zero.2 hlim).mono_left inf_le_left
  simpa using hd.sub hsub

/-- Sufficient criterion `\eqref{d grad}`: if `‖∇ f (x k)‖ ≤ c * ‖d k‖` eventually for some
constant `c > 0`, then `d` is gradient associated with `x`. -/
theorem isGradientAssociated_of_norm_le_mul (f : E → ℝ) (x d : ℕ → E) {c : ℝ}
    (hle : ∀ᶠ k in atTop, ‖∇ f (x k)‖ ≤ c * ‖d k‖) :
    IsGradientAssociated f x d := by
  rw [isGradientAssociated_iff]
  intro J _ hd
  have hnorm_d : Tendsto (fun k ↦ c * ‖d k‖) (atTop ⊓ 𝓟 J) (𝓝 0) := by
    simpa using (hd.norm.const_mul c)
  refine tendsto_zero_iff_norm_tendsto_zero.2 ?_
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (hle.filter_mono inf_le_left) hnorm_d

/-- Remark `\ref{KL-attouch}` (`main.tex:291–308`): for differentiable functions `f`, the
Attouch-type KL property (`AttouchKLAt f xBar`) implies the Absil-type KL property
(`AbsilKLAt f xBar`). -/
theorem AttouchKLAt.absilKLAt {f : E → ℝ} {xBar : E} (h : AttouchKLAt f xBar) :
    AbsilKLAt f xBar := by
  rw [attouchKLAt_iff] at h
  rcases h with ⟨η, U, φ, hη, hU, hφ_cont, hφ_conc, hφ_zero, hφ_c1, hφ_pos, hkl⟩
  let ψ : ℝ → ℝ := fun s ↦ (deriv φ s)⁻¹
  have hφ_diff : ∀ s ∈ Set.Ioo 0 η, DifferentiableAt ℝ φ s := fun s hs ↦
    (hφ_c1.differentiableOn (by simp) s hs).differentiableAt (isOpen_Ioo.mem_nhds hs)
  have hderiv_anti : AntitoneOn (deriv φ) (Set.Ioo 0 η) := by
    intro a ha b hb hab
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    have hba : 0 < b - a := sub_pos.2 hlt
    have ha_icc : a ∈ Set.Icc 0 η := Set.Ioo_subset_Icc_self ha
    have hb_icc : b ∈ Set.Icc 0 η := Set.Ioo_subset_Icc_self hb
    have hleft : (φ b - φ a) / (b - a) ≤ deriv φ a := by
      have hda := (hφ_diff a ha).hasDerivAt
      have hlim := (hasDerivAt_iff_tendsto_slope.1 hda).mono_left
        (nhdsWithin_mono a (fun t (ht : t ∈ Set.Ioi a) ↦ ne_of_gt ht))
      refine ge_of_tendsto hlim ?_
      filter_upwards [Ioo_mem_nhdsGT hlt] with y hy
      let t : ℝ := (y - a) / (b - a)
      have ht0 : 0 < t := div_pos (sub_pos.2 hy.1) hba
      have ht1 : t < 1 := (div_lt_one hba).2 (sub_lt_sub_right hy.2 a)
      have hy_eq : y = (1 - t) • a + t • b := by
        dsimp [t]; field_simp [hba.ne']; ring
      have hc := hφ_conc.2 ha_icc hb_icc (sub_nonneg.2 ht1.le) ht0.le (by ring)
      rw [← hy_eq, smul_eq_mul, smul_eq_mul] at hc
      rw [slope_def_field, le_div_iff₀ (sub_pos.2 hy.1)]
      have hmul : (φ b - φ a) / (b - a) * (y - a) = t * (φ b - φ a) := by
        dsimp [t]; ring
      linarith
    have hright : deriv φ b ≤ (φ b - φ a) / (b - a) := by
      have hdb := (hφ_diff b hb).hasDerivAt
      have hlim := (hasDerivAt_iff_tendsto_slope.1 hdb).mono_left
        (nhdsWithin_mono b (fun t (ht : t ∈ Set.Iio b) ↦ ne_of_lt ht))
      refine le_of_tendsto hlim ?_
      filter_upwards [Ioo_mem_nhdsLT hlt] with y hy
      let t : ℝ := (b - y) / (b - a)
      have ht0 : 0 < t := div_pos (sub_pos.2 hy.2) hba
      have ht1 : t < 1 := (div_lt_one hba).2 (sub_lt_sub_left hy.1 b)
      have hy_eq : y = t • a + (1 - t) • b := by
        dsimp [t]; field_simp [hba.ne']; ring
      have hc := hφ_conc.2 ha_icc hb_icc ht0.le (sub_nonneg.2 ht1.le) (by ring)
      rw [← hy_eq, smul_eq_mul, smul_eq_mul] at hc
      rw [slope_def_field]
      have hneg : y - b < 0 := sub_neg.2 hy.2
      rw [div_le_iff_of_neg hneg]
      have hmul : (φ b - φ a) / (b - a) * (y - b) = -t * (φ b - φ a) := by
        dsimp [t]; ring
      linarith
    exact hright.trans hleft
  have hderiv_cont : ContinuousOn (deriv φ) (Set.Ioo 0 η) := by
    have hcontWithin := (contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo (n := 0)).1 hφ_c1
    exact contDiffOn_zero.1 hcontWithin.2.2
  have hψ_pos : ∀ s ∈ Set.Ioo 0 η, 0 < ψ s := fun s hs ↦ inv_pos.2 (hφ_pos s hs)
  have hψ_mono : MonotoneOn ψ (Set.Ioo 0 η) := fun a ha b hb hab ↦ by
    dsimp [ψ]
    exact inv_anti₀ (hφ_pos b hb) (hderiv_anti ha hb hab)
  have hderiv_int : IntegrableOn (deriv φ) (Set.Ioo 0 η) volume := by
    let a : ℕ → ℝ := fun n ↦ η / (n + 3 : ℝ)
    let b : ℕ → ℝ := fun n ↦ η - η / (n + 3 : ℝ)
    have ha_mem : ∀ n : ℕ, a n ∈ Set.Ioo 0 η := fun n ↦ by
      refine ⟨div_pos hη (by positivity), ?_⟩
      rw [div_lt_iff₀ (by positivity)]
      nlinarith
    have hb_mem : ∀ n : ℕ, b n ∈ Set.Ioo 0 η := fun n ↦ by
      refine ⟨?_, sub_lt_self η (div_pos hη (by positivity))⟩
      dsimp [b]
      have hdiv : η / ((n : ℝ) + 3) < η := by
        rw [div_lt_iff₀ (by positivity)]
        nlinarith
      linarith
    have hab : ∀ n : ℕ, a n ≤ b n := fun n ↦ by
      dsimp [a, b]
      have hdiv : 2 * (η / ((n : ℝ) + 3)) ≤ η := by
        have hpos3 : (0 : ℝ) < (n : ℝ) + 3 := by positivity
        rw [mul_div_assoc', div_le_iff₀ hpos3]
        nlinarith
      linarith
    have hfi : ∀ n : ℕ, IntegrableOn (deriv φ) (Set.Ioc (a n) (b n)) volume := fun n ↦ by
      have hsub : Set.Icc (a n) (b n) ⊆ Set.Ioo 0 η := fun t ht ↦
        ⟨lt_of_lt_of_le (ha_mem n).1 ht.1, lt_of_le_of_lt ht.2 (hb_mem n).2⟩
      exact (hderiv_cont.mono hsub).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    have ha_lim : Tendsto a atTop (𝓝 0) := by
      have hinv : Tendsto (fun n : ℕ ↦ (n : ℝ) + 3) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      simpa [a] using tendsto_const_nhds.div_atTop hinv
    have hb_lim : Tendsto b atTop (𝓝 η) := by
      have hinv : Tendsto (fun n : ℕ ↦ (n : ℝ) + 3) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      have h0 : Tendsto (fun n : ℕ ↦ η / ((n : ℝ) + 3)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hinv
      simpa [b] using tendsto_const_nhds.sub h0
    have hbd : ∀ n : ℕ, ∫ t in Set.Ioc (a n) (b n), ‖deriv φ t‖ ≤ φ η := fun n ↦ by
      have hsub_icc : Set.Icc (a n) (b n) ⊆ Set.Ioo 0 η := fun t ht ↦
        ⟨lt_of_lt_of_le (ha_mem n).1 ht.1, lt_of_le_of_lt ht.2 (hb_mem n).2⟩
      have hdiff_ab : ∀ t ∈ Set.uIcc (a n) (b n), DifferentiableAt ℝ φ t := fun t ht ↦ by
        rw [Set.uIcc_of_le (hab n)] at ht
        exact hφ_diff t (hsub_icc ht)
      have hcont_ab : ContinuousOn (deriv φ) (Set.uIcc (a n) (b n)) := by
        rw [Set.uIcc_of_le (hab n)]
        exact hderiv_cont.mono hsub_icc
      have hint_eq : ∫ t in Set.Ioc (a n) (b n), ‖deriv φ t‖ =
          ∫ t in a n..b n, deriv φ t := by
        rw [intervalIntegral.integral_of_le (hab n)]
        refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
        have ht_mem : t ∈ Set.Ioo 0 η :=
          ⟨(ha_mem n).1.trans ht.1, lt_of_le_of_lt ht.2 (hb_mem n).2⟩
        rw [Real.norm_of_nonneg (hφ_pos t ht_mem).le]
      rw [hint_eq, intervalIntegral.integral_deriv_eq_sub' φ rfl hdiff_ab hcont_ab]
      have hmono_phi : MonotoneOn φ (Set.Icc 0 η) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc (0 : ℝ) η) hφ_cont ?_ ?_
        · rw [interior_Icc]
          exact fun t ht ↦ (hφ_diff t ht).differentiableWithinAt
        · rw [interior_Icc]
          exact fun t ht ↦ (hφ_pos t ht).le
      have ha_nn : 0 ≤ φ (a n) := by
        rw [← hφ_zero]
        exact hmono_phi (Set.left_mem_Icc.2 hη.le)
          ⟨(ha_mem n).1.le, (ha_mem n).2.le⟩ (ha_mem n).1.le
      have hb_le : φ (b n) ≤ φ η :=
        hmono_phi ⟨(hb_mem n).1.le, (hb_mem n).2.le⟩ (Set.right_mem_Icc.2 hη.le)
          (hb_mem n).2.le
      linarith
    have hioc := integrableOn_Ioc_of_intervalIntegral_norm_bounded (I := φ η) hfi ha_lim hb_lim
      (Eventually.of_forall hbd)
    exact hioc.mono_set Set.Ioo_subset_Ioc_self
  have hψ_inv_eq : Set.EqOn (fun s ↦ (ψ s)⁻¹) (deriv φ) (Set.Ioo 0 η) := fun s _ ↦ by
    dsimp [ψ]; rw [inv_inv]
  rw [absilKLAt_iff]
  refine ⟨η, U, ψ, hη, hU, hψ_pos, hψ_mono, hderiv_int.congr_fun hψ_inv_eq.symm measurableSet_Ioo,
    fun x hx hgt hlt ↦ ?_⟩
  have hs_mem : f x - f xBar ∈ Set.Ioo 0 η := ⟨sub_pos.2 hgt, by linarith⟩
  have hd_pos : 0 < deriv φ (f x - f xBar) := hφ_pos _ hs_mem
  have h1 := hkl x hx hgt hlt
  dsimp [ψ]
  rw [inv_le_iff_one_le_mul₀ hd_pos, mul_comm]
  exact h1

/-- Any function satisfying the power-type KL property (`ψ(t) = M t^q` with `M > 0`, `q ∈ (0, 1)`)
satisfies the general Absil-type KL property (`Definition~\ref{KL ine}`). -/
theorem AbsilPowerKLAt.absilKLAt {f : E → ℝ} {xBar : E} {M q : ℝ}
    (h : AbsilPowerKLAt f xBar M q) : AbsilKLAt f xBar := by
  rw [absilPowerKLAt_iff] at h
  rcases h with ⟨hM, hq0, hq1, η, U, hη, hU, hkl⟩
  rw [absilKLAt_iff]
  refine ⟨η, U, fun s ↦ M * s ^ q, hη, hU, ?_, ?_, ?_, hkl⟩
  · intro s hs
    exact mul_pos hM (Real.rpow_pos_of_pos hs.1 q)
  · intro a ha b hb hab
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ha.1.le hab hq0.le) hM.le
  · have hq_neg : -1 < -q := by linarith
    have hint_rpow : IntervalIntegrable (fun s : ℝ ↦ s ^ (-q)) volume 0 η :=
      intervalIntegral.intervalIntegrable_rpow' hq_neg
    have hint_ioc : IntegrableOn (fun s : ℝ ↦ s ^ (-q)) (Set.Ioc 0 η) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hη.le).1 hint_rpow
    have hint_ioo : IntegrableOn (fun s : ℝ ↦ M⁻¹ * s ^ (-q)) (Set.Ioo 0 η) volume :=
      (hint_ioc.mono_set Set.Ioo_subset_Ioc_self).const_mul M⁻¹
    refine hint_ioo.congr_fun (fun s hs ↦ ?_) measurableSet_Ioo
    rw [mul_inv, ← Real.rpow_neg hs.1.le]

/-- Remark `\ref{KL-attouch}` (`main.tex:309`): a `C¹` function satisfies the Absil-type KL
property at every nonstationary point `xBar` (`∇ f xBar ≠ 0`). -/
theorem absilKLAt_of_grad_ne_zero {f : E → ℝ} {xBar : E}
    (hcont : ContinuousAt (∇ f) xBar) (hne : ∇ f xBar ≠ 0) :
    AbsilKLAt f xBar := by
  have hpos : 0 < ‖∇ f xBar‖ := norm_pos_iff.2 hne
  let U : Set E := {x : E | ‖∇ f xBar‖ / 2 ≤ ‖∇ f x‖}
  have hU : U ∈ 𝓝 xBar := by
    have hcont_norm : ContinuousAt (fun x : E ↦ ‖∇ f x‖) xBar := hcont.norm
    exact hcont_norm.preimage_mem_nhds (Ici_mem_nhds (half_lt_self hpos))
  rw [absilKLAt_iff]
  refine ⟨1, U, fun _ ↦ ‖∇ f xBar‖ / 2, zero_lt_one, hU, fun _ _ ↦ half_pos hpos,
    fun _ _ _ _ _ ↦ le_rfl, ?_, fun x hx _ _ ↦ hx⟩
  exact integrableOn_const (hs := measure_Ioo_lt_top.ne)

end GradientAssociationAndKL

/-! ### Fréchet `ε`-subdifferential for differentiable functions (Section 4.1) -/

section FrechetEpsSubdiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Proposition `\eqref{ef-smooth}` (`main.tex:707–735`): when `f : E → ℝ` is differentiable at
`xBar` and `ε > 0`, `frechetEpsSubdiff f xBar ε = Metric.closedBall (∇ f xBar) ε`. -/
theorem frechetEpsSubdiff_eq_closedBall {f : E → ℝ} {xBar : E} {ε : ℝ}
    (hf : DifferentiableAt ℝ f xBar) (hε : 0 < ε) :
    frechetEpsSubdiff f xBar ε = Metric.closedBall (∇ f xBar) ε := by
  rcases subsingleton_or_nontrivial E with hsub | hnt
  · ext v
    have hv_eq : v = ∇ f xBar := Subsingleton.elim _ _
    have hbot : (𝓝[≠] xBar : Filter E) = ⊥ := by
      rw [← Filter.empty_mem_iff_bot, mem_nhdsWithin]
      refine ⟨Set.univ, isOpen_univ, Set.mem_univ _, ?_⟩
      intro y hy
      exact hy.2 (Subsingleton.elim y xBar)
    simp [mem_frechetEpsSubdiff_iff, Metric.mem_closedBall, hv_eq, hε.le, hbot]
  have hneBot : (𝓝[≠] xBar).NeBot := by
    rw [Filter.neBot_iff]
    intro hbot
    rw [← Filter.empty_mem_iff_bot, mem_nhdsWithin] at hbot
    obtain ⟨V, hVopen, hxV, hVempty⟩ := hbot
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hVopen xBar hxV
    obtain ⟨a, b, hab⟩ := hnt.exists_pair_ne
    let u : E := a - b
    have hu_pos : 0 < ‖u‖ := norm_pos_iff.2 (sub_ne_zero.2 hab)
    let y : E := xBar + (δ / (2 * ‖u‖)) • u
    have hy_mem : y ∈ Metric.ball xBar δ := by
      rw [Metric.mem_ball, dist_eq_norm]
      dsimp [y]
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity)]
      have : δ / (2 * ‖u‖) * ‖u‖ = δ / 2 := by field_simp [hu_pos.ne']
      rw [this]
      exact half_lt_self hδ
    have hy_ne : y ≠ xBar := by
      intro heq
      dsimp [y] at heq
      have h0 : (δ / (2 * ‖u‖)) • u = 0 := by simpa using congrArg (· - xBar) heq
      rw [smul_eq_zero] at h0
      rcases h0 with hd0 | hu0
      · have : (0 : ℝ) < δ / (2 * ‖u‖) := by positivity
        exact this.ne' hd0
      · exact hu_pos.ne' (by rw [hu0, norm_zero])
    exact Set.notMem_empty y (hVempty ⟨hball hy_mem, hy_ne⟩)
  have hgrad : HasGradientAt f (∇ f xBar) xBar := hf.hasGradientAt
  have hderiv_lim : Tendsto
      (fun x : E ↦ (f x - f xBar - ⟪∇ f xBar, x - xBar⟫) / ‖x - xBar‖)
      (𝓝[≠] xBar) (𝓝 0) := by
    have htd := hasFDerivAt_iff_tendsto.1 hgrad
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (htd.mono_left nhdsWithin_le_nhds)
    filter_upwards [self_mem_nhdsWithin] with x _
    rw [norm_div, Real.norm_of_nonneg (norm_nonneg _), div_eq_inv_mul]
    exact le_of_eq rfl
  ext v
  simp only [mem_frechetEpsSubdiff_iff, Metric.mem_closedBall, dist_eq_norm]
  constructor
  · intro hv
    by_contra hlt
    push Not at hlt
    rw [norm_sub_rev] at hlt
    have hnorm_pos : 0 < ‖∇ f xBar - v‖ := hε.trans hlt
    let e : E := ‖∇ f xBar - v‖⁻¹ • (∇ f xBar - v)
    have he_norm : ‖e‖ = 1 := by
      dsimp [e]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hnorm_pos.le),
        inv_mul_cancel₀ hnorm_pos.ne']
    let gap : ℝ := ‖∇ f xBar - v‖ - ε
    have hgap : 0 < gap := sub_pos.2 hlt
    have hsmall : ∀ᶠ x : E in 𝓝[≠] xBar,
        (f x - f xBar - ⟪∇ f xBar, x - xBar⟫) / ‖x - xBar‖ < gap / 2 :=
      hderiv_lim.eventually (Iio_mem_nhds (half_pos hgap))
    rw [eventually_nhdsWithin_iff] at hsmall
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.1 hsmall
    have hfreq : ∃ᶠ x : E in 𝓝[≠] xBar,
        (((f x - f xBar - ⟪v, x - xBar⟫) / ‖x - xBar‖ : ℝ) : EReal) ≤
          ((-ε - gap / 2 : ℝ) : EReal) := by
      rw [Filter.frequently_iff]
      intro U hU
      rw [mem_nhdsWithin_iff_exists_mem_nhds_inter] at hU
      obtain ⟨V, hV, hVU⟩ := hU
      obtain ⟨δ', hδ'_pos, hδ'⟩ := Metric.mem_nhds_iff.1 hV
      let δ₀ : ℝ := min δ δ'
      have hδ₀_pos : 0 < δ₀ := lt_min hδ_pos hδ'_pos
      let t₀ : ℝ := min (δ₀ / 2) 1
      have ht₀_pos : 0 < t₀ := lt_min (half_pos hδ₀_pos) zero_lt_one
      let y₀ : E := xBar - t₀ • e
      have hy₀_ne : y₀ ≠ xBar := by
        dsimp [y₀]
        intro heq
        have hte0 : t₀ • e = 0 := by
          have := sub_eq_zero.2 heq.symm
          simpa [sub_eq_add_neg] using this
        rw [smul_eq_zero] at hte0
        rcases hte0 with ht0 | he0
        · exact ht₀_pos.ne' ht0
        · rw [he0, norm_zero] at he_norm; norm_num at he_norm
      have hy₀_dist0 : dist y₀ xBar < δ₀ := by
        dsimp [y₀]
        rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
          Real.norm_of_nonneg ht₀_pos.le, he_norm, mul_one]
        exact (min_le_left _ _).trans_lt (half_lt_self hδ₀_pos)
      have hy₀_memU : y₀ ∈ U := hVU ⟨hδ' (hy₀_dist0.trans_le (min_le_right _ _)), hy₀_ne⟩
      have hy₀_rem := hδ (hy₀_dist0.trans_le (min_le_left _ _)) hy₀_ne
      have hdiff0 : y₀ - xBar = -(t₀ • e) := by dsimp [y₀]; abel
      have hy₀_norm : ‖y₀ - xBar‖ = t₀ := by
        rw [hdiff0, norm_neg, norm_smul, Real.norm_of_nonneg ht₀_pos.le, he_norm, mul_one]
      have hinner0 : ⟪∇ f xBar - v, y₀ - xBar⟫ / ‖y₀ - xBar‖ = -‖∇ f xBar - v‖ := by
        rw [hy₀_norm, hdiff0, inner_neg_right, real_inner_smul_right, neg_div,
          mul_div_cancel_left₀ _ ht₀_pos.ne']
        dsimp [e]
        rw [real_inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
          inv_mul_cancel₀ hnorm_pos.ne', one_mul]
      have hsplit0 : (f y₀ - f xBar - ⟪v, y₀ - xBar⟫) / ‖y₀ - xBar‖ =
          (f y₀ - f xBar - ⟪∇ f xBar, y₀ - xBar⟫) / ‖y₀ - xBar‖ +
            ⟪∇ f xBar - v, y₀ - xBar⟫ / ‖y₀ - xBar‖ := by
        rw [inner_sub_left]; ring
      have hquot0 : (f y₀ - f xBar - ⟪v, y₀ - xBar⟫) / ‖y₀ - xBar‖ ≤ -ε - gap / 2 := by
        rw [hsplit0, hinner0]
        dsimp [gap] at hy₀_rem ⊢
        linarith
      exact ⟨y₀, hy₀_memU, EReal.coe_le_coe_iff.2 hquot0⟩
    have hlim_le : Filter.liminf (fun x : E ↦
        (((f x - f xBar - ⟪v, x - xBar⟫) / ‖x - xBar‖ : ℝ) : EReal)) (𝓝[≠] xBar) ≤
        ((-ε - gap / 2 : ℝ) : EReal) :=
      Filter.liminf_le_of_frequently_le' hfreq
    have hcontra : ((-ε : ℝ) : EReal) ≤ ((-ε - gap / 2 : ℝ) : EReal) := hv.trans hlim_le
    rw [EReal.coe_le_coe_iff] at hcontra
    linarith
  · intro hv
    have hle_neg : ∀ x : E, x ≠ xBar →
        (f x - f xBar - ⟪∇ f xBar, x - xBar⟫) / ‖x - xBar‖ - ε ≤
          (f x - f xBar - ⟪v, x - xBar⟫) / ‖x - xBar‖ := by
      intro x hx
      have hnx : 0 < ‖x - xBar‖ := norm_pos_iff.2 (sub_ne_zero.2 hx)
      have hcs : ⟪v - ∇ f xBar, x - xBar⟫ ≤ ε * ‖x - xBar‖ :=
        (real_inner_le_norm (v - ∇ f xBar) (x - xBar)).trans
          (mul_le_mul_of_nonneg_right hv hnx.le)
      have hdiv : -ε ≤ ⟪∇ f xBar - v, x - xBar⟫ / ‖x - xBar‖ := by
        rw [le_div_iff₀ hnx]
        have hneg : ⟪∇ f xBar - v, x - xBar⟫ = -⟪v - ∇ f xBar, x - xBar⟫ := by
          rw [inner_sub_left, inner_sub_left]; ring
        linarith
      have hsplit : (f x - f xBar - ⟪v, x - xBar⟫) / ‖x - xBar‖ =
          (f x - f xBar - ⟪∇ f xBar, x - xBar⟫) / ‖x - xBar‖ +
            ⟪∇ f xBar - v, x - xBar⟫ / ‖x - xBar‖ := by
        rw [inner_sub_left]; ring
      linarith
    have hsub : Tendsto
        (fun x : E ↦ (f x - f xBar - ⟪∇ f xBar, x - xBar⟫) / ‖x - xBar‖ - ε)
        (𝓝[≠] xBar) (𝓝 (-ε)) := by
      simpa using hderiv_lim.sub_const ε
    have hlower : Tendsto
        (fun x : E ↦
          (((f x - f xBar - ⟪∇ f xBar, x - xBar⟫) / ‖x - xBar‖ - ε : ℝ) : EReal))
        (𝓝[≠] xBar) (𝓝 ((-ε : ℝ) : EReal)) :=
      (continuous_coe_real_ereal.tendsto (-ε)).comp hsub
    have hev_le : ∀ᶠ x in 𝓝[≠] xBar,
        (((f x - f xBar - ⟪∇ f xBar, x - xBar⟫) / ‖x - xBar‖ - ε : ℝ) : EReal) ≤
          (((f x - f xBar - ⟪v, x - xBar⟫) / ‖x - xBar‖ : ℝ) : EReal) := by
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact EReal.coe_le_coe_iff.2 (hle_neg x hx)
    have h1 := Filter.liminf_le_liminf hev_le
    rw [hlower.liminf_eq] at h1
    exact h1

end FrechetEpsSubdiff

/-! ### Intended-domain non-vacuity check -/

section NonVacuity

private noncomputable def irgQuadState (k : ℕ) : ℝ × ℝ × ℝ :=
  match k with
  | 0 => (2, 1 / 4, 1 / 2)
  | k + 1 =>
    let st := irgQuadState k
    let x := st.1
    let eps := st.2.1
    let r := st.2.2
    let g := 2 * x
    let d := if ‖g‖ ≤ r + eps then (0 : ℝ) else -(((‖g‖ - eps) / ‖g‖) • g)
    let rNext := if ‖g‖ ≤ r + eps then (1 / 2 : ℝ) * r else r
    let epsNext := if ‖g‖ ≤ r + eps then (1 / 4 : ℝ) * eps else eps
    (x + (1 / 4 : ℝ) • d, epsNext, rNext)

/-- Concrete non-vacuity check on `ℝ`: `IRGTrace` and `DescentCondition` are jointly inhabited
by `f x = x ^ 2` with non-zero initial gradient and strict first step. -/
theorem exists_irgTrace_nonvacuity :
    ∃ tr : IRGTrace (fun x : ℝ ↦ x ^ 2),
      DescentCondition 2 (fun x : ℝ ↦ x ^ 2) ∧
        tr.x 0 = 2 ∧ tr.x 1 ≠ tr.x 0 ∧ ‖∇ (fun x : ℝ ↦ x ^ 2) (tr.x 0)‖ ≠ 0 := by
  let tr : IRGTrace (fun x : ℝ ↦ x ^ 2) :=
    { mu := 1 / 2
      theta := 1 / 4
      rho := fun _ ↦ 1 / 4
      x := fun k ↦ (irgQuadState k).1
      g := fun k ↦ 2 * (irgQuadState k).1
      d := fun k ↦
        let st := irgQuadState k
        let g := 2 * st.1
        if ‖g‖ ≤ st.2.2 + st.2.1 then (0 : ℝ) else -(((‖g‖ - st.2.1) / ‖g‖) • g)
      t := fun _ ↦ 1 / 4
      eps := fun k ↦ (irgQuadState k).2.1
      r := fun k ↦ (irgQuadState k).2.2
      eps_zero_pos := by norm_num [irgQuadState]
      r_zero_pos := by norm_num [irgQuadState]
      mu_mem := by norm_num
      theta_mem := by norm_num
      rho_pos := fun _ ↦ by norm_num
      approx_grad := fun k ↦ by
        have hgrad : ∀ y : ℝ, ∇ (fun z : ℝ ↦ z ^ 2) y = 2 * y := fun y ↦ by
          have hd : HasDerivAt (fun z : ℝ ↦ z ^ 2) (2 * y) y := by
            convert hasDerivAt_pow 2 y using 1
            ring
          exact hd.hasGradientAt'.gradient
        have heps_pos : ∀ n : ℕ, 0 < (irgQuadState n).2.1 := fun n ↦ by
          induction n with
          | zero => norm_num [irgQuadState]
          | succ n ih =>
            dsimp [irgQuadState]
            split_ifs
            · positivity
            · exact ih
        rw [hgrad, sub_self, norm_zero]
        exact le_min (heps_pos k).le (by norm_num)
      r_succ := fun _ ↦ rfl
      eps_succ := fun _ ↦ rfl
      d_eq := fun _ ↦ rfl
      t_pos := fun _ ↦ by norm_num
      x_succ := fun _ ↦ rfl }
  refine ⟨tr, ?_, rfl, ?_, ?_⟩
  · rw [descentCondition_iff]
    refine ⟨by norm_num, fun x ↦ (hasDerivAt_pow 2 x).differentiableAt, fun x y ↦ ?_⟩
    have hgrad : ∇ (fun z : ℝ ↦ z ^ 2) x = 2 * x := by
      have hd : HasDerivAt (fun z : ℝ ↦ z ^ 2) (2 * x) x := by
        convert hasDerivAt_pow 2 x using 1
        ring
      exact hd.hasGradientAt'.gradient
    rw [hgrad, RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (y - x)]
  · have htr0 : tr.x 0 = 2 := rfl
    have htr1 : tr.x 1 = 17 / 16 := by
      change (irgQuadState 1).1 = 17 / 16
      simp only [irgQuadState, smul_eq_mul, Real.norm_eq_abs]
      norm_num
    rw [htr0, htr1]
    norm_num
  · have hgrad : ∇ (fun z : ℝ ↦ z ^ 2) (tr.x 0) = 4 := by
      have hd : HasDerivAt (fun z : ℝ ↦ z ^ 2) 4 2 := by
        convert hasDerivAt_pow 2 (2 : ℝ) using 1
        ring
      change ∇ (fun z : ℝ ↦ z ^ 2) (2 : ℝ) = 4
      exact hd.hasGradientAt'.gradient
    rw [hgrad]
    norm_num

end NonVacuity

end Papers.arxiv_2204_01806
