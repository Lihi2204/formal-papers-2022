module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quinn T. Kolt, Steven J. Kilner, David L.
   Farnsworth, "A table of Legendre-transformation pairs with methodologies for construction,
   authentication, and approximation of pairs", arXiv:2208.05043 (v1),
   https://arxiv.org/abs/2208.05043. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Variational.InfimalConvolution
public import Mathlib.Algebra.Group.EvenFunction
public import Papers.arxiv_2208_05043.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Convex.FenchelMoreau

/-!
# Operational Properties of Legendre-Transformation Pairs

This module formalizes Section 4 (scaling methodology and the cubic-quadratic reduction) and all
twelve operational rules in Part I (`Properties`) of Table 1 from Quinn T. Kolt, Steven J. Kilner,
and David L. Farnsworth, *"A table of Legendre-transformation pairs with methodologies for
construction, authentication, and approximation of pairs"* (`arXiv:2208.05043v1`).

Algebraic, differential, integral, variational, and parity operations on a primal function `f`
induce corresponding dual operations on its Legendre transform `g`: output scaling (`epi`-scaling),
input scaling, vertical and horizontal translations, general affine coordinate combinations,
functional inversion, differentiation, definite integration, infimal convolution (`epi`-sum),
quadratic regularization (`f(x) + x^2 / 2`), and even or odd symmetry.

## Main declarations

* `LegendreTransform.IsLegendrePairOn.affine_combo`,
  `LegendreTransform.IsConvexLegendreOn.affine_combo`,
  `LegendreTransform.IsLegendrePairOn.affine_combo_specializes`,
  `LegendreTransform.IsConvexLegendreOn.affine_combo_specializes` — combined affine rule and
  elementary specializations (`const_mul`, `const_mul_image`, `const_mul_pos`, `const_mul_neg`,
  `comp_mul_left`, `add_const`, `comp_add_right`).
* `LegendreTransform.cubic_quadratic_scaling_eq`,
  `LegendreTransform.IsLegendrePairOn.cubic_quadratic_of_unscaled`,
  `LegendreTransform.isLegendrePairOn_cubic_quadratic_scaled_lt`,
  `LegendreTransform.isLegendrePairOn_cubic_quadratic_scaled_gt` — scaling reduction of
  `α * x ^ 3 + β * x ^ 2` (`α ≠ 0`, `β ≠ 0`) to `x ^ 3 / 3 + x ^ 2 / 2`.
* `LegendreTransform.IsLegendrePairOn.invFunOn`, `LegendreTransform.IsLegendrePairOn.of_invOn`,
  `LegendreTransform.isLegendrePairOn_deriv`,
  `LegendreTransform.isLegendrePairOn_intervalIntegral` — inverse functions `f⁻¹`, derivatives `f'`,
  and definite integrals `x ↦ ∫ t in a..x, f t`.
* `LegendreTransform.infimalConv_eq_iInf_sub_add`,
  `LegendreTransform.fenchelConjugate_mul_infimalConv`,
  `LegendreTransform.isConvexLegendreOn_of_isGLB_infimalConv`,
  `LegendreTransform.fenchelConjugate_add_half_sq`,
  `LegendreTransform.isConvexLegendreOn_add_half_sq_of_isGLB`,
  `LegendreTransform.isConvexLegendreOn_add_half_sq` — infimal convolution additivity and quadratic
  regularization `f(x) + x ^ 2 / 2` ↔ `g □ (m ^ 2 / 2)` for every globally convex `f : ℝ → ℝ`.
* `LegendreTransform.IsLegendrePairOn.dual_even`, `LegendreTransform.IsConvexLegendreOn.dual_even`,
  `LegendreTransform.legendreDualCurve_neg_of_odd_on`,
  `LegendreTransform.IsLegendrePairOn.neg_branch_of_odd`,
  `LegendreTransform.even_slope_of_intercept_bijOn_of_odd`,
  `LegendreTransform.even_glued_dual_inv_of_odd_branches` — evenness preservation, odd dual-curve
  symmetry, opposite-branch negation, and evenness of the inverse relation `g⁻¹`.

## Source correspondence

* Section 3 (line 289) and Entry `I.3` (, line 697):
  `LegendreTransform.IsLegendrePairOn.add_const`, `LegendreTransform.IsConvexLegendreOn.add_const`.
* Section 4 cubic-quadratic scaling (lines 305–308, ):
  `LegendreTransform.cubic_quadratic_scaling_eq`,
  `LegendreTransform.IsLegendrePairOn.cubic_quadratic_of_unscaled`,
  `LegendreTransform.isLegendrePairOn_cubic_quadratic_scaled_lt`,
  `LegendreTransform.isLegendrePairOn_cubic_quadratic_scaled_gt`.
* Section 4 epi-multiplication (lines 310–312) and Entry `I.1` (, ,
  line 695): `LegendreTransform.IsLegendrePairOn.const_mul`,
  `LegendreTransform.IsLegendrePairOn.const_mul_image`,
  `LegendreTransform.IsConvexLegendreOn.const_mul_pos`,
  `LegendreTransform.IsConvexLegendreOn.const_mul_neg`.
* Entry `I.2` (, line 696): `LegendreTransform.IsLegendrePairOn.comp_mul_left`,
  `LegendreTransform.IsConvexLegendreOn.comp_mul_left`.
* Entry `I.4` (, line 698): `LegendreTransform.IsLegendrePairOn.comp_add_right`,
  `LegendreTransform.IsConvexLegendreOn.comp_add_right`.
* Section 4 amalgam remark (line 299) and Entry `I.5` (, line 699):
  `LegendreTransform.IsLegendrePairOn.affine_combo`,
  `LegendreTransform.IsConvexLegendreOn.affine_combo`,
  `LegendreTransform.IsLegendrePairOn.affine_combo_specializes`,
  `LegendreTransform.IsConvexLegendreOn.affine_combo_specializes`.
* Entry `I.6` (line 700): `LegendreTransform.IsLegendrePairOn.invFunOn`,
  `LegendreTransform.IsLegendrePairOn.of_invOn`.
* Entry `I.7` (line 701): `LegendreTransform.isLegendrePairOn_deriv`,
  `LegendreTransform.isLegendrePairOn_deriv_iteratedDeriv`.
* Entry `I.8` (line 702): `LegendreTransform.isLegendrePairOn_intervalIntegral`,
  `LegendreTransform.isLegendrePairOn_intervalIntegral_of_leftInvOn`.
* Section 4 epi-sum (lines 318–321) and Entry `I.9` (, line 703):
  `LegendreTransform.infimalConv_eq_iInf_sub_add`,
  `LegendreTransform.fenchelConjugate_mul_infimalConv`,
  `LegendreTransform.fenchelConjugate_mul_iInf_sub_add`,
  `LegendreTransform.isConvexLegendreOn_of_isGLB_infimalConv`,
  `LegendreTransform.isConvexLegendreOn_sInf_infimalConv`.
* Entry `I.10` (, line 704): `LegendreTransform.isLegendrePairOn_half_sq`,
  `LegendreTransform.isConvexLegendreOn_half_sq`, `LegendreTransform.fenchelConjugate_add_half_sq`,
  `LegendreTransform.bddBelow_range_dual_add_half_sq`,
  `LegendreTransform.isConvexLegendreOn_add_half_sq_of_isGLB`,
  `LegendreTransform.isConvexLegendreOn_add_half_sq`.
* Entry `I.11` (line 705): `LegendreTransform.legendreDualCurve_neg_of_even_on`,
  `LegendreTransform.IsLegendrePairOn.dual_even`,
  `LegendreTransform.IsLegendrePairOn.even_dual_of_even`,
  `LegendreTransform.IsConvexLegendreOn.dual_even`,
  `LegendreTransform.IsConvexLegendreOn.even_dual_of_even`,
  `LegendreTransform.fenchelConjugate_neg_of_even`.
* Section 5 `sin` symmetry (line 352) and Entry `I.12` (, line 706):
  `LegendreTransform.deriv_neg_eq_of_odd_on`, `LegendreTransform.legendreIntercept_neg_of_odd_on`,
  `LegendreTransform.legendreDualCurve_neg_of_odd_on`,
  `LegendreTransform.IsLegendrePairOn.neg_branch_of_odd`,
  `LegendreTransform.even_slope_of_intercept_bijOn_of_odd`,
  `LegendreTransform.even_glued_dual_inv_of_odd_branches`.

## Formalization Notes

Formalization note on Table 1 Part I:
* For a differentiable odd function `f` on a symmetric open set `U`, `deriv f` is even
  (`deriv f (-x) = deriv f x`), so `deriv f` cannot be globally injective on `U` once `U` contains
  a nonzero point. As explained in Section 5 of `arXiv:2208.05043v1` for `sin`, the parametric dual
  curve `(m(x), d(x))` is symmetric about the `m`-axis (`d(-x) = -d(x)`): opposite half-domains
  carry negated dual branches `g` and `-g` over the same slope domain `V`, while the inverse
  slope-from-intercept relation `d ↦ g⁻¹(d)` is single-valued and even in `d`.
-/

public section

noncomputable section

open Filter Topology

namespace Papers.arxiv_2208_05043.LegendreTransform

/-! ### Entries I.1–I.5: Scaling, translation, and affine coordinate transformations -/

private lemma image_mul_eq_div_mem {a : ℝ} (ha : a ≠ 0) (V : Set ℝ) :
    (a * ·) '' V = {m : ℝ | m / a ∈ V} := by
  ext m
  refine ⟨?_, fun hm ↦ ⟨m / a, hm, mul_div_cancel₀ m ha⟩⟩
  rintro ⟨y, hy, rfl⟩
  simpa only [Set.mem_ofPred_eq, mul_div_cancel_left₀ y ha] using hy

/-- Combined affine transformation of a classical Legendre pair: for `c ≠ 0` and `s ≠ 0`,
`x ↦ c * f (s * x + t) + b * x + a` and `m ↦ c * g ((m - b) / (c * s)) - t * ((m - b) / s) - a`
form a Legendre pair on `({x | s * x + t ∈ U}, {m | (m - b) / (c * s) ∈ V})`. -/
theorem IsLegendrePairOn.affine_combo {f g : ℝ → ℝ} {U V : Set ℝ}
    (h : IsLegendrePairOn f g U V) {c s : ℝ} (hc : c ≠ 0) (hs : s ≠ 0) (t b a : ℝ) :
    IsLegendrePairOn (fun x ↦ c * f (s * x + t) + b * x + a)
      (fun m ↦ c * g ((m - b) / (c * s)) - t * ((m - b) / s) - a)
      {x | s * x + t ∈ U} {m | (m - b) / (c * s) ∈ V} := by
  have hcs : c * s ≠ 0 := mul_ne_zero hc hs
  refine IsLegendrePairOn.of_hasDerivAt_inv
    (f' := fun x ↦ c * s * deriv f (s * x + t) + b)
    (xInv := fun m ↦ (Function.invFunOn (deriv f) U ((m - b) / (c * s)) - t) / s)
    (fun x hx ↦ by
      have hin : HasDerivAt (fun z ↦ s * z + t) s x :=
        (((hasDerivAt_id x).const_mul s).congr_deriv (by ring)).add_const t
      have hcf := ((h.hasDerivAt hx).comp x hin).const_mul c
      have hbx : HasDerivAt (fun z ↦ b * z) b x :=
        ((hasDerivAt_id x).const_mul b).congr_deriv (by ring)
      exact ((hcf.add hbx).add_const a).congr_deriv (by ring))
    (fun x hx ↦ by
      simpa only [Set.mem_ofPred_eq, add_sub_cancel_right, mul_div_cancel_left₀ _ hcs] using
        h.bijOn_deriv.mapsTo hx)
    (fun m hm ↦ by
      simpa only [Set.mem_ofPred_eq, mul_div_cancel₀ _ hs, sub_add_cancel] using
        h.invFunOn_deriv_mem hm)
    (fun x hx ↦ by
      rw [add_sub_cancel_right, mul_div_cancel_left₀ _ hcs, h.invFunOn_deriv_eq hx,
        add_sub_cancel_right, mul_div_cancel_left₀ x hs])
    (fun m hm ↦ by
      rw [mul_div_cancel₀ _ hs, sub_add_cancel, h.deriv_invFunOn_eq hm,
        mul_div_cancel₀ (m - b) hcs, sub_add_cancel])
    fun x hx ↦ ?_
  have hdiv1 : (c * s * deriv f (s * x + t) + b - b) / (c * s) = deriv f (s * x + t) := by
    rw [add_sub_cancel_right, mul_div_cancel_left₀ _ hcs]
  have hdiv2 : (c * s * deriv f (s * x + t) + b - b) / s = c * deriv f (s * x + t) := by
    rw [add_sub_cancel_right, mul_assoc, mul_comm s _, ← mul_assoc, mul_div_cancel_right₀ _ hs]
  rw [hdiv1, hdiv2, h.dual_deriv_eq hx]
  ring

/-- Combined affine transformation of a variational convex Legendre–Fenchel pair: for `0 < c` and
`s ≠ 0`, `x ↦ c * f (s * x + t) + b * x + a` has dual
`m ↦ c * g ((m - b) / (c * s)) - t * ((m - b) / s) - a` on
`({x | s * x + t ∈ U}, {m | (m - b) / (c * s) ∈ V})`. -/
theorem IsConvexLegendreOn.affine_combo {f g : ℝ → ℝ} {U V : Set ℝ}
    (h : IsConvexLegendreOn f g U V) {c s : ℝ} (hc : 0 < c) (hs : s ≠ 0) (t b a : ℝ) :
    IsConvexLegendreOn (fun x ↦ c * f (s * x + t) + b * x + a)
      (fun m ↦ c * g ((m - b) / (c * s)) - t * ((m - b) / s) - a)
      {x | s * x + t ∈ U} {m | (m - b) / (c * s) ∈ V} := by
  rw [isConvexLegendreOn_iff]
  obtain ⟨u₀, hu₀⟩ := h.nonempty
  refine ⟨⟨(u₀ - t) / s, by
      simpa only [Set.mem_ofPred_eq, mul_div_cancel₀ _ hs, sub_add_cancel] using hu₀⟩,
    fun m hm ↦ ⟨?_, ?_⟩⟩
  · rintro _ ⟨x, hx, rfl⟩
    have hle := mul_le_mul_of_nonneg_left (h.sub_le hx hm) hc.le
    have hid : c * ((m - b) / (c * s) * (s * x + t) - f (s * x + t)) =
        m * x - (c * f (s * x + t) + b * x + a) + t * ((m - b) / s) + a := by
      field_simp [hc.ne', hs]; ring
    linarith
  · intro r hr
    have hle : g ((m - b) / (c * s)) ≤ (r + t * ((m - b) / s) + a) / c := by
      refine (h.isLUB hm).2 ?_
      rintro _ ⟨u, hu, rfl⟩
      rw [le_div_iff₀' hc]
      have hx_mem : (u - t) / s ∈ {x | s * x + t ∈ U} := by
        simpa only [Set.mem_ofPred_eq, mul_div_cancel₀ _ hs, sub_add_cancel] using hu
      have hru : m * ((u - t) / s) - (c * f (s * ((u - t) / s) + t) + b * ((u - t) / s) + a) ≤ r :=
        hr ⟨(u - t) / s, hx_mem, rfl⟩
      rw [mul_div_cancel₀ _ hs, sub_add_cancel] at hru
      have hid : c * ((m - b) / (c * s) * u - f u) =
          m * ((u - t) / s) - (c * f u + b * ((u - t) / s) + a) + t * ((m - b) / s) + a := by
        field_simp [hc.ne', hs]; ring
      linarith
    rw [le_div_iff₀' hc] at hle
    linarith

/-- Output scaling of a classical Legendre pair: for `a ≠ 0`, multiplying `f` by `a` transforms the
dual into the epi-product `m ↦ a * g (m / a)` on `{m | m / a ∈ V}`. -/
theorem IsLegendrePairOn.const_mul {f g : ℝ → ℝ} {U V : Set ℝ}
    (h : IsLegendrePairOn f g U V) {a : ℝ} (ha : a ≠ 0) :
    IsLegendrePairOn (fun x ↦ a * f x) (fun m ↦ a * g (m / a)) U {m | m / a ∈ V} := by
  simpa only [one_mul, add_zero, zero_mul, sub_zero, mul_one, Set.ofPred_mem_eq] using
    h.affine_combo ha one_ne_zero 0 0 0

/-- Image-domain form of output scaling for a classical Legendre pair: for `a ≠ 0`, `x ↦ a * f x`
and `m ↦ a * g (m / a)` form a Legendre pair on `(U, (a * ·) '' V)`. -/
theorem IsLegendrePairOn.const_mul_image {f g : ℝ → ℝ} {U V : Set ℝ}
    (h : IsLegendrePairOn f g U V) {a : ℝ} (ha : a ≠ 0) :
    IsLegendrePairOn (fun x ↦ a * f x) (fun m ↦ a * g (m / a)) U ((a * ·) '' V) :=
  image_mul_eq_div_mem ha V ▸ h.const_mul ha

/-- Positive output scaling (epi-multiplication) for a variational convex Legendre–Fenchel pair:
for `0 < a`, `x ↦ a * f x` has dual `m ↦ a * g (m / a)` on `{m | m / a ∈ V}`. -/
theorem IsConvexLegendreOn.const_mul_pos {f g : ℝ → ℝ} {U V : Set ℝ}
    (h : IsConvexLegendreOn f g U V) {a : ℝ} (ha : 0 < a) :
    IsConvexLegendreOn (fun x ↦ a * f x) (fun m ↦ a * g (m / a)) U {m | m / a ∈ V} := by
  simpa only [one_mul, add_zero, zero_mul, sub_zero, mul_one, Set.ofPred_mem_eq] using
    h.affine_combo ha one_ne_zero 0 0 0

/-- Negative output scaling of a variational convex Legendre–Fenchel pair: for `a < 0`, multiplying
`f` by `a` reverses the supporting-line inequality and yields `IsConcaveLegendreOn` with dual
`m ↦ a * g (m / a)` on `{m | m / a ∈ V}`. -/
theorem IsConvexLegendreOn.const_mul_neg {f g : ℝ → ℝ} {U V : Set ℝ}
    (h : IsConvexLegendreOn f g U V) {a : ℝ} (ha : a < 0) :
    IsConcaveLegendreOn (fun x ↦ a * f x) (fun m ↦ a * g (m / a)) U {m | m / a ∈ V} := by
  rw [isConcaveLegendreOn_iff]
  have hid (m x : ℝ) : a * (m / a * x - f x) = m * x - a * f x := by field_simp [ha.ne]
  refine ⟨h.nonempty, fun m hm ↦ ⟨?_, ?_⟩⟩
  · rintro _ ⟨x, hx, rfl⟩
    linarith [mul_le_mul_of_nonpos_left (h.sub_le hx hm) ha.le, hid m x]
  · intro b hb
    have hna : 0 < -a := neg_pos.mpr ha
    have hle : g (m / a) ≤ (-b) / (-a) := (h.isLUB hm).2 <| by
      rintro _ ⟨x, hx, rfl⟩; rw [le_div_iff₀' hna]; linarith [hb ⟨x, hx, rfl⟩, hid m x]
    rw [le_div_iff₀' hna] at hle; linarith

/-- Input scaling of a classical Legendre pair: for `a ≠ 0`, `x ↦ f (a * x)` and `m ↦ g (m / a)`
form a Legendre pair on `({x | a * x ∈ U}, {m | m / a ∈ V})`. -/
theorem IsLegendrePairOn.comp_mul_left {f g : ℝ → ℝ} {U V : Set ℝ}
    (h : IsLegendrePairOn f g U V) {a : ℝ} (ha : a ≠ 0) :
    IsLegendrePairOn (fun x ↦ f (a * x)) (fun m ↦ g (m / a)) {x | a * x ∈ U} {m | m / a ∈ V} := by
  simpa only [one_mul, add_zero, zero_mul, sub_zero] using h.affine_combo one_ne_zero ha 0 0 0

/-- Input scaling of a variational convex Legendre–Fenchel pair: for any `a ≠ 0`, `x ↦ f (a * x)`
and `m ↦ g (m / a)` form a convex Legendre pair on `({x | a * x ∈ U}, {m | m / a ∈ V})`. -/
theorem IsConvexLegendreOn.comp_mul_left {f g : ℝ → ℝ} {U V : Set ℝ}
    (h : IsConvexLegendreOn f g U V) {a : ℝ} (ha : a ≠ 0) :
    IsConvexLegendreOn (fun x ↦ f (a * x)) (fun m ↦ g (m / a)) {x | a * x ∈ U} {m | m / a ∈ V} := by
  simpa only [one_mul, add_zero, zero_mul, sub_zero] using h.affine_combo zero_lt_one ha 0 0 0

/-- Vertical translation of a classical Legendre pair: adding a constant `a` to `f` subtracts `a`
from the dual `g` on the same domains `(U, V)`. -/
theorem IsLegendrePairOn.add_const {f g : ℝ → ℝ} {U V : Set ℝ}
    (h : IsLegendrePairOn f g U V) (a : ℝ) :
    IsLegendrePairOn (fun x ↦ f x + a) (fun m ↦ g m - a) U V := by
  simpa only [one_mul, add_zero, zero_mul, sub_zero, div_one, Set.ofPred_mem_eq] using
    h.affine_combo one_ne_zero one_ne_zero 0 0 a

/-- Vertical translation of a variational convex Legendre–Fenchel pair: adding `a` to `f` subtracts
`a` from `g` on `(U, V)`. -/
theorem IsConvexLegendreOn.add_const {f g : ℝ → ℝ} {U V : Set ℝ}
    (h : IsConvexLegendreOn f g U V) (a : ℝ) :
    IsConvexLegendreOn (fun x ↦ f x + a) (fun m ↦ g m - a) U V := by
  simpa only [one_mul, add_zero, zero_mul, sub_zero, div_one, Set.ofPred_mem_eq] using
    h.affine_combo zero_lt_one one_ne_zero 0 0 a

/-- Horizontal translation of a classical Legendre pair: shifting the input `x ↦ f (x + a)`
subtracts the linear term `a * m` from the dual on `({x | x + a ∈ U}, V)`. -/
theorem IsLegendrePairOn.comp_add_right {f g : ℝ → ℝ} {U V : Set ℝ}
    (h : IsLegendrePairOn f g U V) (a : ℝ) :
    IsLegendrePairOn (fun x ↦ f (x + a)) (fun m ↦ g m - a * m) {x | x + a ∈ U} V := by
  simpa only [one_mul, zero_mul, add_zero, sub_zero, div_one, Set.ofPred_mem_eq] using
    h.affine_combo one_ne_zero one_ne_zero a 0 0

/-- Horizontal translation of a variational convex Legendre–Fenchel pair: `x ↦ f (x + a)` has dual
`m ↦ g m - a * m` on `({x | x + a ∈ U}, V)`. -/
theorem IsConvexLegendreOn.comp_add_right {f g : ℝ → ℝ} {U V : Set ℝ}
    (h : IsConvexLegendreOn f g U V) (a : ℝ) :
    IsConvexLegendreOn (fun x ↦ f (x + a)) (fun m ↦ g m - a * m) {x | x + a ∈ U} V := by
  simpa only [one_mul, zero_mul, add_zero, sub_zero, div_one, Set.ofPred_mem_eq] using
    h.affine_combo zero_lt_one one_ne_zero a 0 0

/-- Combined specialization package showing that `IsLegendrePairOn.affine_combo` simultaneously
yields output scaling, input scaling, vertical translation, and horizontal translation. -/
theorem IsLegendrePairOn.affine_combo_specializes {f g : ℝ → ℝ} {U V : Set ℝ}
    (h : IsLegendrePairOn f g U V) {a : ℝ} (ha : a ≠ 0) :
    IsLegendrePairOn (fun x ↦ a * f x) (fun m ↦ a * g (m / a)) U {m | m / a ∈ V} ∧
      IsLegendrePairOn (fun x ↦ f (a * x)) (fun m ↦ g (m / a))
        {x | a * x ∈ U} {m | m / a ∈ V} ∧
      IsLegendrePairOn (fun x ↦ f x + a) (fun m ↦ g m - a) U V ∧
      IsLegendrePairOn (fun x ↦ f (x + a)) (fun m ↦ g m - a * m) {x | x + a ∈ U} V :=
  ⟨h.const_mul ha, h.comp_mul_left ha, h.add_const a, h.comp_add_right a⟩

/-- Combined specialization package showing that `IsConvexLegendreOn.affine_combo` simultaneously
yields positive output scaling, nonzero input scaling, vertical translation, and horizontal
translation. -/
theorem IsConvexLegendreOn.affine_combo_specializes {f g : ℝ → ℝ} {U V : Set ℝ}
    (h : IsConvexLegendreOn f g U V) {a s : ℝ} (ha : 0 < a) (hs : s ≠ 0) (c : ℝ) :
    IsConvexLegendreOn (fun x ↦ a * f x) (fun m ↦ a * g (m / a)) U {m | m / a ∈ V} ∧
      IsConvexLegendreOn (fun x ↦ f (s * x)) (fun m ↦ g (m / s))
        {x | s * x ∈ U} {m | m / s ∈ V} ∧
      IsConvexLegendreOn (fun x ↦ f x + c) (fun m ↦ g m - c) U V ∧
      IsConvexLegendreOn (fun x ↦ f (x + c)) (fun m ↦ g m - c * m) {x | x + c ∈ U} V :=
  ⟨h.const_mul_pos ha, h.comp_mul_left hs, h.add_const c, h.comp_add_right c⟩

/-! ### Section 4: Worked cubic-quadratic scaling example -/

/-- Algebraic scaling identity reducing any cubic-quadratic polynomial `α * x ^ 3 + β * x ^ 2`
(`α ≠ 0`, `β ≠ 0`) to `u ^ 3 / 3 + u ^ 2 / 2` via input scale `u = 3 * α * x / (2 * β)` and output
scale `(2 * β) ^ 3 / (3 * α) ^ 2`. -/
theorem cubic_quadratic_scaling_eq {α β : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0) (x : ℝ) :
    (2 * β) ^ 3 / (3 * α) ^ 2 *
        ((3 * α * x / (2 * β)) ^ 3 / 3 + (3 * α * x / (2 * β)) ^ 2 / 2) =
      α * x ^ 3 + β * x ^ 2 := by
  field_simp [hα, hβ]

/-- Composing input scaling (`comp_mul_left` with `3 * α / (2 * β)`) and output scaling
(`const_mul` with `(2 * β) ^ 3 / (3 * α) ^ 2`) carries any Legendre-pair branch `g₀` of
`x ↦ x ^ 3 / 3 + x ^ 2 / 2` on `(U₀, V₀)` to a branch of `x ↦ α * x ^ 3 + β * x ^ 2`. -/
theorem IsLegendrePairOn.cubic_quadratic_of_unscaled {g₀ : ℝ → ℝ} {U₀ V₀ : Set ℝ}
    (h₀ : IsLegendrePairOn (fun x : ℝ ↦ x ^ 3 / 3 + x ^ 2 / 2) g₀ U₀ V₀)
    {α β : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0) :
    IsLegendrePairOn (fun x ↦ α * x ^ 3 + β * x ^ 2)
      (fun m ↦ (2 * β) ^ 3 / (3 * α) ^ 2 * g₀ (3 * α * m / (4 * β ^ 2)))
      {x | 3 * α * x / (2 * β) ∈ U₀} {m | 3 * α * m / (4 * β ^ 2) ∈ V₀} := by
  have hs : 3 * α / (2 * β) ≠ 0 :=
    div_ne_zero (mul_ne_zero three_ne_zero hα) (mul_ne_zero two_ne_zero hβ)
  have hc : (2 * β) ^ 3 / (3 * α) ^ 2 ≠ 0 :=
    div_ne_zero (pow_ne_zero 3 (mul_ne_zero two_ne_zero hβ))
      (pow_ne_zero 2 (mul_ne_zero three_ne_zero hα))
  have hstep := (h₀.comp_mul_left hs).const_mul hc
  have hprimal : (fun x ↦ (2 * β) ^ 3 / (3 * α) ^ 2 *
      ((3 * α / (2 * β) * x) ^ 3 / 3 + (3 * α / (2 * β) * x) ^ 2 / 2)) =
      fun x ↦ α * x ^ 3 + β * x ^ 2 :=
    funext fun x ↦ by simpa only [div_mul_eq_mul_div] using cubic_quadratic_scaling_eq hα hβ x
  have harg (m : ℝ) : m / ((2 * β) ^ 3 / (3 * α) ^ 2) / (3 * α / (2 * β)) =
      3 * α * m / (4 * β ^ 2) := by field_simp [hα, hβ]; ring
  have hdomU : {x : ℝ | 3 * α / (2 * β) * x ∈ U₀} = {x : ℝ | 3 * α * x / (2 * β) ∈ U₀} := by
    ext x; simp only [Set.mem_ofPred_eq, div_mul_eq_mul_div]
  have hdomV : {m : ℝ | m / ((2 * β) ^ 3 / (3 * α) ^ 2) ∈
      {u : ℝ | u / (3 * α / (2 * β)) ∈ V₀}} = {m : ℝ | 3 * α * m / (4 * β ^ 2) ∈ V₀} := by
    ext m; simp only [Set.mem_ofPred_eq, harg m]
  rw [hprimal, hdomU, hdomV] at hstep
  exact hstep.congr_dual fun m _ ↦ by dsimp only; rw [harg m]

private lemma isLegendrePairOn_base_cubic_quadratic_gt :
    IsLegendrePairOn (fun x : ℝ ↦ x ^ 3 / 3 + x ^ 2 / 2)
      (fun m : ℝ ↦ -1 / 12 - m / 2 + (1 + 4 * m) ^ ((3 : ℝ) / 2) / 12)
      (Set.Ioi (-1 / 2)) (Set.Ioi (-1 / 4)) := by
  refine IsLegendrePairOn.of_hasDerivAt_inv_dual
    (f' := fun x : ℝ ↦ x ^ 2 + x) (xInv := fun m : ℝ ↦ (-1 + √(1 + 4 * m)) / 2)
    (fun x _ ↦ (((hasDerivAt_pow 3 x).div_const 3).add
      ((hasDerivAt_pow 2 x).div_const 2)).congr_deriv (by ring))
    (fun x hx ↦ by
      rw [Set.mem_Ioi] at hx ⊢; nlinarith [sq_pos_of_pos (show 0 < 2 * x + 1 by linarith)])
    (fun m hm ↦ by
      rw [Set.mem_Ioi] at hm ⊢; linarith [Real.sqrt_pos.mpr (show 0 < 1 + 4 * m by linarith)])
    (fun x hx ↦ by
      rw [Set.mem_Ioi] at hx
      rw [show 1 + 4 * (x ^ 2 + x) = (2 * x + 1) ^ 2 by ring, Real.sqrt_sq (by linarith)]; ring)
    (fun m hm ↦ by
      rw [Set.mem_Ioi] at hm
      have hsq : (√(1 + 4 * m)) ^ 2 = 1 + 4 * m := Real.sq_sqrt (by linarith)
      calc
        ((-1 + √(1 + 4 * m)) / 2) ^ 2 + (-1 + √(1 + 4 * m)) / 2 =
            ((√(1 + 4 * m)) ^ 2 - 1) / 4 := by ring
        _ = m := by rw [hsq]; ring)
    fun m hm ↦ ?_
  rw [Set.mem_Ioi] at hm
  have h14 : 0 < 1 + 4 * m := by linarith
  set s := √(1 + 4 * m)
  have hs2 : s ^ 2 = 1 + 4 * m := Real.sq_sqrt h14.le
  have hrpow : (1 + 4 * m) ^ ((3 : ℝ) / 2) = s ^ 3 := by
    rw [show ((3 : ℝ) / 2) = 1 + (1 : ℝ) / 2 by norm_num, Real.rpow_add h14, Real.rpow_one,
      ← Real.sqrt_eq_rpow]
    calc
      (1 + 4 * m) * s = s ^ 2 * s := by rw [hs2]
      _ = s ^ 3 := by ring
  rw [hrpow, show m = (s ^ 2 - 1) / 4 by linarith]; ring

private lemma isLegendrePairOn_base_cubic_quadratic_lt :
    IsLegendrePairOn (fun x : ℝ ↦ x ^ 3 / 3 + x ^ 2 / 2)
      (fun m : ℝ ↦ -1 / 12 - m / 2 - (1 + 4 * m) ^ ((3 : ℝ) / 2) / 12)
      (Set.Iio (-1 / 2)) (Set.Ioi (-1 / 4)) := by
  have hstep := isLegendrePairOn_base_cubic_quadratic_gt.affine_combo
    (c := -1) (s := -1) (by norm_num) (by norm_num) (-1) 0 (1 / 6)
  have hprimal : (fun x : ℝ ↦ (-1 : ℝ) * (((-1) * x + (-1)) ^ 3 / 3 +
      ((-1) * x + (-1)) ^ 2 / 2) + 0 * x + 1 / 6) = fun x : ℝ ↦ x ^ 3 / 3 + x ^ 2 / 2 :=
    funext fun x ↦ by ring
  have hU : {x : ℝ | (-1 : ℝ) * x + (-1) ∈ Set.Ioi (-1 / 2)} = Set.Iio (-1 / 2) := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_Ioi, Set.mem_Iio]; constructor <;> intro h <;>
      linarith
  have hV : {m : ℝ | (m - 0) / ((-1 : ℝ) * (-1)) ∈ Set.Ioi (-1 / 4)} = Set.Ioi (-1 / 4) := by
    ext m; simp only [Set.mem_ofPred_eq, Set.mem_Ioi, sub_zero, mul_neg, neg_neg, mul_one, div_one]
  rw [hprimal, hU, hV] at hstep
  refine hstep.congr_dual fun m _ ↦ ?_
  dsimp only; rw [show (m - 0) / ((-1 : ℝ) * (-1)) = m by ring]; ring

/-- Lower-scaled Legendre-pair branch (`3 * α * x / (2 * β) < -1 / 2`) for `α * x ^ 3 + β * x ^ 2`
(`α ≠ 0`, `β ≠ 0`), deduced from `x ^ 3 / 3 + x ^ 2 / 2` via `comp_mul_left` and `const_mul`. -/
theorem isLegendrePairOn_cubic_quadratic_scaled_lt {α β : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0) :
    IsLegendrePairOn (fun x ↦ α * x ^ 3 + β * x ^ 2)
      (fun m ↦ (2 * β) ^ 3 / (3 * α) ^ 2 *
        (-1 / 12 - 3 * α * m / (8 * β ^ 2) - (1 + 3 * α * m / β ^ 2) ^ ((3 : ℝ) / 2) / 12))
      {x | 3 * α * x / (2 * β) < -1 / 2} {m | -1 / 4 < 3 * α * m / (4 * β ^ 2)} := by
  refine (isLegendrePairOn_base_cubic_quadratic_lt.cubic_quadratic_of_unscaled hα hβ).congr_dual
    fun m _ ↦ ?_
  dsimp only
  rw [show 3 * α * m / (4 * β ^ 2) / 2 = 3 * α * m / (8 * β ^ 2) by ring,
    show 1 + 4 * (3 * α * m / (4 * β ^ 2)) = 1 + 3 * α * m / β ^ 2 by ring]

/-- Upper-scaled Legendre-pair branch (`-1 / 2 < 3 * α * x / (2 * β)`) for `α * x ^ 3 + β * x ^ 2`
(`α ≠ 0`, `β ≠ 0`), deduced from `x ^ 3 / 3 + x ^ 2 / 2` via `comp_mul_left` and `const_mul`. -/
theorem isLegendrePairOn_cubic_quadratic_scaled_gt {α β : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0) :
    IsLegendrePairOn (fun x ↦ α * x ^ 3 + β * x ^ 2)
      (fun m ↦ (2 * β) ^ 3 / (3 * α) ^ 2 *
        (-1 / 12 - 3 * α * m / (8 * β ^ 2) + (1 + 3 * α * m / β ^ 2) ^ ((3 : ℝ) / 2) / 12))
      {x | -1 / 2 < 3 * α * x / (2 * β)} {m | -1 / 4 < 3 * α * m / (4 * β ^ 2)} := by
  refine (isLegendrePairOn_base_cubic_quadratic_gt.cubic_quadratic_of_unscaled hα hβ).congr_dual
    fun m _ ↦ ?_
  dsimp only
  rw [show 3 * α * m / (4 * β ^ 2) / 2 = 3 * α * m / (8 * β ^ 2) by ring,
    show 1 + 4 * (3 * α * m / (4 * β ^ 2)) = 1 + 3 * α * m / β ^ 2 by ring]

/-! ### Entries I.6–I.8: Inverse function, derivative, and definite integral rules -/

private lemma open_and_mem_image_Ioo_of_continuousOn_injOn {φ : ℝ → ℝ} {x δ : ℝ} (hδ : 0 < δ)
    (hcont : ContinuousOn φ (Set.Icc (x - δ) (x + δ)))
    (hinj : Set.InjOn φ (Set.Icc (x - δ) (x + δ))) :
    IsOpen (φ '' Set.Ioo (x - δ) (x + δ)) ∧ φ x ∈ φ '' Set.Ioo (x - δ) (x + δ) := by
  have hab : x - δ ≤ x + δ := by linarith
  have hx_mem : x ∈ Set.Ioo (x - δ) (x + δ) := ⟨by linarith, by linarith⟩
  rcases hcont.strictMonoOn_of_injOn_Icc' hab hinj with hmono | hanti
  · rw [hcont.image_Ioo_of_strictMonoOn hab hmono]
    exact ⟨isOpen_Ioo, hmono ⟨le_rfl, hab⟩ ⟨hx_mem.1.le, hx_mem.2.le⟩ hx_mem.1,
      hmono ⟨hx_mem.1.le, hx_mem.2.le⟩ ⟨hab, le_rfl⟩ hx_mem.2⟩
  · rw [hcont.image_Ioo_of_strictAntiOn hab hanti]
    exact ⟨isOpen_Ioo, hanti ⟨hx_mem.1.le, hx_mem.2.le⟩ ⟨hab, le_rfl⟩ hx_mem.2,
      hanti ⟨le_rfl, hab⟩ ⟨hx_mem.1.le, hx_mem.2.le⟩ hx_mem.1⟩

private lemma isOpen_of_bijOn_isOpen {φ : ℝ → ℝ} {U W : Set ℝ}
    (hU : IsOpen U) (hcont : ContinuousOn φ U) (hbij : Set.BijOn φ U W) : IsOpen W := by
  rw [← hbij.image_eq, isOpen_iff_mem_nhds]
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU x hx
  have hIcc : Set.Icc (x - ε / 2) (x + ε / 2) ⊆ U := fun z hz ↦ hball <| by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
  obtain ⟨hopen, hx_im⟩ := open_and_mem_image_Ioo_of_continuousOn_injOn (half_pos hε)
    (hcont.mono hIcc) (hbij.injOn.mono hIcc)
  exact Filter.mem_of_superset (hopen.mem_nhds hx_im)
    (Set.image_mono (Set.Ioo_subset_Icc_self.trans hIcc))

private lemma continuousAt_invFunOn_of_bijOn_isOpen {φ : ℝ → ℝ} {U W : Set ℝ}
    (hU : IsOpen U) (hcont : ContinuousOn φ U) (hbij : Set.BijOn φ U W)
    {x : ℝ} (hx : x ∈ U) : ContinuousAt (Function.invFunOn φ U) (φ x) := by
  rw [ContinuousAt, hbij.injOn.leftInvOn_invFunOn hx, tendsto_def]
  intro s hs
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.mem_nhds_iff.mp hs
  obtain ⟨r₂, hr₂, hball₂⟩ := Metric.isOpen_iff.mp hU x hx
  have hmin : 0 < min r₁ r₂ := lt_min hr₁ hr₂
  have hIccU : Set.Icc (x - min r₁ r₂ / 2) (x + min r₁ r₂ / 2) ⊆ U := fun z hz ↦ hball₂ <| by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have hle : min r₁ r₂ / 2 < r₂ := (half_lt_self hmin).trans_le (min_le_right _ _)
    exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hIoos : Set.Ioo (x - min r₁ r₂ / 2) (x + min r₁ r₂ / 2) ⊆ s := fun z hz ↦ hball₁ <| by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have hle : min r₁ r₂ / 2 ≤ r₁ := (half_lt_self hmin).le.trans (min_le_left _ _)
    exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
  obtain ⟨hopen, hx_im⟩ := open_and_mem_image_Ioo_of_continuousOn_injOn (half_pos hmin)
    (hcont.mono hIccU) (hbij.injOn.mono hIccU)
  refine Filter.mem_of_superset (hopen.mem_nhds hx_im) ?_
  rintro _ ⟨z, hz, rfl⟩
  rw [Set.mem_preimage, hbij.injOn.leftInvOn_invFunOn (hIccU (Set.Ioo_subset_Icc_self hz))]
  exact hIoos hz

/-- Legendre transform of an inverse function: if `(f, g)` is a Legendre pair on `(U, V)` with `U`
open, `f` maps `U` bijectively onto `W`, and `deriv f` is nowhere zero on `U`, then
`Function.invFunOn f U` and `m ↦ -m * g (1 / m)` form a Legendre pair on
`(W, {m | m ≠ 0 ∧ 1 / m ∈ V})`. -/
theorem IsLegendrePairOn.invFunOn {f g : ℝ → ℝ} {U V W : Set ℝ}
    (h : IsLegendrePairOn f g U V) (hU : IsOpen U) (hbij : Set.BijOn f U W)
    (hne : ∀ x ∈ U, deriv f x ≠ 0) :
    IsLegendrePairOn (Function.invFunOn f U) (fun m ↦ -m * g (1 / m))
      W {m | m ≠ 0 ∧ 1 / m ∈ V} := by
  have hW : IsOpen W := isOpen_of_bijOn_isOpen hU h.continuousOn hbij
  refine IsLegendrePairOn.of_hasDerivAt_inv
    (f' := fun y ↦ (deriv f (Function.invFunOn f U y))⁻¹)
    (xInv := fun m ↦ f (Function.invFunOn (deriv f) U (1 / m))) ?_ ?_ ?_ ?_ ?_ ?_
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := hbij.surjOn hy
    have hleft : Function.invFunOn f U (f x) = x := hbij.injOn.leftInvOn_invFunOn hx
    have hdx_at : HasDerivAt f (deriv f x) (Function.invFunOn f U (f x)) := by
      rw [hleft]; exact h.hasDerivAt hx
    rw [hleft]
    refine HasDerivAt.of_local_left_inverse
      (continuousAt_invFunOn_of_bijOn_isOpen hU h.continuousOn hbij hx) hdx_at (hne x hx) ?_
    filter_upwards [hW.mem_nhds (hbij.mapsTo hx)] with z hz using hbij.surjOn.rightInvOn_invFunOn hz
  · intro y hy
    have hx : Function.invFunOn f U y ∈ U := hbij.surjOn.mapsTo_invFunOn hy
    exact ⟨inv_ne_zero (hne _ hx), by rw [one_div, inv_inv]; exact h.bijOn_deriv.mapsTo hx⟩
  · exact fun _ hm ↦ hbij.mapsTo (h.invFunOn_deriv_mem hm.2)
  · intro y hy
    have hx : Function.invFunOn f U y ∈ U := hbij.surjOn.mapsTo_invFunOn hy
    rw [one_div, inv_inv, h.invFunOn_deriv_eq hx, hbij.surjOn.rightInvOn_invFunOn hy]
  · intro m hm
    have hx : Function.invFunOn (deriv f) U (1 / m) ∈ U := h.invFunOn_deriv_mem hm.2
    rw [hbij.injOn.leftInvOn_invFunOn hx, h.deriv_invFunOn_eq hm.2, one_div, inv_inv]
  · intro y hy
    set x := Function.invFunOn f U y
    have hx : x ∈ U := hbij.surjOn.mapsTo_invFunOn hy
    have hfx : f x = y := hbij.surjOn.rightInvOn_invFunOn hy
    have hdx : deriv f x ≠ 0 := hne x hx
    rw [one_div, inv_inv, h.dual_deriv_eq hx, ← hfx]; field_simp [hdx]; ring

/-- Explicit-inverse companion to `IsLegendrePairOn.invFunOn` for any function `fInv` satisfying
`Set.LeftInvOn fInv f U` when `f` maps open `U` bijectively onto `W`. -/
theorem IsLegendrePairOn.of_invOn {f fInv g : ℝ → ℝ} {U V W : Set ℝ}
    (h : IsLegendrePairOn f g U V) (hU : IsOpen U) (hbij : Set.BijOn f U W)
    (hleft : Set.LeftInvOn fInv f U) (hne : ∀ x ∈ U, deriv f x ≠ 0) :
    IsLegendrePairOn fInv (fun m ↦ -m * g (1 / m)) W {m | m ≠ 0 ∧ 1 / m ∈ V} := by
  have hW : IsOpen W := isOpen_of_bijOn_isOpen hU h.continuousOn hbij
  refine (h.invFunOn hU hbij hne).congr_primal hW fun y hy ↦ ?_
  obtain ⟨x, hx, rfl⟩ := hbij.surjOn hy
  rw [hbij.injOn.leftInvOn_invFunOn hx, hleft hx]

/-- Legendre transform of a derivative: whenever `deriv f` is differentiable at every point of `U`
and `deriv (deriv f)` maps `U` bijectively onto `V`, `deriv f` and
`m ↦ m * (f'')⁻¹(m) - f'((f'')⁻¹(m))` form a Legendre pair on `(U, V)`. -/
theorem isLegendrePairOn_deriv {f : ℝ → ℝ} {U V : Set ℝ}
    (hf' : ∀ x ∈ U, DifferentiableAt ℝ (deriv f) x)
    (hbij : Set.BijOn (deriv (deriv f)) U V) :
    IsLegendrePairOn (deriv f)
      (fun m ↦ m * Function.invFunOn (deriv (deriv f)) U m -
        deriv f (Function.invFunOn (deriv (deriv f)) U m)) U V :=
  (isLegendrePairOn_legendreTransformOn hf' hbij).congr_dual fun m _ ↦
    legendreTransformOn_apply (deriv f) U m

/-- `iteratedDeriv 2` form of the derivative Legendre-pair rule on `(U, V)`. -/
theorem isLegendrePairOn_deriv_iteratedDeriv {f : ℝ → ℝ} {U V : Set ℝ}
    (hf' : ∀ x ∈ U, DifferentiableAt ℝ (deriv f) x)
    (hbij : Set.BijOn (iteratedDeriv 2 f) U V) :
    IsLegendrePairOn (deriv f)
      (fun m ↦ m * Function.invFunOn (iteratedDeriv 2 f) U m -
        deriv f (Function.invFunOn (iteratedDeriv 2 f) U m)) U V := by
  have h2 : iteratedDeriv 2 f = deriv (deriv f) := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  rw [h2] at hbij ⊢
  exact isLegendrePairOn_deriv hf' hbij

/-- Legendre transform of a definite integral: if `U` is open and convex, `a ∈ U`, `f` is
continuous on `U`, and `f` maps `U` bijectively onto `V`, then `x ↦ ∫ t in a..x, f t` and
`m ↦ m * f⁻¹(m) - ∫ t in a..(f⁻¹(m)), f t` form a Legendre pair on `(U, V)`. -/
theorem isLegendrePairOn_intervalIntegral {f : ℝ → ℝ} {U V : Set ℝ} {a : ℝ}
    (hU : IsOpen U) (hconv : Convex ℝ U) (ha : a ∈ U) (hcont : ContinuousOn f U)
    (hbij : Set.BijOn f U V) :
    IsLegendrePairOn (fun x ↦ ∫ t in a..x, f t)
      (fun m ↦ m * Function.invFunOn f U m - ∫ t in a..(Function.invFunOn f U m), f t) U V := by
  refine IsLegendrePairOn.of_hasDerivAt ?_ hbij fun x hx ↦ ?_
  · intro x hx
    have huIcc : Set.uIcc a x ⊆ U := hconv.ordConnected.uIcc_subset ha hx
    exact intervalIntegral.integral_hasDerivAt_right (hcont.mono huIcc).intervalIntegrable
      (hcont.stronglyMeasurableAtFilter hU x hx) (hcont.continuousAt (hU.mem_nhds hx))
  · rw [hbij.injOn.leftInvOn_invFunOn hx, mul_comm]

/-- Explicit-inverse companion to `isLegendrePairOn_intervalIntegral` when `fInv` satisfies
`Set.LeftInvOn fInv f U`. -/
theorem isLegendrePairOn_intervalIntegral_of_leftInvOn {f fInv : ℝ → ℝ} {U V : Set ℝ} {a : ℝ}
    (hU : IsOpen U) (hconv : Convex ℝ U) (ha : a ∈ U) (hcont : ContinuousOn f U)
    (hbij : Set.BijOn f U V) (hleft : Set.LeftInvOn fInv f U) :
    IsLegendrePairOn (fun x ↦ ∫ t in a..x, f t)
      (fun m ↦ m * fInv m - ∫ t in a..(fInv m), f t) U V := by
  refine (isLegendrePairOn_intervalIntegral hU hconv ha hcont hbij).congr_dual fun m hm ↦ ?_
  obtain ⟨x, hx, rfl⟩ := hbij.surjOn hm
  dsimp only; rw [hbij.injOn.leftInvOn_invFunOn hx, hleft hx]

/-! ### Entries I.9–I.10: Infimal convolution and quadratic regularization -/

/-- Reindexing `TauCeti.infimalConv` on `ℝ` into the `x - t` variable order
`⨅ t, (f₁ (x - t) + f₂ t)`. -/
theorem infimalConv_eq_iInf_sub_add (f₁ f₂ : ℝ → EReal) (x : ℝ) :
    TauCeti.infimalConv f₁ f₂ x = ⨅ t : ℝ, (f₁ (x - t) + f₂ t) := by
  rw [TauCeti.infimalConv_comm_apply, TauCeti.infimalConv_apply]
  exact iInf_congr fun _ ↦ add_comm _ _

/-- Extended-real Legendre–Fenchel conjugate of an infimal convolution on `ℝ`: for proper
`f₁, f₂ : ℝ → EReal`, the conjugate of `TauCeti.infimalConv f₁ f₂` is the pointwise sum of their
conjugates. -/
theorem fenchelConjugate_mul_infimalConv {f₁ f₂ : ℝ → EReal}
    (hf₁ : TauCeti.IsProper f₁) (hf₂ : TauCeti.IsProper f₂) (m : ℝ) :
    TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ) (TauCeti.infimalConv f₁ f₂) m =
      TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ) f₁ m +
        TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ) f₂ m :=
  TauCeti.fenchelConjugate_infimalConv (LinearMap.mul ℝ ℝ) hf₁ hf₂ m

/-- Extended-real Legendre–Fenchel conjugate of `x ↦ ⨅ t, (f₁ (x - t) + f₂ t)` for proper
`f₁, f₂ : ℝ → EReal`. -/
theorem fenchelConjugate_mul_iInf_sub_add {f₁ f₂ : ℝ → EReal}
    (hf₁ : TauCeti.IsProper f₁) (hf₂ : TauCeti.IsProper f₂) (m : ℝ) :
    TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ) (fun x ↦ ⨅ t : ℝ, (f₁ (x - t) + f₂ t)) m =
      TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ) f₁ m +
        TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ) f₂ m := by
  rw [show (fun x ↦ ⨅ t : ℝ, (f₁ (x - t) + f₂ t)) = TauCeti.infimalConv f₁ f₂ from
    funext fun x ↦ (infimalConv_eq_iInf_sub_add f₁ f₂ x).symm]
  exact fenchelConjugate_mul_infimalConv hf₁ hf₂ m

/-- Real-valued variational infimal-convolution rule: if `h x` is the greatest lower bound of
`{f₁ (x - t) + f₂ t | t : ℝ}` for every `x : ℝ`, and `(f₁, g₁)` and `(f₂, g₂)` satisfy
`IsConvexLegendreOn` on `(Set.univ, V)`, then `(h, fun m ↦ g₁ m + g₂ m)` satisfies
`IsConvexLegendreOn` on `(Set.univ, V)`. -/
theorem isConvexLegendreOn_of_isGLB_infimalConv {f₁ f₂ g₁ g₂ h : ℝ → ℝ} {V : Set ℝ}
    (hinf : ∀ x : ℝ, IsGLB (Set.range fun t : ℝ ↦ f₁ (x - t) + f₂ t) (h x))
    (h₁ : IsConvexLegendreOn f₁ g₁ Set.univ V) (h₂ : IsConvexLegendreOn f₂ g₂ Set.univ V) :
    IsConvexLegendreOn h (fun m ↦ g₁ m + g₂ m) Set.univ V := by
  rw [isConvexLegendreOn_iff]
  refine ⟨Set.univ_nonempty, fun m hm ↦ ⟨?_, ?_⟩⟩
  · rintro _ ⟨x, -, rfl⟩
    have hle_hx : m * x - (g₁ m + g₂ m) ≤ h x := (hinf x).2 <| by
      rintro _ ⟨t, rfl⟩
      linarith [h₁.sub_le (Set.mem_univ (x - t)) hm, h₂.sub_le (Set.mem_univ t) hm]
    linarith
  · intro b hb
    have hle₁ : ∀ t : ℝ, g₁ m ≤ b - (m * t - f₂ t) := fun t ↦ (h₁.isLUB hm).2 <| by
      rintro _ ⟨u, -, rfl⟩
      have h_ut : h (u + t) ≤ f₁ u + f₂ t := by
        simpa only [add_sub_cancel_right] using (hinf (u + t)).1 ⟨t, rfl⟩
      linarith [hb ⟨u + t, Set.mem_univ _, rfl⟩]
    have hle₂ : g₂ m ≤ b - g₁ m := (h₂.isLUB hm).2 <| by rintro _ ⟨t, -, rfl⟩; linarith [hle₁ t]
    linarith

/-- `sInf` specialization of the variational infimal-convolution rule when `t ↦ f₁ (x - t) + f₂ t`
is bounded below at every `x : ℝ`. -/
theorem isConvexLegendreOn_sInf_infimalConv {f₁ f₂ g₁ g₂ : ℝ → ℝ} {V : Set ℝ}
    (hbdd : ∀ x : ℝ, BddBelow (Set.range fun t : ℝ ↦ f₁ (x - t) + f₂ t))
    (h₁ : IsConvexLegendreOn f₁ g₁ Set.univ V) (h₂ : IsConvexLegendreOn f₂ g₂ Set.univ V) :
    IsConvexLegendreOn (fun x ↦ sInf (Set.range fun t : ℝ ↦ f₁ (x - t) + f₂ t))
      (fun m ↦ g₁ m + g₂ m) Set.univ V :=
  isConvexLegendreOn_of_isGLB_infimalConv
    (fun x ↦ isGLB_csInf (Set.range_nonempty _) (hbdd x)) h₁ h₂

/-- Self-duality of the half-quadratic `x ↦ x ^ 2 / 2` as a classical Legendre pair on `ℝ`. -/
theorem isLegendrePairOn_half_sq :
    IsLegendrePairOn (fun x : ℝ ↦ x ^ 2 / 2) (fun m : ℝ ↦ m ^ 2 / 2) Set.univ Set.univ :=
  IsLegendrePairOn.of_hasDerivAt_inv_dual (f' := id) (xInv := id)
    (fun x _ ↦ ((hasDerivAt_pow 2 x).div_const 2).congr_deriv (by simp))
    (fun _ _ ↦ Set.mem_univ _) (fun _ _ ↦ Set.mem_univ _)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun m _ ↦ by simp only [id_eq]; ring)

/-- Self-duality of the half-quadratic `x ↦ x ^ 2 / 2` as a variational convex Legendre–Fenchel
pair on `ℝ`. -/
theorem isConvexLegendreOn_half_sq :
    IsConvexLegendreOn (fun x : ℝ ↦ x ^ 2 / 2) (fun m : ℝ ↦ m ^ 2 / 2) Set.univ Set.univ := by
  rw [isConvexLegendreOn_iff]
  refine ⟨Set.univ_nonempty, fun m _ ↦ ⟨fun _ ⟨x, _, h⟩ ↦ by subst h; nlinarith [sq_nonneg (x - m)],
    fun b hb ↦ le_trans (by dsimp only; ring_nf; exact le_rfl) (hb ⟨m, Set.mem_univ m, rfl⟩)⟩⟩

private lemma flip_mul_eq_mul : (LinearMap.mul ℝ ℝ).flip = LinearMap.mul ℝ ℝ :=
  LinearMap.ext₂ fun x y ↦ mul_comm y x

private lemma convex_epigraph_half_sq :
    Convex ℝ {p : ℝ × ℝ | ((p.1 ^ 2 / 2 : ℝ) : EReal) ≤ (p.2 : EReal)} := by
  convert TauCeti.convex_epigraph_half_norm_sq using 1
  ext p; simp only [Set.mem_ofPred_eq, Real.norm_eq_abs, sq_abs]

/-- Quadratic-regularization duality for every globally convex function `f : ℝ → ℝ`: the
Legendre–Fenchel conjugate of `x ↦ f x + x ^ 2 / 2` equals the infimal convolution of the conjugate
of `f` with `t ↦ t ^ 2 / 2` at every `m : ℝ`. -/
theorem fenchelConjugate_add_half_sq {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f) (m : ℝ) :
    TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ)
        (fun x : ℝ ↦ ((f x + x ^ 2 / 2 : ℝ) : EReal)) m =
      TauCeti.infimalConv
        (TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ) (fun x : ℝ ↦ (f x : EReal)))
        (fun t : ℝ ↦ ((t ^ 2 / 2 : ℝ) : EReal)) m := by
  set fE : ℝ → EReal := fun x ↦ (f x : EReal)
  set gE : ℝ → EReal := TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ) fE
  set qE : ℝ → EReal := fun t ↦ ((t ^ 2 / 2 : ℝ) : EReal)
  have hgE_bdd : ∀ y : ℝ, ((-f 0 : ℝ) : EReal) ≤ gE y := fun y ↦ by
    simpa [fE, gE] using TauCeti.sub_le_fenchelConjugate (LinearMap.mul ℝ ℝ) fE 0 y
  have hqE_bdd : ∀ t : ℝ, ((0 : ℝ) : EReal) ≤ qE t := fun _ ↦
    EReal.coe_le_coe_iff.mpr (by positivity)
  have hgE_ne_bot : ∀ y : ℝ, gE y ≠ ⊥ := fun y ↦
    TauCeti.fenchelConjugate_ne_bot (LinearMap.mul ℝ ℝ) (x := 0) (EReal.coe_ne_top (f 0)) y
  have hqE_ne_bot : ∀ t : ℝ, qE t ≠ ⊥ := fun _ ↦ EReal.coe_ne_bot _
  obtain ⟨y₀, hy₀⟩ : ∃ y₀ : ℝ, gE y₀ ≠ ⊤ := by
    by_contra! hall
    exact EReal.coe_ne_bot (f 0) ((fenchelConjugate_flip_fenchelConjugate_coe_eq hf 0).symm.trans
      ((TauCeti.fenchelConjugate_eq_bot_iff (LinearMap.mul ℝ ℝ).flip).mpr hall))
  have hconv_ne_bot : ∀ z : ℝ, TauCeti.infimalConv gE qE z ≠ ⊥ :=
    TauCeti.infimalConv_ne_bot_of_bddBelow ⟨-f 0, hgE_bdd⟩ ⟨0, hqE_bdd⟩
  have hconv_ne_top : ∀ z : ℝ, TauCeti.infimalConv gE qE z ≠ ⊤ := fun z ↦
    ne_top_of_le_ne_top (EReal.add_ne_top hy₀ (EReal.coe_ne_top _))
      (TauCeti.infimalConv_le gE qE z y₀)
  set h : ℝ → ℝ := fun z ↦ (TauCeti.infimalConv gE qE z).toReal
  have hh_coe : ∀ z : ℝ, (h z : EReal) = TauCeti.infimalConv gE qE z := fun z ↦
    EReal.coe_toReal (hconv_ne_top z) (hconv_ne_bot z)
  have hepi_conv : Convex ℝ {p : ℝ × ℝ | TauCeti.infimalConv gE qE p.1 ≤ (p.2 : EReal)} :=
    TauCeti.convex_epigraph_infimalConv hgE_ne_bot hqE_ne_bot
      (TauCeti.convex_epigraph_fenchelConjugate (LinearMap.mul ℝ ℝ) fE) convex_epigraph_half_sq
  have hh_convex : ConvexOn ℝ Set.univ h := ⟨convex_univ, fun z₁ _ z₂ _ a b ha hb hab ↦ by
    have hp := hepi_conv (x := (z₁, h z₁)) (y := (z₂, h z₂))
      (by simp only [Set.mem_ofPred_eq, ← hh_coe z₁, le_rfl])
      (by simp only [Set.mem_ofPred_eq, ← hh_coe z₂, le_rfl]) ha hb hab
    simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
      smul_eq_mul, ← hh_coe] at hp
    exact EReal.coe_le_coe_iff.mp hp⟩
  have hdual_h : TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ) (fun z ↦ (h z : EReal)) =
      fun x : ℝ ↦ ((f x + x ^ 2 / 2 : ℝ) : EReal) := by
    ext x
    rw [funext hh_coe, ← flip_mul_eq_mul,
      TauCeti.fenchelConjugate_infimalConv_of_ne_bot (LinearMap.mul ℝ ℝ).flip hgE_ne_bot hqE_ne_bot,
      fenchelConjugate_flip_fenchelConjugate_coe_eq hf x, flip_mul_eq_mul,
      isConvexLegendreOn_half_sq.fenchelConjugate_eq (Set.mem_univ x), EReal.coe_add]
  have hbiconj_h := fenchelConjugate_flip_fenchelConjugate_coe_eq hh_convex m
  rw [flip_mul_eq_mul, hdual_h] at hbiconj_h
  exact hbiconj_h.trans (hh_coe m)

/-- Boundedness below of `{g (m - t) + t ^ 2 / 2 | t : ℝ}` whenever `(f, g)` satisfies
`IsConvexLegendreOn f g Set.univ Set.univ`. -/
theorem bddBelow_range_dual_add_half_sq {f g : ℝ → ℝ}
    (hg : IsConvexLegendreOn f g Set.univ Set.univ) (m : ℝ) :
    BddBelow (Set.range fun t : ℝ ↦ g (m - t) + t ^ 2 / 2) := by
  refine ⟨-f 0, ?_⟩
  rintro _ ⟨t, rfl⟩
  linarith [hg.sub_le (Set.mem_univ 0) (Set.mem_univ (m - t)), show 0 ≤ t ^ 2 / 2 by positivity]

/-- Real-valued quadratic-regularization theorem: if `f` is convex on `ℝ`, `(f, g)` satisfies
`IsConvexLegendreOn f g Set.univ Set.univ`, and `h m` is the greatest lower bound of
`{g (m - t) + t ^ 2 / 2 | t : ℝ}` for every `m : ℝ`, then `(fun x ↦ f x + x ^ 2 / 2, h)` satisfies
`IsConvexLegendreOn` on `(Set.univ, Set.univ)`. -/
theorem isConvexLegendreOn_add_half_sq_of_isGLB {f g h : ℝ → ℝ}
    (hf : ConvexOn ℝ Set.univ f) (hg : IsConvexLegendreOn f g Set.univ Set.univ)
    (hh : ∀ m : ℝ, IsGLB (Set.range fun t : ℝ ↦ g (m - t) + t ^ 2 / 2) (h m)) :
    IsConvexLegendreOn (fun x ↦ f x + x ^ 2 / 2) h Set.univ Set.univ := by
  rw [isConvexLegendreOn_iff]
  refine ⟨Set.univ_nonempty, fun m _ ↦ ?_⟩
  have hconj := fenchelConjugate_add_half_sq hf m
  have hg_coe : TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ) (fun x : ℝ ↦ (f x : EReal)) =
      fun y : ℝ ↦ (g y : EReal) :=
    funext fun y ↦ hg.fenchelConjugate_eq (Set.mem_univ y)
  rw [hg_coe, infimalConv_eq_iInf_sub_add] at hconj
  have hinf_eq : (⨅ t : ℝ, ((g (m - t) : EReal) + ((t ^ 2 / 2 : ℝ) : EReal))) = (h m : EReal) := by
    refine le_antisymm ?_ (le_iInf fun t ↦ ?_)
    · refine EReal.le_of_forall_lt_iff_le.mp fun r hr ↦ ?_
      rw [EReal.coe_lt_coe_iff] at hr
      obtain ⟨_, ⟨t, rfl⟩, htr⟩ := (hh m).exists_between hr
      exact (iInf_le (fun s : ℝ ↦ (g (m - s) : EReal) + ((s ^ 2 / 2 : ℝ) : EReal)) t).trans
        (by rw [← EReal.coe_add, EReal.coe_le_coe_iff]; exact htr.2.le)
    · rw [← EReal.coe_add, EReal.coe_le_coe_iff]
      exact (hh m).1 ⟨t, rfl⟩
  rw [hinf_eq] at hconj
  refine ⟨?_, ?_⟩
  · rintro _ ⟨x, -, rfl⟩
    have hle := TauCeti.sub_le_fenchelConjugate (LinearMap.mul ℝ ℝ)
      (fun z : ℝ ↦ ((f z + z ^ 2 / 2 : ℝ) : EReal)) x m
    rwa [hconj, LinearMap.mul_apply', mul_comm x m, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hle
  · intro b hb
    have hle : TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ)
        (fun z : ℝ ↦ ((f z + z ^ 2 / 2 : ℝ) : EReal)) m ≤ (b : EReal) :=
      TauCeti.fenchelConjugate_le (LinearMap.mul ℝ ℝ) fun x ↦ by
        rw [LinearMap.mul_apply', mul_comm x m, ← EReal.coe_sub, EReal.coe_le_coe_iff]
        exact hb ⟨x, Set.mem_univ x, rfl⟩
    rwa [hconj, EReal.coe_le_coe_iff] at hle

/-- Explicit `sInf` form of real-valued quadratic-regularization duality for convex `f` with global
Legendre–Fenchel dual `g`. -/
theorem isConvexLegendreOn_add_half_sq {f g : ℝ → ℝ}
    (hf : ConvexOn ℝ Set.univ f) (hg : IsConvexLegendreOn f g Set.univ Set.univ) :
    IsConvexLegendreOn (fun x ↦ f x + x ^ 2 / 2)
      (fun m ↦ sInf (Set.range fun t : ℝ ↦ g (m - t) + t ^ 2 / 2)) Set.univ Set.univ :=
  isConvexLegendreOn_add_half_sq_of_isGLB hf hg fun m ↦
    isGLB_csInf (Set.range_nonempty _) (bddBelow_range_dual_add_half_sq hg m)

/-! ### Entries I.11–I.12: Even and odd parity symmetries -/

private lemma deriv_neg_eq_neg_of_even_on {f : ℝ → ℝ} {U : Set ℝ}
    (hU : IsOpen U) (hsym : ∀ x ∈ U, -x ∈ U) (hdf : ∀ x ∈ U, DifferentiableAt ℝ f x)
    (heven : ∀ x ∈ U, f (-x) = f x) {x : ℝ} (hx : x ∈ U) :
    deriv f (-x) = -deriv f x := by
  have hd_comp : HasDerivAt (fun t ↦ f (-t)) (-deriv f (-x)) x :=
    (((hdf (-x) (hsym x hx)).hasDerivAt.comp x (hasDerivAt_id x).neg)).congr_deriv (by ring)
  have hev : (fun t ↦ f (-t)) =ᶠ[𝓝 x] f :=
    Filter.eventuallyEq_of_mem (hU.mem_nhds hx) fun t ht ↦ heven t ht
  linarith [hd_comp.unique ((hdf x hx).hasDerivAt.congr_of_eventuallyEq hev)]

/-- Parametric dual-curve symmetry for an even differentiable function on a symmetric open set `U`:
`legendreDualCurve f (-x) = (-(legendreDualCurve f x).1, (legendreDualCurve f x).2)`. -/
theorem legendreDualCurve_neg_of_even_on {f : ℝ → ℝ} {U : Set ℝ}
    (hU : IsOpen U) (hsym : ∀ x ∈ U, -x ∈ U) (hdf : ∀ x ∈ U, DifferentiableAt ℝ f x)
    (heven : ∀ x ∈ U, f (-x) = f x) {x : ℝ} (hx : x ∈ U) :
    legendreDualCurve f (-x) = (-(legendreDualCurve f x).1, (legendreDualCurve f x).2) := by
  apply Prod.ext
  · simp only [legendreDualCurve_fst, deriv_neg_eq_neg_of_even_on hU hsym hdf heven hx]
  · simp only [legendreDualCurve_snd, deriv_neg_eq_neg_of_even_on hU hsym hdf heven hx,
      heven x hx]; ring

/-- Evenness of the classical Legendre dual on a symmetric open primal domain `U`: if `(f, g)` is a
Legendre pair on `(U, V)` and `f (-x) = f x` on `U`, then for every `m ∈ V`, `-m ∈ V` and
`g (-m) = g m`. -/
theorem IsLegendrePairOn.dual_even {f g : ℝ → ℝ} {U V : Set ℝ}
    (h : IsLegendrePairOn f g U V) (hU : IsOpen U) (hsym : ∀ x ∈ U, -x ∈ U)
    (heven : ∀ x ∈ U, f (-x) = f x) {m : ℝ} (hm : m ∈ V) :
    -m ∈ V ∧ g (-m) = g m := by
  obtain ⟨x, hx, rfl⟩ := h.bijOn_deriv.surjOn hm
  have hdn : deriv f (-x) = -deriv f x :=
    deriv_neg_eq_neg_of_even_on hU hsym (fun z hz ↦ h.differentiableAt hz) heven hx
  refine ⟨hdn ▸ h.bijOn_deriv.mapsTo (hsym x hx), ?_⟩
  rw [← hdn, h.dual_deriv_eq (hsym x hx), hdn, heven x hx, h.dual_deriv_eq hx]; ring

/-- Global `Function.Even` corollary for a classical Legendre pair on `(Set.univ, Set.univ)`. -/
theorem IsLegendrePairOn.even_dual_of_even {f g : ℝ → ℝ}
    (h : IsLegendrePairOn f g Set.univ Set.univ) (heven : Function.Even f) :
    Function.Even g := fun m ↦
  (h.dual_even isOpen_univ (fun _ _ ↦ Set.mem_univ _) (fun x _ ↦ heven x) (Set.mem_univ m)).2

/-- Variational evenness of the convex Legendre–Fenchel dual on a symmetric domain `U`: if
`f (-x) = f x` for all `x ∈ U`, then `g (-m) = g m` whenever `m ∈ V` and `-m ∈ V`. -/
theorem IsConvexLegendreOn.dual_even {f g : ℝ → ℝ} {U V : Set ℝ}
    (h : IsConvexLegendreOn f g U V) (hsym : ∀ x ∈ U, -x ∈ U)
    (heven : ∀ x ∈ U, f (-x) = f x) {m : ℝ} (hm : m ∈ V) (hnm : -m ∈ V) :
    g (-m) = g m := by
  have himg : ((fun x ↦ (-m) * x - f x) '' U) = ((fun y ↦ m * y - f y) '' U) := by
    ext z; constructor
    · rintro ⟨x, hx, rfl⟩; refine ⟨-x, hsym x hx, ?_⟩; dsimp only; rw [heven x hx]; ring
    · rintro ⟨y, hy, rfl⟩; refine ⟨-y, hsym y hy, ?_⟩; dsimp only; rw [heven y hy]; ring
  exact (himg ▸ h.isLUB hnm).unique (h.isLUB hm)

/-- Global `Function.Even` corollary for a variational convex Legendre–Fenchel pair on
`(Set.univ, Set.univ)`. -/
theorem IsConvexLegendreOn.even_dual_of_even {f g : ℝ → ℝ}
    (h : IsConvexLegendreOn f g Set.univ Set.univ) (heven : Function.Even f) :
    Function.Even g := fun m ↦
  h.dual_even (fun _ _ ↦ Set.mem_univ _) (fun x _ ↦ heven x) (Set.mem_univ m) (Set.mem_univ (-m))

/-- Evenness of the extended-real Legendre–Fenchel conjugate for any even `f : ℝ → EReal`. -/
theorem fenchelConjugate_neg_of_even {f : ℝ → EReal} (heven : Function.Even f) (m : ℝ) :
    TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ) f (-m) =
      TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ) f m := by
  rw [TauCeti.fenchelConjugate_apply, TauCeti.fenchelConjugate_apply, ← (Equiv.neg ℝ).iSup_comp]
  exact iSup_congr fun x ↦ by
    simp only [Equiv.neg_apply, LinearMap.mul_apply', neg_mul_neg, heven x]

/-- For a differentiable odd function `f` on a symmetric open set `U`, `deriv f` is even on `U`:
`deriv f (-x) = deriv f x`. -/
theorem deriv_neg_eq_of_odd_on {f : ℝ → ℝ} {U : Set ℝ}
    (hU : IsOpen U) (hsym : ∀ x ∈ U, -x ∈ U) (hdf : ∀ x ∈ U, DifferentiableAt ℝ f x)
    (hodd : ∀ x ∈ U, f (-x) = -f x) {x : ℝ} (hx : x ∈ U) :
    deriv f (-x) = deriv f x := by
  have hd_comp : HasDerivAt (fun t ↦ f (-t)) (-deriv f (-x)) x :=
    (((hdf (-x) (hsym x hx)).hasDerivAt.comp x (hasDerivAt_id x).neg)).congr_deriv (by ring)
  have hev : (fun t ↦ f (-t)) =ᶠ[𝓝 x] -f :=
    Filter.eventuallyEq_of_mem (hU.mem_nhds hx) fun t ht ↦ hodd t ht
  linarith [hd_comp.unique ((hdf x hx).hasDerivAt.neg.congr_of_eventuallyEq hev)]

/-- For a differentiable odd function `f` on a symmetric open set `U`, the negated `y`-intercept
`legendreIntercept f` is odd on `U`: `legendreIntercept f (-x) = -legendreIntercept f x`. -/
theorem legendreIntercept_neg_of_odd_on {f : ℝ → ℝ} {U : Set ℝ}
    (hU : IsOpen U) (hsym : ∀ x ∈ U, -x ∈ U) (hdf : ∀ x ∈ U, DifferentiableAt ℝ f x)
    (hodd : ∀ x ∈ U, f (-x) = -f x) {x : ℝ} (hx : x ∈ U) :
    legendreIntercept f (-x) = -legendreIntercept f x := by
  rw [legendreIntercept_apply, legendreIntercept_apply, deriv_neg_eq_of_odd_on hU hsym hdf hodd hx,
    hodd x hx]; ring

/-- Symmetry of the parametric Legendre dual curve about the `m`-axis for a differentiable odd
function `f` on a symmetric open set `U`:
`legendreDualCurve f (-x) = ((legendreDualCurve f x).1, -(legendreDualCurve f x).2)`. -/
theorem legendreDualCurve_neg_of_odd_on {f : ℝ → ℝ} {U : Set ℝ}
    (hU : IsOpen U) (hsym : ∀ x ∈ U, -x ∈ U) (hdf : ∀ x ∈ U, DifferentiableAt ℝ f x)
    (hodd : ∀ x ∈ U, f (-x) = -f x) {x : ℝ} (hx : x ∈ U) :
    legendreDualCurve f (-x) = ((legendreDualCurve f x).1, -(legendreDualCurve f x).2) := by
  rw [legendreDualCurve_eq_slope_intercept, legendreDualCurve_eq_slope_intercept]
  exact Prod.ext (by simp only [legendreSlope_apply, deriv_neg_eq_of_odd_on hU hsym hdf hodd hx])
    (legendreIntercept_neg_of_odd_on hU hsym hdf hodd hx)

/-- Opposite-branch Legendre duality for an odd function: if `(f, gPos)` is a Legendre pair on
`(UPos, V)` with `UPos` open and `f (-x) = -f x` for all `x ∈ UPos`, then `(f, fun m ↦ -gPos m)`
is a Legendre pair on `((- ·) '' UPos, V)` over the same slope domain `V`. -/
theorem IsLegendrePairOn.neg_branch_of_odd {f gPos : ℝ → ℝ} {UPos V : Set ℝ}
    (hPos : IsLegendrePairOn f gPos UPos V) (hUPos : IsOpen UPos)
    (hodd : ∀ x ∈ UPos, f (-x) = -f x) :
    IsLegendrePairOn f (fun m ↦ -gPos m) ((- ·) '' UPos) V := by
  have himg_eq : (- ·) '' UPos = (- ·) ⁻¹' UPos := by
    ext z
    exact ⟨fun ⟨x, hx, hxz⟩ ↦ by simpa only [Set.mem_preimage, ← hxz, neg_neg] using hx,
      fun hz ↦ ⟨-z, hz, neg_neg z⟩⟩
  have hUNeg_open : IsOpen ((- ·) '' UPos) := himg_eq ▸ hUPos.preimage continuous_neg
  refine IsLegendrePairOn.of_hasDerivAt_inv (f' := fun z ↦ deriv f (-z))
    (xInv := fun m ↦ -Function.invFunOn (deriv f) UPos m) ?_ ?_ ?_ ?_ ?_ ?_
  · intro z hz
    have hnz : -z ∈ UPos := by rwa [himg_eq, Set.mem_preimage] at hz
    have hd_model : HasDerivAt (fun w ↦ -f (-w)) (deriv f (-z)) z :=
      (((hPos.hasDerivAt hnz).comp z (hasDerivAt_id z).neg).neg).congr_deriv (by ring)
    have hev : f =ᶠ[𝓝 z] fun w ↦ -f (-w) := by
      refine Filter.eventuallyEq_of_mem (hUNeg_open.mem_nhds hz) fun w hw ↦ ?_
      have hnw : -w ∈ UPos := by rwa [himg_eq, Set.mem_preimage] at hw
      have hw_odd := hodd (-w) hnw; rw [neg_neg] at hw_odd; linarith
    exact hd_model.congr_of_eventuallyEq hev
  · intro z hz; rw [himg_eq, Set.mem_preimage] at hz; exact hPos.bijOn_deriv.mapsTo hz
  · exact fun m hm ↦ ⟨Function.invFunOn (deriv f) UPos m, hPos.invFunOn_deriv_mem hm, rfl⟩
  · intro z hz; rw [himg_eq, Set.mem_preimage] at hz; rw [hPos.invFunOn_deriv_eq hz, neg_neg]
  · exact fun m hm ↦ by rw [neg_neg, hPos.deriv_invFunOn_eq hm]
  · intro z hz
    rw [himg_eq, Set.mem_preimage] at hz
    have hz_odd := hodd (-z) hz; rw [neg_neg] at hz_odd
    rw [hPos.dual_deriv_eq hz, hz_odd]; ring

/-- Evenness of the slope-from-intercept inverse relation `d ↦ g⁻¹(d)` for a differentiable odd
function `f` on a symmetric open set `U`: when `legendreIntercept f` maps `U` bijectively onto `D`,
every `d ∈ D` satisfies `-d ∈ D` and
`deriv f (Function.invFunOn (legendreIntercept f) U (-d)) =
  deriv f (Function.invFunOn (legendreIntercept f) U d)`. -/
theorem even_slope_of_intercept_bijOn_of_odd {f : ℝ → ℝ} {U D : Set ℝ}
    (hU : IsOpen U) (hsym : ∀ x ∈ U, -x ∈ U) (hdf : ∀ x ∈ U, DifferentiableAt ℝ f x)
    (hodd : ∀ x ∈ U, f (-x) = -f x) (hbij : Set.BijOn (legendreIntercept f) U D)
    {d : ℝ} (hd : d ∈ D) :
    -d ∈ D ∧ deriv f (Function.invFunOn (legendreIntercept f) U (-d)) =
      deriv f (Function.invFunOn (legendreIntercept f) U d) := by
  obtain ⟨x, hx, rfl⟩ := hbij.surjOn hd
  have hdn : legendreIntercept f (-x) = -legendreIntercept f x :=
    legendreIntercept_neg_of_odd_on hU hsym hdf hodd hx
  refine ⟨hdn ▸ hbij.mapsTo (hsym x hx), ?_⟩
  rw [← hdn, hbij.injOn.leftInvOn_invFunOn (hsym x hx), hbij.injOn.leftInvOn_invFunOn hx,
    deriv_neg_eq_of_odd_on hU hsym hdf hodd hx]

/-- Two-branch relational-inverse evenness (`g⁻¹` even): if `gPos` maps `V` onto `DPos` and `GInv`
is a left inverse to `gPos` on `V` and to `m ↦ -gPos m` on `V`, then `GInv (-d) = GInv d` for every
`d ∈ DPos ∪ (- ·) '' DPos`; moreover, when `Set.BijOn gPos V DPos` and `∀ d ∈ DPos, 0 ≤ d`, the
glued inverse `d ↦ Function.invFunOn gPos V |d|` is globally `Function.Even` and inverts both
branches `gPos` on `(V, DPos)` and `m ↦ -gPos m` on `(V, (- ·) '' DPos)`. -/
theorem even_glued_dual_inv_of_odd_branches {gPos GInv : ℝ → ℝ} {V DPos : Set ℝ}
    (hbij : Set.BijOn gPos V DPos) (hnonneg : ∀ d ∈ DPos, 0 ≤ d)
    (hleftPos : Set.LeftInvOn GInv gPos V)
    (hleftNeg : Set.LeftInvOn GInv (fun m ↦ -gPos m) V) :
    (∀ d ∈ DPos ∪ (- ·) '' DPos, GInv (-d) = GInv d) ∧
      Function.Even (fun d ↦ Function.invFunOn gPos V |d|) ∧
      Set.InvOn (fun d ↦ Function.invFunOn gPos V |d|) gPos V DPos ∧
      Set.InvOn (fun d ↦ Function.invFunOn gPos V |d|) (fun m ↦ -gPos m) V ((- ·) '' DPos) := by
  refine ⟨?_, fun d ↦ by simp only [abs_neg], ?_, ?_⟩
  · rintro d (hd | ⟨d₀, hd₀, rfl⟩)
    · obtain ⟨m, hm, rfl⟩ := hbij.surjOn hd; exact (hleftNeg hm).trans (hleftPos hm).symm
    · obtain ⟨m, hm, rfl⟩ := hbij.surjOn hd₀
      rw [neg_neg]; exact (hleftPos hm).trans (hleftNeg hm).symm
  · refine ⟨fun m hm ↦ ?_, fun d hd ↦ ?_⟩
    · dsimp only; rw [abs_of_nonneg (hnonneg _ (hbij.mapsTo hm)), hbij.injOn.leftInvOn_invFunOn hm]
    · dsimp only; rw [abs_of_nonneg (hnonneg d hd), hbij.surjOn.rightInvOn_invFunOn hd]
  · refine ⟨fun m hm ↦ ?_, ?_⟩
    · dsimp only
      rw [abs_neg, abs_of_nonneg (hnonneg _ (hbij.mapsTo hm)), hbij.injOn.leftInvOn_invFunOn hm]
    · rintro _ ⟨d, hd, rfl⟩; dsimp only
      rw [abs_neg, abs_of_nonneg (hnonneg d hd), hbij.surjOn.rightInvOn_invFunOn hd]

end Papers.arxiv_2208_05043.LegendreTransform

end

end
