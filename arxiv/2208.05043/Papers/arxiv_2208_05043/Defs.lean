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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.Convex.Conjugate

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Convex.FenchelMoreau

/-!
# Foundations and Methodologies for Legendre-Transformation Pairs

This module formalizes Sections 1–3 of Quinn T. Kolt, Steven J. Kilner, and David L. Farnsworth,
*"A table of Legendre-transformation pairs with methodologies for construction, authentication,
and approximation of pairs"* (`arXiv:2208.05043v1`).

For a differentiable curve `y = f x`, the tangent line at `x = a` has slope `m = deriv f a` and
negated `y`-intercept `d = a * deriv f a - f a`, tracing a parametric dual curve in `(m, d)`-space.
When `deriv f` maps a domain `U` bijectively onto `V`, eliminating `x` produces a classical
Legendre-transformation pair `(f, g)` on `(U, V)`. For convex (respectively, concave) functions,
supporting lines yield the variational Legendre–Fenchel supremum (respectively, infimum) over `U`.

## Main declarations

* `LegendreTransform.legendreSlope`, `LegendreTransform.legendreIntercept`,
  `LegendreTransform.legendreDualCurve` — parametric slope, negated `y`-intercept, and dual-curve
  map `x ↦ (deriv f x, x * deriv f x - f x)`.
* `LegendreTransform.legendreDualCurve_sin_sq`,
  `LegendreTransform.legendreDualCurve_sin_sq_sub_cube_add_exp` — parametric dual curves of
  `x ↦ sin (x ^ 2)` and `x ↦ sin (x ^ 2) - x ^ 3 + exp x`.
* `LegendreTransform.legendreTransformOn`, `LegendreTransform.IsLegendrePairOn` — explicit
  inverse-derivative Legendre transform on a domain `U` and classical differentiable Legendre-pair
  relation on `(U, V)`, together with constructors, congruence, union, and authentication criteria.
* `LegendreTransform.IsConvexLegendreOn`, `LegendreTransform.IsConcaveLegendreOn` — variational
  least-upper-bound and greatest-lower-bound Legendre–Fenchel pairs on `(U, V)`, bridged to
  `TauCeti.fenchelConjugate` and deduced from differentiable convex or concave pairs.
* `LegendreTransform.IsLegendrePairOn.hasDerivAt_dual`,
  `LegendreTransform.IsLegendrePairOn.iteratedDeriv_two_dual_eq`,
  `LegendreTransform.IsLegendrePairOn.strictConvexOn_dual`,
  `LegendreTransform.IsLegendrePairOn.strictConcaveOn_dual`,
  `LegendreTransform.IsLegendrePairOn.symm`,
  `LegendreTransform.legendreTransformOn_legendreTransformOn`,
  `LegendreTransform.fenchelConjugate_flip_fenchelConjugate_coe_eq` — slope reciprocity,
  zero-derivative locus, reciprocal second derivatives, preservation of strict convexity and strict
  concavity, and involutive biconjugation in both the smooth and convex settings.
* `LegendreTransform.IsLegendrePairOn.dual_eq_integral_add` — definite-integral representation of
  the dual function via the inverse derivative, together with worked examples for `x ^ 3 / 3`, the
  piecewise affine convex example, `cos` on `(-π / 2, π / 2)`, and `exp`.

## Source correspondence

* Section 2, tangent line and equations `\eqref{mdef}`–`\eqref{ddef}`:
  `LegendreTransform.legendreSlope`, `LegendreTransform.legendreIntercept`,
  `LegendreTransform.legendreDualCurve`, `LegendreTransform.tangentLine_eq_sub_legendreIntercept`.
* Section 2, Examples 1 and 2: `LegendreTransform.hasDerivAt_sin_sq`,
  `LegendreTransform.legendreDualCurve_sin_sq`,
  `LegendreTransform.legendreDualCurve_sin_sq_sub_cube_add_exp`.
* Section 3, main Legendre duality properties and zero-derivative corollary:
  `LegendreTransform.IsLegendrePairOn.hasDerivAt_dual`,
  `LegendreTransform.IsLegendrePairOn.deriv_dual_eq`,
  `LegendreTransform.IsLegendrePairOn.dual_slope_and_second_deriv`,
  `LegendreTransform.IsLegendrePairOn.zero_deriv_primal`,
  `LegendreTransform.IsLegendrePairOn.zero_deriv_dual`,
  `LegendreTransform.IsLegendrePairOn.hasDerivAt_deriv_dual`,
  `LegendreTransform.IsLegendrePairOn.deriv_deriv_dual_eq`,
  `LegendreTransform.IsLegendrePairOn.iteratedDeriv_two_dual_eq`,
  `LegendreTransform.IsLegendrePairOn.iteratedDeriv_two_dual_pos_iff`,
  `LegendreTransform.IsLegendrePairOn.iteratedDeriv_two_dual_neg_iff`,
  `LegendreTransform.IsLegendrePairOn.strictConvexOn_dual`,
  `LegendreTransform.IsLegendrePairOn.strictConcaveOn_dual`,
  `LegendreTransform.IsLegendrePairOn.symm`,
  `LegendreTransform.legendreTransformOn_legendreTransformOn`,
  `LegendreTransform.fenchelConjugate_flip_fenchelConjugate_coe_eq`.
* Section 3, Method 1 (, `\eqref{mff}`, `\eqref{tangex}`, `\eqref{Lx33}`):
  `LegendreTransform.legendreTransformOn`,
  `LegendreTransform.IsLegendrePairOn.eq_legendreTransformOn`,
  `LegendreTransform.isLegendrePairOn_legendreTransformOn`,
  `LegendreTransform.isLegendrePairOn_cube_div_three`,
  `LegendreTransform.isConvexLegendreOn_cube_div_three`.
* Section 3, Method 2 (, `\eqref{supportex}`):
  `LegendreTransform.piecewiseSupportEx`, `LegendreTransform.convexOn_piecewiseSupportEx`,
  `LegendreTransform.isConvexLegendreOn_piecewiseSupportEx`.
* Section 3, Method 3 (, `\eqref{defint}`) and `cos` example:
  `LegendreTransform.IsLegendrePairOn.dual_eq_integral_add`,
  `LegendreTransform.integral_neg_arcsin`, `LegendreTransform.isLegendrePairOn_cos_Ioo`,
  `LegendreTransform.isConcaveLegendreOn_cos_Ioo`.
* Section 3, Method 4 (, `\eqref{sup}`), `exp` example, and authentication test:
  `LegendreTransform.IsConvexLegendreOn`, `LegendreTransform.IsConcaveLegendreOn`,
  `LegendreTransform.IsLegendrePairOn.isConvexLegendreOn`,
  `LegendreTransform.IsLegendrePairOn.isConcaveLegendreOn`,
  `LegendreTransform.isLegendrePairOn_exp`, `LegendreTransform.isConvexLegendreOn_exp`,
  `LegendreTransform.isLegendrePairOn_iff_auth`.

## Formalization Notes

Formalization notes on minor typographical slips in `arXiv:2208.05043v1` Section 3:
* Equation `\eqref{lif}` prints `g(m) = m x(m) = f(x(m))` with `=` in place of `-`; equation
  `\eqref{mff}` immediately states the intended difference `m x(m) - f(x(m))`.
* At the end of Method 4, the displayed vertical-shift calculation prints
  `\sup_x \{m x - (y(x) - a)\}` in its middle step instead of `\sup_x \{m x - (y(x) + a)\}` while
  stating the intended identity `\mathcal{L}\{y(x) + a\}(m) = \mathcal{L}\{y(x)\}(m) - a`.
-/

public section

noncomputable section

open Filter Topology

namespace Papers.arxiv_2208_05043.LegendreTransform

/-! ### Section 2: Parametric dual curve -/

/-- Slope coordinate `m = f'(x)` of the tangent line to `y = f(x)` at `x`. -/
def legendreSlope (f : ℝ → ℝ) (x : ℝ) : ℝ := deriv f x

theorem legendreSlope_def (f : ℝ → ℝ) (x : ℝ) : legendreSlope f x = deriv f x := by rfl

@[simp, grind =]
theorem legendreSlope_apply (f : ℝ → ℝ) (x : ℝ) : legendreSlope f x = deriv f x := by rfl

/-- Negated `y`-intercept `d = x f'(x) - f(x)` of the tangent line to `y = f(x)` at `x`. -/
def legendreIntercept (f : ℝ → ℝ) (x : ℝ) : ℝ := x * deriv f x - f x

theorem legendreIntercept_def (f : ℝ → ℝ) (x : ℝ) :
    legendreIntercept f x = x * deriv f x - f x := by rfl

@[simp, grind =]
theorem legendreIntercept_apply (f : ℝ → ℝ) (x : ℝ) :
    legendreIntercept f x = x * deriv f x - f x := by rfl

/-- Parametric Legendre dual curve `x ↦ (f'(x), x f'(x) - f(x))` in `(m, d)`-space. -/
def legendreDualCurve (f : ℝ → ℝ) (x : ℝ) : ℝ × ℝ := (deriv f x, x * deriv f x - f x)

theorem legendreDualCurve_def (f : ℝ → ℝ) (x : ℝ) :
    legendreDualCurve f x = (deriv f x, x * deriv f x - f x) := by rfl

@[simp, grind =]
theorem legendreDualCurve_fst (f : ℝ → ℝ) (x : ℝ) :
    (legendreDualCurve f x).1 = deriv f x := by rfl

@[simp, grind =]
theorem legendreDualCurve_snd (f : ℝ → ℝ) (x : ℝ) :
    (legendreDualCurve f x).2 = x * deriv f x - f x := by rfl

/-- Decomposition of `legendreDualCurve` into `legendreSlope` and `legendreIntercept`. -/
theorem legendreDualCurve_eq_slope_intercept (f : ℝ → ℝ) (x : ℝ) :
    legendreDualCurve f x = (legendreSlope f x, legendreIntercept f x) := by rfl

/-- Writing the tangent line to `f` at `a` in slope-intercept form `m x - d` matches the standard
point-slope form `f a + f'(a) (x - a)`. -/
theorem tangentLine_eq_sub_legendreIntercept (f : ℝ → ℝ) (a x : ℝ) :
    deriv f a * x - legendreIntercept f a = f a + deriv f a * (x - a) := by
  rw [legendreIntercept_def]; ring

/-- Derivative of `t ↦ sin (t ^ 2)` at any real point `x`. -/
theorem hasDerivAt_sin_sq (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.sin (t ^ 2)) (2 * x * Real.cos (x ^ 2)) x := by
  simpa [mul_comm, mul_left_comm, mul_assoc] using (hasDerivAt_pow 2 x).sin

/-- Parametric dual curve of `t ↦ sin (t ^ 2)`. -/
theorem legendreDualCurve_sin_sq (x : ℝ) :
    legendreDualCurve (fun t : ℝ ↦ Real.sin (t ^ 2)) x =
      (2 * x * Real.cos (x ^ 2), 2 * x ^ 2 * Real.cos (x ^ 2) - Real.sin (x ^ 2)) := by
  rw [legendreDualCurve_def, (hasDerivAt_sin_sq x).deriv]
  exact Prod.ext (by ring) (by ring)

private lemma hasDerivAt_sin_sq_sub_cube_add_exp (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.sin (t ^ 2) - t ^ 3 + Real.exp t)
      (2 * x * Real.cos (x ^ 2) - 3 * x ^ 2 + Real.exp x) x :=
  (((hasDerivAt_sin_sq x).sub (hasDerivAt_pow 3 x)).add (Real.hasDerivAt_exp x)).congr_deriv
    (by ring)

/-- Parametric dual curve of `t ↦ sin (t ^ 2) - t ^ 3 + exp t`. -/
theorem legendreDualCurve_sin_sq_sub_cube_add_exp (x : ℝ) :
    legendreDualCurve (fun t : ℝ ↦ Real.sin (t ^ 2) - t ^ 3 + Real.exp t) x =
      (2 * x * Real.cos (x ^ 2) - 3 * x ^ 2 + Real.exp x,
        2 * x ^ 2 * Real.cos (x ^ 2) - Real.sin (x ^ 2) - 2 * x ^ 3 +
          (x - 1) * Real.exp x) := by
  rw [legendreDualCurve_def, (hasDerivAt_sin_sq_sub_cube_add_exp x).deriv]
  exact Prod.ext (by ring) (by ring)

/-! ### Sections 2–3: Classical differentiable Legendre pairs on domains -/

/-- Explicit Legendre transform `m ↦ m * (f')⁻¹(m) - f((f')⁻¹(m))` computed via the partial
inverse of `deriv f` on `U`. -/
def legendreTransformOn (f : ℝ → ℝ) (U : Set ℝ) (m : ℝ) : ℝ :=
  m * Function.invFunOn (deriv f) U m - f (Function.invFunOn (deriv f) U m)

theorem legendreTransformOn_def (f : ℝ → ℝ) (U : Set ℝ) (m : ℝ) :
    legendreTransformOn f U m =
      m * Function.invFunOn (deriv f) U m - f (Function.invFunOn (deriv f) U m) := by rfl

@[simp, grind =]
theorem legendreTransformOn_apply (f : ℝ → ℝ) (U : Set ℝ) (m : ℝ) :
    legendreTransformOn f U m =
      m * Function.invFunOn (deriv f) U m - f (Function.invFunOn (deriv f) U m) := by rfl

/-- Classical differentiable Legendre-transformation pair on domains `U` and `V`: `f` is
differentiable at every point of `U`, `deriv f` maps `U` bijectively onto `V`, and `g` satisfies
`g (deriv f x) = x * deriv f x - f x` throughout `U`. -/
def IsLegendrePairOn (f g : ℝ → ℝ) (U V : Set ℝ) : Prop :=
  (∀ x ∈ U, DifferentiableAt ℝ f x) ∧ Set.BijOn (deriv f) U V ∧
    ∀ x ∈ U, g (deriv f x) = x * deriv f x - f x

theorem isLegendrePairOn_def (f g : ℝ → ℝ) (U V : Set ℝ) :
    IsLegendrePairOn f g U V ↔
      (∀ x ∈ U, DifferentiableAt ℝ f x) ∧ Set.BijOn (deriv f) U V ∧
        ∀ x ∈ U, g (deriv f x) = x * deriv f x - f x := by rfl

@[simp, grind =]
theorem isLegendrePairOn_iff {f g : ℝ → ℝ} {U V : Set ℝ} :
    IsLegendrePairOn f g U V ↔
      (∀ x ∈ U, DifferentiableAt ℝ f x) ∧ Set.BijOn (deriv f) U V ∧
        ∀ x ∈ U, g (deriv f x) = x * deriv f x - f x := by rfl

section PairAPI

variable {f g : ℝ → ℝ} {U V : Set ℝ}

/-- Pointwise differentiability of the primal function of a Legendre pair on `U`. -/
theorem IsLegendrePairOn.differentiableAt (h : IsLegendrePairOn f g U V) {x : ℝ} (hx : x ∈ U) :
    DifferentiableAt ℝ f x := h.1 x hx

/-- `HasDerivAt` form of differentiability of the primal function on `U`. -/
theorem IsLegendrePairOn.hasDerivAt (h : IsLegendrePairOn f g U V) {x : ℝ} (hx : x ∈ U) :
    HasDerivAt f (deriv f x) x := (h.differentiableAt hx).hasDerivAt

/-- Differentiability of the primal function within `U`. -/
theorem IsLegendrePairOn.differentiableOn (h : IsLegendrePairOn f g U V) :
    DifferentiableOn ℝ f U := fun _ hx ↦ (h.differentiableAt hx).differentiableWithinAt

/-- Continuity of the primal function on `U`. -/
theorem IsLegendrePairOn.continuousOn (h : IsLegendrePairOn f g U V) :
    ContinuousOn f U := h.differentiableOn.continuousOn

/-- Bijectivity of `deriv f` between `U` and `V`. -/
theorem IsLegendrePairOn.bijOn_deriv (h : IsLegendrePairOn f g U V) :
    Set.BijOn (deriv f) U V := h.2.1

/-- Evaluation of the dual function at `deriv f x` for `x ∈ U`. -/
theorem IsLegendrePairOn.dual_deriv_eq (h : IsLegendrePairOn f g U V) {x : ℝ} (hx : x ∈ U) :
    g (deriv f x) = x * deriv f x - f x := h.2.2 x hx

/-- The partial inverse of `deriv f` maps `V` into `U`. -/
theorem IsLegendrePairOn.invFunOn_deriv_mem (h : IsLegendrePairOn f g U V) {m : ℝ} (hm : m ∈ V) :
    Function.invFunOn (deriv f) U m ∈ U := h.bijOn_deriv.surjOn.mapsTo_invFunOn hm

/-- Right-inverse law `deriv f ((deriv f)⁻¹ m) = m` for `m ∈ V`. -/
theorem IsLegendrePairOn.deriv_invFunOn_eq (h : IsLegendrePairOn f g U V) {m : ℝ} (hm : m ∈ V) :
    deriv f (Function.invFunOn (deriv f) U m) = m := h.bijOn_deriv.surjOn.rightInvOn_invFunOn hm

/-- Left-inverse law `(deriv f)⁻¹ (deriv f x) = x` for `x ∈ U`. -/
theorem IsLegendrePairOn.invFunOn_deriv_eq (h : IsLegendrePairOn f g U V) {x : ℝ} (hx : x ∈ U) :
    Function.invFunOn (deriv f) U (deriv f x) = x := h.bijOn_deriv.injOn.leftInvOn_invFunOn hx

/-- On the dual domain `V`, any Legendre dual `g` coincides with `legendreTransformOn f U`. -/
theorem IsLegendrePairOn.eq_legendreTransformOn (h : IsLegendrePairOn f g U V) {m : ℝ}
    (hm : m ∈ V) : g m = legendreTransformOn f U m := by
  have hg := h.dual_deriv_eq (h.invFunOn_deriv_mem hm)
  rw [h.deriv_invFunOn_eq hm] at hg
  rw [hg, legendreTransformOn_def]; ring

end PairAPI

/-- Construct `IsLegendrePairOn` from an explicit derivative formula `f'` on `U`. -/
theorem IsLegendrePairOn.of_hasDerivAt {f f' g : ℝ → ℝ} {U V : Set ℝ}
    (hf : ∀ x ∈ U, HasDerivAt f (f' x) x) (hbij : Set.BijOn f' U V)
    (hg : ∀ x ∈ U, g (f' x) = x * f' x - f x) : IsLegendrePairOn f g U V := by
  refine ⟨fun x hx ↦ (hf x hx).differentiableAt,
    hbij.congr (fun x hx ↦ ((hf x hx).deriv).symm), fun x hx ↦ ?_⟩
  rw [(hf x hx).deriv]; exact hg x hx

/-- Construct `IsLegendrePairOn` from an explicit derivative `f'`, an explicit two-sided inverse
`xInv` between `U` and `V`, and the primal-side intercept identity on `U`. -/
theorem IsLegendrePairOn.of_hasDerivAt_inv {f f' xInv g : ℝ → ℝ} {U V : Set ℝ}
    (hf : ∀ x ∈ U, HasDerivAt f (f' x) x) (hmaps_f' : Set.MapsTo f' U V)
    (hmaps_inv : Set.MapsTo xInv V U) (hleft : ∀ x ∈ U, xInv (f' x) = x)
    (hright : ∀ m ∈ V, f' (xInv m) = m) (hg : ∀ x ∈ U, g (f' x) = x * f' x - f x) :
    IsLegendrePairOn f g U V :=
  IsLegendrePairOn.of_hasDerivAt hf (Set.InvOn.bijOn ⟨hleft, hright⟩ hmaps_f' hmaps_inv) hg

/-- Construct `IsLegendrePairOn` from an explicit derivative `f'`, an explicit two-sided inverse
`xInv` between `U` and `V`, and the dual-side formula `g m = m * xInv m - f (xInv m)` on `V`. -/
theorem IsLegendrePairOn.of_hasDerivAt_inv_dual {f f' xInv g : ℝ → ℝ} {U V : Set ℝ}
    (hf : ∀ x ∈ U, HasDerivAt f (f' x) x) (hmaps_f' : Set.MapsTo f' U V)
    (hmaps_inv : Set.MapsTo xInv V U) (hleft : ∀ x ∈ U, xInv (f' x) = x)
    (hright : ∀ m ∈ V, f' (xInv m) = m) (hg : ∀ m ∈ V, g m = m * xInv m - f (xInv m)) :
    IsLegendrePairOn f g U V := by
  refine IsLegendrePairOn.of_hasDerivAt_inv hf hmaps_f' hmaps_inv hleft hright fun x hx ↦ ?_
  rw [hg (f' x) (hmaps_f' hx), hleft x hx, mul_comm]

/-- Replace the dual function by any function agreeing with it on `V`. -/
theorem IsLegendrePairOn.congr_dual {f g₁ g₂ : ℝ → ℝ} {U V : Set ℝ}
    (h : IsLegendrePairOn f g₁ U V) (hg : Set.EqOn g₁ g₂ V) : IsLegendrePairOn f g₂ U V :=
  ⟨fun _ hx ↦ h.differentiableAt hx, h.bijOn_deriv, fun _ hx ↦
    (hg (h.bijOn_deriv.mapsTo hx)).symm.trans (h.dual_deriv_eq hx)⟩

/-- Replace the primal function by any function agreeing with it on an open domain `U`. -/
theorem IsLegendrePairOn.congr_primal {f₁ f₂ g : ℝ → ℝ} {U V : Set ℝ}
    (h : IsLegendrePairOn f₁ g U V) (hU : IsOpen U) (hf : Set.EqOn f₁ f₂ U) :
    IsLegendrePairOn f₂ g U V := by
  have hev : ∀ x ∈ U, f₁ =ᶠ[𝓝 x] f₂ := fun _ hx ↦ Filter.eventuallyEq_of_mem (hU.mem_nhds hx) hf
  have hderiv : Set.EqOn (deriv f₁) (deriv f₂) U := fun x hx ↦ (hev x hx).deriv_eq
  refine ⟨fun x hx ↦ (h.differentiableAt hx).congr_of_eventuallyEq (hev x hx).symm,
    h.bijOn_deriv.congr hderiv, fun x hx ↦ ?_⟩
  rw [← hderiv hx, ← hf hx]; exact h.dual_deriv_eq hx

/-- Glue two Legendre-pair branches of the same functions `(f, g)` when their dual slope domains
`V₁` and `V₂` are disjoint. -/
theorem IsLegendrePairOn.union {f g : ℝ → ℝ} {U₁ U₂ V₁ V₂ : Set ℝ}
    (h₁ : IsLegendrePairOn f g U₁ V₁) (h₂ : IsLegendrePairOn f g U₂ V₂) (hdisj : Disjoint V₁ V₂) :
    IsLegendrePairOn f g (U₁ ∪ U₂) (V₁ ∪ V₂) := by
  refine ⟨fun _ hx ↦ hx.elim h₁.differentiableAt h₂.differentiableAt,
    ⟨h₁.bijOn_deriv.mapsTo.union_union h₂.bijOn_deriv.mapsTo, ?_,
      h₁.bijOn_deriv.surjOn.union_union h₂.bijOn_deriv.surjOn⟩,
    fun _ hx ↦ hx.elim h₁.dual_deriv_eq h₂.dual_deriv_eq⟩
  rintro x (hx | hx) y (hy | hy) hxy
  · exact h₁.bijOn_deriv.injOn hx hy hxy
  · exact False.elim (Set.disjoint_left.mp hdisj
      (h₁.bijOn_deriv.mapsTo hx) (hxy ▸ h₂.bijOn_deriv.mapsTo hy))
  · exact False.elim (Set.disjoint_left.mp hdisj
      (hxy ▸ h₁.bijOn_deriv.mapsTo hy) (h₂.bijOn_deriv.mapsTo hx))
  · exact h₂.bijOn_deriv.injOn hx hy hxy

/-- Uniqueness of the dual function on `V` for a classical Legendre pair. -/
theorem IsLegendrePairOn.eqOn_dual {f g₁ g₂ : ℝ → ℝ} {U V : Set ℝ}
    (h₁ : IsLegendrePairOn f g₁ U V) (h₂ : IsLegendrePairOn f g₂ U V) : Set.EqOn g₁ g₂ V :=
  fun _ hm ↦ (h₁.eq_legendreTransformOn hm).trans (h₂.eq_legendreTransformOn hm).symm

/-- Whenever `f` is differentiable on `U` and `deriv f` maps `U` bijectively onto `V`,
`legendreTransformOn f U` forms a Legendre pair with `f` on `(U, V)`. -/
theorem isLegendrePairOn_legendreTransformOn {f : ℝ → ℝ} {U V : Set ℝ}
    (hf : ∀ x ∈ U, DifferentiableAt ℝ f x) (hbij : Set.BijOn (deriv f) U V) :
    IsLegendrePairOn f (legendreTransformOn f U) U V := by
  refine ⟨hf, hbij, fun x hx ↦ ?_⟩
  rw [legendreTransformOn_def, hbij.injOn.leftInvOn_invFunOn hx]; ring

/-- Authentication criterion for a candidate Legendre pair `(f, g)` when `f` is differentiable on
`U` with injective derivative: `(f, g)` is a Legendre pair on `(U, V)` if and only if `V` is the
range `deriv f '' U` and `x * deriv f x - f x - g (deriv f x) = 0` holds identically on `U`. -/
theorem isLegendrePairOn_iff_auth {f g : ℝ → ℝ} {U V : Set ℝ}
    (hf : ∀ x ∈ U, DifferentiableAt ℝ f x) (hinj : Set.InjOn (deriv f) U) :
    IsLegendrePairOn f g U V ↔
      V = deriv f '' U ∧ ∀ x ∈ U, x * deriv f x - f x - g (deriv f x) = 0 := by
  refine ⟨fun h ↦ ⟨h.bijOn_deriv.image_eq.symm, fun x hx ↦ by linarith [h.dual_deriv_eq hx]⟩, ?_⟩
  rintro ⟨rfl, hzero⟩
  exact ⟨hf, hinj.bijOn_image, fun x hx ↦ by linarith [hzero x hx]⟩

/-! ### Section 3: Variational supporting-line Legendre–Fenchel carriers -/

/-- Convex supporting-line Legendre–Fenchel relation on `(U, V)`: `U` is nonempty and for every
slope `m ∈ V`, `g m` is the least upper bound of `{m * x - f x | x ∈ U}`. -/
def IsConvexLegendreOn (f g : ℝ → ℝ) (U V : Set ℝ) : Prop :=
  U.Nonempty ∧ ∀ m ∈ V, IsLUB ((fun x ↦ m * x - f x) '' U) (g m)

theorem isConvexLegendreOn_def (f g : ℝ → ℝ) (U V : Set ℝ) :
    IsConvexLegendreOn f g U V ↔
      U.Nonempty ∧ ∀ m ∈ V, IsLUB ((fun x ↦ m * x - f x) '' U) (g m) := by rfl

@[simp, grind =]
theorem isConvexLegendreOn_iff {f g : ℝ → ℝ} {U V : Set ℝ} :
    IsConvexLegendreOn f g U V ↔
      U.Nonempty ∧ ∀ m ∈ V, IsLUB ((fun x ↦ m * x - f x) '' U) (g m) := by rfl

/-- Concave supporting-line Legendre–Fenchel relation on `(U, V)`: `U` is nonempty and for every
slope `m ∈ V`, `g m` is the greatest lower bound of `{m * x - f x | x ∈ U}`. -/
def IsConcaveLegendreOn (f g : ℝ → ℝ) (U V : Set ℝ) : Prop :=
  U.Nonempty ∧ ∀ m ∈ V, IsGLB ((fun x ↦ m * x - f x) '' U) (g m)

theorem isConcaveLegendreOn_def (f g : ℝ → ℝ) (U V : Set ℝ) :
    IsConcaveLegendreOn f g U V ↔
      U.Nonempty ∧ ∀ m ∈ V, IsGLB ((fun x ↦ m * x - f x) '' U) (g m) := by rfl

@[simp, grind =]
theorem isConcaveLegendreOn_iff {f g : ℝ → ℝ} {U V : Set ℝ} :
    IsConcaveLegendreOn f g U V ↔
      U.Nonempty ∧ ∀ m ∈ V, IsGLB ((fun x ↦ m * x - f x) '' U) (g m) := by rfl

section VariationalAPI

variable {f g : ℝ → ℝ} {U V : Set ℝ}

/-- Nonemptiness of the primal domain `U` in `IsConvexLegendreOn`. -/
theorem IsConvexLegendreOn.nonempty (h : IsConvexLegendreOn f g U V) : U.Nonempty := h.1

/-- Least-upper-bound specification of `g m` for `m ∈ V`. -/
theorem IsConvexLegendreOn.isLUB (h : IsConvexLegendreOn f g U V) {m : ℝ} (hm : m ∈ V) :
    IsLUB ((fun x ↦ m * x - f x) '' U) (g m) := h.2 m hm

/-- Boundedness above of `{m * x - f x | x ∈ U}` for `m ∈ V`. -/
theorem IsConvexLegendreOn.bddAbove (h : IsConvexLegendreOn f g U V) {m : ℝ} (hm : m ∈ V) :
    BddAbove ((fun x ↦ m * x - f x) '' U) := (h.isLUB hm).bddAbove

/-- Real supremum formula `sSup ((fun x ↦ m * x - f x) '' U) = g m` for `m ∈ V`. -/
theorem IsConvexLegendreOn.sSup_eq (h : IsConvexLegendreOn f g U V) {m : ℝ} (hm : m ∈ V) :
    sSup ((fun x ↦ m * x - f x) '' U) = g m := (h.isLUB hm).csSup_eq (h.nonempty.image _)

/-- Supporting-line bound `m * x - f x ≤ g m` for `x ∈ U` and `m ∈ V`. -/
theorem IsConvexLegendreOn.sub_le (h : IsConvexLegendreOn f g U V) {x m : ℝ} (hx : x ∈ U)
    (hm : m ∈ V) : m * x - f x ≤ g m := (h.isLUB hm).1 ⟨x, hx, rfl⟩

/-- Fenchel–Young inequality `m * x ≤ f x + g m` for `x ∈ U` and `m ∈ V`. -/
theorem IsConvexLegendreOn.mul_le_add (h : IsConvexLegendreOn f g U V) {x m : ℝ} (hx : x ∈ U)
    (hm : m ∈ V) : m * x ≤ f x + g m := by linarith [h.sub_le hx hm]

/-- Nonemptiness of the primal domain `U` in `IsConcaveLegendreOn`. -/
theorem IsConcaveLegendreOn.nonempty (h : IsConcaveLegendreOn f g U V) : U.Nonempty := h.1

/-- Greatest-lower-bound specification of `g m` for `m ∈ V`. -/
theorem IsConcaveLegendreOn.isGLB (h : IsConcaveLegendreOn f g U V) {m : ℝ} (hm : m ∈ V) :
    IsGLB ((fun x ↦ m * x - f x) '' U) (g m) := h.2 m hm

/-- Boundedness below of `{m * x - f x | x ∈ U}` for `m ∈ V`. -/
theorem IsConcaveLegendreOn.bddBelow (h : IsConcaveLegendreOn f g U V) {m : ℝ} (hm : m ∈ V) :
    BddBelow ((fun x ↦ m * x - f x) '' U) := (h.isGLB hm).bddBelow

/-- Real infimum formula `sInf ((fun x ↦ m * x - f x) '' U) = g m` for `m ∈ V`. -/
theorem IsConcaveLegendreOn.sInf_eq (h : IsConcaveLegendreOn f g U V) {m : ℝ} (hm : m ∈ V) :
    sInf ((fun x ↦ m * x - f x) '' U) = g m := (h.isGLB hm).csInf_eq (h.nonempty.image _)

/-- Supporting-line bound `g m ≤ m * x - f x` for `x ∈ U` and `m ∈ V`. -/
theorem IsConcaveLegendreOn.le_sub (h : IsConcaveLegendreOn f g U V) {x m : ℝ} (hx : x ∈ U)
    (hm : m ∈ V) : g m ≤ m * x - f x := (h.isGLB hm).1 ⟨x, hx, rfl⟩

/-- Concave Young-type inequality `f x + g m ≤ m * x` for `x ∈ U` and `m ∈ V`. -/
theorem IsConcaveLegendreOn.add_le_mul (h : IsConcaveLegendreOn f g U V) {x m : ℝ} (hx : x ∈ U)
    (hm : m ∈ V) : f x + g m ≤ m * x := by linarith [h.le_sub hx hm]

end VariationalAPI

/-- Congruence of `IsConvexLegendreOn` with respect to equality of dual functions on `V`. -/
theorem IsConvexLegendreOn.congr_dual {f g₁ g₂ : ℝ → ℝ} {U V : Set ℝ}
    (h : IsConvexLegendreOn f g₁ U V) (hg : Set.EqOn g₁ g₂ V) : IsConvexLegendreOn f g₂ U V :=
  ⟨h.nonempty, fun _ hm ↦ hg hm ▸ h.isLUB hm⟩

/-- Congruence of `IsConcaveLegendreOn` with respect to equality of dual functions on `V`. -/
theorem IsConcaveLegendreOn.congr_dual {f g₁ g₂ : ℝ → ℝ} {U V : Set ℝ}
    (h : IsConcaveLegendreOn f g₁ U V) (hg : Set.EqOn g₁ g₂ V) : IsConcaveLegendreOn f g₂ U V :=
  ⟨h.nonempty, fun _ hm ↦ hg hm ▸ h.isGLB hm⟩

/-- On `Set.univ`, `IsConvexLegendreOn f g Set.univ V` agrees at every `m ∈ V` with the
extended-real Legendre–Fenchel conjugate `TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ)`. -/
theorem IsConvexLegendreOn.fenchelConjugate_eq {f g : ℝ → ℝ} {V : Set ℝ}
    (h : IsConvexLegendreOn f g Set.univ V) {m : ℝ} (hm : m ∈ V) :
    TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ) (fun x ↦ (f x : EReal)) m = (g m : EReal) := by
  have hle : TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ) (fun x ↦ (f x : EReal)) m ≤
      (g m : EReal) := by
    refine TauCeti.fenchelConjugate_le (LinearMap.mul ℝ ℝ) fun x ↦ ?_
    simp only [LinearMap.mul_apply', mul_comm x m, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    exact h.sub_le (Set.mem_univ x) hm
  refine le_antisymm hle ?_
  have hbot : TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ) (fun x ↦ (f x : EReal)) m ≠ ⊥ :=
    TauCeti.fenchelConjugate_ne_bot (LinearMap.mul ℝ ℝ)
      (f := fun x ↦ (f x : EReal)) (x := 0) (EReal.coe_ne_top (f 0)) m
  have htop : TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ) (fun x ↦ (f x : EReal)) m ≠ ⊤ :=
    fun hz ↦ EReal.coe_ne_top (g m) (top_le_iff.mp (hz ▸ hle))
  rw [← EReal.coe_toReal htop hbot, EReal.coe_le_coe_iff]
  refine (h.isLUB hm).2 fun y hy ↦ ?_
  rcases hy with ⟨x, -, rfl⟩
  have hsub := TauCeti.sub_le_fenchelConjugate (LinearMap.mul ℝ ℝ) (fun t ↦ (f t : EReal)) x m
  rw [LinearMap.mul_apply', mul_comm x m, ← EReal.coe_sub] at hsub
  rw [← EReal.coe_toReal htop hbot, EReal.coe_le_coe_iff] at hsub
  exact hsub

private lemma deriv_mul_sub_le_of_convexOn {f : ℝ → ℝ} {U : Set ℝ} (hconv : ConvexOn ℝ U f)
    {x y : ℝ} (hx : x ∈ U) (hy : y ∈ U) (hdf : DifferentiableAt ℝ f x) :
    deriv f x * (y - x) ≤ f y - f x := by
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · have hsl := hconv.deriv_le_slope hx hy hxy hdf
    rwa [slope_def_field, le_div_iff₀ (sub_pos.mpr hxy)] at hsl
  · simp
  · have hsl := hconv.slope_le_deriv hy hx hyx hdf
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hyx)] at hsl
    linarith

/-- Any classical differentiable Legendre pair `(f, g)` on `(U, V)` with `U` nonempty and `f`
convex on `U` satisfies the variational supremum characterization `IsConvexLegendreOn f g U V`. -/
theorem IsLegendrePairOn.isConvexLegendreOn {f g : ℝ → ℝ} {U V : Set ℝ}
    (hpair : IsLegendrePairOn f g U V) (hU : U.Nonempty) (hconv : ConvexOn ℝ U f) :
    IsConvexLegendreOn f g U V := by
  refine ⟨hU, fun m hm ↦ ?_⟩
  obtain ⟨x, hx, rfl⟩ := hpair.bijOn_deriv.surjOn hm
  refine ⟨?_, fun b hb ↦ le_trans (by linarith [hpair.dual_deriv_eq hx]) (hb ⟨x, hx, rfl⟩)⟩
  rintro _ ⟨y, hy, rfl⟩
  linarith [deriv_mul_sub_le_of_convexOn hconv hx hy (hpair.differentiableAt hx),
    hpair.dual_deriv_eq hx]

/-- Any classical differentiable Legendre pair `(f, g)` on `(U, V)` with `U` nonempty and `f`
concave on `U` satisfies the variational infimum characterization `IsConcaveLegendreOn f g U V`. -/
theorem IsLegendrePairOn.isConcaveLegendreOn {f g : ℝ → ℝ} {U V : Set ℝ}
    (hpair : IsLegendrePairOn f g U V) (hU : U.Nonempty) (hconc : ConcaveOn ℝ U f) :
    IsConcaveLegendreOn f g U V := by
  refine ⟨hU, fun m hm ↦ ?_⟩
  obtain ⟨x, hx, rfl⟩ := hpair.bijOn_deriv.surjOn hm
  refine ⟨?_, fun b hb ↦ le_trans (hb ⟨x, hx, rfl⟩) (by linarith [hpair.dual_deriv_eq hx])⟩
  rintro _ ⟨y, hy, rfl⟩
  have htan := deriv_mul_sub_le_of_convexOn hconc.neg hx hy (hpair.differentiableAt hx).neg
  rw [(hpair.hasDerivAt hx).neg.deriv] at htan
  simp only [Pi.neg_apply] at htan
  linarith [hpair.dual_deriv_eq hx]

/-! ### Section 3: Slope reciprocity, concavity preservation, and involutivity -/

private lemma isOpen_image_Ioo_of_continuousOn_injOn {φ : ℝ → ℝ} {x δ : ℝ} (hδ : 0 < δ)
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

private lemma isOpen_image_of_continuousOn_injOn {φ : ℝ → ℝ} {U : Set ℝ}
    (hU : IsOpen U) (hcont : ContinuousOn φ U) (hinj : Set.InjOn φ U) : IsOpen (φ '' U) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU x hx
  have hIcc : Set.Icc (x - ε / 2) (x + ε / 2) ⊆ U := fun z hz ↦ hball <| by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
  obtain ⟨hopen, hx_im⟩ := isOpen_image_Ioo_of_continuousOn_injOn (half_pos hε)
    (hcont.mono hIcc) (hinj.mono hIcc)
  exact Filter.mem_of_superset (hopen.mem_nhds hx_im)
    (Set.image_mono (Set.Ioo_subset_Icc_self.trans hIcc))

private lemma continuousAt_invFunOn_of_isOpen {φ : ℝ → ℝ} {U : Set ℝ}
    (hU : IsOpen U) (hcont : ContinuousOn φ U) (hinj : Set.InjOn φ U)
    {x : ℝ} (hx : x ∈ U) : ContinuousAt (Function.invFunOn φ U) (φ x) := by
  rw [ContinuousAt, hinj.leftInvOn_invFunOn hx, tendsto_def]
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
  obtain ⟨hopen, hx_im⟩ := isOpen_image_Ioo_of_continuousOn_injOn (half_pos hmin)
    (hcont.mono hIccU) (hinj.mono hIccU)
  refine Filter.mem_of_superset (hopen.mem_nhds hx_im) ?_
  rintro _ ⟨z, hz, rfl⟩
  rw [Set.mem_preimage, hinj.leftInvOn_invFunOn (hIccU (Set.Ioo_subset_Icc_self hz))]
  exact hIoos hz

private lemma abs_sub_le_of_monotone_or_antitone {φ : ℝ → ℝ} {a b x₀ x c : ℝ}
    (hmono : StrictMonoOn φ (Set.Icc a b) ∨ StrictAntiOn φ (Set.Icc a b))
    (hx₀ : x₀ ∈ Set.Icc a b) (hx : x ∈ Set.Icc a b)
    (hc : c ∈ Set.Ioo (min x₀ x) (max x₀ x)) : |φ x - φ c| ≤ |φ x - φ x₀| := by
  have hcIcc : c ∈ Set.Icc a b :=
    ⟨(le_min hx₀.1 hx.1).trans hc.1.le, hc.2.le.trans (max_le hx₀.2 hx.2)⟩
  rcases le_total x₀ x with hle | hle
  · rw [min_eq_left hle, max_eq_right hle] at hc
    rcases hmono with hm | ha
    · have h1 := hm hx₀ hcIcc hc.1; have h2 := hm hcIcc hx hc.2
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
    · have h1 := ha hx₀ hcIcc hc.1; have h2 := ha hcIcc hx hc.2
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
  · rw [min_eq_right hle, max_eq_left hle] at hc
    rcases hmono with hm | ha
    · have h1 := hm hx hcIcc hc.1; have h2 := hm hcIcc hx₀ hc.2
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
    · have h1 := ha hx hcIcc hc.1; have h2 := ha hcIcc hx₀ hc.2
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith

section SmoothTheory

variable {f g : ℝ → ℝ} {U V : Set ℝ}

/-- When `U` is open and `deriv f` is continuous on `U`, the dual slope domain `V` is open. -/
theorem IsLegendrePairOn.isOpen_dual (h : IsLegendrePairOn f g U V) (hU : IsOpen U)
    (hcont : ContinuousOn (deriv f) U) : IsOpen V :=
  h.bijOn_deriv.image_eq ▸ isOpen_image_of_continuousOn_injOn hU hcont h.bijOn_deriv.injOn

/-- When `U` is open and `deriv f` is continuous on `U`, `V` is a neighborhood of `deriv f x` for
every `x ∈ U`. -/
theorem IsLegendrePairOn.dual_mem_nhds (h : IsLegendrePairOn f g U V) (hU : IsOpen U)
    (hcont : ContinuousOn (deriv f) U) {x : ℝ} (hx : x ∈ U) : V ∈ 𝓝 (deriv f x) :=
  (h.isOpen_dual hU hcont).mem_nhds (h.bijOn_deriv.mapsTo hx)

/-- Pointwise continuity of the inverse derivative `Function.invFunOn (deriv f) U` at every
`m ∈ V` when `U` is open and `deriv f` is continuous on `U`. -/
theorem IsLegendrePairOn.continuousAt_invFunOn_deriv (h : IsLegendrePairOn f g U V)
    (hU : IsOpen U) (hcont : ContinuousOn (deriv f) U) {m : ℝ} (hm : m ∈ V) :
    ContinuousAt (Function.invFunOn (deriv f) U) m := by
  obtain ⟨x, hx, rfl⟩ := h.bijOn_deriv.surjOn hm
  exact continuousAt_invFunOn_of_isOpen hU hcont h.bijOn_deriv.injOn hx

/-- Slope reciprocity for a differentiable Legendre pair: if `U` is open and `deriv f` is
continuous on `U`, then at every `x ∈ U` the dual function `g` has derivative `x` at `deriv f x`. -/
theorem IsLegendrePairOn.hasDerivAt_dual (h : IsLegendrePairOn f g U V) (hU : IsOpen U)
    (hcont : ContinuousOn (deriv f) U) {x : ℝ} (hx : x ∈ U) :
    HasDerivAt g x (deriv f x) := by
  rw [hasDerivAt_iff_tendsto]
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU x hx
  have hIccU : Set.Icc (x - ε / 2) (x + ε / 2) ⊆ U := fun z hz ↦ hball <| by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hxIcc : x ∈ Set.Icc (x - ε / 2) (x + ε / 2) := ⟨by linarith, by linarith⟩
  have hmono := (hcont.mono hIccU).strictMonoOn_of_injOn_Icc' (by linarith)
    (h.bijOn_deriv.injOn.mono hIccU)
  have hcont_inv : ContinuousAt (Function.invFunOn (deriv f) U) (deriv f x) :=
    h.continuousAt_invFunOn_deriv hU hcont (h.bijOn_deriv.mapsTo hx)
  have hxInv_m₀ : Function.invFunOn (deriv f) U (deriv f x) = x := h.invFunOn_deriv_eq hx
  have hmem_Ioo : Set.Ioo (x - ε / 2) (x + ε / 2) ∈
      𝓝 (Function.invFunOn (deriv f) U (deriv f x)) :=
    hxInv_m₀.symm ▸ Ioo_mem_nhds (by linarith) (by linarith)
  have hev : ∀ᶠ m in 𝓝 (deriv f x),
      ‖m - deriv f x‖⁻¹ * ‖g m - g (deriv f x) - (m - deriv f x) • x‖ ≤
        ‖Function.invFunOn (deriv f) U m - x‖ := by
    filter_upwards [h.dual_mem_nhds hU hcont hx, hcont_inv hmem_Ioo] with m hmV hmIoo
    set z := Function.invFunOn (deriv f) U m
    have hzIcc : z ∈ Set.Icc (x - ε / 2) (x + ε / 2) := Set.Ioo_subset_Icc_self hmIoo
    have hzU : z ∈ U := hIccU hzIcc
    have hdz : deriv f z = m := h.deriv_invFunOn_eq hmV
    have hgm : g m = z * m - f z := by have hg := h.dual_deriv_eq hzU; rwa [hdz] at hg
    have hgm₀ : g (deriv f x) = x * deriv f x - f x := h.dual_deriv_eq hx
    rcases eq_or_ne z x with hzx | hzx
    · have hmm₀ : m = deriv f x := by rw [← hdz, hzx]
      simp [hmm₀]
    · have hmin_lt : min x z < max x z := min_lt_max.mpr hzx.symm
      have hsubU : Set.Icc (min x z) (max x z) ⊆ U :=
        (Set.Icc_subset_Icc (le_min hxIcc.1 hzIcc.1) (max_le hxIcc.2 hzIcc.2)).trans hIccU
      obtain ⟨c, hcIoo, hderiv_c⟩ := exists_deriv_eq_slope f hmin_lt
        (h.continuousOn.mono hsubU) (h.differentiableOn.mono (Set.Ioo_subset_Icc_self.trans hsubU))
      have hf_eq : f z = f x + deriv f c * (z - x) := by
        rcases lt_or_gt_of_ne hzx.symm with hlt | hgt
        · simp only [min_eq_left hlt.le, max_eq_right hlt.le] at hderiv_c
          rw [eq_div_iff (sub_ne_zero.mpr hzx)] at hderiv_c; linarith
        · simp only [min_eq_right hgt.le, max_eq_left hgt.le] at hderiv_c
          rw [eq_div_iff (sub_ne_zero.mpr hzx.symm)] at hderiv_c; linarith
      have hrem : g m - g (deriv f x) - (m - deriv f x) • x =
          (z - x) * (deriv f z - deriv f c) := by
        rw [hgm, hgm₀, smul_eq_mul, hdz, hf_eq]; ring
      have habs_le : |deriv f z - deriv f c| ≤ |m - deriv f x| := by
        simpa only [hdz] using abs_sub_le_of_monotone_or_antitone hmono hxIcc hzIcc hcIoo
      have hnorm_le : ‖g m - g (deriv f x) - (m - deriv f x) • x‖ ≤
          ‖z - x‖ * ‖m - deriv f x‖ := by
        rw [hrem, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_left habs_le (abs_nonneg _)
      rcases eq_or_ne m (deriv f x) with hmeq | hne
      · simp [hmeq]
      · have hpos : 0 < ‖m - deriv f x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
        calc
          ‖m - deriv f x‖⁻¹ * ‖g m - g (deriv f x) - (m - deriv f x) • x‖
            ≤ ‖m - deriv f x‖⁻¹ * (‖z - x‖ * ‖m - deriv f x‖) :=
              mul_le_mul_of_nonneg_left hnorm_le (inv_nonneg.mpr hpos.le)
          _ = ‖z - x‖ := by field_simp [hpos.ne']
  have htend : Tendsto (fun m ↦ ‖Function.invFunOn (deriv f) U m - x‖) (𝓝 (deriv f x)) (𝓝 0) := by
    have h0 : ‖Function.invFunOn (deriv f) U (deriv f x) - x‖ = 0 := by simp [hxInv_m₀]
    exact h0 ▸ ((hcont_inv.sub continuousAt_const).norm).tendsto
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend
    (Eventually.of_forall fun _ ↦ by positivity) hev

/-- When `U` is open and `deriv f` is continuous on `U`, `deriv g (deriv f x) = x` for all
`x ∈ U`. -/
theorem IsLegendrePairOn.deriv_dual_eq (h : IsLegendrePairOn f g U V) (hU : IsOpen U)
    (hcont : ContinuousOn (deriv f) U) {x : ℝ} (hx : x ∈ U) :
    deriv g (deriv f x) = x := (h.hasDerivAt_dual hU hcont hx).deriv

/-- On `V`, `deriv g` coincides with `Function.invFunOn (deriv f) U` when `U` is open and
`deriv f` is continuous on `U`. -/
theorem IsLegendrePairOn.deriv_dual_eq_invFunOn (h : IsLegendrePairOn f g U V) (hU : IsOpen U)
    (hcont : ContinuousOn (deriv f) U) {m : ℝ} (hm : m ∈ V) :
    deriv g m = Function.invFunOn (deriv f) U m := by
  obtain ⟨x, hx, rfl⟩ := h.bijOn_deriv.surjOn hm
  rw [h.deriv_dual_eq hU hcont hx, h.invFunOn_deriv_eq hx]

/-- Critical points of the primal function correspond to `(deriv g 0, -g 0)`: if `x ∈ U` and
`deriv f x = 0`, then `x = deriv g 0` and `f x = -g 0`. -/
theorem IsLegendrePairOn.zero_deriv_primal (h : IsLegendrePairOn f g U V) (hU : IsOpen U)
    (hcont : ContinuousOn (deriv f) U) {x : ℝ} (hx : x ∈ U) (hzero : deriv f x = 0) :
    x = deriv g 0 ∧ f x = -g 0 := by
  have hd : deriv g 0 = x := hzero ▸ h.deriv_dual_eq hU hcont hx
  have hv := h.dual_deriv_eq hx; rw [hzero] at hv
  exact ⟨hd.symm, by linarith⟩

/-- Zero-slope point of the dual function: if `0 ∈ U`, then `deriv g (deriv f 0) = 0` and
`g (deriv f 0) = -f 0`. -/
theorem IsLegendrePairOn.zero_deriv_dual (h : IsLegendrePairOn f g U V) (hU : IsOpen U)
    (hcont : ContinuousOn (deriv f) U) (h0 : (0 : ℝ) ∈ U) :
    deriv g (deriv f 0) = 0 ∧ g (deriv f 0) = -f 0 :=
  ⟨h.deriv_dual_eq hU hcont h0, by linarith [h.dual_deriv_eq h0]⟩

/-- Differentiability of `Function.invFunOn (deriv f) U` at `deriv f x` with derivative `d2⁻¹`
whenever `deriv f` has nonzero derivative `d2` at `x ∈ U`. -/
theorem IsLegendrePairOn.hasDerivAt_invFunOn_deriv (h : IsLegendrePairOn f g U V) (hU : IsOpen U)
    (hcont : ContinuousOn (deriv f) U) {x d2 : ℝ} (hx : x ∈ U)
    (hd2 : HasDerivAt (deriv f) d2 x) (hne : d2 ≠ 0) :
    HasDerivAt (Function.invFunOn (deriv f) U) d2⁻¹ (deriv f x) := by
  refine HasDerivAt.of_local_left_inverse
    (h.continuousAt_invFunOn_deriv hU hcont (h.bijOn_deriv.mapsTo hx))
    ((h.invFunOn_deriv_eq hx).symm ▸ hd2) hne ?_
  filter_upwards [h.dual_mem_nhds hU hcont hx] with y hy using h.deriv_invFunOn_eq hy

/-- Second-derivative reciprocity in `HasDerivAt` form: if `deriv f` has nonzero derivative `d2`
at `x ∈ U`, then `deriv g` has derivative `d2⁻¹` at `deriv f x`. -/
theorem IsLegendrePairOn.hasDerivAt_deriv_dual (h : IsLegendrePairOn f g U V) (hU : IsOpen U)
    (hcont : ContinuousOn (deriv f) U) {x d2 : ℝ} (hx : x ∈ U)
    (hd2 : HasDerivAt (deriv f) d2 x) (hne : d2 ≠ 0) :
    HasDerivAt (deriv g) d2⁻¹ (deriv f x) := by
  refine (h.hasDerivAt_invFunOn_deriv hU hcont hx hd2 hne).congr_of_eventuallyEq ?_
  filter_upwards [h.dual_mem_nhds hU hcont hx] with y hy
  exact h.deriv_dual_eq_invFunOn hU hcont hy

/-- Combined first- and nonzero-second-derivative reciprocity at `x ∈ U`: when `deriv f` has
nonzero derivative `d2` at `x`, `g` has first derivative `x` and nonzero second derivative `d2⁻¹`
at `deriv f x`. -/
theorem IsLegendrePairOn.dual_slope_and_second_deriv (h : IsLegendrePairOn f g U V) (hU : IsOpen U)
    (hcont : ContinuousOn (deriv f) U) {x d2 : ℝ} (hx : x ∈ U)
    (hd2 : HasDerivAt (deriv f) d2 x) (hne : d2 ≠ 0) :
    HasDerivAt g x (deriv f x) ∧ deriv g (deriv f x) = x ∧
      HasDerivAt (deriv g) d2⁻¹ (deriv f x) ∧ deriv (deriv g) (deriv f x) ≠ 0 := by
  have hdg := h.hasDerivAt_dual hU hcont hx
  have hd2g := h.hasDerivAt_deriv_dual hU hcont hx hd2 hne
  exact ⟨hdg, hdg.deriv, hd2g, hd2g.deriv.symm ▸ inv_ne_zero hne⟩

/-- Reciprocal second-derivative formula `deriv (deriv g) (deriv f x) = 1 / deriv (deriv f) x`
whenever `deriv (deriv f) x ≠ 0`. -/
theorem IsLegendrePairOn.deriv_deriv_dual_eq (h : IsLegendrePairOn f g U V) (hU : IsOpen U)
    (hcont : ContinuousOn (deriv f) U) {x : ℝ} (hx : x ∈ U) (hne : deriv (deriv f) x ≠ 0) :
    deriv (deriv g) (deriv f x) = 1 / deriv (deriv f) x := by
  have hd2 := (differentiableAt_of_deriv_ne_zero hne).hasDerivAt
  rw [(h.hasDerivAt_deriv_dual hU hcont hx hd2 hne).deriv, one_div]

/-- Reciprocal second-derivative formula in `iteratedDeriv 2` form whenever
`iteratedDeriv 2 f x ≠ 0`. -/
theorem IsLegendrePairOn.iteratedDeriv_two_dual_eq (h : IsLegendrePairOn f g U V) (hU : IsOpen U)
    (hcont : ContinuousOn (deriv f) U) {x : ℝ} (hx : x ∈ U) (hne : iteratedDeriv 2 f x ≠ 0) :
    iteratedDeriv 2 g (deriv f x) = (iteratedDeriv 2 f x)⁻¹ := by
  have h2f : iteratedDeriv 2 f = deriv (deriv f) := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  have h2g : iteratedDeriv 2 g = deriv (deriv g) := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  rw [h2f] at hne ⊢
  rw [h2g, h.deriv_deriv_dual_eq hU hcont hx hne, one_div]

/-- Sign preservation of positive second derivatives between a Legendre pair at `x ∈ U` when
`iteratedDeriv 2 f x ≠ 0`. -/
theorem IsLegendrePairOn.iteratedDeriv_two_dual_pos_iff (h : IsLegendrePairOn f g U V)
    (hU : IsOpen U) (hcont : ContinuousOn (deriv f) U) {x : ℝ} (hx : x ∈ U)
    (hne : iteratedDeriv 2 f x ≠ 0) :
    0 < iteratedDeriv 2 f x ↔ 0 < iteratedDeriv 2 g (deriv f x) := by
  rw [h.iteratedDeriv_two_dual_eq hU hcont hx hne, inv_pos]

/-- Sign preservation of negative second derivatives between a Legendre pair at `x ∈ U` when
`iteratedDeriv 2 f x ≠ 0`. -/
theorem IsLegendrePairOn.iteratedDeriv_two_dual_neg_iff (h : IsLegendrePairOn f g U V)
    (hU : IsOpen U) (hcont : ContinuousOn (deriv f) U) {x : ℝ} (hx : x ∈ U)
    (hne : iteratedDeriv 2 f x ≠ 0) :
    iteratedDeriv 2 f x < 0 ↔ iteratedDeriv 2 g (deriv f x) < 0 := by
  rw [h.iteratedDeriv_two_dual_eq hU hcont hx hne, inv_lt_zero]

/-- If `U` is convex and `deriv f` is continuous on `U`, then the dual slope domain `V` is
convex. -/
theorem IsLegendrePairOn.convex_dual (h : IsLegendrePairOn f g U V) (hconvU : Convex ℝ U)
    (hcont : ContinuousOn (deriv f) U) : Convex ℝ V :=
  h.bijOn_deriv.image_eq ▸ (hconvU.isPreconnected.image (deriv f) hcont).ordConnected.convex

/-- Preservation of strict convexity on intervals: if `U` is open, `deriv f` is continuous on `U`,
and `f` is strictly convex on `U`, then `g` is strictly convex on the convex open domain `V`. -/
theorem IsLegendrePairOn.strictConvexOn_dual (h : IsLegendrePairOn f g U V) (hU : IsOpen U)
    (hcont : ContinuousOn (deriv f) U) (hsc : StrictConvexOn ℝ U f) :
    StrictConvexOn ℝ V g := by
  have hg_cont : ContinuousOn g V := fun m hm ↦ by
    obtain ⟨x, hx, rfl⟩ := h.bijOn_deriv.surjOn hm
    exact (h.hasDerivAt_dual hU hcont hx).continuousAt.continuousWithinAt
  have hmono_f' : StrictMonoOn (deriv f) U :=
    hsc.strictMonoOn_deriv fun _ hx ↦ h.differentiableAt hx
  refine (StrictMonoOn.strictConvexOn_of_deriv (h.convex_dual hsc.1 hcont) hg_cont)
    fun m₁ hm₁ m₂ hm₂ hlt ↦ ?_
  obtain ⟨x₁, hx₁, rfl⟩ := h.bijOn_deriv.surjOn (interior_subset hm₁)
  obtain ⟨x₂, hx₂, rfl⟩ := h.bijOn_deriv.surjOn (interior_subset hm₂)
  rw [h.deriv_dual_eq hU hcont hx₁, h.deriv_dual_eq hU hcont hx₂]
  exact (hmono_f'.lt_iff_lt hx₁ hx₂).mp hlt

/-- Preservation of strict concavity on intervals: if `U` is open, `deriv f` is continuous on `U`,
and `f` is strictly concave on `U`, then `g` is strictly concave on the convex open domain `V`. -/
theorem IsLegendrePairOn.strictConcaveOn_dual (h : IsLegendrePairOn f g U V) (hU : IsOpen U)
    (hcont : ContinuousOn (deriv f) U) (hsc : StrictConcaveOn ℝ U f) :
    StrictConcaveOn ℝ V g := by
  have hg_cont : ContinuousOn g V := fun m hm ↦ by
    obtain ⟨x, hx, rfl⟩ := h.bijOn_deriv.surjOn hm
    exact (h.hasDerivAt_dual hU hcont hx).continuousAt.continuousWithinAt
  have hanti_f' : StrictAntiOn (deriv f) U := fun x₁ hx₁ x₂ hx₂ hlt ↦ by
    have hlt_neg := (hsc.neg.strictMonoOn_deriv fun z hz ↦ (h.differentiableAt hz).neg) hx₁ hx₂ hlt
    rwa [(h.hasDerivAt hx₁).neg.deriv, (h.hasDerivAt hx₂).neg.deriv, neg_lt_neg_iff] at hlt_neg
  refine (StrictAntiOn.strictConcaveOn_of_deriv (h.convex_dual hsc.1 hcont) hg_cont)
    fun m₁ hm₁ m₂ hm₂ hlt ↦ ?_
  obtain ⟨x₁, hx₁, rfl⟩ := h.bijOn_deriv.surjOn (interior_subset hm₁)
  obtain ⟨x₂, hx₂, rfl⟩ := h.bijOn_deriv.surjOn (interior_subset hm₂)
  rw [h.deriv_dual_eq hU hcont hx₁, h.deriv_dual_eq hU hcont hx₂]
  by_contra! hle
  rcases eq_or_lt_of_le hle with rfl | hlt_x
  · exact lt_irrefl _ hlt
  · exact not_lt_of_gt hlt (hanti_f' hx₁ hx₂ hlt_x)

/-- Smooth symmetry (reflexivity) of differentiable Legendre pairs: if `(f, g)` is a Legendre
pair on `(U, V)` with `U` open and `deriv f` continuous on `U`, then `(g, f)` is a Legendre pair
on `(V, U)`. -/
theorem IsLegendrePairOn.symm (h : IsLegendrePairOn f g U V) (hU : IsOpen U)
    (hcont : ContinuousOn (deriv f) U) : IsLegendrePairOn g f V U := by
  refine ⟨fun m hm ↦ ?_, ?_, fun m hm ↦ ?_⟩
  · obtain ⟨x, hx, rfl⟩ := h.bijOn_deriv.surjOn hm
    exact (h.hasDerivAt_dual hU hcont hx).differentiableAt
  · exact (Set.InvOn.bijOn h.bijOn_deriv.invOn_invFunOn.symm
      h.bijOn_deriv.surjOn.mapsTo_invFunOn h.bijOn_deriv.mapsTo).congr
      fun m hm ↦ (h.deriv_dual_eq_invFunOn hU hcont hm).symm
  · obtain ⟨x, hx, rfl⟩ := h.bijOn_deriv.surjOn hm
    rw [h.deriv_dual_eq hU hcont hx, h.dual_deriv_eq hx]; ring

/-- Recovering `f a` for `a ∈ U` as `legendreTransformOn g V a` from a Legendre pair `(f, g)`. -/
theorem IsLegendrePairOn.legendreTransformOn_dual_eq (h : IsLegendrePairOn f g U V) (hU : IsOpen U)
    (hcont : ContinuousOn (deriv f) U) {a : ℝ} (ha : a ∈ U) :
    legendreTransformOn g V a = f a :=
  ((h.symm hU hcont).eq_legendreTransformOn ha).symm

/-- Definite-integral representation of the Legendre dual: when `(f, g)` is a Legendre pair on
`(U, V)` with `U` open and convex and `deriv f` continuous on `U`, for any `m₀, m ∈ V`,
`g m = (∫ t in m₀..m, Function.invFunOn (deriv f) U t) + g m₀`. -/
theorem IsLegendrePairOn.dual_eq_integral_add (h : IsLegendrePairOn f g U V) (hU : IsOpen U)
    (hconvU : Convex ℝ U) (hcont : ContinuousOn (deriv f) U) {m₀ m : ℝ}
    (hm₀ : m₀ ∈ V) (hm : m ∈ V) :
    g m = (∫ t in m₀..m, Function.invFunOn (deriv f) U t) + g m₀ := by
  have huIcc : Set.uIcc m₀ m ⊆ V := (h.convex_dual hconvU hcont).ordConnected.uIcc_subset hm₀ hm
  have hderiv : ∀ t ∈ Set.uIcc m₀ m, HasDerivAt g (Function.invFunOn (deriv f) U t) t := by
    intro t ht
    have hdt := h.hasDerivAt_dual hU hcont (h.invFunOn_deriv_mem (huIcc ht))
    rwa [h.deriv_invFunOn_eq (huIcc ht)] at hdt
  have hcont_inv : ContinuousOn (Function.invFunOn (deriv f) U) (Set.uIcc m₀ m) :=
    fun _ ht ↦ (h.continuousAt_invFunOn_deriv hU hcont (huIcc ht)).continuousWithinAt
  linarith [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont_inv.intervalIntegrable]

end SmoothTheory

/-- Smooth involutive property of `legendreTransformOn`: if `f` is differentiable on an open set
`U` and `deriv f` is continuous on `U` and maps `U` bijectively onto `V`, then applying
`legendreTransformOn` on `U` and then on `V` recovers `f a` at every `a ∈ U`. -/
theorem legendreTransformOn_legendreTransformOn {f : ℝ → ℝ} {U V : Set ℝ}
    (hf : ∀ x ∈ U, DifferentiableAt ℝ f x) (hbij : Set.BijOn (deriv f) U V)
    (hU : IsOpen U) (hcont : ContinuousOn (deriv f) U) {a : ℝ} (ha : a ∈ U) :
    legendreTransformOn (legendreTransformOn f U) V a = f a :=
  (isLegendrePairOn_legendreTransformOn hf hbij).legendreTransformOn_dual_eq hU hcont ha

/-- Fenchel–Moreau involutive biconjugation for any globally convex real-valued function
`f : ℝ → ℝ`: applying `TauCeti.fenchelConjugate` twice with respect to real multiplication
recovers `f a`. -/
theorem fenchelConjugate_flip_fenchelConjugate_coe_eq {f : ℝ → ℝ}
    (hf : ConvexOn ℝ Set.univ f) (a : ℝ) :
    TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ).flip
      (TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ) (fun x ↦ (f x : EReal))) a = (f a : EReal) := by
  have hB : ∀ ℓ : ℝ →L[ℝ] ℝ, ∃ y : ℝ, ∀ x : ℝ, (LinearMap.mul ℝ ℝ) x y = ℓ x := fun ℓ ↦
    ⟨ℓ 1, fun x ↦ by
      have hx : x = x • (1 : ℝ) := by simp
      conv_rhs => rw [hx]
      rw [ℓ.map_smul, smul_eq_mul, LinearMap.mul_apply']⟩
  have hepi : Convex ℝ {p : ℝ × ℝ | (f p.1 : EReal) ≤ (p.2 : EReal)} := by
    rintro ⟨x₁, r₁⟩ hx₁ ⟨x₂, r₂⟩ hx₂ u v hu hv huv
    simp only [Set.mem_ofPred_eq, EReal.coe_le_coe_iff] at hx₁ hx₂ ⊢
    exact (hf.2 (Set.mem_univ _) (Set.mem_univ _) hu hv huv).trans
      (add_le_add (mul_le_mul_of_nonneg_left hx₁ hu) (mul_le_mul_of_nonneg_left hx₂ hv))
  have hlsc : LowerSemicontinuous (fun x : ℝ ↦ (f x : EReal)) :=
    (continuous_coe_real_ereal.comp (continuousOn_univ.mp (hf.continuousOn isOpen_univ)))
      |>.lowerSemicontinuous
  exact congr_fun (TauCeti.fenchelConjugate_flip_fenchelConjugate_eq hB hepi hlsc
    fun x ↦ EReal.coe_ne_bot (f x)) a

/-! ### Section 3: Worked examples of Methods 1–4 -/

/-- Classical Legendre-transformation pair `f(x) = x ^ 3 / 3` and `g(m) = 2 * m ^ (3 / 2) / 3` on
`(0, ∞)`. -/
theorem isLegendrePairOn_cube_div_three :
    IsLegendrePairOn (fun x : ℝ ↦ x ^ 3 / 3) (fun m : ℝ ↦ 2 * m ^ ((3 : ℝ) / 2) / 3)
      (Set.Ioi 0) (Set.Ioi 0) := by
  refine IsLegendrePairOn.of_hasDerivAt_inv_dual
    (f' := fun x : ℝ ↦ x ^ 2) (xInv := Real.sqrt)
    (fun x _ ↦ ((hasDerivAt_pow 3 x).div_const 3).congr_deriv (by ring))
    (fun _ hx ↦ sq_pos_of_pos hx) (fun _ hm ↦ Real.sqrt_pos.mpr hm)
    (fun _ hx ↦ Real.sqrt_sq hx.le) (fun _ hm ↦ Real.sq_sqrt hm.le) fun m hm ↦ ?_
  have hm32 : m ^ ((3 : ℝ) / 2) = m * √m := by
    rw [show ((3 : ℝ) / 2) = 1 + (1 : ℝ) / 2 by norm_num, Real.rpow_add hm, Real.rpow_one,
      ← Real.sqrt_eq_rpow]
  have hsq3 : (√m) ^ 3 = m * √m := by
    calc (√m) ^ 3 = (√m) ^ 2 * √m := by ring
      _ = m * √m := by rw [Real.sq_sqrt hm.le]
  rw [hm32, hsq3]; ring

/-- Variational convex Legendre–Fenchel pair for `f(x) = x ^ 3 / 3` and
`g(m) = 2 * m ^ (3 / 2) / 3` on `(0, ∞)`. -/
theorem isConvexLegendreOn_cube_div_three :
    IsConvexLegendreOn (fun x : ℝ ↦ x ^ 3 / 3) (fun m : ℝ ↦ 2 * m ^ ((3 : ℝ) / 2) / 3)
      (Set.Ioi 0) (Set.Ioi 0) := by
  refine isLegendrePairOn_cube_div_three.isConvexLegendreOn ⟨1, zero_lt_one⟩ ?_
  refine MonotoneOn.convexOn_of_deriv (convex_Ioi 0)
    (((continuous_pow 3).div_const 3).continuousOn)
    (((differentiable_pow 3).div_const 3).differentiableOn) ?_
  rw [isOpen_Ioi.interior_eq]
  intro x hx y hy hxy
  have hd : ∀ t : ℝ, deriv (fun s : ℝ ↦ s ^ 3 / 3) t = t ^ 2 := fun t ↦
    HasDerivAt.deriv (((hasDerivAt_pow 3 t).div_const (3 : ℝ)).congr_deriv (by ring))
  rw [hd x, hd y]
  nlinarith [Set.mem_Ioi.mp hx, Set.mem_Ioi.mp hy]

/-- Piecewise affine convex function `x ↦ -x + 2` for `x ≤ 1` and `x ↦ 2 * x - 1` for `1 < x`
used to illustrate supporting-line duality at a corner vertex. -/
def piecewiseSupportEx (x : ℝ) : ℝ := if x ≤ 1 then -x + 2 else 2 * x - 1

theorem piecewiseSupportEx_def (x : ℝ) :
    piecewiseSupportEx x = if x ≤ 1 then -x + 2 else 2 * x - 1 := by rfl

@[simp, grind =]
theorem piecewiseSupportEx_of_le {x : ℝ} (hx : x ≤ 1) : piecewiseSupportEx x = -x + 2 := by
  rw [piecewiseSupportEx_def]; simp [hx]

@[simp, grind =]
theorem piecewiseSupportEx_of_gt {x : ℝ} (hx : 1 < x) : piecewiseSupportEx x = 2 * x - 1 := by
  rw [piecewiseSupportEx_def]; simp [not_le.mpr hx]

/-- Representation of `piecewiseSupportEx` as the pointwise maximum of its two affine branches. -/
theorem piecewiseSupportEx_eq_max (x : ℝ) :
    piecewiseSupportEx x = max (-x + 2) (2 * x - 1) := by
  by_cases hx : x ≤ 1
  · rw [piecewiseSupportEx_of_le hx, max_eq_left (by linarith)]
  · rw [piecewiseSupportEx_of_gt (not_le.mp hx), max_eq_right (by linarith)]

/-- Global convexity of `piecewiseSupportEx` on `ℝ`. -/
theorem convexOn_piecewiseSupportEx : ConvexOn ℝ Set.univ piecewiseSupportEx := by
  have h1 : ConvexOn ℝ Set.univ (fun x : ℝ ↦ -x + 2) :=
    ⟨convex_univ, fun x _ y _ a b _ _ hab ↦ by simp only [smul_eq_mul]; nlinarith⟩
  have h2 : ConvexOn ℝ Set.univ (fun x : ℝ ↦ 2 * x - 1) :=
    ⟨convex_univ, fun x _ y _ a b _ _ hab ↦ by simp only [smul_eq_mul]; nlinarith⟩
  have hsup := h1.sup h2
  refine ⟨convex_univ, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hle := hsup.2 hx hy ha hb hab
  simpa only [Pi.sup_apply, ← piecewiseSupportEx_eq_max] using hle

/-- Supporting-line Legendre–Fenchel transform of `piecewiseSupportEx`: on `[-1, 2]`, the dual
function is `m ↦ m - 1`. -/
theorem isConvexLegendreOn_piecewiseSupportEx :
    IsConvexLegendreOn piecewiseSupportEx (fun m : ℝ ↦ m - 1) Set.univ (Set.Icc (-1) 2) := by
  refine ⟨Set.univ_nonempty, fun m hm ↦ ⟨?_, ?_⟩⟩
  · rintro _ ⟨x, -, rfl⟩
    dsimp only
    by_cases hx : x ≤ 1
    · rw [piecewiseSupportEx_of_le hx]; nlinarith [hm.1]
    · rw [piecewiseSupportEx_of_gt (not_le.mp hx)]; nlinarith [hm.2]
  · intro b hb
    refine le_trans ?_ (hb ⟨1, Set.mem_univ 1, rfl⟩)
    dsimp only; rw [piecewiseSupportEx_of_le le_rfl]; linarith

/-- Evaluation of the definite integral `∫ t in 0..m, -arcsin t` for `m ∈ (-1, 1)`. -/
theorem integral_neg_arcsin {m : ℝ} (hm : m ∈ Set.Ioo (-1) 1) :
    (∫ t in (0 : ℝ)..m, -Real.arcsin t) = -m * Real.arcsin m - √(1 - m ^ 2) + 1 := by
  have huIcc : Set.uIcc (0 : ℝ) m ⊆ Set.Ioo (-1) 1 :=
    (convex_Ioo (-1) 1).ordConnected.uIcc_subset ⟨by norm_num, by norm_num⟩ hm
  set F : ℝ → ℝ := fun t ↦ -t * Real.arcsin t - Real.cos (Real.arcsin t)
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) m, HasDerivAt F (-Real.arcsin t) t := by
    intro t ht
    have htIoo := huIcc ht
    have hd_asin := Real.hasDerivAt_arcsin htIoo.1.ne' htIoo.2.ne
    have hd1 : HasDerivAt (fun s : ℝ ↦ -s * Real.arcsin s)
        (-1 * Real.arcsin t + -t * (1 / √(1 - t ^ 2))) t :=
      (hasDerivAt_id t).neg.mul hd_asin
    have hd2 := hd_asin.cos
    refine (hd1.sub hd2).congr_deriv ?_
    rw [Real.sin_arcsin htIoo.1.le htIoo.2.le]; ring
  have hint : IntervalIntegrable (fun t : ℝ ↦ -Real.arcsin t) MeasureTheory.volume 0 m :=
    Real.continuous_arcsin.neg.continuousOn.intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [hftc]; simp only [F, Real.arcsin_zero, Real.cos_arcsin]
  norm_num

/-- Classical Legendre-transformation pair for `cos` on `(-π / 2, π / 2)` and
`m ↦ -m * arcsin m - √(1 - m ^ 2)` on `(-1, 1)`. -/
theorem isLegendrePairOn_cos_Ioo :
    IsLegendrePairOn Real.cos (fun m : ℝ ↦ -m * Real.arcsin m - √(1 - m ^ 2))
      (Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) (Set.Ioo (-1) 1) := by
  refine IsLegendrePairOn.of_hasDerivAt_inv_dual
    (f' := fun x : ℝ ↦ -Real.sin x) (xInv := fun m : ℝ ↦ -Real.arcsin m)
    (fun x _ ↦ Real.hasDerivAt_cos x) (fun x hx ↦ ?_) (fun m hm ↦ ?_)
    (fun x hx ↦ by rw [Real.arcsin_neg, neg_neg, Real.arcsin_sin hx.1.le hx.2.le])
    (fun m hm ↦ by rw [Real.sin_neg, neg_neg, Real.sin_arcsin hm.1.le hm.2.le])
    (fun m _ ↦ by rw [Real.cos_neg, Real.cos_arcsin]; ring)
  · have hlt1 : Real.sin x < 1 := by
      rw [← Real.sin_pi_div_two]
      exact Real.strictMonoOn_sin
        ⟨by linarith [hx.1, Real.pi_pos], hx.2.le⟩ ⟨by linarith [Real.pi_pos], le_rfl⟩ hx.2
    have hgt1 : -1 < Real.sin x := by
      have hsin_neg : Real.sin (-(Real.pi / 2)) = -1 := by rw [Real.sin_neg, Real.sin_pi_div_two]
      rw [← hsin_neg]
      exact Real.strictMonoOn_sin
        ⟨le_rfl, by linarith [Real.pi_pos]⟩ ⟨hx.1.le, by linarith [hx.2, Real.pi_pos]⟩ hx.1
    exact ⟨by linarith, by linarith⟩
  · exact ⟨by linarith [Real.arcsin_lt_pi_div_two.mpr hm.2],
      by linarith [Real.neg_pi_div_two_lt_arcsin.mpr hm.1]⟩

/-- Variational concave Legendre–Fenchel pair for `cos` on `(-π / 2, π / 2)` and
`m ↦ -m * arcsin m - √(1 - m ^ 2)` on `(-1, 1)`. -/
theorem isConcaveLegendreOn_cos_Ioo :
    IsConcaveLegendreOn Real.cos (fun m : ℝ ↦ -m * Real.arcsin m - √(1 - m ^ 2))
      (Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) (Set.Ioo (-1) 1) :=
  isLegendrePairOn_cos_Ioo.isConcaveLegendreOn
    ⟨0, by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    (strictConcaveOn_cos_Icc.subset Set.Ioo_subset_Icc_self (convex_Ioo _ _)).concaveOn

/-- Classical Legendre-transformation pair for `exp` on `ℝ` and `m ↦ m * log m - m` on `(0, ∞)`. -/
theorem isLegendrePairOn_exp :
    IsLegendrePairOn Real.exp (fun m : ℝ ↦ m * Real.log m - m) Set.univ (Set.Ioi 0) :=
  IsLegendrePairOn.of_hasDerivAt_inv_dual (f' := Real.exp) (xInv := Real.log)
    (fun x _ ↦ Real.hasDerivAt_exp x) (fun x _ ↦ Real.exp_pos x) (fun _ _ ↦ Set.mem_univ _)
    (fun x _ ↦ Real.log_exp x) (fun _ hm ↦ Real.exp_log hm) (fun _ hm ↦ by rw [Real.exp_log hm])

/-- Variational convex Legendre–Fenchel pair for `exp` on `ℝ` and `m ↦ m * log m - m` on
`(0, ∞)`. -/
theorem isConvexLegendreOn_exp :
    IsConvexLegendreOn Real.exp (fun m : ℝ ↦ m * Real.log m - m) Set.univ (Set.Ioi 0) :=
  isLegendrePairOn_exp.isConvexLegendreOn Set.univ_nonempty convexOn_exp

end Papers.arxiv_2208_05043.LegendreTransform

end

end
