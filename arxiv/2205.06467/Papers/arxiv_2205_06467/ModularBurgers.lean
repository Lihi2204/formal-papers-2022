module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry E. Pelinovsky, Bjorn de Rijk,
   "Extinction of multiple shocks in the modular Burgers equation", arXiv:2205.06467 (2022-06-16),
   https://arxiv.org/abs/2205.06467, DOI: https://doi.org/10.1007/s11071-022-07873-x. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# Modular Burgers' PDE, Regional Linear Reductions, and Spatial Odd Reflection

This module defines the pointwise residual of the one-dimensional modular Burgers' equation
$\partial_t u = \partial_x |u| + \partial_{xx} u$, establishes its regional linear
advection-diffusion reductions where $u(t, \cdot) > 0$ or $u(t, \cdot) < 0$, and proves
invariance under spatial odd reflection $(t, x) \mapsto -u(t, -x)$.

## Main declarations

* `Papers.arxiv_2205_06467.modularBurgersResidual`,
  `Papers.arxiv_2205_06467.deriv_abs_of_eventually_pos`,
  `Papers.arxiv_2205_06467.deriv_abs_of_eventually_neg`,
  `Papers.arxiv_2205_06467.modularBurgersResidual_eq_zero_iff`,
  `Papers.arxiv_2205_06467.modularBurgersResidual_eq_zero_iff_of_eventually_pos`,
  `Papers.arxiv_2205_06467.modularBurgersResidual_eq_zero_iff_of_eventually_neg`: pointwise
  residual of the modular Burgers' equation and its linear advection-diffusion reductions on
  positive and negative sign regimes.
* `Papers.arxiv_2205_06467.spatialOddReflect`,
  `Papers.arxiv_2205_06467.modularBurgersResidual_spatialOddReflect`,
  `Papers.arxiv_2205_06467.modularBurgersResidual_neg_of_odd`,
  `Papers.arxiv_2205_06467.odd_modularBurgersResidual_of_odd`: spatial odd reflection
  $(t, x) \mapsto -u(t, -x)$ and odd-symmetry preservation of the modular Burgers' operator.

## Source correspondence

- Paper: Dmitry E. Pelinovsky and Björn de Rijk, *Extinction of multiple shocks in the modular
  Burgers' equation* (`MBevaporation7.tex`, `arXiv:2205.06467`, updated 2022-06-16).
- `\label{Burgers}` (Section 1): `modularBurgersResidual`, `deriv_abs_of_eventually_pos`,
  `deriv_abs_of_eventually_neg`, `modularBurgersResidual_eq_zero_iff`,
  `modularBurgersResidual_eq_zero_iff_of_eventually_pos`,
  `modularBurgersResidual_eq_zero_iff_of_eventually_neg`.
- `\label{sec-new}` (Section 3, odd-function invariance in time evolution): `spatialOddReflect`,
  `modularBurgersResidual_spatialOddReflect`, `modularBurgersResidual_neg_of_odd`,
  `modularBurgersResidual_neg_eq_zero_iff_of_odd`.

## Formalization notes

See `Papers/arxiv_2205_06467/README.md` (`## Formalization Notes`) for the sign discrepancy in
the displayed PDE for $z(t, x) = 1 - u(t, x)$ in Subsection 3.1 (`MBevaporation7.tex`, line 235)
of `arXiv:2205.06467` (updated 2022-06-16).
-/

public section

noncomputable section

namespace Papers.arxiv_2205_06467

open Filter Set Topology

/-! ### Modular Burgers' PDE, regional linear reductions, and spatial odd reflection -/

section ModularBurgersPDE

/-- Pointwise residual $\partial_t u(t, x) - \partial_x |u(t, x)| - \partial_{xx} u(t, x)$
of the one-dimensional modular Burgers' equation. -/
def modularBurgersResidual (u : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  deriv (fun s ↦ u s x) t - deriv (fun y ↦ |u t y|) x - deriv (deriv (u t)) x

theorem modularBurgersResidual_def (u : ℝ → ℝ → ℝ) :
    modularBurgersResidual u = fun t x ↦
      deriv (fun s ↦ u s x) t - deriv (fun y ↦ |u t y|) x - deriv (deriv (u t)) x := by
  rfl

@[simp, grind =]
theorem modularBurgersResidual_apply (u : ℝ → ℝ → ℝ) (t x : ℝ) :
    modularBurgersResidual u t x =
      deriv (fun s ↦ u s x) t - deriv (fun y ↦ |u t y|) x - deriv (deriv (u t)) x := by
  rfl

/-- The modular Burgers' residual vanishes at $(t, x)$ if and only if
$\partial_t u(t, x) = \partial_x |u(t, x)| + \partial_{xx} u(t, x)$. -/
@[grind =]
theorem modularBurgersResidual_eq_zero_iff (u : ℝ → ℝ → ℝ) (t x : ℝ) :
    modularBurgersResidual u t x = 0 ↔
      deriv (fun s ↦ u s x) t = deriv (fun y ↦ |u t y|) x + deriv (deriv (u t)) x := by
  rw [modularBurgersResidual_apply]
  constructor <;> intro h <;> linarith

/-- Every constant space-time field has zero modular Burgers' residual everywhere. -/
theorem modularBurgersResidual_const (c t x : ℝ) :
    modularBurgersResidual (fun _ _ ↦ c) t x = 0 := by
  simp

/-- Where $u(t, \cdot)$ is strictly positive near $x$,
$\partial_x |u(t, x)| = \partial_x u(t, x)$. -/
theorem deriv_abs_of_eventually_pos {u : ℝ → ℝ → ℝ} {t x : ℝ}
    (hpos : ∀ᶠ y in 𝓝 x, 0 < u t y) :
    deriv (fun y ↦ |u t y|) x = deriv (u t) x :=
  EventuallyEq.deriv_eq (hpos.mono fun _ hy ↦ abs_of_pos hy)

/-- On a neighborhood where $u(t, \cdot) > 0$, the modular Burgers' residual reduces to the
linear advection-diffusion residual $\partial_t u - \partial_x u - \partial_{xx} u$. -/
theorem modularBurgersResidual_of_eventually_pos {u : ℝ → ℝ → ℝ} {t x : ℝ}
    (hpos : ∀ᶠ y in 𝓝 x, 0 < u t y) :
    modularBurgersResidual u t x =
      deriv (fun s ↦ u s x) t - deriv (u t) x - deriv (deriv (u t)) x := by
  rw [modularBurgersResidual_apply, deriv_abs_of_eventually_pos hpos]

/-- On a neighborhood where $u(t, \cdot) > 0$, the modular Burgers' equation at $(t, x)$ is
equivalent to $\partial_t u(t, x) = \partial_x u(t, x) + \partial_{xx} u(t, x)$. -/
theorem modularBurgersResidual_eq_zero_iff_of_eventually_pos {u : ℝ → ℝ → ℝ} {t x : ℝ}
    (hpos : ∀ᶠ y in 𝓝 x, 0 < u t y) :
    modularBurgersResidual u t x = 0 ↔
      deriv (fun s ↦ u s x) t = deriv (u t) x + deriv (deriv (u t)) x := by
  rw [modularBurgersResidual_eq_zero_iff, deriv_abs_of_eventually_pos hpos]

/-- Where $u(t, \cdot)$ is strictly negative near $x$,
$\partial_x |u(t, x)| = -\partial_x u(t, x)$. -/
theorem deriv_abs_of_eventually_neg {u : ℝ → ℝ → ℝ} {t x : ℝ}
    (hneg : ∀ᶠ y in 𝓝 x, u t y < 0) :
    deriv (fun y ↦ |u t y|) x = -deriv (u t) x :=
  (EventuallyEq.deriv_eq (hneg.mono fun _ hy ↦ abs_of_neg hy)).trans (deriv.neg (f := u t))

/-- On a neighborhood where $u(t, \cdot) < 0$, the modular Burgers' residual reduces to the
linear advection-diffusion residual $\partial_t u + \partial_x u - \partial_{xx} u$. -/
theorem modularBurgersResidual_of_eventually_neg {u : ℝ → ℝ → ℝ} {t x : ℝ}
    (hneg : ∀ᶠ y in 𝓝 x, u t y < 0) :
    modularBurgersResidual u t x =
      deriv (fun s ↦ u s x) t + deriv (u t) x - deriv (deriv (u t)) x := by
  rw [modularBurgersResidual_apply, deriv_abs_of_eventually_neg hneg]
  ring

/-- On a neighborhood where $u(t, \cdot) < 0$, the modular Burgers' equation at $(t, x)$ is
equivalent to $\partial_t u(t, x) = -\partial_x u(t, x) + \partial_{xx} u(t, x)$. -/
theorem modularBurgersResidual_eq_zero_iff_of_eventually_neg {u : ℝ → ℝ → ℝ} {t x : ℝ}
    (hneg : ∀ᶠ y in 𝓝 x, u t y < 0) :
    modularBurgersResidual u t x = 0 ↔
      deriv (fun s ↦ u s x) t = -deriv (u t) x + deriv (deriv (u t)) x := by
  rw [modularBurgersResidual_eq_zero_iff, deriv_abs_of_eventually_neg hneg]

/-- Spatial odd reflection $(t, x) \mapsto -u(t, -x)$ of a space-time function $u$. -/
def spatialOddReflect (u : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  -u t (-x)

theorem spatialOddReflect_def (u : ℝ → ℝ → ℝ) :
    spatialOddReflect u = fun t x ↦ -u t (-x) := by
  rfl

@[simp, grind =]
theorem spatialOddReflect_apply (u : ℝ → ℝ → ℝ) (t x : ℝ) :
    spatialOddReflect u t x = -u t (-x) := by
  rfl

/-- Spatial odd reflection is an involution on space-time functions. -/
theorem spatialOddReflect_involutive : Function.Involutive spatialOddReflect := by
  intro u
  ext t x
  simp

@[simp]
theorem spatialOddReflect_spatialOddReflect (u : ℝ → ℝ → ℝ) :
    spatialOddReflect (spatialOddReflect u) = u :=
  spatialOddReflect_involutive u

/-- At time $t$, `spatialOddReflect u t` coincides with `u t` if and only if `u t` is odd. -/
@[simp]
theorem spatialOddReflect_eq_self_iff_odd (u : ℝ → ℝ → ℝ) (t : ℝ) :
    spatialOddReflect u t = u t ↔ Function.Odd (u t) := by
  constructor
  · intro h x
    have hx := congr_fun h (-x)
    simp only [spatialOddReflect_apply, neg_neg] at hx
    linarith
  · intro h
    ext x
    rw [spatialOddReflect_apply, h x, neg_neg]

/-- `spatialOddReflect u = u` if and only if every time slice `u t` is spatially odd. -/
theorem spatialOddReflect_eq_self_iff (u : ℝ → ℝ → ℝ) :
    spatialOddReflect u = u ↔ ∀ t, Function.Odd (u t) := by
  rw [funext_iff]
  simp_rw [spatialOddReflect_eq_self_iff_odd]

private lemma deriv_neg_comp_neg (f : ℝ → ℝ) (x : ℝ) :
    deriv (fun y ↦ -f (-y)) x = deriv f (-x) := by
  have h1 : (fun y ↦ -f (-y)) = -(fun y ↦ f (-y)) := rfl
  rw [h1, deriv.neg, deriv_comp_neg (f := f) (x := x), neg_neg]

/-- The modular Burgers' residual anti-commutes with spatial odd reflection:
`modularBurgersResidual (spatialOddReflect u) t x = -modularBurgersResidual u t (-x)`. -/
theorem modularBurgersResidual_spatialOddReflect (u : ℝ → ℝ → ℝ) (t x : ℝ) :
    modularBurgersResidual (spatialOddReflect u) t x = -modularBurgersResidual u t (-x) := by
  have ht : deriv (fun s ↦ spatialOddReflect u s x) t = -deriv (fun s ↦ u s (-x)) t := by
    have h1 : (fun s ↦ spatialOddReflect u s x) = -(fun s ↦ u s (-x)) := rfl
    rw [h1, deriv.neg]
  have habs : deriv (fun y ↦ |spatialOddReflect u t y|) x = -deriv (fun y ↦ |u t y|) (-x) := by
    simp_rw [spatialOddReflect_apply, abs_neg]
    exact deriv_comp_neg (f := fun y ↦ |u t y|) (x := x)
  have hderiv1 : deriv (spatialOddReflect u t) = fun z ↦ deriv (u t) (-z) := by
    ext z
    exact deriv_neg_comp_neg (u t) z
  have hxx : deriv (deriv (spatialOddReflect u t)) x = -deriv (deriv (u t)) (-x) := by
    rw [hderiv1]
    exact deriv_comp_neg (f := deriv (u t)) (x := x)
  rw [modularBurgersResidual_apply, ht, habs, hxx, modularBurgersResidual_apply]
  ring

/-- `spatialOddReflect u` satisfies the modular Burgers' equation at $(t, x)$ if and only if
$u$ satisfies the modular Burgers' equation at $(t, -x)$. -/
theorem modularBurgersResidual_spatialOddReflect_eq_zero_iff (u : ℝ → ℝ → ℝ) (t x : ℝ) :
    modularBurgersResidual (spatialOddReflect u) t x = 0 ↔
      modularBurgersResidual u t (-x) = 0 := by
  rw [modularBurgersResidual_spatialOddReflect, neg_eq_zero]

/-- If every time slice of $u$ is spatially odd, then the modular Burgers' residual of $u$ is
spatially odd at every time $t$. -/
theorem modularBurgersResidual_neg_of_odd {u : ℝ → ℝ → ℝ}
    (hodd : ∀ s, Function.Odd (u s)) (t x : ℝ) :
    modularBurgersResidual u t (-x) = -modularBurgersResidual u t x := by
  have hrefl : spatialOddReflect u = u := (spatialOddReflect_eq_self_iff u).mpr hodd
  have h := modularBurgersResidual_spatialOddReflect u t (-x)
  rw [hrefl, neg_neg] at h
  linarith

/-- If every time slice of $u$ is spatially odd, then `modularBurgersResidual u t` is an odd
function of $x$. -/
theorem odd_modularBurgersResidual_of_odd {u : ℝ → ℝ → ℝ}
    (hodd : ∀ s, Function.Odd (u s)) (t : ℝ) :
    Function.Odd (modularBurgersResidual u t) :=
  fun x ↦ modularBurgersResidual_neg_of_odd hodd t x

/-- For spatially odd $u$, the modular Burgers' residual vanishes at $(t, -x)$ if and only if it
vanishes at $(t, x)$. -/
theorem modularBurgersResidual_neg_eq_zero_iff_of_odd {u : ℝ → ℝ → ℝ}
    (hodd : ∀ s, Function.Odd (u s)) (t x : ℝ) :
    modularBurgersResidual u t (-x) = 0 ↔ modularBurgersResidual u t x = 0 := by
  rw [modularBurgersResidual_neg_of_odd hodd, neg_eq_zero]

end ModularBurgersPDE

end Papers.arxiv_2205_06467
