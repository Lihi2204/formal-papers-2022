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

public import PaperLib.Analysis.SpecialFunctions.Arcoth
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Papers.arxiv_2208_05043.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.SpecialFunctions.Artanh
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Hyperbolic and Inverse Hyperbolic Legendre-Transformation Pairs

This module formalizes the hyperbolic and inverse hyperbolic entries (`III.16`–`III.27`) of Table 1,
Part III (*Exponential and Logarithmic Functions*) in Quinn T. Kolt, Steven J. Kilner, and David L.
Farnsworth, *"A table of Legendre-transformation pairs with methodologies for construction,
authentication, and approximation of pairs"* (`arXiv:2208.05043v1`).

Each smooth branch is established as a classical differentiable Legendre-transformation pair
`LegendreTransform.IsLegendrePairOn`, accompanied by the variational supporting-line supremum or
infimum relation (`LegendreTransform.IsConvexLegendreOn` or `LegendreTransform.IsConcaveLegendreOn`)
on globally convex or single-branch concave domains. Where Table 1 prints a typographical slip in
the dual formula or slope domain (`III.19`, `III.20`, `III.21`), this module provides both an
explicit domain-respecting refutation of the printed statement and the sharp repaired theorem.

## Main declarations

* `LegendreTransform.isLegendrePairOn_sinh_Iio`, `LegendreTransform.isLegendrePairOn_sinh_Ioi` —
  ray Legendre pairs for `Real.sinh`.
* `LegendreTransform.isLegendrePairOn_cosh`, `LegendreTransform.isLegendrePairOn_cosh_Iio`,
  `LegendreTransform.isLegendrePairOn_cosh_Ioi`, `LegendreTransform.isConvexLegendreOn_cosh` —
  global and ray-restricted Legendre pairs for `Real.cosh`.
* `LegendreTransform.isLegendrePairOn_tanh_Iio`, `LegendreTransform.isLegendrePairOn_tanh_Ioi` —
  ray Legendre pairs for `Real.tanh`.
* `LegendreTransform.deriv_sinh_sq_zero_and_intercept`,
  `LegendreTransform.not_isLegendrePairOn_sinh_sq_printed`,
  `LegendreTransform.isLegendrePairOn_sinh_sq`, `LegendreTransform.isConvexLegendreOn_sinh_sq` —
  origin counterexample to the printed `-1` constant for `x ↦ sinh x ^ 2` and repaired `+1` pair.
* `LegendreTransform.cosh_sq_printed_counterexample`,
  `LegendreTransform.not_isLegendrePairOn_cosh_sq_printed`,
  `LegendreTransform.isLegendrePairOn_cosh_sq`, `LegendreTransform.isConvexLegendreOn_cosh_sq` —
  interior counterexample at `x₀ = arsinh (1 / 4) / 2` (`m₀ = 1 / 4 ∈ (0, 1)`) for `x ↦ cosh x ^ 2`
  and repaired global pair.
* `LegendreTransform.one_lt_deriv_log_sinh`,
  `LegendreTransform.not_isLegendrePairOn_log_sinh_Iio_one`,
  `LegendreTransform.not_bddAbove_and_not_bddBelow_log_sinh_of_lt_one`,
  `LegendreTransform.isLegendrePairOn_log_sinh`, `LegendreTransform.isConcaveLegendreOn_log_sinh` —
  slope-range and variational unboundedness disproofs on `m < 1` for `x ↦ log (sinh x)` and
  repaired concave pair on `(0, ∞)` and `(1, ∞)`.
* `LegendreTransform.isLegendrePairOn_log_cosh`, `LegendreTransform.isLegendrePairOn_log_cosh_Iio`,
  `LegendreTransform.isLegendrePairOn_log_cosh_Ioi`,
  `LegendreTransform.isConvexLegendreOn_log_cosh` — global and ray Legendre pairs for
  `x ↦ log (cosh x)`.
* `LegendreTransform.isLegendrePairOn_log_tanh`, `LegendreTransform.isConcaveLegendreOn_log_tanh` —
  positive-ray Legendre pair for `x ↦ log (tanh x)`.
* `LegendreTransform.arsinh_eq_log`, `LegendreTransform.isLegendrePairOn_arsinh_Iio`,
  `LegendreTransform.isLegendrePairOn_arsinh_Ioi` — logarithmic identity and ray Legendre pairs for
  `Real.arsinh`.
* `LegendreTransform.arcosh_eq_log`, `LegendreTransform.isLegendrePairOn_arcosh`,
  `LegendreTransform.isConcaveLegendreOn_arcosh` — logarithmic identity on `[1, ∞)` and Legendre
  pair on `(1, ∞)` for `Real.arcosh`.
* `LegendreTransform.artanh_eq_half_log_Ioo`, `LegendreTransform.isLegendrePairOn_artanh_Ioo_neg`,
  `LegendreTransform.isLegendrePairOn_artanh_Ioo_pos` — logarithmic identity on `(-1, 1)` and
  half-interval Legendre pairs for `Real.artanh`.
* `LegendreTransform.arcoth_eq_half_log`, `LegendreTransform.isLegendrePairOn_arcoth_Iio`,
  `LegendreTransform.isLegendrePairOn_arcoth_Ioi` — logarithmic identity and exterior-ray Legendre
  pairs for `Real.arcoth`.

## Source correspondence

* Table 1, Part III, `III.16`–`III.18` (`\sinh x`, `\cosh x`, `\tanh x`):
  `LegendreTransform.isLegendrePairOn_sinh_Iio`, `LegendreTransform.isLegendrePairOn_sinh_Ioi`,
  `LegendreTransform.isLegendrePairOn_cosh`, `LegendreTransform.isLegendrePairOn_cosh_Iio`,
  `LegendreTransform.isLegendrePairOn_cosh_Ioi`, `LegendreTransform.isConvexLegendreOn_cosh`,
  `LegendreTransform.isLegendrePairOn_tanh_Iio`, `LegendreTransform.isLegendrePairOn_tanh_Ioi`.
* Table 1, Part III, `III.19`–`III.20` (`\sinh^2 x`, `\cosh^2 x`):
  `LegendreTransform.deriv_sinh_sq_zero_and_intercept`,
  `LegendreTransform.not_isLegendrePairOn_sinh_sq_printed`,
  `LegendreTransform.isLegendrePairOn_sinh_sq`, `LegendreTransform.isConvexLegendreOn_sinh_sq`,
  `LegendreTransform.cosh_sq_printed_counterexample`,
  `LegendreTransform.not_isLegendrePairOn_cosh_sq_printed`,
  `LegendreTransform.isLegendrePairOn_cosh_sq`, `LegendreTransform.isConvexLegendreOn_cosh_sq`.
* Table 1, Part III, `III.21`–`III.23` (`\ln \sinh x`, `\ln \cosh x`, `\ln \tanh x`):
  `LegendreTransform.one_lt_deriv_log_sinh`,
  `LegendreTransform.not_isLegendrePairOn_log_sinh_Iio_one`,
  `LegendreTransform.not_bddAbove_and_not_bddBelow_log_sinh_of_lt_one`,
  `LegendreTransform.isLegendrePairOn_log_sinh`, `LegendreTransform.isConcaveLegendreOn_log_sinh`,
  `LegendreTransform.isLegendrePairOn_log_cosh`, `LegendreTransform.isLegendrePairOn_log_cosh_Iio`,
  `LegendreTransform.isLegendrePairOn_log_cosh_Ioi`,
  `LegendreTransform.isConvexLegendreOn_log_cosh`,
  `LegendreTransform.isLegendrePairOn_log_tanh`, `LegendreTransform.isConcaveLegendreOn_log_tanh`.
* Table 1, Part III, `III.24`–`III.27` (`\sinh^{-1} x`, `\cosh^{-1} x`, `\tanh^{-1} x`,
  `\coth^{-1} x`): `LegendreTransform.arsinh_eq_log`,
  `LegendreTransform.isLegendrePairOn_arsinh_Iio`, `LegendreTransform.isLegendrePairOn_arsinh_Ioi`,
  `LegendreTransform.arcosh_eq_log`, `LegendreTransform.isLegendrePairOn_arcosh`,
  `LegendreTransform.isConcaveLegendreOn_arcosh`, `LegendreTransform.artanh_eq_half_log_Ioo`,
  `LegendreTransform.isLegendrePairOn_artanh_Ioo_neg`,
  `LegendreTransform.isLegendrePairOn_artanh_Ioo_pos`, `LegendreTransform.arcoth_eq_half_log`,
  `LegendreTransform.isLegendrePairOn_arcoth_Iio`, `LegendreTransform.isLegendrePairOn_arcoth_Ioi`.

## Formalization Notes

Formalization notes on statement discrepancies in Table 1, Part III of `arXiv:2208.05043v1`:
* Entry `III.19` (`f(x) = \sinh^2 x`): Table 1 prints the dual function
  `\frac{1}{2}(m \ln(m + \sqrt{m^2 + 1}) - 1 - \sqrt{m^2 + 1})`, whose constant term `-1` belongs to
  `\cosh^2 x = \sinh^2 x + 1`. At `x = 0`, `f'(0) = 0` and `0 \cdot f'(0) - f(0) = 0`, whereas the
  printed expression evaluates at `m = 0` to `-1`
  (`LegendreTransform.deriv_sinh_sq_zero_and_intercept`,
  `LegendreTransform.not_isLegendrePairOn_sinh_sq_printed`). Replacing `-1` by `+1` yields the
  global dual `(m \ln(m + \sqrt{m^2 + 1}) + 1 - \sqrt{m^2 + 1}) / 2`
  (`LegendreTransform.isLegendrePairOn_sinh_sq`).
* Entry `III.20` (`f(x) = \cosh^2 x`): Table 1 prints
  `-(\sqrt{1 - m^2} + \ln m - \ln(1 + \sqrt{1 - m^2}))`. At `x_0 = \mathrm{arsinh}(1 / 4) / 2 > 0`,
  the slope `m_0 = f'(x_0) = \sinh(2 x_0) = 1 / 4` lies strictly in `(0, 1)` so all radicals and
  logarithms in the printed formula have strictly positive arguments, yet `x_0 m_0 - \cosh^2 x_0`
  is negative while the printed expression is strictly positive
  (`LegendreTransform.cosh_sq_printed_counterexample`,
  `LegendreTransform.not_isLegendrePairOn_cosh_sq_printed`). Because `\cosh^2 x = \sinh^2 x + 1`,
  the global dual is `(m \ln(m + \sqrt{m^2 + 1}) - 1 - \sqrt{m^2 + 1}) / 2`
  (`LegendreTransform.isLegendrePairOn_cosh_sq`).
* Entry `III.21` (`f(x) = \ln \sinh x` on `0 < x`): Table 1 repeats the `\ln \cosh x` dual formula
  `\frac{m}{2}\ln\frac{1 + m}{1 - m} + \frac{1}{2}\ln(1 - m^2)` with domain note `0 < x, m < 1`.
  For every `x > 0`, `f'(x) = \coth x > 1`, so `f'` never takes values in `(-\infty, 1)` and for
  every `m < 1` the set `\{m x - \ln \sinh x \mid x > 0\}` is neither bounded above nor bounded
  below (`LegendreTransform.one_lt_deriv_log_sinh`,
  `LegendreTransform.not_isLegendrePairOn_log_sinh_Iio_one`,
  `LegendreTransform.not_bddAbove_and_not_bddBelow_log_sinh_of_lt_one`). On `(0, \infty)` and
  `(1, \infty)`, the concave Legendre dual is
  `\frac{m}{2}\ln\frac{m + 1}{m - 1} + \frac{1}{2}\ln(m^2 - 1)`
  (`LegendreTransform.isLegendrePairOn_log_sinh`).
-/

public section

noncomputable section

namespace Papers.arxiv_2208_05043.LegendreTransform

/-! ### Internal symmetry, restriction, and monotonicity-to-convexity helpers -/

private lemma isLegendrePairOn_restrict {f f' xInv g : ℝ → ℝ} {U V U' V' : Set ℝ}
    (hpair : IsLegendrePairOn f g U V) (hsub : U' ⊆ U) (hf : ∀ x ∈ U', HasDerivAt f (f' x) x)
    (hmaps_f' : Set.MapsTo f' U' V') (hmaps_inv : Set.MapsTo xInv V' U')
    (hleft : ∀ x ∈ U', xInv (f' x) = x) (hright : ∀ m ∈ V', f' (xInv m) = m) :
    IsLegendrePairOn f g U' V' :=
  isLegendrePairOn_iff.mpr ⟨fun _ hx ↦ hpair.differentiableAt (hsub hx),
    (Set.InvOn.bijOn ⟨hleft, hright⟩ hmaps_f' hmaps_inv).congr fun x hx ↦ ((hf x hx).deriv).symm,
    fun _ hx ↦ hpair.dual_deriv_eq (hsub hx)⟩

private lemma isLegendrePairOn_of_odd {f g g' : ℝ → ℝ} {U U' V : Set ℝ}
    (hpair : IsLegendrePairOn f g U V) (hodd : ∀ x : ℝ, f (-x) = -f x)
    (hU' : ∀ x : ℝ, x ∈ U' ↔ -x ∈ U) (hg' : ∀ m ∈ V, g' m = -g m) :
    IsLegendrePairOn f g' U' V := by
  have hderiv_even : ∀ x ∈ U', HasDerivAt f (deriv f (-x)) x := fun x hx ↦ by
    have hd := ((hpair.hasDerivAt ((hU' x).mp hx)).comp x (hasDerivAt_id x).neg).neg
    refine (hd.congr_deriv (by ring)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)
    simp [hodd t]
  have hdeq : ∀ x ∈ U', deriv f x = deriv f (-x) := fun x hx ↦ (hderiv_even x hx).deriv
  refine isLegendrePairOn_iff.mpr
    ⟨fun x hx ↦ (hderiv_even x hx).differentiableAt, ⟨?_, ?_, ?_⟩, fun x hx ↦ ?_⟩
  · intro x hx; rw [hdeq x hx]; exact hpair.bijOn_deriv.mapsTo ((hU' x).mp hx)
  · intro x hx y hy hxy; rw [hdeq x hx, hdeq y hy] at hxy
    exact neg_inj.mp (hpair.bijOn_deriv.injOn ((hU' x).mp hx) ((hU' y).mp hy) hxy)
  · intro m hm
    obtain ⟨u, hu, rfl⟩ := hpair.bijOn_deriv.surjOn hm
    refine ⟨-u, (hU' (-u)).mpr (by simpa using hu), ?_⟩
    rw [hdeq (-u) ((hU' (-u)).mpr (by simpa using hu)), neg_neg]
  · have hxU : -x ∈ U := (hU' x).mp hx
    rw [hdeq x hx, hg' _ (hpair.bijOn_deriv.mapsTo hxU), hpair.dual_deriv_eq hxU, hodd x]; ring

private lemma isConvexLegendreOn_of_monotoneOn {f f' g : ℝ → ℝ} {U V : Set ℝ}
    (hpair : IsLegendrePairOn f g U V) (hopen : IsOpen U) (hconv : Convex ℝ U)
    (hne : U.Nonempty) (hf : ∀ x ∈ U, HasDerivAt f (f' x) x) (hmono : MonotoneOn f' U) :
    IsConvexLegendreOn f g U V := by
  refine hpair.isConvexLegendreOn hne (MonotoneOn.convexOn_of_deriv hconv hpair.continuousOn ?_ ?_)
  · rw [hopen.interior_eq]; exact hpair.differentiableOn
  · rw [hopen.interior_eq]; exact hmono.congr fun x hx ↦ ((hf x hx).deriv).symm

private lemma isConcaveLegendreOn_of_antitoneOn {f f' g : ℝ → ℝ} {U V : Set ℝ}
    (hpair : IsLegendrePairOn f g U V) (hopen : IsOpen U) (hconv : Convex ℝ U)
    (hne : U.Nonempty) (hf : ∀ x ∈ U, HasDerivAt f (f' x) x) (hanti : AntitoneOn f' U) :
    IsConcaveLegendreOn f g U V := by
  refine hpair.isConcaveLegendreOn hne
    (AntitoneOn.concaveOn_of_deriv hconv hpair.continuousOn ?_ ?_)
  · rw [hopen.interior_eq]; exact hpair.differentiableOn
  · rw [hopen.interior_eq]; exact hanti.congr fun x hx ↦ ((hf x hx).deriv).symm

/-! ### Hyperbolic functions: `sinh`, `cosh`, and `tanh` -/

/-- Classical Legendre-transformation pair for `Real.sinh` on `(0, ∞)` and
`m ↦ m * log (m + √(m ^ 2 - 1)) - √(m ^ 2 - 1)` on `(1, ∞)`. -/
theorem isLegendrePairOn_sinh_Ioi :
    IsLegendrePairOn Real.sinh (fun m ↦ m * Real.log (m + √(m ^ 2 - 1)) - √(m ^ 2 - 1))
      (Set.Ioi 0) (Set.Ioi 1) := by
  refine IsLegendrePairOn.of_hasDerivAt_inv_dual (f' := Real.cosh) (xInv := Real.arcosh)
    (fun x _ ↦ Real.hasDerivAt_sinh x) (fun _ hx ↦ Real.one_lt_cosh.mpr (Set.mem_Ioi.mp hx).ne')
    (fun _ hm ↦ Real.arcosh_pos hm) (fun _ hx ↦ Real.arcosh_cosh (Set.mem_Ioi.mp hx).le)
    (fun _ hm ↦ Real.cosh_arcosh (Set.mem_Ioi.mp hm).le) fun m hm ↦ ?_
  have hm1 : 1 ≤ m := (Set.mem_Ioi.mp hm).le
  rw [Real.sinh_arcosh hm1, ← Real.log_exp (Real.arcosh m), Real.exp_arcosh hm1]

/-- Classical Legendre-transformation pair for `Real.sinh` on `(-∞, 0)` and
`m ↦ -m * log (m + √(m ^ 2 - 1)) + √(m ^ 2 - 1)` on `(1, ∞)`. -/
theorem isLegendrePairOn_sinh_Iio :
    IsLegendrePairOn Real.sinh (fun m ↦ -m * Real.log (m + √(m ^ 2 - 1)) + √(m ^ 2 - 1))
      (Set.Iio 0) (Set.Ioi 1) :=
  isLegendrePairOn_of_odd isLegendrePairOn_sinh_Ioi Real.sinh_neg (fun x ↦ by simp)
    (fun _ _ ↦ by ring)

/-- Global classical Legendre-transformation pair for `Real.cosh` and
`m ↦ m * log (m + √(m ^ 2 + 1)) - √(m ^ 2 + 1)` on `ℝ`. -/
theorem isLegendrePairOn_cosh :
    IsLegendrePairOn Real.cosh (fun m ↦ m * Real.log (m + √(m ^ 2 + 1)) - √(m ^ 2 + 1))
      Set.univ Set.univ := by
  refine IsLegendrePairOn.of_hasDerivAt_inv_dual (f' := Real.sinh) (xInv := Real.arsinh)
    (fun x _ ↦ Real.hasDerivAt_cosh x) (fun _ _ ↦ Set.mem_univ _) (fun _ _ ↦ Set.mem_univ _)
    (fun x _ ↦ Real.arsinh_sinh x) (fun m _ ↦ Real.sinh_arsinh m) fun m _ ↦ ?_
  rw [Real.cosh_arsinh, ← Real.log_exp (Real.arsinh m), Real.exp_arsinh, add_comm 1 (m ^ 2)]

/-- Classical Legendre-transformation pair for `Real.cosh` restricted to `(-∞, 0)` and
`(-∞, 0)`. -/
theorem isLegendrePairOn_cosh_Iio :
    IsLegendrePairOn Real.cosh (fun m ↦ m * Real.log (m + √(m ^ 2 + 1)) - √(m ^ 2 + 1))
      (Set.Iio 0) (Set.Iio 0) :=
  isLegendrePairOn_restrict isLegendrePairOn_cosh (Set.subset_univ _)
    (fun x _ ↦ Real.hasDerivAt_cosh x) (fun _ hx ↦ Real.sinh_neg_iff.mpr hx)
    (fun _ hm ↦ Real.arsinh_neg_iff.mpr hm) (fun x _ ↦ Real.arsinh_sinh x)
    (fun m _ ↦ Real.sinh_arsinh m)

/-- Classical Legendre-transformation pair for `Real.cosh` restricted to `(0, ∞)` and `(0, ∞)`. -/
theorem isLegendrePairOn_cosh_Ioi :
    IsLegendrePairOn Real.cosh (fun m ↦ m * Real.log (m + √(m ^ 2 + 1)) - √(m ^ 2 + 1))
      (Set.Ioi 0) (Set.Ioi 0) :=
  isLegendrePairOn_restrict isLegendrePairOn_cosh (Set.subset_univ _)
    (fun x _ ↦ Real.hasDerivAt_cosh x) (fun _ hx ↦ Real.sinh_pos_iff.mpr hx)
    (fun _ hm ↦ Real.arsinh_pos_iff.mpr hm) (fun x _ ↦ Real.arsinh_sinh x)
    (fun m _ ↦ Real.sinh_arsinh m)

/-- Global variational convex Legendre–Fenchel pair for `Real.cosh` and
`m ↦ m * log (m + √(m ^ 2 + 1)) - √(m ^ 2 + 1)` on `ℝ`. -/
theorem isConvexLegendreOn_cosh :
    IsConvexLegendreOn Real.cosh (fun m ↦ m * Real.log (m + √(m ^ 2 + 1)) - √(m ^ 2 + 1))
      Set.univ Set.univ :=
  isConvexLegendreOn_of_monotoneOn isLegendrePairOn_cosh isOpen_univ convex_univ Set.univ_nonempty
    (fun x _ ↦ Real.hasDerivAt_cosh x) (Real.sinhOrderIso.monotone.monotoneOn _)

private lemma one_lt_one_div_sqrt_of_mem_Ioo {m : ℝ} (hm : m ∈ Set.Ioo (0 : ℝ) 1) :
    1 < 1 / √m :=
  (one_lt_div (Real.sqrt_pos.mpr hm.1)).mpr (by simpa using Real.sqrt_lt_sqrt hm.1.le hm.2)

/-- Classical Legendre-transformation pair for `Real.tanh` on `(0, ∞)` and
`m ↦ m * log ((1 + √(1 - m)) / √m) - √(1 - m)` on `(0, 1)`. -/
theorem isLegendrePairOn_tanh_Ioi :
    IsLegendrePairOn Real.tanh (fun m ↦ m * Real.log ((1 + √(1 - m)) / √m) - √(1 - m))
      (Set.Ioi 0) (Set.Ioo 0 1) := by
  refine IsLegendrePairOn.of_hasDerivAt_inv_dual
    (f' := fun x ↦ 1 / Real.cosh x ^ 2) (xInv := fun m ↦ Real.arcosh (1 / √m))
    (fun x _ ↦ Real.hasDerivAt_tanh x)
    (fun x hx ↦ ?_) (fun _ hm ↦ Real.arcosh_pos (one_lt_one_div_sqrt_of_mem_Ioo hm))
    (fun x hx ↦ ?_) (fun m hm ↦ ?_) (fun m hm ↦ ?_)
  · have hc : 1 < Real.cosh x := Real.one_lt_cosh.mpr (Set.mem_Ioi.mp hx).ne'
    exact ⟨by positivity, (div_lt_one (by positivity)).mpr (by nlinarith)⟩
  · have hsqrt : 1 / √(1 / Real.cosh x ^ 2) = Real.cosh x := by
      rw [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq (Real.cosh_pos x).le,
        one_div_one_div]
    rw [hsqrt, Real.arcosh_cosh (Set.mem_Ioi.mp hx).le]
  · rw [Real.cosh_arcosh (one_lt_one_div_sqrt_of_mem_Ioo hm).le, div_pow, one_pow,
      Real.sq_sqrt hm.1.le, one_div_one_div]
  · have hge : 1 ≤ 1 / √m := (one_lt_one_div_sqrt_of_mem_Ioo hm).le
    have hsm_pos : 0 < √m := Real.sqrt_pos.mpr hm.1
    have hrad : √((1 / √m) ^ 2 - 1) = √(1 - m) / √m := by
      have hsub : (1 / √m) ^ 2 - 1 = (1 - m) / m := by
        rw [div_pow, one_pow, Real.sq_sqrt hm.1.le]; field_simp [hm.1.ne']
      rw [hsub, Real.sqrt_div (by linarith [hm.2])]
    have hlog : Real.arcosh (1 / √m) = Real.log ((1 + √(1 - m)) / √m) := by
      rw [← Real.log_exp (Real.arcosh (1 / √m)), Real.exp_arcosh hge, hrad, add_div]
    have htanh : Real.tanh (Real.arcosh (1 / √m)) = √(1 - m) := by
      rw [Real.tanh_arcosh hge, hrad]; field_simp [hsm_pos.ne']
    rw [htanh, hlog]

/-- Classical Legendre-transformation pair for `Real.tanh` on `(-∞, 0)` and
`m ↦ -m * log ((1 + √(1 - m)) / √m) + √(1 - m)` on `(0, 1)`. -/
theorem isLegendrePairOn_tanh_Iio :
    IsLegendrePairOn Real.tanh (fun m ↦ -m * Real.log ((1 + √(1 - m)) / √m) + √(1 - m))
      (Set.Iio 0) (Set.Ioo 0 1) :=
  isLegendrePairOn_of_odd isLegendrePairOn_tanh_Ioi Real.tanh_neg (fun x ↦ by simp)
    (fun _ _ ↦ by ring)

/-! ### Squared hyperbolic functions: `sinh ^ 2` and `cosh ^ 2` (errata and repairs) -/

private lemma hasDerivAt_sinh_sq (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.sinh t ^ 2) (Real.sinh (2 * x)) x :=
  ((Real.hasDerivAt_sinh x).pow 2).congr_deriv (by rw [Real.sinh_two_mul]; ring)

private lemma hasDerivAt_cosh_sq (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.cosh t ^ 2) (Real.sinh (2 * x)) x :=
  ((Real.hasDerivAt_cosh x).pow 2).congr_deriv (by rw [Real.sinh_two_mul]; ring)

/-- At `x = 0`, `t ↦ sinh t ^ 2` has derivative `0` and Legendre intercept `0`, whereas the
formula `(m * log (m + √(m ^ 2 + 1)) - 1 - √(m ^ 2 + 1)) / 2` evaluates at `m = 0` to `-1`. -/
theorem deriv_sinh_sq_zero_and_intercept :
    deriv (fun t : ℝ ↦ Real.sinh t ^ 2) 0 = 0 ∧
      legendreIntercept (fun t : ℝ ↦ Real.sinh t ^ 2) 0 = 0 ∧
      ((0 : ℝ) * Real.log (0 + √((0 : ℝ) ^ 2 + 1)) - 1 - √((0 : ℝ) ^ 2 + 1)) / 2 = -1 := by
  have hd : deriv (fun t : ℝ ↦ Real.sinh t ^ 2) 0 = 0 := by
    rw [(hasDerivAt_sinh_sq 0).deriv, mul_zero, Real.sinh_zero]
  exact ⟨hd, by rw [legendreIntercept_def, hd, Real.sinh_zero]; norm_num, by norm_num⟩

/-- Disproof of the `-1` constant in the printed dual formula for `x ↦ sinh x ^ 2`:
`m ↦ (m * log (m + √(m ^ 2 + 1)) - 1 - √(m ^ 2 + 1)) / 2` does not form a Legendre pair with
`x ↦ sinh x ^ 2` on `(ℝ, ℝ)`. -/
theorem not_isLegendrePairOn_sinh_sq_printed :
    ¬ IsLegendrePairOn (fun x ↦ Real.sinh x ^ 2)
      (fun m ↦ (m * Real.log (m + √(m ^ 2 + 1)) - 1 - √(m ^ 2 + 1)) / 2) Set.univ Set.univ := by
  intro h
  obtain ⟨hd, hint, hval⟩ := deriv_sinh_sq_zero_and_intercept
  have heq := h.dual_deriv_eq (Set.mem_univ (0 : ℝ))
  rw [← legendreIntercept_def, hint, hd, hval] at heq; norm_num at heq

/-- Repaired global classical Legendre-transformation pair for `x ↦ sinh x ^ 2` and
`m ↦ (m * log (m + √(m ^ 2 + 1)) + 1 - √(m ^ 2 + 1)) / 2` on `ℝ`. -/
theorem isLegendrePairOn_sinh_sq :
    IsLegendrePairOn (fun x ↦ Real.sinh x ^ 2)
      (fun m ↦ (m * Real.log (m + √(m ^ 2 + 1)) + 1 - √(m ^ 2 + 1)) / 2) Set.univ Set.univ := by
  refine IsLegendrePairOn.of_hasDerivAt_inv_dual
    (f' := fun x ↦ Real.sinh (2 * x)) (xInv := fun m ↦ Real.arsinh m / 2)
    (fun x _ ↦ hasDerivAt_sinh_sq x) (fun _ _ ↦ Set.mem_univ _) (fun _ _ ↦ Set.mem_univ _)
    (fun x _ ↦ by rw [Real.arsinh_sinh]; ring)
    (fun m _ ↦ by rw [show 2 * (Real.arsinh m / 2) = Real.arsinh m by ring, Real.sinh_arsinh])
    fun m _ ↦ ?_
  have hsq : Real.sinh (Real.arsinh m / 2) ^ 2 = (√(m ^ 2 + 1) - 1) / 2 := by
    have hc2 := Real.cosh_two_mul (Real.arsinh m / 2)
    have hcs := Real.cosh_sq (Real.arsinh m / 2)
    rw [show 2 * (Real.arsinh m / 2) = Real.arsinh m by ring, Real.cosh_arsinh,
      add_comm 1 (m ^ 2)] at hc2
    linarith
  rw [hsq, ← Real.log_exp (Real.arsinh m), Real.exp_arsinh, add_comm 1 (m ^ 2)]; ring

/-- Repaired global variational convex Legendre–Fenchel pair for `x ↦ sinh x ^ 2` on `ℝ`. -/
theorem isConvexLegendreOn_sinh_sq :
    IsConvexLegendreOn (fun x ↦ Real.sinh x ^ 2)
      (fun m ↦ (m * Real.log (m + √(m ^ 2 + 1)) + 1 - √(m ^ 2 + 1)) / 2) Set.univ Set.univ :=
  isConvexLegendreOn_of_monotoneOn isLegendrePairOn_sinh_sq isOpen_univ convex_univ
    Set.univ_nonempty (fun x _ ↦ hasDerivAt_sinh_sq x)
    (fun _ _ _ _ hxy ↦ Real.sinh_le_sinh.mpr (by linarith))

/-- Interior counterexample at `x₀ = arsinh (1 / 4) / 2` to the printed formula
`m ↦ -(√(1 - m ^ 2) + log m - log (1 + √(1 - m ^ 2)))` for `x ↦ cosh x ^ 2`: the slope
`m₀ = 1 / 4` lies strictly in `(0, 1)` with `0 < 1 - m₀ ^ 2`, yet the Legendre intercept is
strictly negative while the printed expression is strictly positive. -/
theorem cosh_sq_printed_counterexample :
    let x₀ := Real.arsinh (1 / 4) / 2
    let m₀ := deriv (fun t : ℝ ↦ Real.cosh t ^ 2) x₀
    0 < x₀ ∧ m₀ = 1 / 4 ∧ 0 < m₀ ∧ m₀ < 1 ∧ 0 < 1 - m₀ ^ 2 ∧
      legendreIntercept (fun t : ℝ ↦ Real.cosh t ^ 2) x₀ ≠
        -(√(1 - m₀ ^ 2) + Real.log m₀ - Real.log (1 + √(1 - m₀ ^ 2))) := by
  dsimp only
  set x₀ : ℝ := Real.arsinh (1 / 4) / 2
  have hx₀_pos : 0 < x₀ := half_pos (Real.arsinh_pos_iff.mpr (by norm_num))
  have hm₀ : deriv (fun t : ℝ ↦ Real.cosh t ^ 2) x₀ = 1 / 4 := by
    rw [(hasDerivAt_cosh_sq x₀).deriv, show 2 * x₀ = Real.arsinh (1 / 4) by dsimp [x₀]; ring,
      Real.sinh_arsinh]
  refine ⟨hx₀_pos, hm₀, by norm_num [hm₀], by norm_num [hm₀], by norm_num [hm₀], ?_⟩
  rw [legendreIntercept_def, hm₀]
  have hx₀_lt : x₀ < 1 / 2 := by
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hmul := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (-1)).le
    rw [← Real.exp_add] at hmul; norm_num at hmul
    have hsinh1 : (1 / 4 : ℝ) < Real.sinh 1 := by rw [Real.sinh_eq]; linarith
    have hars : Real.arsinh (1 / 4) < 1 := by rwa [← Real.sinh_lt_sinh, Real.sinh_arsinh]
    dsimp [x₀]; linarith
  have hlhs_neg : x₀ * (1 / 4) - Real.cosh x₀ ^ 2 < 0 := by
    nlinarith [Real.one_le_cosh x₀]
  have hrhs_pos : 0 < -(√(1 - (1 / 4 : ℝ) ^ 2) + Real.log (1 / 4) -
      Real.log (1 + √(1 - (1 / 4 : ℝ) ^ 2))) := by
    have hrad_pos : 0 < √(1 - (1 / 4 : ℝ) ^ 2) := Real.sqrt_pos.mpr (by norm_num)
    have hrad_le : √(1 - (1 / 4 : ℝ) ^ 2) ≤ 1 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    have hquot : Real.exp 1 < (1 + √(1 - (1 / 4 : ℝ) ^ 2)) / (1 / 4) := by
      linarith [Real.exp_one_lt_three]
    have hlog_gt : 1 < Real.log ((1 + √(1 - (1 / 4 : ℝ) ^ 2)) / (1 / 4)) := by
      have hlt := Real.log_lt_log (Real.exp_pos 1) hquot; rwa [Real.log_exp] at hlt
    rw [Real.log_div (by positivity) (by norm_num)] at hlog_gt; linarith
  exact ne_of_lt (hlhs_neg.trans hrhs_pos)

/-- On any domain `U` containing `arsinh (1 / 4) / 2`, the printed expression
`m ↦ -(√(1 - m ^ 2) + log m - log (1 + √(1 - m ^ 2)))` cannot be a Legendre dual of
`x ↦ cosh x ^ 2`. -/
theorem not_isLegendrePairOn_cosh_sq_printed {U V : Set ℝ} (hx₀ : Real.arsinh (1 / 4) / 2 ∈ U) :
    ¬ IsLegendrePairOn (fun x ↦ Real.cosh x ^ 2)
      (fun m ↦ -(√(1 - m ^ 2) + Real.log m - Real.log (1 + √(1 - m ^ 2)))) U V := by
  intro h
  obtain ⟨-, -, -, -, -, hne⟩ := cosh_sq_printed_counterexample
  rw [legendreIntercept_def] at hne
  exact hne (h.dual_deriv_eq hx₀).symm

/-- Repaired global classical Legendre-transformation pair for `x ↦ cosh x ^ 2` and
`m ↦ (m * log (m + √(m ^ 2 + 1)) - 1 - √(m ^ 2 + 1)) / 2` on `ℝ`. -/
theorem isLegendrePairOn_cosh_sq :
    IsLegendrePairOn (fun x ↦ Real.cosh x ^ 2)
      (fun m ↦ (m * Real.log (m + √(m ^ 2 + 1)) - 1 - √(m ^ 2 + 1)) / 2) Set.univ Set.univ := by
  refine IsLegendrePairOn.of_hasDerivAt_inv_dual
    (f' := fun x ↦ Real.sinh (2 * x)) (xInv := fun m ↦ Real.arsinh m / 2)
    (fun x _ ↦ hasDerivAt_cosh_sq x) (fun _ _ ↦ Set.mem_univ _) (fun _ _ ↦ Set.mem_univ _)
    (fun x _ ↦ by rw [Real.arsinh_sinh]; ring)
    (fun m _ ↦ by rw [show 2 * (Real.arsinh m / 2) = Real.arsinh m by ring, Real.sinh_arsinh])
    fun m _ ↦ ?_
  have hsq : Real.cosh (Real.arsinh m / 2) ^ 2 = (√(m ^ 2 + 1) + 1) / 2 := by
    have hc2 := Real.cosh_two_mul (Real.arsinh m / 2)
    have hcs := Real.cosh_sq (Real.arsinh m / 2)
    rw [show 2 * (Real.arsinh m / 2) = Real.arsinh m by ring, Real.cosh_arsinh,
      add_comm 1 (m ^ 2)] at hc2
    linarith
  rw [hsq, ← Real.log_exp (Real.arsinh m), Real.exp_arsinh, add_comm 1 (m ^ 2)]; ring

/-- Repaired global variational convex Legendre–Fenchel pair for `x ↦ cosh x ^ 2` on `ℝ`. -/
theorem isConvexLegendreOn_cosh_sq :
    IsConvexLegendreOn (fun x ↦ Real.cosh x ^ 2)
      (fun m ↦ (m * Real.log (m + √(m ^ 2 + 1)) - 1 - √(m ^ 2 + 1)) / 2) Set.univ Set.univ :=
  isConvexLegendreOn_of_monotoneOn isLegendrePairOn_cosh_sq isOpen_univ convex_univ
    Set.univ_nonempty (fun x _ ↦ hasDerivAt_cosh_sq x)
    (fun _ _ _ _ hxy ↦ Real.sinh_le_sinh.mpr (by linarith))

/-! ### Logarithmic hyperbolic compositions: `log ∘ sinh`, `log ∘ cosh`, and `log ∘ tanh` -/

private lemma hasDerivAt_log_sinh {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ ↦ Real.log (Real.sinh t)) (Real.coth x) x :=
  ((Real.hasDerivAt_sinh x).log (Real.sinh_pos_iff.mpr hx).ne').congr_deriv (Real.coth_def x).symm

/-- For every `x > 0`, the derivative of `t ↦ log (sinh t)` satisfies `1 < deriv f x`. -/
theorem one_lt_deriv_log_sinh {x : ℝ} (hx : 0 < x) :
    1 < deriv (fun t : ℝ ↦ Real.log (Real.sinh t)) x := by
  rw [(hasDerivAt_log_sinh hx).deriv]; exact Real.one_lt_coth_of_pos hx

/-- Because `deriv (log ∘ sinh)` exceeds `1` throughout `(0, ∞)`, no function `g` can form a
classical Legendre pair with `x ↦ log (sinh x)` on `(0, ∞)` and `(-∞, 1)`. -/
theorem not_isLegendrePairOn_log_sinh_Iio_one (g : ℝ → ℝ) :
    ¬ IsLegendrePairOn (fun x ↦ Real.log (Real.sinh x)) g (Set.Ioi 0) (Set.Iio 1) := fun h ↦ by
  linarith [Set.mem_Iio.mp (h.bijOn_deriv.mapsTo zero_lt_one), one_lt_deriv_log_sinh zero_lt_one]

/-- Variational obstruction for `x ↦ log (sinh x)` at slopes `m < 1`: the image of `(0, ∞)` under
`x ↦ m * x - log (sinh x)` is neither bounded above (as `x → 0⁺`) nor bounded below
(as `x → +∞`). -/
theorem not_bddAbove_and_not_bddBelow_log_sinh_of_lt_one {m : ℝ} (hm : m < 1) :
    ¬ BddAbove ((fun x ↦ m * x - Real.log (Real.sinh x)) '' Set.Ioi 0) ∧
      ¬ BddBelow ((fun x ↦ m * x - Real.log (Real.sinh x)) '' Set.Ioi 0) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨B, hB⟩
    set x : ℝ := min 1 (Real.exp (-(B + |m| + 2)))
    have hx_pos : 0 < x := lt_min zero_lt_one (Real.exp_pos _)
    have hx_le1 : x ≤ 1 := min_le_left _ _
    have hsh_le : Real.sinh x ≤ x * Real.exp 1 :=
      (Real.sinh_le_mul_exp_sq_div_six hx_pos.le).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hx_pos.le)
    have hlog_sh : Real.log (Real.sinh x) ≤ -(B + |m| + 1) := by
      have h1 := Real.log_le_log (Real.sinh_pos_iff.mpr hx_pos) hsh_le
      rw [Real.log_mul hx_pos.ne' (Real.exp_pos 1).ne', Real.log_exp] at h1
      have h2 := Real.log_le_log hx_pos (min_le_right 1 (Real.exp (-(B + |m| + 2))))
      rw [Real.log_exp] at h2; linarith
    have hmx : -|m| ≤ m * x := by nlinarith [neg_abs_le m, abs_nonneg m]
    linarith [hB ⟨x, hx_pos, rfl⟩]
  · rintro ⟨A, hA⟩
    have h1m : 0 < 1 - m := sub_pos.mpr hm
    set x : ℝ := max 1 ((Real.log 4 - A + 1) / (1 - m))
    have hx_ge1 : 1 ≤ x := le_max_left _ _
    have hx_pos : 0 < x := zero_lt_one.trans_le hx_ge1
    have h1mx := (div_le_iff₀ h1m).mp (le_max_right 1 ((Real.log 4 - A + 1) / (1 - m)))
    have hsh_ge : Real.exp x / 4 ≤ Real.sinh x := by
      have hexp_ge : 2 ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
      have hexp_neg : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      rw [Real.sinh_eq]; linarith
    have hlog_ge : x - Real.log 4 ≤ Real.log (Real.sinh x) := by
      have h1 := Real.log_le_log (by positivity) hsh_ge
      rwa [Real.log_div (Real.exp_pos x).ne' (by norm_num), Real.log_exp] at h1
    linarith [hA ⟨x, hx_pos, rfl⟩]

/-- Repaired classical Legendre-transformation pair for `x ↦ log (sinh x)` on `(0, ∞)` and
`m ↦ (m / 2) * log ((m + 1) / (m - 1)) + (1 / 2) * log (m ^ 2 - 1)` on `(1, ∞)`. -/
theorem isLegendrePairOn_log_sinh :
    IsLegendrePairOn (fun x ↦ Real.log (Real.sinh x))
      (fun m ↦ (m / 2) * Real.log ((m + 1) / (m - 1)) + (1 / 2) * Real.log (m ^ 2 - 1))
      (Set.Ioi 0) (Set.Ioi 1) := by
  refine IsLegendrePairOn.of_hasDerivAt_inv_dual (f' := Real.coth) (xInv := Real.arcoth)
    (fun _ hx ↦ hasDerivAt_log_sinh hx) (fun _ hx ↦ Real.one_lt_coth_of_pos hx)
    (fun _ hm ↦ Real.arcoth_pos hm) (fun _ hx ↦ Real.arcoth_coth (Set.mem_Ioi.mp hx).ne')
    (fun _ hm ↦ Real.coth_arcoth ((Set.mem_Ioi.mp hm).trans_le (le_abs_self _))) fun m hm ↦ ?_
  have harc_pos : 0 < Real.arcoth m := Real.arcoth_pos hm
  have hsh_pos : 0 < Real.sinh (Real.arcoth m) := Real.sinh_pos_iff.mpr harc_pos
  have hpyth := Real.coth_sq_sub_one harc_pos.ne'
  rw [Real.coth_arcoth ((Set.mem_Ioi.mp hm).trans_le (le_abs_self m))] at hpyth
  have hsh_sq : Real.sinh (Real.arcoth m) ^ 2 = (m ^ 2 - 1)⁻¹ :=
    eq_inv_of_mul_eq_one_right (by rw [hpyth]; field_simp [hsh_pos.ne'])
  have hlog_sh : Real.log (Real.sinh (Real.arcoth m)) = -(1 / 2) * Real.log (m ^ 2 - 1) := by
    have h2 : 2 * Real.log (Real.sinh (Real.arcoth m)) = -Real.log (m ^ 2 - 1) := by
      calc 2 * Real.log (Real.sinh (Real.arcoth m))
          = Real.log (Real.sinh (Real.arcoth m) ^ 2) := by rw [Real.log_pow]; norm_num
        _ = -Real.log (m ^ 2 - 1) := by rw [hsh_sq, Real.log_inv]
    linarith
  rw [hlog_sh, Real.arcoth_def]; ring

/-- Repaired variational concave Legendre–Fenchel pair for `x ↦ log (sinh x)` on `(0, ∞)` and
`(1, ∞)`. -/
theorem isConcaveLegendreOn_log_sinh :
    IsConcaveLegendreOn (fun x ↦ Real.log (Real.sinh x))
      (fun m ↦ (m / 2) * Real.log ((m + 1) / (m - 1)) + (1 / 2) * Real.log (m ^ 2 - 1))
      (Set.Ioi 0) (Set.Ioi 1) := by
  refine isConcaveLegendreOn_of_antitoneOn isLegendrePairOn_log_sinh isOpen_Ioi (convex_Ioi 0)
    ⟨1, zero_lt_one⟩ (fun _ hx ↦ hasDerivAt_log_sinh hx) fun x hx _ _ hxy ↦ ?_
  rw [Real.coth_eq_inv_tanh, Real.coth_eq_inv_tanh]
  exact inv_anti₀ (by simpa using Real.tanh_strictMono (Set.mem_Ioi.mp hx))
    (Real.tanh_strictMono.monotone hxy)

/-- Global classical Legendre-transformation pair for `x ↦ log (cosh x)` on `ℝ` and
`m ↦ (m / 2) * log ((1 + m) / (1 - m)) + (1 / 2) * log (1 - m ^ 2)` on `(-1, 1)`. -/
theorem isLegendrePairOn_log_cosh :
    IsLegendrePairOn (fun x ↦ Real.log (Real.cosh x))
      (fun m ↦ (m / 2) * Real.log ((1 + m) / (1 - m)) + (1 / 2) * Real.log (1 - m ^ 2))
      Set.univ (Set.Ioo (-1) 1) := by
  refine IsLegendrePairOn.of_hasDerivAt_inv_dual (f' := Real.tanh) (xInv := Real.artanh)
    (fun x _ ↦ Real.hasDerivAt_log_cosh x)
    (fun x _ ↦ ⟨Real.neg_one_lt_tanh x, Real.tanh_lt_one x⟩) (fun _ _ ↦ Set.mem_univ _)
    (fun x _ ↦ Real.artanh_tanh x) (fun _ hm ↦ Real.tanh_artanh hm) fun m hm ↦ ?_
  have hlog_cosh : Real.log (Real.cosh (Real.artanh m)) = -(1 / 2) * Real.log (1 - m ^ 2) := by
    rw [Real.cosh_artanh hm, one_div, Real.log_inv, Real.log_sqrt (by nlinarith [hm.1, hm.2])]; ring
  rw [hlog_cosh, Real.artanh_eq_half_log (Set.Ioo_subset_Icc_self hm)]; ring

/-- Classical Legendre-transformation pair for `x ↦ log (cosh x)` restricted to `(-∞, 0)` and
`(-1, 0)`. -/
theorem isLegendrePairOn_log_cosh_Iio :
    IsLegendrePairOn (fun x ↦ Real.log (Real.cosh x))
      (fun m ↦ (m / 2) * Real.log ((1 + m) / (1 - m)) + (1 / 2) * Real.log (1 - m ^ 2))
      (Set.Iio 0) (Set.Ioo (-1) 0) :=
  isLegendrePairOn_restrict isLegendrePairOn_log_cosh (Set.subset_univ _)
    (fun x _ ↦ Real.hasDerivAt_log_cosh x)
    (fun x hx ↦ ⟨Real.neg_one_lt_tanh x, Real.tanh_neg_iff.mpr hx⟩) (fun _ hm ↦ Real.artanh_neg hm)
    (fun x _ ↦ Real.artanh_tanh x) (fun _ hm ↦ Real.tanh_artanh ⟨hm.1, hm.2.trans zero_lt_one⟩)

/-- Classical Legendre-transformation pair for `x ↦ log (cosh x)` restricted to `(0, ∞)` and
`(0, 1)`. -/
theorem isLegendrePairOn_log_cosh_Ioi :
    IsLegendrePairOn (fun x ↦ Real.log (Real.cosh x))
      (fun m ↦ (m / 2) * Real.log ((1 + m) / (1 - m)) + (1 / 2) * Real.log (1 - m ^ 2))
      (Set.Ioi 0) (Set.Ioo 0 1) :=
  isLegendrePairOn_restrict isLegendrePairOn_log_cosh (Set.subset_univ _)
    (fun x _ ↦ Real.hasDerivAt_log_cosh x)
    (fun x hx ↦ ⟨by simpa using Real.tanh_strictMono hx, Real.tanh_lt_one x⟩)
    (fun _ hm ↦ Real.artanh_pos hm) (fun x _ ↦ Real.artanh_tanh x)
    (fun _ hm ↦ Real.tanh_artanh ⟨(by norm_num : (-1 : ℝ) < 0).trans hm.1, hm.2⟩)

/-- Global variational convex Legendre–Fenchel pair for `x ↦ log (cosh x)` on `ℝ` and `(-1, 1)`. -/
theorem isConvexLegendreOn_log_cosh :
    IsConvexLegendreOn (fun x ↦ Real.log (Real.cosh x))
      (fun m ↦ (m / 2) * Real.log ((1 + m) / (1 - m)) + (1 / 2) * Real.log (1 - m ^ 2))
      Set.univ (Set.Ioo (-1) 1) :=
  isConvexLegendreOn_of_monotoneOn isLegendrePairOn_log_cosh isOpen_univ convex_univ
    Set.univ_nonempty (fun x _ ↦ Real.hasDerivAt_log_cosh x)
    (Real.tanh_strictMono.monotone.monotoneOn _)

private lemma hasDerivAt_log_tanh {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ ↦ Real.log (Real.tanh t)) (2 / Real.sinh (2 * x)) x := by
  have ht_pos : 0 < Real.tanh x := by simpa using Real.tanh_strictMono hx
  have hsh_ne : Real.sinh x ≠ 0 := (Real.sinh_pos_iff.mpr hx).ne'
  have hch_ne : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
  refine ((Real.hasDerivAt_tanh x).log ht_pos.ne').congr_deriv ?_
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_two_mul]; field_simp [hsh_ne, hch_ne]

/-- Classical Legendre-transformation pair for `x ↦ log (tanh x)` on `(0, ∞)` and
`m ↦ (m / 2) * log ((√(m ^ 2 + 4) + 2) / m) + log ((√(m ^ 2 + 4) + m) / 2)` on `(0, ∞)`. -/
theorem isLegendrePairOn_log_tanh :
    IsLegendrePairOn (fun x ↦ Real.log (Real.tanh x))
      (fun m ↦ (m / 2) * Real.log ((√(m ^ 2 + 4) + 2) / m) +
        Real.log ((√(m ^ 2 + 4) + m) / 2)) (Set.Ioi 0) (Set.Ioi 0) := by
  refine IsLegendrePairOn.of_hasDerivAt_inv_dual
    (f' := fun x ↦ 2 / Real.sinh (2 * x)) (xInv := fun m ↦ Real.arsinh (2 / m) / 2)
    (fun _ hx ↦ hasDerivAt_log_tanh hx)
    (fun x hx ↦ div_pos two_pos (Real.sinh_pos_iff.mpr (by linarith [Set.mem_Ioi.mp hx])))
    (fun m hm ↦ half_pos (Real.arsinh_pos_iff.mpr (div_pos two_pos hm)))
    (fun x hx ↦ by
      have hsh : Real.sinh (2 * x) ≠ 0 :=
        (Real.sinh_pos_iff.mpr (by linarith [Set.mem_Ioi.mp hx])).ne'
      rw [show 2 / (2 / Real.sinh (2 * x)) = Real.sinh (2 * x) by field_simp [hsh],
        Real.arsinh_sinh]; ring)
    (fun m hm ↦ by
      have hm_ne : m ≠ 0 := (Set.mem_Ioi.mp hm).ne'
      rw [show 2 * (Real.arsinh (2 / m) / 2) = Real.arsinh (2 / m) by ring, Real.sinh_arsinh]
      field_simp [hm_ne])
    fun m hm ↦ ?_
  have hm_pos : 0 < m := hm
  set t : ℝ := Real.arsinh (2 / m) / 2
  have ht_pos : 0 < t := half_pos (Real.arsinh_pos_iff.mpr (div_pos two_pos hm_pos))
  have h2t : 2 * t = Real.arsinh (2 / m) := by dsimp [t]; ring
  have hrad : √(1 + (2 / m) ^ 2) = √(m ^ 2 + 4) / m := by
    have hsum : 1 + (2 / m) ^ 2 = (m ^ 2 + 4) / m ^ 2 := by field_simp [hm_pos.ne']; ring
    rw [hsum, Real.sqrt_div (by positivity), Real.sqrt_sq hm_pos.le]
  have hars : Real.arsinh (2 / m) = Real.log ((√(m ^ 2 + 4) + 2) / m) := by
    rw [← Real.log_exp (Real.arsinh (2 / m)), Real.exp_arsinh, hrad]; congr 1; ring
  have htanh_inv : (Real.tanh t)⁻¹ = (√(m ^ 2 + 4) + m) / 2 := by
    have hsh_ne : Real.sinh t ≠ 0 := (Real.sinh_pos_iff.mpr ht_pos).ne'
    have hch_ne : Real.cosh t ≠ 0 := (Real.cosh_pos t).ne'
    have hhalf : (Real.tanh t)⁻¹ = (Real.cosh (2 * t) + 1) / Real.sinh (2 * t) := by
      have hnum : Real.cosh (2 * t) + 1 = 2 * Real.cosh t ^ 2 := by
        linarith [Real.cosh_two_mul t, Real.cosh_sq_sub_sinh_sq t]
      rw [hnum, Real.sinh_two_mul, Real.tanh_eq_sinh_div_cosh]; field_simp [hsh_ne, hch_ne]
    rw [hhalf, h2t, Real.cosh_arsinh, Real.sinh_arsinh, hrad]; field_simp [hm_pos.ne']
  have hlog_tanh : -Real.log (Real.tanh t) = Real.log ((√(m ^ 2 + 4) + m) / 2) := by
    rw [← Real.log_inv, htanh_inv]
  dsimp only [t] at hlog_tanh ⊢
  rw [sub_eq_add_neg, hlog_tanh, hars]; ring

/-- Variational concave Legendre–Fenchel pair for `x ↦ log (tanh x)` on `(0, ∞)` and `(0, ∞)`. -/
theorem isConcaveLegendreOn_log_tanh :
    IsConcaveLegendreOn (fun x ↦ Real.log (Real.tanh x))
      (fun m ↦ (m / 2) * Real.log ((√(m ^ 2 + 4) + 2) / m) +
        Real.log ((√(m ^ 2 + 4) + m) / 2)) (Set.Ioi 0) (Set.Ioi 0) := by
  refine isConcaveLegendreOn_of_antitoneOn isLegendrePairOn_log_tanh isOpen_Ioi (convex_Ioi 0)
    ⟨1, zero_lt_one⟩ (fun _ hx ↦ hasDerivAt_log_tanh hx) fun x hx y _ hxy ↦ ?_
  have hshx : 0 < Real.sinh (2 * x) := Real.sinh_pos_iff.mpr (by linarith [Set.mem_Ioi.mp hx])
  exact div_le_div_of_nonneg_left (by norm_num) hshx (Real.sinh_le_sinh.mpr (by linarith))

/-! ### Inverse hyperbolic functions: `arsinh`, `arcosh`, `artanh`, and `arcoth` -/

/-- Global logarithmic representation `arsinh x = log (x + √(x ^ 2 + 1))` for all `x : ℝ`. -/
theorem arsinh_eq_log (x : ℝ) : Real.arsinh x = Real.log (x + √(x ^ 2 + 1)) := by
  rw [← Real.log_exp (Real.arsinh x), Real.exp_arsinh, add_comm 1 (x ^ 2)]

/-- Classical Legendre-transformation pair for `Real.arsinh` on `(-∞, 0)` and
`m ↦ -√(1 - m ^ 2) + log ((1 + √(1 - m ^ 2)) / m)` on `(0, 1)`. -/
theorem isLegendrePairOn_arsinh_Iio :
    IsLegendrePairOn Real.arsinh (fun m ↦ -√(1 - m ^ 2) + Real.log ((1 + √(1 - m ^ 2)) / m))
      (Set.Iio 0) (Set.Ioo 0 1) := by
  refine IsLegendrePairOn.of_hasDerivAt_inv_dual
    (f' := fun x ↦ (√(1 + x ^ 2))⁻¹) (xInv := fun m ↦ -√(1 - m ^ 2) / m)
    (fun x _ ↦ Real.hasDerivAt_arsinh x)
    (fun x hx ↦ ?_) (fun m hm ↦ ?_) (fun x hx ↦ ?_) (fun m hm ↦ ?_) (fun m hm ↦ ?_)
  · have hx2 : 0 < x ^ 2 := sq_pos_of_neg hx
    have hgt1 : 1 < √(1 + x ^ 2) := by
      simpa using Real.sqrt_lt_sqrt zero_le_one (by linarith : (1 : ℝ) < 1 + x ^ 2)
    exact ⟨inv_pos.mpr (zero_lt_one.trans hgt1), inv_lt_one_of_one_lt₀ hgt1⟩
  · exact div_neg_of_neg_of_pos (neg_neg_of_pos (Real.sqrt_pos.mpr (by nlinarith [hm.1, hm.2])))
      hm.1
  · have hx_neg : x < 0 := hx
    have hr_pos : 0 < √(1 + x ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have hsub : 1 - ((√(1 + x ^ 2))⁻¹) ^ 2 = (-x / √(1 + x ^ 2)) ^ 2 := by
      rw [inv_pow, div_pow, neg_sq, Real.sq_sqrt (by positivity)]; field_simp [hr_pos.ne']; ring
    rw [hsub, Real.sqrt_sq (div_nonneg (by linarith) hr_pos.le)]; field_simp [hr_pos.ne']
  · have hm_pos : 0 < m := hm.1
    have hsum : 1 + (-√(1 - m ^ 2) / m) ^ 2 = (1 / m) ^ 2 := by
      rw [div_pow, neg_sq, Real.sq_sqrt (by nlinarith [hm.1, hm.2])]; field_simp [hm_pos.ne']; ring
    rw [hsum, Real.sqrt_sq (by positivity), one_div, inv_inv]
  · have hm_pos : 0 < m := hm.1
    have hsum : (√(1 - m ^ 2) / m) ^ 2 + 1 = (1 / m) ^ 2 := by
      rw [div_pow, Real.sq_sqrt (by nlinarith [hm.1, hm.2])]; field_simp [hm_pos.ne']; ring
    rw [neg_div, Real.arsinh_neg, arsinh_eq_log, hsum, Real.sqrt_sq (by positivity),
      ← add_div, add_comm _ 1]
    field_simp [hm_pos.ne']; ring

/-- Classical Legendre-transformation pair for `Real.arsinh` on `(0, ∞)` and
`m ↦ √(1 - m ^ 2) + log ((1 - √(1 - m ^ 2)) / m)` on `(0, 1)`. -/
theorem isLegendrePairOn_arsinh_Ioi :
    IsLegendrePairOn Real.arsinh (fun m ↦ √(1 - m ^ 2) + Real.log ((1 - √(1 - m ^ 2)) / m))
      (Set.Ioi 0) (Set.Ioo 0 1) := by
  refine (isLegendrePairOn_of_odd (U' := Set.Ioi 0) isLegendrePairOn_arsinh_Iio Real.arsinh_neg
    (fun x ↦ by simp) (fun _ _ ↦ rfl)).congr_dual fun m hm ↦ ?_
  dsimp only
  have hm_pos : 0 < m := hm.1
  have hprod : ((1 + √(1 - m ^ 2)) / m) * ((1 - √(1 - m ^ 2)) / m) = 1 := by
    field_simp [hm_pos.ne']; nlinarith [Real.sq_sqrt (by nlinarith [hm.1, hm.2] : 0 ≤ 1 - m ^ 2)]
  have hlog : -Real.log ((1 + √(1 - m ^ 2)) / m) = Real.log ((1 - √(1 - m ^ 2)) / m) := by
    rw [← Real.log_inv, inv_eq_of_mul_eq_one_right hprod]
  linarith

/-- Logarithmic representation `arcosh x = log (x + √(x ^ 2 - 1))` on `[1, ∞)`. -/
theorem arcosh_eq_log {x : ℝ} (hx : 1 ≤ x) : Real.arcosh x = Real.log (x + √(x ^ 2 - 1)) := by
  rw [← Real.exp_arcosh hx, Real.log_exp]

private lemma one_lt_sqrt_one_add_sq_div {m : ℝ} (hm : 0 < m) : 1 < √(1 + m ^ 2) / m :=
  (one_lt_div hm).mpr <| by
    conv_lhs => rw [← Real.sqrt_sq hm.le]
    exact Real.sqrt_lt_sqrt (sq_nonneg m) (by linarith)

/-- Classical Legendre-transformation pair for `Real.arcosh` on `(1, ∞)` and
`m ↦ √(1 + m ^ 2) - log ((1 + √(1 + m ^ 2)) / m)` on `(0, ∞)`. -/
theorem isLegendrePairOn_arcosh :
    IsLegendrePairOn Real.arcosh (fun m ↦ √(1 + m ^ 2) - Real.log ((1 + √(1 + m ^ 2)) / m))
      (Set.Ioi 1) (Set.Ioi 0) := by
  refine IsLegendrePairOn.of_hasDerivAt_inv_dual
    (f' := fun x ↦ (√(x ^ 2 - 1))⁻¹) (xInv := fun m ↦ √(1 + m ^ 2) / m)
    (fun _ hx ↦ Real.hasDerivAt_arcosh hx)
    (fun x hx ↦ inv_pos.mpr (Real.sqrt_pos.mpr (by nlinarith [Set.mem_Ioi.mp hx])))
    (fun _ hm ↦ one_lt_sqrt_one_add_sq_div hm) (fun x hx ↦ ?_) (fun m hm ↦ ?_) (fun m hm ↦ ?_)
  · have hx1 : 1 < x := hx
    have hr_pos : 0 < √(x ^ 2 - 1) := Real.sqrt_pos.mpr (by nlinarith)
    have hr_sq : √(x ^ 2 - 1) ^ 2 = x ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
    have hsum : 1 + ((√(x ^ 2 - 1))⁻¹) ^ 2 = (x / √(x ^ 2 - 1)) ^ 2 := by
      field_simp [hr_pos.ne']; linarith
    rw [hsum, Real.sqrt_sq (div_nonneg (by linarith) hr_pos.le)]; field_simp [hr_pos.ne']
  · have hm_pos : 0 < m := hm
    have hsub : (√(1 + m ^ 2) / m) ^ 2 - 1 = (1 / m) ^ 2 := by
      rw [div_pow, Real.sq_sqrt (by positivity)]; field_simp [hm_pos.ne']; ring
    rw [hsub, Real.sqrt_sq (by positivity), one_div, inv_inv]
  · have hm_pos : 0 < m := hm
    have hsub : (√(1 + m ^ 2) / m) ^ 2 - 1 = (1 / m) ^ 2 := by
      rw [div_pow, Real.sq_sqrt (by positivity)]; field_simp [hm_pos.ne']; ring
    rw [arcosh_eq_log (one_lt_sqrt_one_add_sq_div hm).le, hsub, Real.sqrt_sq (by positivity),
      ← add_div, add_comm _ 1]
    field_simp [hm_pos.ne']

/-- Variational concave Legendre–Fenchel pair for `Real.arcosh` on `(1, ∞)` and `(0, ∞)`. -/
theorem isConcaveLegendreOn_arcosh :
    IsConcaveLegendreOn Real.arcosh (fun m ↦ √(1 + m ^ 2) - Real.log ((1 + √(1 + m ^ 2)) / m))
      (Set.Ioi 1) (Set.Ioi 0) := by
  refine isConcaveLegendreOn_of_antitoneOn isLegendrePairOn_arcosh isOpen_Ioi (convex_Ioi 1)
    ⟨2, by norm_num⟩ (fun _ hx ↦ Real.hasDerivAt_arcosh hx) fun x hx y hy hxy ↦ ?_
  have hx1 : 1 < x := hx
  exact inv_anti₀ (Real.sqrt_pos.mpr (by nlinarith))
    (Real.sqrt_le_sqrt (by nlinarith [Set.mem_Ioi.mp hy]))

/-- Logarithmic representation `artanh x = (1 / 2) * log ((1 + x) / (1 - x))` on `(-1, 1)`. -/
theorem artanh_eq_half_log_Ioo {x : ℝ} (hx : x ∈ Set.Ioo (-1) 1) :
    Real.artanh x = (1 / 2) * Real.log ((1 + x) / (1 - x)) :=
  Real.artanh_eq_half_log (Set.Ioo_subset_Icc_self hx)

/-- Classical Legendre-transformation pair for `Real.artanh` on `(0, 1)` and
`m ↦ √(m * (m - 1)) - (1 / 2) * log (2 * m - 1 + 2 * √(m * (m - 1)))` on `(1, ∞)`. -/
theorem isLegendrePairOn_artanh_Ioo_pos :
    IsLegendrePairOn Real.artanh
      (fun m ↦ √(m * (m - 1)) - (1 / 2) * Real.log (2 * m - 1 + 2 * √(m * (m - 1))))
      (Set.Ioo 0 1) (Set.Ioi 1) := by
  refine IsLegendrePairOn.of_hasDerivAt_inv_dual
    (f' := fun x ↦ (1 - x ^ 2)⁻¹) (xInv := fun m ↦ √(m * (m - 1)) / m)
    (fun _ hx ↦ Real.hasDerivAt_artanh ⟨by linarith [hx.1], hx.2⟩)
    (fun x hx ↦ (one_lt_inv₀ (by nlinarith [hx.1, hx.2])).mpr (by nlinarith [sq_pos_of_pos hx.1]))
    (fun m hm ↦ ?_) (fun x hx ↦ ?_) (fun m hm ↦ ?_) (fun m hm ↦ ?_)
  · have hm1 : 1 < m := hm
    have hs_lt : √(m * (m - 1)) < m := by
      conv_rhs => rw [← Real.sqrt_sq (by linarith : 0 ≤ m)]
      exact Real.sqrt_lt_sqrt (by nlinarith) (by nlinarith)
    exact ⟨div_pos (Real.sqrt_pos.mpr (by nlinarith)) (by linarith),
      (div_lt_one (by linarith)).mpr hs_lt⟩
  · have hd_pos : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    have hprod : (1 - x ^ 2)⁻¹ * ((1 - x ^ 2)⁻¹ - 1) = (x / (1 - x ^ 2)) ^ 2 := by
      field_simp [hd_pos.ne']; ring
    rw [hprod, Real.sqrt_sq (div_nonneg hx.1.le hd_pos.le)]; field_simp [hd_pos.ne']
  · have hm1 : 1 < m := hm
    have hm_pos : 0 < m := zero_lt_one.trans hm1
    have hsub : 1 - (√(m * (m - 1)) / m) ^ 2 = m⁻¹ := by
      rw [div_pow, Real.sq_sqrt (by nlinarith)]; field_simp [hm_pos.ne']; ring
    rw [hsub, inv_inv]
  · have hm1 : 1 < m := hm
    have hm_pos : 0 < m := zero_lt_one.trans hm1
    set s : ℝ := √(m * (m - 1))
    have hs_sq : s ^ 2 = m * (m - 1) := Real.sq_sqrt (by nlinarith)
    have hs_lt : s < m := by
      conv_rhs => rw [← Real.sqrt_sq hm_pos.le]
      exact Real.sqrt_lt_sqrt (by nlinarith) (by nlinarith)
    have h0 : 0 ≤ s / m := div_nonneg (Real.sqrt_nonneg _) hm_pos.le
    have hx_mem : s / m ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith, (div_lt_one hm_pos).mpr hs_lt⟩
    have hquot : (1 + s / m) / (1 - s / m) = 2 * m - 1 + 2 * s := by
      have hms_ne : m - s ≠ 0 := sub_ne_zero.mpr hs_lt.ne'
      have hdiv : (1 + s / m) / (1 - s / m) = (m + s) / (m - s) := by
        field_simp [hm_pos.ne', hms_ne]
      rw [hdiv, div_eq_iff hms_ne]; linear_combination 2 * hs_sq
    rw [artanh_eq_half_log_Ioo hx_mem, hquot]; field_simp [hm_pos.ne']

/-- Classical Legendre-transformation pair for `Real.artanh` on `(-1, 0)` and
`m ↦ -√(m * (m - 1)) - (1 / 2) * log (2 * m - 1 - 2 * √(m * (m - 1)))` on `(1, ∞)`. -/
theorem isLegendrePairOn_artanh_Ioo_neg :
    IsLegendrePairOn Real.artanh
      (fun m ↦ -√(m * (m - 1)) - (1 / 2) * Real.log (2 * m - 1 - 2 * √(m * (m - 1))))
      (Set.Ioo (-1) 0) (Set.Ioi 1) := by
  refine (isLegendrePairOn_of_odd (U' := Set.Ioo (-1) 0) isLegendrePairOn_artanh_Ioo_pos
    Real.artanh_neg_eq_neg_artanh
    (fun x ↦ ⟨fun hx ↦ ⟨by linarith [hx.2], by linarith [hx.1]⟩,
      fun hx ↦ ⟨by linarith [hx.2], by linarith [hx.1]⟩⟩) (fun _ _ ↦ rfl)).congr_dual fun m hm ↦ ?_
  dsimp only
  have hm1 : 1 < m := hm
  set s : ℝ := √(m * (m - 1))
  have hs_sq : s ^ 2 = m * (m - 1) := Real.sq_sqrt (by nlinarith)
  have hprod : (2 * m - 1 + 2 * s) * (2 * m - 1 - 2 * s) = 1 := by linear_combination -4 * hs_sq
  have hlog : Real.log (2 * m - 1 + 2 * s) = -Real.log (2 * m - 1 - 2 * s) := by
    rw [← inv_eq_of_mul_eq_one_right hprod, Real.log_inv]; ring
  linarith

/-- Logarithmic formula `arcoth x = (1 / 2) * log ((x + 1) / (x - 1))` matching
`Real.arcoth_def`. -/
theorem arcoth_eq_half_log (x : ℝ) : Real.arcoth x = (1 / 2) * Real.log ((x + 1) / (x - 1)) := by
  rw [Real.arcoth_def, one_div]

/-- Classical Legendre-transformation pair for `Real.arcoth` on `(1, ∞)` and
`m ↦ -√(m * (m - 1)) - (1 / 2) * log (1 - 2 * m + 2 * √(m * (m - 1)))` on `(-∞, 0)`. -/
theorem isLegendrePairOn_arcoth_Ioi :
    IsLegendrePairOn Real.arcoth
      (fun m ↦ -√(m * (m - 1)) - (1 / 2) * Real.log (1 - 2 * m + 2 * √(m * (m - 1))))
      (Set.Ioi 1) (Set.Iio 0) := by
  refine IsLegendrePairOn.of_hasDerivAt_inv_dual
    (f' := fun x ↦ (1 - x ^ 2)⁻¹) (xInv := fun m ↦ -√(m * (m - 1)) / m)
    (fun x hx ↦ Real.hasDerivAt_arcoth ((Set.mem_Ioi.mp hx).trans_le (le_abs_self x)))
    (fun x hx ↦ inv_lt_zero.mpr (by nlinarith [Set.mem_Ioi.mp hx]))
    (fun m hm ↦ ?_) (fun x hx ↦ ?_) (fun m hm ↦ ?_) (fun m hm ↦ ?_)
  · have hm_neg : m < 0 := hm
    have hs_gt : -m < √(m * (m - 1)) := by
      conv_lhs => rw [← Real.sqrt_sq (by linarith : 0 ≤ -m)]
      exact Real.sqrt_lt_sqrt (sq_nonneg (-m)) (by nlinarith)
    dsimp only
    rw [Set.mem_Ioi, show -√(m * (m - 1)) / m = √(m * (m - 1)) / (-m) by ring]
    exact (one_lt_div (by linarith)).mpr hs_gt
  · have hx1 : 1 < x := hx
    have hd_pos : 0 < x ^ 2 - 1 := by nlinarith
    have hd_ne : 1 - x ^ 2 ≠ 0 := by linarith
    have hprod : (1 - x ^ 2)⁻¹ * ((1 - x ^ 2)⁻¹ - 1) = (x / (x ^ 2 - 1)) ^ 2 := by
      field_simp [hd_ne, hd_pos.ne']; ring
    rw [hprod, Real.sqrt_sq (div_nonneg (by linarith) hd_pos.le)]
    field_simp [hd_ne, hd_pos.ne']; ring
  · have hm_neg : m < 0 := hm
    have hsub : 1 - (-√(m * (m - 1)) / m) ^ 2 = m⁻¹ := by
      rw [div_pow, neg_sq, Real.sq_sqrt (by nlinarith)]; field_simp [hm_neg.ne]; ring
    rw [hsub, inv_inv]
  · have hm_neg : m < 0 := hm
    set s : ℝ := √(m * (m - 1))
    have hs_sq : s ^ 2 = m * (m - 1) := Real.sq_sqrt (by nlinarith)
    have hs_gt : -m < s := by
      conv_lhs => rw [← Real.sqrt_sq (by linarith : 0 ≤ -m)]
      exact Real.sqrt_lt_sqrt (sq_nonneg (-m)) (by nlinarith)
    have hsm_ne : s + m ≠ 0 := by linarith
    have hnsm_ne : -s - m ≠ 0 := by linarith
    have hquot : (-s / m + 1) / (-s / m - 1) = 1 - 2 * m + 2 * s := by
      have hdiv : (-s / m + 1) / (-s / m - 1) = (s - m) / (s + m) := by
        field_simp [hm_neg.ne, hsm_ne, hnsm_ne]; ring
      rw [hdiv, div_eq_iff hsm_ne]; linear_combination -2 * hs_sq
    rw [arcoth_eq_half_log, hquot]; field_simp [hm_neg.ne]

/-- Classical Legendre-transformation pair for `Real.arcoth` on `(-∞, -1)` and
`m ↦ √(m * (m - 1)) - (1 / 2) * log (1 - 2 * m - 2 * √(m * (m - 1)))` on `(-∞, 0)`. -/
theorem isLegendrePairOn_arcoth_Iio :
    IsLegendrePairOn Real.arcoth
      (fun m ↦ √(m * (m - 1)) - (1 / 2) * Real.log (1 - 2 * m - 2 * √(m * (m - 1))))
      (Set.Iio (-1)) (Set.Iio 0) := by
  refine (isLegendrePairOn_of_odd (U' := Set.Iio (-1)) isLegendrePairOn_arcoth_Ioi Real.arcoth_neg
    (fun x ↦ ⟨fun hx ↦ by rw [Set.mem_Ioi]; linarith [Set.mem_Iio.mp hx],
      fun hx ↦ by rw [Set.mem_Iio]; linarith [Set.mem_Ioi.mp hx]⟩)
    (fun _ _ ↦ rfl)).congr_dual fun m hm ↦ ?_
  dsimp only
  have hm_neg : m < 0 := hm
  set s : ℝ := √(m * (m - 1))
  have hs_sq : s ^ 2 = m * (m - 1) := Real.sq_sqrt (by nlinarith)
  have hprod : (1 - 2 * m + 2 * s) * (1 - 2 * m - 2 * s) = 1 := by linear_combination -4 * hs_sq
  have hlog : Real.log (1 - 2 * m + 2 * s) = -Real.log (1 - 2 * m - 2 * s) := by
    rw [← inv_eq_of_mul_eq_one_right hprod, Real.log_inv]; ring
  linarith

end Papers.arxiv_2208_05043.LegendreTransform

end

end
