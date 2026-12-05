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

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Papers.arxiv_2208_05043.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Logarithmic-Trigonometric and Inverse Trigonometric Legendre-Transformation Pairs

This module formalizes the logarithmic-trigonometric, logarithmic-oscillatory, and inverse
trigonometric entries (`IV.13`–`IV.23`) of Table 1, Part IV (*Trigonometric Functions*) in Quinn T.
Kolt, Steven J. Kilner, and David L. Farnsworth, *"A table of Legendre-transformation pairs with
methodologies for construction, authentication, and approximation of pairs"* (`arXiv:2208.05043v1`).

Each smooth branch is established as a classical differentiable Legendre-transformation pair
`LegendreTransform.IsLegendrePairOn`, accompanied on single-branch convex or concave domains by the
variational supporting-line supremum or infimum characterization
(`LegendreTransform.IsConvexLegendreOn` or `LegendreTransform.IsConcaveLegendreOn`), together with
the accompanying reciprocal-logarithmic identities and the Gudermannian identity
`arcsin (tanh x) = arctan (sinh x)`.

## Main declarations

* `LegendreTransform.log_sin_eq_neg_log_one_div_sin`,
  `LegendreTransform.isLegendrePairOn_log_sin`,
  `LegendreTransform.isConcaveLegendreOn_log_sin` — cosecant-logarithm identity and concave
  Legendre pair for `x ↦ log (sin x)` on `(0, π / 2)` and `(0, ∞)`.
* `LegendreTransform.log_cos_eq_neg_log_one_div_cos`,
  `LegendreTransform.isLegendrePairOn_log_cos_Ioo_neg`,
  `LegendreTransform.isLegendrePairOn_log_cos_Ioo_pos` — secant-logarithm identity and half-period
  Legendre pairs for `x ↦ log (cos x)` on `(-π / 2, 0)` and `(0, π / 2)`.
* `LegendreTransform.log_tan_eq_neg_log_cot`,
  `LegendreTransform.isLegendrePairOn_log_tan_Ioo_lt`,
  `LegendreTransform.isLegendrePairOn_log_tan_Ioo_gt` — cotangent-logarithm identity and Legendre
  pairs for `x ↦ log (tan x)` on `(0, π / 4)` and `(π / 4, π / 2)` with slope domain `(2, ∞)`.
* `LegendreTransform.isLegendrePairOn_half_mul_sin_log_add_cos_log`,
  `LegendreTransform.isConcaveLegendreOn_half_mul_sin_log_add_cos_log`,
  `LegendreTransform.isLegendrePairOn_half_mul_sin_log_sub_cos_log`,
  `LegendreTransform.isConvexLegendreOn_half_mul_sin_log_sub_cos_log` — concave and convex Legendre
  pairs for `x ↦ (x / 2) * (sin (log x) ± cos (log x))` with slope domain `(-1, 1)`.
* `LegendreTransform.isLegendrePairOn_arcsin_Ioo_neg`,
  `LegendreTransform.isLegendrePairOn_arcsin_Ioo_pos`,
  `LegendreTransform.isLegendrePairOn_arccos_Ioo_neg`,
  `LegendreTransform.isLegendrePairOn_arccos_Ioo_pos`,
  `LegendreTransform.isLegendrePairOn_arctan_Iio`,
  `LegendreTransform.isLegendrePairOn_arctan_Ioi` — half-domain Legendre pairs for `Real.arcsin`,
  `Real.arccos`, and `Real.arctan`.
* `LegendreTransform.isLegendrePairOn_arcsin_sqrt_Ioo_lt`,
  `LegendreTransform.isLegendrePairOn_arcsin_sqrt_Ioo_gt`,
  `LegendreTransform.isLegendrePairOn_arcsin_sub_sqrt_one_sub_sq`,
  `LegendreTransform.isConvexLegendreOn_arcsin_sub_sqrt_one_sub_sq` — Legendre pairs for
  `x ↦ arcsin √x` on `(0, 1 / 2)` and `(1 / 2, 1)`, and convex Legendre pair for
  `x ↦ arcsin x - √(1 - x ^ 2)` on `(-1, 1)` and `(0, ∞)`.
* `LegendreTransform.arcsin_tanh_eq_arctan_sinh`,
  `LegendreTransform.isLegendrePairOn_arcsin_tanh_Iio`,
  `LegendreTransform.isLegendrePairOn_arcsin_tanh_Ioi` — Gudermannian identity and ray Legendre
  pairs for `x ↦ arcsin (tanh x)` on `(-∞, 0)` and `(0, ∞)` with slope domain `(0, 1)`.

## Source correspondence

* Table 1, Part IV, `IV.13`–`IV.15` (`\ln \sin x`, `\ln \cos x`, `\ln \tan x`, lines 900–906):
  `LegendreTransform.log_sin_eq_neg_log_one_div_sin`,
  `LegendreTransform.isLegendrePairOn_log_sin`,
  `LegendreTransform.isConcaveLegendreOn_log_sin`,
  `LegendreTransform.log_cos_eq_neg_log_one_div_cos`,
  `LegendreTransform.isLegendrePairOn_log_cos_Ioo_neg`,
  `LegendreTransform.isLegendrePairOn_log_cos_Ioo_pos`,
  `LegendreTransform.log_tan_eq_neg_log_cot`,
  `LegendreTransform.isLegendrePairOn_log_tan_Ioo_lt`,
  `LegendreTransform.isLegendrePairOn_log_tan_Ioo_gt`.
* Table 1, Part IV, `IV.16`–`IV.17` (`\frac{x}{2}(\sin\ln x \pm \cos\ln x)`, lines 908–909):
  `LegendreTransform.isLegendrePairOn_half_mul_sin_log_add_cos_log`,
  `LegendreTransform.isConcaveLegendreOn_half_mul_sin_log_add_cos_log`,
  `LegendreTransform.isLegendrePairOn_half_mul_sin_log_sub_cos_log`,
  `LegendreTransform.isConvexLegendreOn_half_mul_sin_log_sub_cos_log`.
* Table 1, Part IV, `IV.18`–`IV.20` (`\mathrm{Sin}\,x`, `\mathrm{Cos}\,x`, `\mathrm{Tan}\,x`,
  lines 911–912 and 924–928):
  `LegendreTransform.isLegendrePairOn_arcsin_Ioo_neg`,
  `LegendreTransform.isLegendrePairOn_arcsin_Ioo_pos`,
  `LegendreTransform.isLegendrePairOn_arccos_Ioo_neg`,
  `LegendreTransform.isLegendrePairOn_arccos_Ioo_pos`,
  `LegendreTransform.isLegendrePairOn_arctan_Iio`,
  `LegendreTransform.isLegendrePairOn_arctan_Ioi`.
* Table 1, Part IV, `IV.21`–`IV.23` (`\mathrm{Sin}\sqrt{x}`, `\mathrm{Sin}\,x - \sqrt{1 - x^2}`,
  `\mathrm{Sin}\tanh x = \mathrm{Tan}\sinh x`, lines 930–936):
  `LegendreTransform.isLegendrePairOn_arcsin_sqrt_Ioo_lt`,
  `LegendreTransform.isLegendrePairOn_arcsin_sqrt_Ioo_gt`,
  `LegendreTransform.isLegendrePairOn_arcsin_sub_sqrt_one_sub_sq`,
  `LegendreTransform.isConvexLegendreOn_arcsin_sub_sqrt_one_sub_sq`,
  `LegendreTransform.arcsin_tanh_eq_arctan_sinh`,
  `LegendreTransform.isLegendrePairOn_arcsin_tanh_Iio`,
  `LegendreTransform.isLegendrePairOn_arcsin_tanh_Ioi`.
-/

public section

noncomputable section

namespace Papers.arxiv_2208_05043.LegendreTransform

/-! ### Internal symmetry and monotonicity-to-convexity helpers -/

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

private lemma isLegendrePairOn_of_even {f g g' : ℝ → ℝ} {U U' V V' : Set ℝ}
    (hpair : IsLegendrePairOn f g U V) (heven : ∀ x : ℝ, f (-x) = f x)
    (hU' : ∀ x : ℝ, x ∈ U' ↔ -x ∈ U) (hV' : ∀ m : ℝ, m ∈ V' ↔ -m ∈ V)
    (hg' : ∀ m ∈ V', g' m = g (-m)) :
    IsLegendrePairOn f g' U' V' := by
  have hderiv_odd : ∀ x ∈ U', HasDerivAt f (-deriv f (-x)) x := fun x hx ↦ by
    have hd := (hpair.hasDerivAt ((hU' x).mp hx)).comp x (hasDerivAt_id x).neg
    refine (hd.congr_deriv (by ring)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)
    simp [heven t]
  have hdeq : ∀ x ∈ U', deriv f x = -deriv f (-x) := fun x hx ↦ (hderiv_odd x hx).deriv
  have hmaps : Set.MapsTo (deriv f) U' V' := fun x hx ↦ by
    rw [hdeq x hx, hV', neg_neg]; exact hpair.bijOn_deriv.mapsTo ((hU' x).mp hx)
  refine isLegendrePairOn_iff.mpr
    ⟨fun x hx ↦ (hderiv_odd x hx).differentiableAt, ⟨hmaps, ?_, ?_⟩, fun x hx ↦ ?_⟩
  · intro x hx y hy hxy; rw [hdeq x hx, hdeq y hy, neg_inj] at hxy
    exact neg_inj.mp (hpair.bijOn_deriv.injOn ((hU' x).mp hx) ((hU' y).mp hy) hxy)
  · intro m hm
    obtain ⟨u, hu, hdu⟩ := hpair.bijOn_deriv.surjOn ((hV' m).mp hm)
    refine ⟨-u, (hU' (-u)).mpr (by simpa using hu), ?_⟩
    rw [hdeq (-u) ((hU' (-u)).mpr (by simpa using hu)), neg_neg, hdu, neg_neg]
  · have hxU : -x ∈ U := (hU' x).mp hx
    rw [hg' _ (hmaps hx), hdeq x hx, neg_neg, hpair.dual_deriv_eq hxU, heven x]; ring

private lemma isLegendrePairOn_const_sub {f f₂ g g' : ℝ → ℝ} {U V V' : Set ℝ} (c : ℝ)
    (hpair : IsLegendrePairOn f g U V) (hf₂ : ∀ x : ℝ, f₂ x = c - f x)
    (hV' : ∀ m : ℝ, m ∈ V' ↔ -m ∈ V) (hg' : ∀ m ∈ V', g' m = -g (-m) - c) :
    IsLegendrePairOn f₂ g' U V' := by
  have hderiv : ∀ x ∈ U, HasDerivAt f₂ (-deriv f x) x := fun x hx ↦
    ((hpair.hasDerivAt hx).const_sub c).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t ↦ hf₂ t)
  have hdeq : ∀ x ∈ U, deriv f₂ x = -deriv f x := fun x hx ↦ (hderiv x hx).deriv
  have hmaps : Set.MapsTo (deriv f₂) U V' := fun x hx ↦ by
    rw [hdeq x hx, hV', neg_neg]; exact hpair.bijOn_deriv.mapsTo hx
  refine isLegendrePairOn_iff.mpr
    ⟨fun x hx ↦ (hderiv x hx).differentiableAt, ⟨hmaps, ?_, ?_⟩, fun x hx ↦ ?_⟩
  · intro x hx y hy hxy; rw [hdeq x hx, hdeq y hy, neg_inj] at hxy
    exact hpair.bijOn_deriv.injOn hx hy hxy
  · intro m hm
    obtain ⟨x, hx, hdx⟩ := hpair.bijOn_deriv.surjOn ((hV' m).mp hm)
    exact ⟨x, hx, by rw [hdeq x hx, hdx, neg_neg]⟩
  · rw [hg' _ (hmaps hx), hdeq x hx, neg_neg, hpair.dual_deriv_eq hx, hf₂ x]; ring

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

/-! ### Logarithmic-trigonometric compositions: `log ∘ sin`, `log ∘ cos`, and `log ∘ tan` -/

/-- Reciprocal-sine logarithm identity `log (sin x) = -log (1 / sin x)` for all `x : ℝ`. -/
theorem log_sin_eq_neg_log_one_div_sin (x : ℝ) :
    Real.log (Real.sin x) = -Real.log (1 / Real.sin x) := by
  rw [one_div, Real.log_inv, neg_neg]

private lemma hasDerivAt_log_sin {x : ℝ} (hx : x ∈ Set.Ioo 0 (Real.pi / 2)) :
    HasDerivAt (fun t : ℝ ↦ Real.log (Real.sin t)) (Real.cos x / Real.sin x) x :=
  (Real.hasDerivAt_sin x).log
    (Real.sin_pos_of_pos_of_lt_pi hx.1 (hx.2.trans (half_lt_self Real.pi_pos))).ne'

private lemma one_div_sqrt_one_add_sq_mem_Ioo {m : ℝ} (hm : m ≠ 0) :
    1 / √(1 + m ^ 2) ∈ Set.Ioo (0 : ℝ) 1 := by
  have hm2 : 0 < m ^ 2 := sq_pos_of_ne_zero hm
  have hgt1 : 1 < √(1 + m ^ 2) := by
    simpa using Real.sqrt_lt_sqrt zero_le_one (by linarith : (1 : ℝ) < 1 + m ^ 2)
  exact ⟨div_pos one_pos (zero_lt_one.trans hgt1), (div_lt_one (zero_lt_one.trans hgt1)).mpr hgt1⟩

/-- Classical Legendre-transformation pair for `x ↦ log (sin x)` on `(0, π / 2)` and
`m ↦ m * arcsin (1 / √(1 + m ^ 2)) + log √(1 + m ^ 2)` on `(0, ∞)`. -/
theorem isLegendrePairOn_log_sin :
    IsLegendrePairOn (fun x ↦ Real.log (Real.sin x))
      (fun m ↦ m * Real.arcsin (1 / √(1 + m ^ 2)) + Real.log √(1 + m ^ 2))
      (Set.Ioo 0 (Real.pi / 2)) (Set.Ioi 0) := by
  refine IsLegendrePairOn.of_hasDerivAt_inv_dual
    (f' := fun x ↦ Real.cos x / Real.sin x) (xInv := fun m ↦ Real.arcsin (1 / √(1 + m ^ 2)))
    (fun _ hx ↦ hasDerivAt_log_sin hx) (fun x hx ↦ ?_) (fun m hm ↦ ?_)
    (fun x hx ↦ ?_) (fun m hm ↦ ?_) (fun m hm ↦ ?_)
  · exact div_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1, Real.pi_pos], hx.2⟩)
      (Real.sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2, Real.pi_pos]))
  · have hu := one_div_sqrt_one_add_sq_mem_Ioo (Set.mem_Ioi.mp hm).ne'
    exact ⟨Real.arcsin_pos.mpr hu.1, Real.arcsin_lt_pi_div_two.mpr hu.2⟩
  · have hs_pos : 0 < Real.sin x :=
      Real.sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2, Real.pi_pos])
    have hsum : 1 + (Real.cos x / Real.sin x) ^ 2 = (1 / Real.sin x) ^ 2 := by
      field_simp [hs_pos.ne']; linarith [Real.sin_sq_add_cos_sq x]
    rw [hsum, Real.sqrt_sq (by positivity), one_div_one_div,
      Real.arcsin_sin (by linarith [hx.1, Real.pi_pos]) hx.2.le]
  · have hu := one_div_sqrt_one_add_sq_mem_Ioo (Set.mem_Ioi.mp hm).ne'
    have hr_pos : 0 < √(1 + m ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have hsub : 1 - (1 / √(1 + m ^ 2)) ^ 2 = (m / √(1 + m ^ 2)) ^ 2 := by
      rw [div_pow, div_pow, one_pow, Real.sq_sqrt (by positivity)]; field_simp [hr_pos.ne']; ring
    rw [Real.cos_arcsin, Real.sin_arcsin (by linarith [hu.1]) hu.2.le, hsub,
      Real.sqrt_sq (div_nonneg (Set.mem_Ioi.mp hm).le hr_pos.le)]; field_simp [hr_pos.ne']
  · have hu := one_div_sqrt_one_add_sq_mem_Ioo (Set.mem_Ioi.mp hm).ne'
    rw [Real.sin_arcsin (by linarith [hu.1]) hu.2.le, one_div, Real.log_inv]; ring

/-- Variational concave Legendre–Fenchel pair for `x ↦ log (sin x)` on `(0, π / 2)` and
`(0, ∞)`. -/
theorem isConcaveLegendreOn_log_sin :
    IsConcaveLegendreOn (fun x ↦ Real.log (Real.sin x))
      (fun m ↦ m * Real.arcsin (1 / √(1 + m ^ 2)) + Real.log √(1 + m ^ 2))
      (Set.Ioo 0 (Real.pi / 2)) (Set.Ioi 0) := by
  refine isConcaveLegendreOn_of_antitoneOn isLegendrePairOn_log_sin isOpen_Ioo (convex_Ioo _ _)
    ⟨Real.pi / 4, by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    (fun _ hx ↦ hasDerivAt_log_sin hx) fun x hx y hy hxy ↦ ?_
  have htx_pos : 0 < Real.tan x :=
    Real.tan_pos_of_pos_of_lt_pi_div_two hx.1 hx.2
  have htan_le : Real.tan x ≤ Real.tan y :=
    Real.strictMonoOn_tan.monotoneOn ⟨by linarith [hx.1, Real.pi_pos], hx.2⟩
      ⟨by linarith [hy.1, Real.pi_pos], hy.2⟩ hxy
  have hcot : ∀ t : ℝ, Real.cos t / Real.sin t = (Real.tan t)⁻¹ := fun t ↦ by
    rw [Real.tan_eq_sin_div_cos, inv_div]
  rw [hcot x, hcot y]
  exact inv_anti₀ htx_pos htan_le

/-- Reciprocal-cosine logarithm identity `log (cos x) = -log (1 / cos x)` for all `x : ℝ`. -/
theorem log_cos_eq_neg_log_one_div_cos (x : ℝ) :
    Real.log (Real.cos x) = -Real.log (1 / Real.cos x) := by
  rw [one_div, Real.log_inv, neg_neg]

private lemma hasDerivAt_log_cos {x : ℝ} (hx : x ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    HasDerivAt (fun t : ℝ ↦ Real.log (Real.cos t)) (-Real.tan x) x :=
  ((Real.hasDerivAt_cos x).log (Real.cos_pos_of_mem_Ioo hx).ne').congr_deriv
    (by rw [Real.tan_eq_sin_div_cos, neg_div])

/-- Classical Legendre-transformation pair for `x ↦ log (cos x)` on `(-π / 2, 0)` and
`m ↦ -m * arccos (1 / √(1 + m ^ 2)) + log √(1 + m ^ 2)` on `(0, ∞)`. -/
theorem isLegendrePairOn_log_cos_Ioo_neg :
    IsLegendrePairOn (fun x ↦ Real.log (Real.cos x))
      (fun m ↦ -m * Real.arccos (1 / √(1 + m ^ 2)) + Real.log √(1 + m ^ 2))
      (Set.Ioo (-(Real.pi / 2)) 0) (Set.Ioi 0) := by
  refine IsLegendrePairOn.of_hasDerivAt_inv_dual
    (f' := fun x ↦ -Real.tan x) (xInv := fun m ↦ -Real.arccos (1 / √(1 + m ^ 2)))
    (fun _ hx ↦ hasDerivAt_log_cos ⟨hx.1, hx.2.trans (half_pos Real.pi_pos)⟩)
    (fun x hx ↦ ?_) (fun m hm ↦ ?_) (fun x hx ↦ ?_) (fun m hm ↦ ?_) (fun m hm ↦ ?_)
  · have hpos : 0 < Real.tan (-x) :=
      Real.tan_pos_of_pos_of_lt_pi_div_two (by linarith [hx.2]) (by linarith [hx.1])
    rwa [Real.tan_neg] at hpos
  · have hu := one_div_sqrt_one_add_sq_mem_Ioo (Set.mem_Ioi.mp hm).ne'
    exact ⟨neg_lt_neg (Real.arccos_lt_pi_div_two.mpr hu.1),
      neg_neg_of_pos (Real.arccos_pos.mpr hu.2)⟩
  · have hc_pos : 0 < Real.cos x :=
      Real.cos_pos_of_mem_Ioo ⟨hx.1, hx.2.trans (half_pos Real.pi_pos)⟩
    have hsum : 1 + (-Real.tan x) ^ 2 = (1 / Real.cos x) ^ 2 := by
      rw [neg_sq, Real.tan_eq_sin_div_cos, div_pow, one_div, inv_pow]
      field_simp [hc_pos.ne']; linarith [Real.sin_sq_add_cos_sq x]
    rw [hsum, Real.sqrt_sq (by positivity), one_div_one_div, ← Real.cos_neg x,
      Real.arccos_cos (by linarith [hx.2]) (by linarith [hx.1, Real.pi_pos]), neg_neg]
  · have hr_pos : 0 < √(1 + m ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have hsub : 1 - (1 / √(1 + m ^ 2)) ^ 2 = (m / √(1 + m ^ 2)) ^ 2 := by
      rw [div_pow, div_pow, one_pow, Real.sq_sqrt (by positivity)]; field_simp [hr_pos.ne']; ring
    rw [Real.tan_neg, neg_neg, Real.tan_arccos, hsub,
      Real.sqrt_sq (div_nonneg (Set.mem_Ioi.mp hm).le hr_pos.le)]; field_simp [hr_pos.ne']
  · have hu := one_div_sqrt_one_add_sq_mem_Ioo (Set.mem_Ioi.mp hm).ne'
    rw [Real.cos_neg, Real.cos_arccos (by linarith [hu.1]) hu.2.le, one_div, Real.log_inv]; ring

/-- Classical Legendre-transformation pair for `x ↦ log (cos x)` on `(0, π / 2)` and
`m ↦ m * arccos (1 / √(1 + m ^ 2)) + log √(1 + m ^ 2)` on `(-∞, 0)`. -/
theorem isLegendrePairOn_log_cos_Ioo_pos :
    IsLegendrePairOn (fun x ↦ Real.log (Real.cos x))
      (fun m ↦ m * Real.arccos (1 / √(1 + m ^ 2)) + Real.log √(1 + m ^ 2))
      (Set.Ioo 0 (Real.pi / 2)) (Set.Iio 0) :=
  isLegendrePairOn_of_even isLegendrePairOn_log_cos_Ioo_neg
    (fun x ↦ by rw [Real.cos_neg])
    (fun x ↦ ⟨fun hx ↦ ⟨by linarith [hx.2], by linarith [hx.1]⟩,
      fun hx ↦ ⟨by linarith [hx.2], by linarith [hx.1]⟩⟩)
    (fun m ↦ by simp) (fun m _ ↦ by rw [neg_sq]; ring)

/-- Reciprocal-tangent logarithm identity `log (tan x) = -log (cot x)` for all `x : ℝ`. -/
theorem log_tan_eq_neg_log_cot (x : ℝ) :
    Real.log (Real.tan x) = -Real.log (Real.cot x) := by
  rw [← Real.tan_inv_eq_cot, Real.log_inv, neg_neg]

private lemma hasDerivAt_log_tan {x : ℝ} (hx : x ∈ Set.Ioo 0 (Real.pi / 2)) :
    HasDerivAt (fun t : ℝ ↦ Real.log (Real.tan t)) ((1 + Real.tan x ^ 2) / Real.tan x) x := by
  have hc_pos : 0 < Real.cos x :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1, Real.pi_pos], hx.2⟩
  have ht_pos : 0 < Real.tan x := Real.tan_pos_of_pos_of_lt_pi_div_two hx.1 hx.2
  have hsec : 1 / Real.cos x ^ 2 = 1 + Real.tan x ^ 2 := by
    rw [Real.tan_eq_sin_div_cos]; field_simp [hc_pos.ne']; linarith [Real.sin_sq_add_cos_sq x]
  exact ((Real.hasDerivAt_tan hc_pos.ne').log ht_pos.ne').congr_deriv (by rw [hsec])

/-- Classical Legendre-transformation pair for `x ↦ log (tan x)` on `(0, π / 4)` and
`m ↦ m * arctan ((m - √(m ^ 2 - 4)) / 2) - log ((m - √(m ^ 2 - 4)) / 2)` on `(2, ∞)`. -/
theorem isLegendrePairOn_log_tan_Ioo_lt :
    IsLegendrePairOn (fun x ↦ Real.log (Real.tan x))
      (fun m ↦ m * Real.arctan ((m - √(m ^ 2 - 4)) / 2) - Real.log ((m - √(m ^ 2 - 4)) / 2))
      (Set.Ioo 0 (Real.pi / 4)) (Set.Ioi 2) := by
  refine IsLegendrePairOn.of_hasDerivAt_inv_dual
    (f' := fun x ↦ (1 + Real.tan x ^ 2) / Real.tan x)
    (xInv := fun m ↦ Real.arctan ((m - √(m ^ 2 - 4)) / 2))
    (fun _ hx ↦ hasDerivAt_log_tan ⟨hx.1, by linarith [hx.2, Real.pi_pos]⟩)
    (fun x hx ↦ ?_) (fun m hm ↦ ?_) (fun x hx ↦ ?_) (fun m hm ↦ ?_)
    (fun _ _ ↦ by rw [Real.tan_arctan])
  · have ht_pos : 0 < Real.tan x :=
      Real.tan_pos_of_pos_of_lt_pi_div_two hx.1 (by linarith [hx.2, Real.pi_pos])
    have ht_lt1 : Real.tan x < 1 := by
      rw [← Real.tan_pi_div_four]
      exact Real.strictMonoOn_tan ⟨by linarith [hx.1, Real.pi_pos], by linarith [hx.2, Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hx.2
    rw [Set.mem_Ioi, lt_div_iff₀ ht_pos]
    nlinarith [sq_pos_of_pos (sub_pos.mpr ht_lt1)]
  · have hm2 : 2 < m := hm
    have hs_lt_m : √(m ^ 2 - 4) < m := by
      conv_rhs => rw [← Real.sqrt_sq (by linarith : 0 ≤ m)]
      exact Real.sqrt_lt_sqrt (by nlinarith) (by linarith)
    have hs_gt : m - 2 < √(m ^ 2 - 4) := by
      rw [← Real.sqrt_sq (by linarith : 0 ≤ m - 2)]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) (by nlinarith)
    have hr_pos : 0 < (m - √(m ^ 2 - 4)) / 2 := by linarith
    have hr_lt1 : (m - √(m ^ 2 - 4)) / 2 < 1 := by linarith
    exact ⟨Real.arctan_pos.mpr hr_pos,
      by rw [← Real.arctan_one]; exact Real.arctan_strictMono hr_lt1⟩
  · have ht_pos : 0 < Real.tan x :=
      Real.tan_pos_of_pos_of_lt_pi_div_two hx.1 (by linarith [hx.2, Real.pi_pos])
    have ht_lt1 : Real.tan x < 1 := by
      rw [← Real.tan_pi_div_four]
      exact Real.strictMonoOn_tan ⟨by linarith [hx.1, Real.pi_pos], by linarith [hx.2, Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hx.2
    have hrad : ((1 + Real.tan x ^ 2) / Real.tan x) ^ 2 - 4 =
        ((1 - Real.tan x ^ 2) / Real.tan x) ^ 2 := by field_simp [ht_pos.ne']; ring
    have hnum_nn : 0 ≤ (1 - Real.tan x ^ 2) / Real.tan x :=
      div_nonneg (by nlinarith) ht_pos.le
    have hsimp : ((1 + Real.tan x ^ 2) / Real.tan x - (1 - Real.tan x ^ 2) / Real.tan x) / 2 =
        Real.tan x := by field_simp [ht_pos.ne']; ring
    rw [hrad, Real.sqrt_sq hnum_nn, hsimp,
      Real.arctan_tan (by linarith [hx.1, Real.pi_pos]) (by linarith [hx.2, Real.pi_pos])]
  · have hm2 : 2 < m := hm
    set s : ℝ := √(m ^ 2 - 4)
    have hs_sq : s ^ 2 = m ^ 2 - 4 := Real.sq_sqrt (by nlinarith)
    have hs_lt_m : s < m := by
      conv_rhs => rw [← Real.sqrt_sq (by linarith : 0 ≤ m)]
      exact Real.sqrt_lt_sqrt (by nlinarith) (by linarith)
    have hr_ne : (m - s) / 2 ≠ 0 := div_ne_zero (sub_ne_zero.mpr hs_lt_m.ne') two_ne_zero
    rw [Real.tan_arctan, div_eq_iff hr_ne]
    nlinarith [hs_sq]

/-- Classical Legendre-transformation pair for `x ↦ log (tan x)` on `(π / 4, π / 2)` and
`m ↦ m * arctan ((m + √(m ^ 2 - 4)) / 2) - log ((m + √(m ^ 2 - 4)) / 2)` on `(2, ∞)`. -/
theorem isLegendrePairOn_log_tan_Ioo_gt :
    IsLegendrePairOn (fun x ↦ Real.log (Real.tan x))
      (fun m ↦ m * Real.arctan ((m + √(m ^ 2 - 4)) / 2) - Real.log ((m + √(m ^ 2 - 4)) / 2))
      (Set.Ioo (Real.pi / 4) (Real.pi / 2)) (Set.Ioi 2) := by
  refine IsLegendrePairOn.of_hasDerivAt_inv_dual
    (f' := fun x ↦ (1 + Real.tan x ^ 2) / Real.tan x)
    (xInv := fun m ↦ Real.arctan ((m + √(m ^ 2 - 4)) / 2))
    (fun _ hx ↦ hasDerivAt_log_tan ⟨by linarith [hx.1, Real.pi_pos], hx.2⟩)
    (fun x hx ↦ ?_) (fun m hm ↦ ?_) (fun x hx ↦ ?_) (fun m hm ↦ ?_)
    (fun _ _ ↦ by rw [Real.tan_arctan])
  · have ht_gt1 : 1 < Real.tan x := by
      rw [← Real.tan_pi_div_four]
      exact Real.strictMonoOn_tan ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        ⟨by linarith [hx.1, Real.pi_pos], hx.2⟩ hx.1
    rw [Set.mem_Ioi, lt_div_iff₀ (zero_lt_one.trans ht_gt1)]
    nlinarith [sq_pos_of_pos (sub_pos.mpr ht_gt1)]
  · have hm2 : 2 < m := hm
    have hs_pos : 0 < √(m ^ 2 - 4) := Real.sqrt_pos.mpr (by nlinarith)
    have hr_gt1 : 1 < (m + √(m ^ 2 - 4)) / 2 := by linarith
    exact ⟨by rw [← Real.arctan_one]; exact Real.arctan_strictMono hr_gt1,
      Real.arctan_lt_pi_div_two _⟩
  · have ht_gt1 : 1 < Real.tan x := by
      rw [← Real.tan_pi_div_four]
      exact Real.strictMonoOn_tan ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        ⟨by linarith [hx.1, Real.pi_pos], hx.2⟩ hx.1
    have ht_pos : 0 < Real.tan x := zero_lt_one.trans ht_gt1
    have hrad : ((1 + Real.tan x ^ 2) / Real.tan x) ^ 2 - 4 =
        ((Real.tan x ^ 2 - 1) / Real.tan x) ^ 2 := by field_simp [ht_pos.ne']; ring
    have hnum_nn : 0 ≤ (Real.tan x ^ 2 - 1) / Real.tan x :=
      div_nonneg (by nlinarith) ht_pos.le
    have hsimp : ((1 + Real.tan x ^ 2) / Real.tan x + (Real.tan x ^ 2 - 1) / Real.tan x) / 2 =
        Real.tan x := by field_simp [ht_pos.ne']; ring
    rw [hrad, Real.sqrt_sq hnum_nn, hsimp,
      Real.arctan_tan (by linarith [hx.1, Real.pi_pos]) hx.2]
  · have hm2 : 2 < m := hm
    set s : ℝ := √(m ^ 2 - 4)
    have hs_sq : s ^ 2 = m ^ 2 - 4 := Real.sq_sqrt (by nlinarith)
    have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
    have hr_ne : (m + s) / 2 ≠ 0 := by positivity
    rw [Real.tan_arctan, div_eq_iff hr_ne]
    nlinarith [hs_sq]

/-! ### Logarithmic-oscillatory products: `(x / 2) * (sin (log x) ± cos (log x))` -/

private lemma hasDerivAt_half_mul_sin_log_add_cos_log {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ ↦ (t / 2) * (Real.sin (Real.log t) + Real.cos (Real.log t)))
      (Real.cos (Real.log x)) x := by
  have hd_log := Real.hasDerivAt_log hx.ne'
  have hd_sum := hd_log.sin.add hd_log.cos
  refine (((hasDerivAt_id x).div_const 2).mul hd_sum).congr_deriv ?_
  simp only [Pi.add_apply, id_eq]; field_simp [hx.ne']; ring

/-- Classical Legendre-transformation pair for
`x ↦ (x / 2) * (sin (log x) + cos (log x))` on `(1, exp π)` and
`m ↦ (1 / 2) * exp (arccos m) * (m - √(1 - m ^ 2))` on `(-1, 1)`. -/
theorem isLegendrePairOn_half_mul_sin_log_add_cos_log :
    IsLegendrePairOn (fun x ↦ (x / 2) * (Real.sin (Real.log x) + Real.cos (Real.log x)))
      (fun m ↦ (1 / 2) * Real.exp (Real.arccos m) * (m - √(1 - m ^ 2)))
      (Set.Ioo 1 (Real.exp Real.pi)) (Set.Ioo (-1) 1) := by
  refine IsLegendrePairOn.of_hasDerivAt_inv_dual
    (f' := fun x ↦ Real.cos (Real.log x)) (xInv := fun m ↦ Real.exp (Real.arccos m))
    (fun _ hx ↦ hasDerivAt_half_mul_sin_log_add_cos_log (zero_lt_one.trans hx.1))
    (fun x hx ↦ ?_) (fun m hm ↦ ?_) (fun x hx ↦ ?_)
    (fun m hm ↦ by rw [Real.log_exp, Real.cos_arccos hm.1.le hm.2.le])
    (fun m hm ↦ ?_)
  · refine Real.mapsTo_cos_Ioo ⟨Real.log_pos hx.1, ?_⟩
    exact (Real.log_lt_log_iff (zero_lt_one.trans hx.1) (Real.exp_pos Real.pi)).mpr hx.2 |>.trans_eq
      (Real.log_exp Real.pi)
  · exact ⟨Real.one_lt_exp_iff.mpr (Real.arccos_pos.mpr hm.2),
      Real.exp_lt_exp.mpr (Real.arccos_lt_pi.mpr hm.1)⟩
  · have hx_pos : 0 < x := zero_lt_one.trans hx.1
    have hlog_lt : Real.log x < Real.pi := by
      have h := Real.log_lt_log hx_pos hx.2; rwa [Real.log_exp] at h
    rw [Real.arccos_cos (Real.log_pos hx.1).le hlog_lt.le, Real.exp_log hx_pos]
  · rw [Real.log_exp, Real.sin_arccos, Real.cos_arccos hm.1.le hm.2.le]; ring

/-- Variational concave Legendre–Fenchel pair for
`x ↦ (x / 2) * (sin (log x) + cos (log x))` on `(1, exp π)` and `(-1, 1)`. -/
theorem isConcaveLegendreOn_half_mul_sin_log_add_cos_log :
    IsConcaveLegendreOn (fun x ↦ (x / 2) * (Real.sin (Real.log x) + Real.cos (Real.log x)))
      (fun m ↦ (1 / 2) * Real.exp (Real.arccos m) * (m - √(1 - m ^ 2)))
      (Set.Ioo 1 (Real.exp Real.pi)) (Set.Ioo (-1) 1) := by
  refine isConcaveLegendreOn_of_antitoneOn isLegendrePairOn_half_mul_sin_log_add_cos_log
    isOpen_Ioo (convex_Ioo _ _)
    ⟨Real.exp (Real.pi / 2), Real.one_lt_exp_iff.mpr (half_pos Real.pi_pos),
      Real.exp_lt_exp.mpr (half_lt_self Real.pi_pos)⟩
    (fun _ hx ↦ hasDerivAt_half_mul_sin_log_add_cos_log (zero_lt_one.trans hx.1))
    fun x hx y hy hxy ↦ ?_
  have hx_pos : 0 < x := zero_lt_one.trans hx.1
  have hy_pos : 0 < y := zero_lt_one.trans hy.1
  have hlx : Real.log x ∈ Set.Icc 0 Real.pi :=
    ⟨(Real.log_pos hx.1).le, (Real.log_exp Real.pi ▸ Real.log_lt_log hx_pos hx.2).le⟩
  have hly : Real.log y ∈ Set.Icc 0 Real.pi :=
    ⟨(Real.log_pos hy.1).le, (Real.log_exp Real.pi ▸ Real.log_lt_log hy_pos hy.2).le⟩
  exact Real.strictAntiOn_cos.antitoneOn hlx hly (Real.log_le_log hx_pos hxy)

private lemma hasDerivAt_half_mul_sin_log_sub_cos_log {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ ↦ (t / 2) * (Real.sin (Real.log t) - Real.cos (Real.log t)))
      (Real.sin (Real.log x)) x := by
  have hd_log := Real.hasDerivAt_log hx.ne'
  have hd_diff := hd_log.sin.sub hd_log.cos
  refine (((hasDerivAt_id x).div_const 2).mul hd_diff).congr_deriv ?_
  simp only [Pi.sub_apply, id_eq]; field_simp [hx.ne']; ring

/-- Classical Legendre-transformation pair for
`x ↦ (x / 2) * (sin (log x) - cos (log x))` on `(exp (-π / 2), exp (π / 2))` and
`m ↦ (1 / 2) * exp (arcsin m) * (m + √(1 - m ^ 2))` on `(-1, 1)`. -/
theorem isLegendrePairOn_half_mul_sin_log_sub_cos_log :
    IsLegendrePairOn (fun x ↦ (x / 2) * (Real.sin (Real.log x) - Real.cos (Real.log x)))
      (fun m ↦ (1 / 2) * Real.exp (Real.arcsin m) * (m + √(1 - m ^ 2)))
      (Set.Ioo (Real.exp (-(Real.pi / 2))) (Real.exp (Real.pi / 2))) (Set.Ioo (-1) 1) := by
  refine IsLegendrePairOn.of_hasDerivAt_inv_dual
    (f' := fun x ↦ Real.sin (Real.log x)) (xInv := fun m ↦ Real.exp (Real.arcsin m))
    (fun _ hx ↦ hasDerivAt_half_mul_sin_log_sub_cos_log ((Real.exp_pos _).trans hx.1))
    (fun x hx ↦ ?_) (fun m hm ↦ ?_) (fun x hx ↦ ?_)
    (fun m hm ↦ by rw [Real.log_exp, Real.sin_arcsin hm.1.le hm.2.le])
    (fun m hm ↦ ?_)
  · have hx_pos : 0 < x := (Real.exp_pos _).trans hx.1
    exact Real.mapsTo_sin_Ioo
      ⟨Real.log_exp (-(Real.pi / 2)) ▸ Real.log_lt_log (Real.exp_pos _) hx.1,
        Real.log_exp (Real.pi / 2) ▸ Real.log_lt_log hx_pos hx.2⟩
  · exact ⟨Real.exp_lt_exp.mpr (Real.neg_pi_div_two_lt_arcsin.mpr hm.1),
      Real.exp_lt_exp.mpr (Real.arcsin_lt_pi_div_two.mpr hm.2)⟩
  · have hx_pos : 0 < x := (Real.exp_pos _).trans hx.1
    have hl1 : -(Real.pi / 2) < Real.log x :=
      Real.log_exp (-(Real.pi / 2)) ▸ Real.log_lt_log (Real.exp_pos _) hx.1
    have hl2 : Real.log x < Real.pi / 2 :=
      Real.log_exp (Real.pi / 2) ▸ Real.log_lt_log hx_pos hx.2
    rw [Real.arcsin_sin hl1.le hl2.le, Real.exp_log hx_pos]
  · rw [Real.log_exp, Real.sin_arcsin hm.1.le hm.2.le, Real.cos_arcsin]; ring

/-- Variational convex Legendre–Fenchel pair for
`x ↦ (x / 2) * (sin (log x) - cos (log x))` on `(exp (-π / 2), exp (π / 2))` and `(-1, 1)`. -/
theorem isConvexLegendreOn_half_mul_sin_log_sub_cos_log :
    IsConvexLegendreOn (fun x ↦ (x / 2) * (Real.sin (Real.log x) - Real.cos (Real.log x)))
      (fun m ↦ (1 / 2) * Real.exp (Real.arcsin m) * (m + √(1 - m ^ 2)))
      (Set.Ioo (Real.exp (-(Real.pi / 2))) (Real.exp (Real.pi / 2))) (Set.Ioo (-1) 1) := by
  refine isConvexLegendreOn_of_monotoneOn isLegendrePairOn_half_mul_sin_log_sub_cos_log
    isOpen_Ioo (convex_Ioo _ _)
    ⟨1, Real.exp_lt_one_iff.mpr (by linarith [Real.pi_pos]),
      Real.one_lt_exp_iff.mpr (half_pos Real.pi_pos)⟩
    (fun _ hx ↦ hasDerivAt_half_mul_sin_log_sub_cos_log ((Real.exp_pos _).trans hx.1))
    fun x hx y hy hxy ↦ ?_
  have hx_pos : 0 < x := (Real.exp_pos _).trans hx.1
  have hy_pos : 0 < y := (Real.exp_pos _).trans hy.1
  have hlx : Real.log x ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨(Real.log_exp (-(Real.pi / 2)) ▸ Real.log_lt_log (Real.exp_pos _) hx.1).le,
      (Real.log_exp (Real.pi / 2) ▸ Real.log_lt_log hx_pos hx.2).le⟩
  have hly : Real.log y ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨(Real.log_exp (-(Real.pi / 2)) ▸ Real.log_lt_log (Real.exp_pos _) hy.1).le,
      (Real.log_exp (Real.pi / 2) ▸ Real.log_lt_log hy_pos hy.2).le⟩
  exact Real.strictMonoOn_sin.monotoneOn hlx hly (Real.log_le_log hx_pos hxy)

/-! ### Inverse trigonometric functions: `arcsin`, `arccos`, and `arctan` -/

/-- Classical Legendre-transformation pair for `Real.arcsin` on `(0, 1)` and
`m ↦ √(m ^ 2 - 1) - arcsin (√(m ^ 2 - 1) / m)` on `(1, ∞)`. -/
theorem isLegendrePairOn_arcsin_Ioo_pos :
    IsLegendrePairOn Real.arcsin (fun m ↦ √(m ^ 2 - 1) - Real.arcsin (√(m ^ 2 - 1) / m))
      (Set.Ioo 0 1) (Set.Ioi 1) := by
  refine IsLegendrePairOn.of_hasDerivAt_inv_dual
    (f' := fun x ↦ 1 / √(1 - x ^ 2)) (xInv := fun m ↦ √(m ^ 2 - 1) / m)
    (fun x hx ↦ Real.hasDerivAt_arcsin (by linarith [hx.1]) hx.2.ne)
    (fun x hx ↦ ?_) (fun m hm ↦ ?_) (fun x hx ↦ ?_) (fun m hm ↦ ?_) (fun m hm ↦ ?_)
  · have hpos : 0 < √(1 - x ^ 2) := Real.sqrt_pos.mpr (by nlinarith [hx.1, hx.2])
    have hlt1 : √(1 - x ^ 2) < 1 := by
      simpa using Real.sqrt_lt_sqrt (by nlinarith [hx.1, hx.2])
        (by nlinarith [sq_pos_of_pos hx.1] : 1 - x ^ 2 < 1)
    exact (one_lt_div hpos).mpr hlt1
  · have hm1 : 1 < m := hm
    have hs_lt : √(m ^ 2 - 1) < m := by
      conv_rhs => rw [← Real.sqrt_sq (by linarith : 0 ≤ m)]
      exact Real.sqrt_lt_sqrt (by nlinarith) (by linarith)
    exact ⟨div_pos (Real.sqrt_pos.mpr (by nlinarith)) (by linarith),
      (div_lt_one (by linarith)).mpr hs_lt⟩
  · have hd_pos : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    have hr_pos : 0 < √(1 - x ^ 2) := Real.sqrt_pos.mpr hd_pos
    have hsub : (1 / √(1 - x ^ 2)) ^ 2 - 1 = (x / √(1 - x ^ 2)) ^ 2 := by
      rw [div_pow, div_pow, one_pow, Real.sq_sqrt hd_pos.le]
      field_simp [hd_pos.ne']; ring
    rw [hsub, Real.sqrt_sq (div_nonneg hx.1.le hr_pos.le)]; field_simp [hr_pos.ne']
  · have hm1 : 1 < m := hm
    have hm_pos : 0 < m := zero_lt_one.trans hm1
    have hsub : 1 - (√(m ^ 2 - 1) / m) ^ 2 = (1 / m) ^ 2 := by
      rw [div_pow, Real.sq_sqrt (by nlinarith)]; field_simp [hm_pos.ne']; ring
    rw [hsub, Real.sqrt_sq (by positivity), one_div_one_div]
  · have hm_ne : m ≠ 0 := (zero_lt_one.trans (Set.mem_Ioi.mp hm)).ne'
    field_simp [hm_ne]

/-- Classical Legendre-transformation pair for `Real.arcsin` on `(-1, 0)` and
`m ↦ -√(m ^ 2 - 1) + arcsin (√(m ^ 2 - 1) / m)` on `(1, ∞)`. -/
theorem isLegendrePairOn_arcsin_Ioo_neg :
    IsLegendrePairOn Real.arcsin (fun m ↦ -√(m ^ 2 - 1) + Real.arcsin (√(m ^ 2 - 1) / m))
      (Set.Ioo (-1) 0) (Set.Ioi 1) :=
  isLegendrePairOn_of_odd isLegendrePairOn_arcsin_Ioo_pos Real.arcsin_neg
    (fun x ↦ ⟨fun hx ↦ ⟨by linarith [hx.2], by linarith [hx.1]⟩,
      fun hx ↦ ⟨by linarith [hx.2], by linarith [hx.1]⟩⟩)
    (fun _ _ ↦ by ring)

/-- Classical Legendre-transformation pair for `Real.arccos` on `(-1, 0)` and
`m ↦ √(m ^ 2 - 1) - arccos (√(m ^ 2 - 1) / m)` on `(-∞, -1)`. -/
theorem isLegendrePairOn_arccos_Ioo_neg :
    IsLegendrePairOn Real.arccos (fun m ↦ √(m ^ 2 - 1) - Real.arccos (√(m ^ 2 - 1) / m))
      (Set.Ioo (-1) 0) (Set.Iio (-1)) :=
  isLegendrePairOn_const_sub (Real.pi / 2) isLegendrePairOn_arcsin_Ioo_neg
    Real.arccos_eq_pi_div_two_sub_arcsin
    (fun m ↦ ⟨fun hm ↦ by rw [Set.mem_Ioi]; linarith [Set.mem_Iio.mp hm],
      fun hm ↦ by rw [Set.mem_Iio]; linarith [Set.mem_Ioi.mp hm]⟩)
    fun m _ ↦ by
      rw [neg_sq, div_neg, Real.arcsin_neg, Real.arccos_eq_pi_div_two_sub_arcsin]
      ring

/-- Classical Legendre-transformation pair for `Real.arccos` on `(0, 1)` and
`m ↦ -√(m ^ 2 - 1) - arccos (-√(m ^ 2 - 1) / m)` on `(-∞, -1)`. -/
theorem isLegendrePairOn_arccos_Ioo_pos :
    IsLegendrePairOn Real.arccos (fun m ↦ -√(m ^ 2 - 1) - Real.arccos (-√(m ^ 2 - 1) / m))
      (Set.Ioo 0 1) (Set.Iio (-1)) :=
  isLegendrePairOn_const_sub (Real.pi / 2) isLegendrePairOn_arcsin_Ioo_pos
    Real.arccos_eq_pi_div_two_sub_arcsin
    (fun m ↦ ⟨fun hm ↦ by rw [Set.mem_Ioi]; linarith [Set.mem_Iio.mp hm],
      fun hm ↦ by rw [Set.mem_Iio]; linarith [Set.mem_Ioi.mp hm]⟩)
    fun m _ ↦ by
      rw [neg_sq, div_neg, ← neg_div, Real.arccos_eq_pi_div_two_sub_arcsin]
      ring

/-- Classical Legendre-transformation pair for `Real.arctan` on `(0, ∞)` and
`m ↦ -arctan √((1 - m) / m) + √(m * (1 - m))` on `(0, 1)`. -/
theorem isLegendrePairOn_arctan_Ioi :
    IsLegendrePairOn Real.arctan (fun m ↦ -Real.arctan √((1 - m) / m) + √(m * (1 - m)))
      (Set.Ioi 0) (Set.Ioo 0 1) := by
  refine IsLegendrePairOn.of_hasDerivAt_inv_dual
    (f' := fun x ↦ 1 / (1 + x ^ 2)) (xInv := fun m ↦ √((1 - m) / m))
    (fun x _ ↦ Real.hasDerivAt_arctan x)
    (fun x hx ↦ ⟨by positivity, (div_lt_one (by positivity)).mpr (by nlinarith [sq_pos_of_pos hx])⟩)
    (fun m hm ↦ Real.sqrt_pos.mpr (div_pos (by linarith [hm.2]) hm.1))
    (fun x hx ↦ ?_) (fun m hm ↦ ?_) (fun m hm ↦ ?_)
  · have hquot : (1 - 1 / (1 + x ^ 2)) / (1 / (1 + x ^ 2)) = x ^ 2 := by
      field_simp [(by positivity : 1 + x ^ 2 ≠ 0)]; ring
    rw [hquot, Real.sqrt_sq (Set.mem_Ioi.mp hx).le]
  · have hm_pos : 0 < m := hm.1
    rw [Real.sq_sqrt (div_nonneg (by linarith [hm.2]) hm_pos.le)]
    field_simp [hm_pos.ne']; ring
  · have hm_pos : 0 < m := hm.1
    have hmul : m * √((1 - m) / m) = √(m * (1 - m)) := by
      calc m * √((1 - m) / m) = √(m ^ 2) * √((1 - m) / m) := by rw [Real.sqrt_sq hm_pos.le]
        _ = √(m ^ 2 * ((1 - m) / m)) := (Real.sqrt_mul (sq_nonneg m) _).symm
        _ = √(m * (1 - m)) := by congr 1; field_simp [hm_pos.ne']
    rw [hmul]; ring

/-- Classical Legendre-transformation pair for `Real.arctan` on `(-∞, 0)` and
`m ↦ arctan √((1 - m) / m) - √(m * (1 - m))` on `(0, 1)`. -/
theorem isLegendrePairOn_arctan_Iio :
    IsLegendrePairOn Real.arctan (fun m ↦ Real.arctan √((1 - m) / m) - √(m * (1 - m)))
      (Set.Iio 0) (Set.Ioo 0 1) :=
  isLegendrePairOn_of_odd isLegendrePairOn_arctan_Ioi Real.arctan_neg (fun x ↦ by simp)
    (fun _ _ ↦ by ring)

/-! ### Composite inverse trigonometric pairs and the Gudermannian -/

private lemma hasDerivAt_arcsin_sqrt {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun t : ℝ ↦ Real.arcsin √t) (1 / (2 * √(x * (1 - x)))) x := by
  have hs_pos : 0 < √x := Real.sqrt_pos.mpr hx.1
  have hs_lt1 : √x < 1 := by simpa using Real.sqrt_lt_sqrt hx.1.le hx.2
  have hd := (Real.hasDerivAt_arcsin (by linarith : √x ≠ -1) hs_lt1.ne).comp x
    (Real.hasDerivAt_sqrt hx.1.ne')
  refine hd.congr_deriv ?_
  have h1x_pos : 0 < √(1 - x) := Real.sqrt_pos.mpr (by linarith [hx.2])
  rw [Real.sq_sqrt hx.1.le, Real.sqrt_mul hx.1.le]
  field_simp [hs_pos.ne', h1x_pos.ne']

private lemma one_lt_deriv_arcsin_sqrt {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hne : x ≠ 1 / 2) :
    1 < 1 / (2 * √(x * (1 - x))) := by
  have hprod_pos : 0 < x * (1 - x) := mul_pos hx.1 (by linarith [hx.2])
  have hprod_lt : x * (1 - x) < (1 / 2 : ℝ) ^ 2 := by
    nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hne)]
  have hsqrt_lt : √(x * (1 - x)) < 1 / 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    exact Real.sqrt_lt_sqrt hprod_pos.le hprod_lt
  exact (one_lt_div (mul_pos two_pos (Real.sqrt_pos.mpr hprod_pos))).mpr (by linarith)

/-- Classical Legendre-transformation pair for `x ↦ arcsin √x` on `(0, 1 / 2)` and
`m ↦ (m - √(m ^ 2 - 1)) / 2 - arcsin √((m - √(m ^ 2 - 1)) / (2 * m))` on `(1, ∞)`. -/
theorem isLegendrePairOn_arcsin_sqrt_Ioo_lt :
    IsLegendrePairOn (fun x ↦ Real.arcsin √x)
      (fun m ↦ (m - √(m ^ 2 - 1)) / 2 - Real.arcsin √((m - √(m ^ 2 - 1)) / (2 * m)))
      (Set.Ioo 0 (1 / 2)) (Set.Ioi 1) := by
  refine IsLegendrePairOn.of_hasDerivAt_inv_dual
    (f' := fun x ↦ 1 / (2 * √(x * (1 - x))))
    (xInv := fun m ↦ (m - √(m ^ 2 - 1)) / (2 * m))
    (fun _ hx ↦ hasDerivAt_arcsin_sqrt ⟨hx.1, by linarith [hx.2]⟩)
    (fun _ hx ↦ one_lt_deriv_arcsin_sqrt ⟨hx.1, by linarith [hx.2]⟩ hx.2.ne)
    (fun m hm ↦ ?_) (fun x hx ↦ ?_) (fun m hm ↦ ?_) (fun m hm ↦ ?_)
  · have hm1 : 1 < m := hm
    have hs_pos : 0 < √(m ^ 2 - 1) := Real.sqrt_pos.mpr (by nlinarith)
    have hs_lt : √(m ^ 2 - 1) < m := by
      conv_rhs => rw [← Real.sqrt_sq (by linarith : 0 ≤ m)]
      exact Real.sqrt_lt_sqrt (by nlinarith) (by linarith)
    refine ⟨div_pos (by linarith) (by linarith), ?_⟩
    rw [div_lt_iff₀ (by linarith : 0 < 2 * m)]; linarith
  · have hr_pos : 0 < √(x * (1 - x)) := Real.sqrt_pos.mpr (mul_pos hx.1 (by linarith [hx.2]))
    have hr_sq : √(x * (1 - x)) ^ 2 = x * (1 - x) :=
      Real.sq_sqrt (mul_nonneg hx.1.le (by linarith [hx.2]))
    have hsub : (1 / (2 * √(x * (1 - x)))) ^ 2 - 1 =
        ((1 - 2 * x) / (2 * √(x * (1 - x)))) ^ 2 := by field_simp [hr_pos.ne']; nlinarith [hr_sq]
    rw [hsub, Real.sqrt_sq (div_nonneg (by linarith [hx.2]) (by positivity))]
    field_simp [hr_pos.ne']; ring
  · have hm_pos : 0 < m := zero_lt_one.trans hm
    have hs_sq : √(m ^ 2 - 1) ^ 2 = m ^ 2 - 1 := Real.sq_sqrt (by nlinarith [Set.mem_Ioi.mp hm])
    have hprod : ((m - √(m ^ 2 - 1)) / (2 * m)) * (1 - (m - √(m ^ 2 - 1)) / (2 * m)) =
        (1 / (2 * m)) ^ 2 := by field_simp [hm_pos.ne']; linear_combination -hs_sq
    rw [hprod, Real.sqrt_sq (by positivity)]; field_simp [hm_pos.ne']
  · congr 1; field_simp [(zero_lt_one.trans (Set.mem_Ioi.mp hm)).ne']

/-- Classical Legendre-transformation pair for `x ↦ arcsin √x` on `(1 / 2, 1)` and
`m ↦ (m + √(m ^ 2 - 1)) / 2 - arcsin √((m + √(m ^ 2 - 1)) / (2 * m))` on `(1, ∞)`. -/
theorem isLegendrePairOn_arcsin_sqrt_Ioo_gt :
    IsLegendrePairOn (fun x ↦ Real.arcsin √x)
      (fun m ↦ (m + √(m ^ 2 - 1)) / 2 - Real.arcsin √((m + √(m ^ 2 - 1)) / (2 * m)))
      (Set.Ioo (1 / 2) 1) (Set.Ioi 1) := by
  refine IsLegendrePairOn.of_hasDerivAt_inv_dual
    (f' := fun x ↦ 1 / (2 * √(x * (1 - x))))
    (xInv := fun m ↦ (m + √(m ^ 2 - 1)) / (2 * m))
    (fun _ hx ↦ hasDerivAt_arcsin_sqrt ⟨by linarith [hx.1], hx.2⟩)
    (fun _ hx ↦ one_lt_deriv_arcsin_sqrt ⟨by linarith [hx.1], hx.2⟩ hx.1.ne')
    (fun m hm ↦ ?_) (fun x hx ↦ ?_) (fun m hm ↦ ?_) (fun m hm ↦ ?_)
  · have hm1 : 1 < m := hm
    have hs_pos : 0 < √(m ^ 2 - 1) := Real.sqrt_pos.mpr (by nlinarith)
    have hs_lt : √(m ^ 2 - 1) < m := by
      conv_rhs => rw [← Real.sqrt_sq (by linarith : 0 ≤ m)]
      exact Real.sqrt_lt_sqrt (by nlinarith) (by linarith)
    refine ⟨?_, (div_lt_one (by linarith)).mpr (by linarith)⟩
    rw [lt_div_iff₀ (by linarith : 0 < 2 * m)]; linarith
  · have hr_pos : 0 < √(x * (1 - x)) :=
      Real.sqrt_pos.mpr (mul_pos (by linarith [hx.1]) (by linarith [hx.2]))
    have hr_sq : √(x * (1 - x)) ^ 2 = x * (1 - x) :=
      Real.sq_sqrt (mul_nonneg (by linarith [hx.1]) (by linarith [hx.2]))
    have hsub : (1 / (2 * √(x * (1 - x)))) ^ 2 - 1 =
        ((2 * x - 1) / (2 * √(x * (1 - x)))) ^ 2 := by field_simp [hr_pos.ne']; nlinarith [hr_sq]
    rw [hsub, Real.sqrt_sq (div_nonneg (by linarith [hx.1]) (by positivity))]
    field_simp [hr_pos.ne']; ring
  · have hm_pos : 0 < m := zero_lt_one.trans hm
    have hs_sq : √(m ^ 2 - 1) ^ 2 = m ^ 2 - 1 := Real.sq_sqrt (by nlinarith [Set.mem_Ioi.mp hm])
    have hprod : ((m + √(m ^ 2 - 1)) / (2 * m)) * (1 - (m + √(m ^ 2 - 1)) / (2 * m)) =
        (1 / (2 * m)) ^ 2 := by field_simp [hm_pos.ne']; linear_combination -hs_sq
    rw [hprod, Real.sqrt_sq (by positivity)]; field_simp [hm_pos.ne']
  · congr 1; field_simp [(zero_lt_one.trans (Set.mem_Ioi.mp hm)).ne']

private lemma hasDerivAt_arcsin_sub_sqrt_one_sub_sq {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun t : ℝ ↦ Real.arcsin t - √(1 - t ^ 2)) ((1 + x) / √(1 - x ^ 2)) x := by
  have hd_pos : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have hr_ne : √(1 - x ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hd_pos).ne'
  have hd_rad := ((hasDerivAt_pow 2 x).const_sub 1).sqrt hd_pos.ne'
  refine ((Real.hasDerivAt_arcsin hx.1.ne' hx.2.ne).sub hd_rad).congr_deriv ?_
  field_simp [hr_ne]; ring

/-- Classical Legendre-transformation pair for `x ↦ arcsin x - √(1 - x ^ 2)` on `(-1, 1)` and
`m ↦ m - arcsin ((m ^ 2 - 1) / (m ^ 2 + 1))` on `(0, ∞)`. -/
theorem isLegendrePairOn_arcsin_sub_sqrt_one_sub_sq :
    IsLegendrePairOn (fun x ↦ Real.arcsin x - √(1 - x ^ 2))
      (fun m ↦ m - Real.arcsin ((m ^ 2 - 1) / (m ^ 2 + 1)))
      (Set.Ioo (-1) 1) (Set.Ioi 0) := by
  have hrad : ∀ m : ℝ, 0 < m → √(1 - ((m ^ 2 - 1) / (m ^ 2 + 1)) ^ 2) = 2 * m / (m ^ 2 + 1) := by
    intro m hm
    have hsub : 1 - ((m ^ 2 - 1) / (m ^ 2 + 1)) ^ 2 = (2 * m / (m ^ 2 + 1)) ^ 2 := by
      field_simp [(by positivity : m ^ 2 + 1 ≠ 0)]; ring
    rw [hsub, Real.sqrt_sq (by positivity)]
  refine IsLegendrePairOn.of_hasDerivAt_inv_dual
    (f' := fun x ↦ (1 + x) / √(1 - x ^ 2)) (xInv := fun m ↦ (m ^ 2 - 1) / (m ^ 2 + 1))
    (fun _ hx ↦ hasDerivAt_arcsin_sub_sqrt_one_sub_sq hx)
    (fun x hx ↦ div_pos (by linarith [hx.1]) (Real.sqrt_pos.mpr (by nlinarith [hx.1, hx.2])))
    (fun m hm ↦ ⟨(lt_div_iff₀ (by positivity)).mpr (by linarith [sq_pos_of_pos hm]),
      (div_lt_one (by positivity)).mpr (by linarith [sq_pos_of_pos hm])⟩)
    (fun x hx ↦ ?_)
    (fun m hm ↦ by
      rw [hrad m hm]; field_simp [(Set.mem_Ioi.mp hm).ne', (by positivity : m ^ 2 + 1 ≠ 0)]; ring)
    (fun m hm ↦ by rw [hrad m hm]; field_simp [(by positivity : m ^ 2 + 1 ≠ 0)]; ring)
  have hd_pos : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have hsq : ((1 + x) / √(1 - x ^ 2)) ^ 2 = (1 + x) / (1 - x) := by
    rw [div_pow, Real.sq_sqrt hd_pos.le]
    field_simp [(by linarith [hx.2] : 1 - x ≠ 0), hd_pos.ne']; ring
  rw [hsq]; field_simp [(by linarith [hx.2] : 1 - x ≠ 0)]; ring

/-- Variational convex Legendre–Fenchel pair for `x ↦ arcsin x - √(1 - x ^ 2)` on `(-1, 1)` and
`(0, ∞)`. -/
theorem isConvexLegendreOn_arcsin_sub_sqrt_one_sub_sq :
    IsConvexLegendreOn (fun x ↦ Real.arcsin x - √(1 - x ^ 2))
      (fun m ↦ m - Real.arcsin ((m ^ 2 - 1) / (m ^ 2 + 1)))
      (Set.Ioo (-1) 1) (Set.Ioi 0) := by
  refine isConvexLegendreOn_of_monotoneOn isLegendrePairOn_arcsin_sub_sqrt_one_sub_sq isOpen_Ioo
    (convex_Ioo _ _) ⟨0, by norm_num, by norm_num⟩
    (fun _ hx ↦ hasDerivAt_arcsin_sub_sqrt_one_sub_sq hx) fun x hx y hy hxy ↦ ?_
  have hrew : ∀ t ∈ Set.Ioo (-1 : ℝ) 1, (1 + t) / √(1 - t ^ 2) = √((1 + t) / (1 - t)) := by
    intro t ht
    have h1t : 0 < 1 - t := by linarith [ht.2]
    have hd_pos : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    rw [← Real.sqrt_sq (div_nonneg (by linarith [ht.1]) (Real.sqrt_nonneg _))]
    congr 1; rw [div_pow, Real.sq_sqrt hd_pos.le]; field_simp [h1t.ne', hd_pos.ne']; ring
  rw [hrew x hx, hrew y hy]
  refine Real.sqrt_le_sqrt ?_
  rw [div_le_div_iff₀ (by linarith [hx.2]) (by linarith [hy.2])]
  nlinarith

/-- Global Gudermannian identity `arcsin (tanh x) = arctan (sinh x)` for all `x : ℝ`. -/
theorem arcsin_tanh_eq_arctan_sinh (x : ℝ) :
    Real.arcsin (Real.tanh x) = Real.arctan (Real.sinh x) := by
  have hc_sq : 1 + Real.sinh x ^ 2 = Real.cosh x ^ 2 := by linarith [Real.cosh_sq_sub_sinh_sq x]
  rw [Real.arctan_eq_arcsin, hc_sq, Real.sqrt_sq (Real.cosh_pos x).le, ← Real.tanh_eq_sinh_div_cosh]

private lemma hasDerivAt_arcsin_tanh (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.arcsin (Real.tanh t)) (1 / Real.cosh x) x := by
  have heq : (fun t : ℝ ↦ Real.arcsin (Real.tanh t)) = fun t : ℝ ↦ Real.arctan (Real.sinh t) :=
    funext arcsin_tanh_eq_arctan_sinh
  rw [heq]
  have hc_sq : 1 + Real.sinh x ^ 2 = Real.cosh x ^ 2 := by linarith [Real.cosh_sq_sub_sinh_sq x]
  refine (Real.hasDerivAt_sinh x).arctan.congr_deriv ?_
  rw [hc_sq]; field_simp [(Real.cosh_pos x).ne']

/-- Classical Legendre-transformation pair for the Gudermannian `x ↦ arcsin (tanh x)` on `(0, ∞)`
and `m ↦ m * log ((1 + √(1 - m ^ 2)) / m) - arcsin √(1 - m ^ 2)` on `(0, 1)`. -/
theorem isLegendrePairOn_arcsin_tanh_Ioi :
    IsLegendrePairOn (fun x ↦ Real.arcsin (Real.tanh x))
      (fun m ↦ m * Real.log ((1 + √(1 - m ^ 2)) / m) - Real.arcsin √(1 - m ^ 2))
      (Set.Ioi 0) (Set.Ioo 0 1) := by
  refine IsLegendrePairOn.of_hasDerivAt_inv_dual
    (f' := fun x ↦ 1 / Real.cosh x) (xInv := fun m ↦ Real.arcosh (1 / m))
    (fun x _ ↦ hasDerivAt_arcsin_tanh x)
    (fun x hx ↦ ⟨by positivity,
      (div_lt_one (Real.cosh_pos x)).mpr (Real.one_lt_cosh.mpr (Set.mem_Ioi.mp hx).ne')⟩)
    (fun m hm ↦ Real.arcosh_pos ((one_lt_div hm.1).mpr hm.2))
    (fun x hx ↦ by rw [one_div_one_div, Real.arcosh_cosh (Set.mem_Ioi.mp hx).le])
    (fun m hm ↦ by rw [Real.cosh_arcosh ((one_lt_div hm.1).mpr hm.2).le, one_div_one_div])
    fun m hm ↦ ?_
  have hm_pos : 0 < m := hm.1
  have hge : 1 ≤ 1 / m := ((one_lt_div hm.1).mpr hm.2).le
  have hrad : √((1 / m) ^ 2 - 1) = √(1 - m ^ 2) / m := by
    have hsub : (1 / m) ^ 2 - 1 = (1 - m ^ 2) / m ^ 2 := by field_simp [hm_pos.ne']
    rw [hsub, Real.sqrt_div (by nlinarith [hm.1, hm.2]), Real.sqrt_sq hm_pos.le]
  have hlog : Real.arcosh (1 / m) = Real.log ((1 + √(1 - m ^ 2)) / m) := by
    rw [← Real.log_exp (Real.arcosh (1 / m)), Real.exp_arcosh hge, hrad, add_div]
  have htanh : Real.tanh (Real.arcosh (1 / m)) = √(1 - m ^ 2) := by
    rw [Real.tanh_arcosh hge, hrad]; field_simp [hm_pos.ne']
  rw [htanh, hlog]

/-- Classical Legendre-transformation pair for the Gudermannian `x ↦ arcsin (tanh x)` on `(-∞, 0)`
and `m ↦ -m * log ((1 + √(1 - m ^ 2)) / m) + arcsin √(1 - m ^ 2)` on `(0, 1)`. -/
theorem isLegendrePairOn_arcsin_tanh_Iio :
    IsLegendrePairOn (fun x ↦ Real.arcsin (Real.tanh x))
      (fun m ↦ -m * Real.log ((1 + √(1 - m ^ 2)) / m) + Real.arcsin √(1 - m ^ 2))
      (Set.Iio 0) (Set.Ioo 0 1) :=
  isLegendrePairOn_of_odd isLegendrePairOn_arcsin_tanh_Ioi
    (fun x ↦ by rw [Real.tanh_neg, Real.arcsin_neg]) (fun x ↦ by simp) (fun _ _ ↦ by ring)

end Papers.arxiv_2208_05043.LegendreTransform

end

end
