module

/- Source paper attribution (adapted work):
Title: Caustics of light rays and Euler's angle of inclination
Authors: Sergiy Koshkin and Ivan Rocha
Source: arXiv:2206.09510 (v1) (https://arxiv.org/abs/2206.09510; published 2022-06-19;
  PUMP Journal of Undergraduate Research, 3 (2020) 205-225)
Copyright: Copyright © 2020, 2022 Sergiy Koshkin and Ivan Rocha (retained under CC BY 4.0)
License: Creative Commons Attribution 4.0 International (CC BY 4.0),
  https://creativecommons.org/licenses/by/4.0/ (legalcode:
  https://creativecommons.org/licenses/by/4.0/legalcode)
Warranty disclaimer: Provided as-is without warranties of any kind (see CC BY 4.0 Section 5).
Modifications: This Lean 4 file is an AI-generated formalization adapted from the source preprint.
Non-endorsement: The authors and licensors do not endorse this adapted work or its maintainers. -/

public import PaperLib.Geometry.Euclidean.FocusDirectrixConic
public import Papers.arxiv_2206_09510.ConormalCaustics

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Vertical Mirrors, Caustics by Reflection, Cusp Locations, and Parabolic Mirrors

Formalization of the first half of Section 4 (, ll. 340–395) of Sergiy Koshkin and
Ivan Rocha, *Caustics of light rays and Euler's angle of inclination* (`arXiv:2206.09510v1`), on
`EuclideanSpace ℝ (Fin 2)` using `EuclideanGeometry.focusDirectrixConic` and
`EuclideanGeometry.perpLine` under standard Lean axioms.

## Main declarations

- **Vertical mirrors (`Definition \ref{VertMir}`)**:
  `Papers.arxiv_2206_09510.IsVerticalCurveOn`,
  `Papers.arxiv_2206_09510.isVerticalCurveOn_def`,
  `Papers.arxiv_2206_09510.isVerticalCurveOn_iff`,
  `Papers.arxiv_2206_09510.IsVerticalCurveOn.mono`,
  `Papers.arxiv_2206_09510.isVerticalCurveOn_of_injOn_y`,
  `Papers.arxiv_2206_09510.isVerticalCurveOn_of_strictMonoOn_y`,
  `Papers.arxiv_2206_09510.isVerticalCurveOn_of_strictAntiOn_y`,
  `Papers.arxiv_2206_09510.hasDerivWithinAt_x_of_isInclinationParamOn`,
  `Papers.arxiv_2206_09510.hasDerivWithinAt_y_of_isInclinationParamOn`,
  `Papers.arxiv_2206_09510.strictMonoOn_y_of_pos_deriv`,
  `Papers.arxiv_2206_09510.strictAntiOn_y_of_neg_deriv`,
  `Papers.arxiv_2206_09510.isVerticalCurveOn_of_pos_y_deriv`,
  `Papers.arxiv_2206_09510.isVerticalCurveOn_of_neg_y_deriv`.
- **Reflection tilting angle & caustic by reflection (`\eqref{R1Ref}`, `Corollary \ref{MirCaust}`,
  `\eqref{ParCaust}`)**:
  `Papers.arxiv_2206_09510.reflectionTilt`,
  `Papers.arxiv_2206_09510.reflectionTilt_def`,
  `Papers.arxiv_2206_09510.reflectionTilt_apply`,
  `Papers.arxiv_2206_09510.hasDerivWithinAt_reflectionTilt`,
  `Papers.arxiv_2206_09510.hasDerivAt_reflectionTilt`,
  `Papers.arxiv_2206_09510.reflectionCausticAngle_eq`,
  `Papers.arxiv_2206_09510.conormalField_reflectionTilt`,
  `Papers.arxiv_2206_09510.reflectionCausticRadius`,
  `Papers.arxiv_2206_09510.reflectionCausticRadius_def`,
  `Papers.arxiv_2206_09510.reflectionCausticRadius_apply`,
  `Papers.arxiv_2206_09510.causticRadius_reflectionTilt`,
  `Papers.arxiv_2206_09510.reflectionCaustic`,
  `Papers.arxiv_2206_09510.reflectionCaustic_def`,
  `Papers.arxiv_2206_09510.reflectionCaustic_apply`,
  `Papers.arxiv_2206_09510.reflectionCaustic_apply_zero`,
  `Papers.arxiv_2206_09510.reflectionCaustic_apply_one`,
  `Papers.arxiv_2206_09510.conormalCaustic_reflectionTilt`,
  `Papers.arxiv_2206_09510.reflectionCaustic_ray_length`,
  `Papers.arxiv_2206_09510.reflectionCaustic_add_const`,
  `Papers.arxiv_2206_09510.hasDerivWithinAt_reflectionCaustic`,
  `Papers.arxiv_2206_09510.hasDerivAt_reflectionCaustic`,
  `Papers.arxiv_2206_09510.reflectionCaustic_inclination_paramOn`,
  `Papers.arxiv_2206_09510.reflectionCaustic_inclination_param`,
  `Papers.arxiv_2206_09510.isVerticalCurveOn_circleCurve_Icc`,
  `Papers.arxiv_2206_09510.isVerticalCurveOn_circleCurve`,
  `Papers.arxiv_2206_09510.reflectionCausticRadius_circleCurve`,
  `Papers.arxiv_2206_09510.reflectionCausticRadius_circleCurve_pi`,
  `Papers.arxiv_2206_09510.isInclinationParam_reflectionCaustic_circleCurve`.
- **Cusp locations (`Corollary \ref{CuspLoc}`)**:
  `Papers.arxiv_2206_09510.vertical_mirror_sign_change_at_mul_pi`,
  `Papers.arxiv_2206_09510.vertical_mirror_radius_eq_zero_at_mul_pi`,
  `Papers.arxiv_2206_09510.vertical_mirror_sign_reversal_at_mul_pi`,
  `Papers.arxiv_2206_09510.strictMonoOn_y_of_pos_away_from_mul_pi`,
  `Papers.arxiv_2206_09510.strictAntiOn_y_of_neg_away_from_mul_pi`,
  `Papers.arxiv_2206_09510.vertical_mirror_of_sign_alternating`,
  `Papers.arxiv_2206_09510.reconstructCurve_vertical_of_sign_alternating`,
  `Papers.arxiv_2206_09510.reflectionCaustic_at_mul_pi`,
  `Papers.arxiv_2206_09510.reflectionCaustic_at_zero`,
  `Papers.arxiv_2206_09510.reflectionCaustic_at_half_pi`,
  `Papers.arxiv_2206_09510.vertical_reflectionCaustic_cusp_locs`,
  `Papers.arxiv_2206_09510.vertical_reflectionCaustic_cusp_at_half_mul_pi`,
  `Papers.arxiv_2206_09510.vertical_reflectionCaustic_cusp_at_mul_pi`,
  `Papers.arxiv_2206_09510.vertical_reflectionCaustic_cusp_at_half_pi`,
  `Papers.arxiv_2206_09510.vertical_reflectionCaustic_sign_reversal_at_half_mul_pi`,
  `Papers.arxiv_2206_09510.circleCurve_reflectionCaustic_cusp_witness`,
  `Papers.arxiv_2206_09510.cycloid_vertical_mirror_cusp_witness`.
- **Parabolic mirror (`a = 0`) & focus–directrix bridge**:
  `Papers.arxiv_2206_09510.parabolaRadius`,
  `Papers.arxiv_2206_09510.parabolaRadius_def`,
  `Papers.arxiv_2206_09510.parabolaRadius_apply`,
  `Papers.arxiv_2206_09510.parabolaCurve`,
  `Papers.arxiv_2206_09510.parabolaCurve_def`,
  `Papers.arxiv_2206_09510.parabolaCurve_apply_zero`,
  `Papers.arxiv_2206_09510.parabolaCurve_apply_one`,
  `Papers.arxiv_2206_09510.isInclinationParamOn_parabolaCurve`,
  `Papers.arxiv_2206_09510.strictMonoOn_y_parabolaCurve_of_pos`,
  `Papers.arxiv_2206_09510.strictAntiOn_y_parabolaCurve_of_neg`,
  `Papers.arxiv_2206_09510.isVerticalCurveOn_parabolaCurve`,
  `Papers.arxiv_2206_09510.parabolaCurve_cartesian`,
  `Papers.arxiv_2206_09510.parabolaCurve_mem_focusDirectrixConic`,
  `Papers.arxiv_2206_09510.reflectionCaustic_parabolaCurve`,
  `Papers.arxiv_2206_09510.reflectionCaustic_shifted_parabolaCurve`.

## Source correspondence

- `main.tex` (, ll. 340–395):
  - Vertical mirrors (`Definition \ref{VertMir}`, ll. 342–344): `IsVerticalCurveOn` and monotonicity
    criteria via `\eqref{Inc-Par}`.
  - Reflection tilting angle and caustic by reflection (`\eqref{R1Ref}`,
    `Corollary \ref{MirCaust}`, `\eqref{ParCaust}`, ll. 345–375): `reflectionTilt`,
    `reflectionCausticAngle_eq`, `conormalField_reflectionTilt`, `reflectionCausticRadius`,
    `causticRadius_reflectionTilt`, `reflectionCaustic`, `conormalCaustic_reflectionTilt`,
    `reflectionCaustic_ray_length`, `reflectionCaustic_add_const`,
    `hasDerivWithinAt_reflectionCaustic`, `hasDerivAt_reflectionCaustic`,
    `reflectionCaustic_inclination_paramOn`, `reflectionCaustic_inclination_param`, and
    semicircle/nephroid warm-up on `circleCurve` (`l. 359`).
  - Cusp locations (`Corollary \ref{CuspLoc}`, ll. 377–383):
    `vertical_mirror_sign_change_at_mul_pi`, `vertical_mirror_radius_eq_zero_at_mul_pi`,
    `vertical_mirror_sign_reversal_at_mul_pi`, `strictMonoOn_y_of_pos_away_from_mul_pi`,
    `strictAntiOn_y_of_neg_away_from_mul_pi`, `vertical_mirror_of_sign_alternating`,
    `reconstructCurve_vertical_of_sign_alternating`, `reflectionCaustic_at_mul_pi`,
    `reflectionCaustic_at_zero`, `reflectionCaustic_at_half_pi`,
    `vertical_reflectionCaustic_cusp_locs`, `vertical_reflectionCaustic_cusp_at_half_mul_pi`,
    `vertical_reflectionCaustic_cusp_at_mul_pi`, `vertical_reflectionCaustic_cusp_at_half_pi`,
    `vertical_reflectionCaustic_sign_reversal_at_half_mul_pi`,
    `circleCurve_reflectionCaustic_cusp_witness`, `cycloid_vertical_mirror_cusp_witness`.
  - Parabolic mirror (`a = 0`, ll. 385–394): `parabolaRadius`, `parabolaCurve`,
    `isInclinationParamOn_parabolaCurve`, `isVerticalCurveOn_parabolaCurve`,
    `parabolaCurve_cartesian`, `parabolaCurve_mem_focusDirectrixConic`,
    `reflectionCaustic_parabolaCurve`, `reflectionCaustic_shifted_parabolaCurve`.

## Formalization Notes

None.
-/

public section

open Filter Topology EuclideanGeometry
open scoped Real InnerProductSpace

namespace Papers.arxiv_2206_09510

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-! ### Section 1: Vertical Mirrors -/

section VerticalMirrors

/-- A plane curve `r : ℝ → ℝ²` is vertical on `S : Set ℝ` if its `x`-coordinate is a function
of its `y`-coordinate along `S`, i.e. `∃ f : ℝ → ℝ, ∀ θ ∈ S, r θ 0 = f (r θ 1)`. -/
def IsVerticalCurveOn (S : Set ℝ) (r : ℝ → ℝ²) : Prop :=
  ∃ f : ℝ → ℝ, ∀ θ ∈ S, r θ 0 = f (r θ 1)

/-- Definitional unfolding of `Papers.arxiv_2206_09510.IsVerticalCurveOn`. -/
theorem isVerticalCurveOn_def (S : Set ℝ) (r : ℝ → ℝ²) :
    IsVerticalCurveOn S r = (∃ f : ℝ → ℝ, ∀ θ ∈ S, r θ 0 = f (r θ 1)) := by
  rfl

/-- Equivalence unfolding of `Papers.arxiv_2206_09510.IsVerticalCurveOn`. -/
@[simp, grind =]
theorem isVerticalCurveOn_iff {S : Set ℝ} {r : ℝ → ℝ²} :
    IsVerticalCurveOn S r ↔ ∃ f : ℝ → ℝ, ∀ θ ∈ S, r θ 0 = f (r θ 1) := by
  rfl

/-- Monotonicity of `IsVerticalCurveOn` under set inclusion. -/
theorem IsVerticalCurveOn.mono {S T : Set ℝ} {r : ℝ → ℝ²} (h : IsVerticalCurveOn T r)
    (hST : S ⊆ T) : IsVerticalCurveOn S r := by
  rcases isVerticalCurveOn_iff.mp h with ⟨f, hf⟩
  exact isVerticalCurveOn_iff.mpr ⟨f, fun θ hθ ↦ hf θ (hST hθ)⟩

/-- Injectivity of the `y`-coordinate on `S` implies that `r` is a vertical curve on `S`. -/
theorem isVerticalCurveOn_of_injOn_y {S : Set ℝ} {r : ℝ → ℝ²}
    (hinj : Set.InjOn (fun θ ↦ r θ 1) S) : IsVerticalCurveOn S r := by
  classical
  refine isVerticalCurveOn_iff.mpr ⟨fun y ↦ if h : ∃ θ ∈ S, r θ 1 = y then r h.choose 0 else 0,
    fun θ hθ ↦ ?_⟩
  dsimp only
  split_ifs with h
  · rw [← hinj hθ h.choose_spec.1 h.choose_spec.2.symm]
  · exact absurd ⟨θ, hθ, rfl⟩ h

/-- Strict monotonicity of the `y`-coordinate on `S` implies `IsVerticalCurveOn S r`. -/
theorem isVerticalCurveOn_of_strictMonoOn_y {S : Set ℝ} {r : ℝ → ℝ²}
    (hmono : StrictMonoOn (fun θ ↦ r θ 1) S) : IsVerticalCurveOn S r :=
  isVerticalCurveOn_of_injOn_y hmono.injOn

/-- Strict antitonicity of the `y`-coordinate on `S` implies `IsVerticalCurveOn S r`. -/
theorem isVerticalCurveOn_of_strictAntiOn_y {S : Set ℝ} {r : ℝ → ℝ²}
    (hanti : StrictAntiOn (fun θ ↦ r θ 1) S) : IsVerticalCurveOn S r :=
  isVerticalCurveOn_of_injOn_y hanti.injOn

private lemma hasDerivWithinAt_coord {r : ℝ → ℝ²} {v : ℝ²} {S : Set ℝ} {θ : ℝ}
    (hr : HasDerivWithinAt r v S θ) (i : Fin 2) :
    HasDerivWithinAt (fun t ↦ r t i) (v i) S θ := by
  have h := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) i).hasFDerivAt.comp_hasDerivWithinAt θ hr
  convert h using 1
  · rfl
  · simp

/-- Derivative within `S` of the `x`-coordinate `t ↦ r t 0` along an inclination parametrization
on `S`. -/
theorem hasDerivWithinAt_x_of_isInclinationParamOn {S : Set ℝ} {r : ℝ → ℝ²} {R : ℝ → ℝ}
    (hr : IsInclinationParamOn S r R) {θ : ℝ} (hθ : θ ∈ S) :
    HasDerivWithinAt (fun t ↦ r t 0) (R θ * Real.cos θ) S θ := by
  convert hasDerivWithinAt_coord (isInclinationParamOn_iff.mp hr θ hθ) 0 using 1
  simp

/-- Derivative within `S` of the `y`-coordinate `t ↦ r t 1` along an inclination parametrization
on `S`. -/
theorem hasDerivWithinAt_y_of_isInclinationParamOn {S : Set ℝ} {r : ℝ → ℝ²} {R : ℝ → ℝ}
    (hr : IsInclinationParamOn S r R) {θ : ℝ} (hθ : θ ∈ S) :
    HasDerivWithinAt (fun t ↦ r t 1) (R θ * Real.sin θ) S θ := by
  convert hasDerivWithinAt_coord (isInclinationParamOn_iff.mp hr θ hθ) 1 using 1
  simp

/-- If `r` is inclination-parametrized by `R` on `Set.Ioo a b` and `0 < R θ * sin θ` throughout
`Set.Ioo a b`, then `θ ↦ r θ 1` is strictly increasing on `Set.Ioo a b`. -/
theorem strictMonoOn_y_of_pos_deriv {a b : ℝ} {r : ℝ → ℝ²} {R : ℝ → ℝ}
    (hr : IsInclinationParamOn (Set.Ioo a b) r R)
    (hpos : ∀ θ ∈ Set.Ioo a b, 0 < R θ * Real.sin θ) :
    StrictMonoOn (fun θ ↦ r θ 1) (Set.Ioo a b) := by
  have hderiv : ∀ θ ∈ Set.Ioo a b, HasDerivWithinAt (fun t ↦ r t 1) (R θ * Real.sin θ)
      (Set.Ioo a b) θ :=
    fun θ hθ ↦ hasDerivWithinAt_y_of_isInclinationParamOn hr hθ
  have hcont : ContinuousOn (fun t ↦ r t 1) (Set.Ioo a b) :=
    fun θ hθ ↦ (hderiv θ hθ).continuousWithinAt
  exact strictMonoOn_of_hasDerivWithinAt_pos (convex_Ioo a b) hcont
    (by simpa [interior_Ioo] using hderiv) (by simpa [interior_Ioo] using hpos)

/-- If `r` is inclination-parametrized by `R` on `Set.Ioo a b` and `R θ * sin θ < 0` throughout
`Set.Ioo a b`, then `θ ↦ r θ 1` is strictly decreasing on `Set.Ioo a b`. -/
theorem strictAntiOn_y_of_neg_deriv {a b : ℝ} {r : ℝ → ℝ²} {R : ℝ → ℝ}
    (hr : IsInclinationParamOn (Set.Ioo a b) r R)
    (hneg : ∀ θ ∈ Set.Ioo a b, R θ * Real.sin θ < 0) :
    StrictAntiOn (fun θ ↦ r θ 1) (Set.Ioo a b) := by
  have hderiv : ∀ θ ∈ Set.Ioo a b, HasDerivWithinAt (fun t ↦ r t 1) (R θ * Real.sin θ)
      (Set.Ioo a b) θ :=
    fun θ hθ ↦ hasDerivWithinAt_y_of_isInclinationParamOn hr hθ
  have hcont : ContinuousOn (fun t ↦ r t 1) (Set.Ioo a b) :=
    fun θ hθ ↦ (hderiv θ hθ).continuousWithinAt
  exact strictAntiOn_of_hasDerivWithinAt_neg (convex_Ioo a b) hcont
    (by simpa [interior_Ioo] using hderiv) (by simpa [interior_Ioo] using hneg)

/-- An inclination-parametrized curve on `Set.Ioo a b` with `0 < R θ * sin θ` is vertical. -/
theorem isVerticalCurveOn_of_pos_y_deriv {a b : ℝ} {r : ℝ → ℝ²} {R : ℝ → ℝ}
    (hr : IsInclinationParamOn (Set.Ioo a b) r R)
    (hpos : ∀ θ ∈ Set.Ioo a b, 0 < R θ * Real.sin θ) :
    IsVerticalCurveOn (Set.Ioo a b) r :=
  isVerticalCurveOn_of_strictMonoOn_y (strictMonoOn_y_of_pos_deriv hr hpos)

/-- An inclination-parametrized curve on `Set.Ioo a b` with `R θ * sin θ < 0` is vertical. -/
theorem isVerticalCurveOn_of_neg_y_deriv {a b : ℝ} {r : ℝ → ℝ²} {R : ℝ → ℝ}
    (hr : IsInclinationParamOn (Set.Ioo a b) r R)
    (hneg : ∀ θ ∈ Set.Ioo a b, R θ * Real.sin θ < 0) :
    IsVerticalCurveOn (Set.Ioo a b) r :=
  isVerticalCurveOn_of_strictAntiOn_y (strictAntiOn_y_of_neg_deriv hr hneg)

end VerticalMirrors

/-! ### Section 2: Reflection Tilting Angle and Caustic by Reflection -/

section ReflectionCaustic

/-- Tilting angle `φ(θ) = π / 2 - θ` for reflection of horizontal rays (incoming along `+x`). -/
noncomputable def reflectionTilt (θ : ℝ) : ℝ :=
  π / 2 - θ

/-- Definitional unfolding of `Papers.arxiv_2206_09510.reflectionTilt`. -/
theorem reflectionTilt_def : reflectionTilt = fun θ ↦ π / 2 - θ := by
  rfl

/-- Pointwise evaluation of `Papers.arxiv_2206_09510.reflectionTilt`. -/
theorem reflectionTilt_apply (θ : ℝ) : reflectionTilt θ = π / 2 - θ := by
  rfl

/-- Derivative within `S` of `reflectionTilt` equals `-1`. -/
theorem hasDerivWithinAt_reflectionTilt (S : Set ℝ) (θ : ℝ) :
    HasDerivWithinAt reflectionTilt (-1) S θ := by
  rw [reflectionTilt_def]
  convert (hasDerivWithinAt_const θ S (π / 2)).sub (hasDerivWithinAt_id θ S) using 1
  · rfl
  · ring

/-- Derivative of `reflectionTilt` equals `-1`. -/
theorem hasDerivAt_reflectionTilt (θ : ℝ) : HasDerivAt reflectionTilt (-1) θ := by
  rw [← hasDerivWithinAt_univ]
  exact hasDerivWithinAt_reflectionTilt Set.univ θ

/-- Angle of inclination of the caustic by reflection equals `2 * θ`. -/
@[simp, grind =]
theorem reflectionCausticAngle_eq (θ : ℝ) : causticAngle reflectionTilt θ = 2 * θ := by
  rw [causticAngle_apply, reflectionTilt_apply]
  ring

/-- The conormal ray direction for reflection equals `unitTangent (2 * θ)`. -/
@[simp, grind =]
theorem conormalField_reflectionTilt (θ : ℝ) :
    conormalField reflectionTilt θ = unitTangent (2 * θ) := by
  rw [conormalField_eq_unitTangent_causticAngle, reflectionCausticAngle_eq]

/-- Signed radius of curvature of the caustic by reflection:
`R₁(θ) = (3 * cos θ * R θ + sin θ * R' θ) / 4`. -/
noncomputable def reflectionCausticRadius (R R' : ℝ → ℝ) (θ : ℝ) : ℝ :=
  (3 * Real.cos θ * R θ + Real.sin θ * R' θ) / 4

/-- Definitional unfolding of `Papers.arxiv_2206_09510.reflectionCausticRadius`. -/
theorem reflectionCausticRadius_def (R R' : ℝ → ℝ) :
    reflectionCausticRadius R R' = fun θ ↦ (3 * Real.cos θ * R θ + Real.sin θ * R' θ) / 4 := by
  rfl

/-- Pointwise evaluation of `Papers.arxiv_2206_09510.reflectionCausticRadius`. -/
theorem reflectionCausticRadius_apply (R R' : ℝ → ℝ) (θ : ℝ) :
    reflectionCausticRadius R R' θ = (3 * Real.cos θ * R θ + Real.sin θ * R' θ) / 4 := by
  rfl

/-- Specialization of `causticRadius` to `reflectionTilt` (`φ' = -1`, `φ'' = 0`) recovers
`reflectionCausticRadius`. -/
theorem causticRadius_reflectionTilt (R R' : ℝ → ℝ) (θ : ℝ) :
    causticRadius R R' reflectionTilt (fun _ ↦ -1) (fun _ ↦ 0) θ =
      reflectionCausticRadius R R' θ := by
  rw [causticRadius_apply, reflectionCausticRadius_apply, reflectionTilt_apply,
    Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub]
  ring

/-- Parametric equation of the caustic by reflection of horizontal rays:
`c(θ) = r(θ) + ((1 / 2) * R θ * sin θ) • unitTangent (2 * θ)`. -/
noncomputable def reflectionCaustic (r : ℝ → ℝ²) (R : ℝ → ℝ) (θ : ℝ) : ℝ² :=
  r θ + ((1 / 2) * R θ * Real.sin θ) • unitTangent (2 * θ)

/-- Definitional unfolding of `Papers.arxiv_2206_09510.reflectionCaustic`. -/
theorem reflectionCaustic_def (r : ℝ → ℝ²) (R : ℝ → ℝ) :
    reflectionCaustic r R =
      fun θ ↦ r θ + ((1 / 2) * R θ * Real.sin θ) • unitTangent (2 * θ) := by
  rfl

/-- Pointwise evaluation of `Papers.arxiv_2206_09510.reflectionCaustic`. -/
theorem reflectionCaustic_apply (r : ℝ → ℝ²) (R : ℝ → ℝ) (θ : ℝ) :
    reflectionCaustic r R θ = r θ + ((1 / 2) * R θ * Real.sin θ) • unitTangent (2 * θ) := by
  rfl

@[simp, grind =]
theorem reflectionCaustic_apply_zero (r : ℝ → ℝ²) (R : ℝ → ℝ) (θ : ℝ) :
    reflectionCaustic r R θ 0 = r θ 0 + (1 / 2) * R θ * Real.sin θ * Real.cos (2 * θ) := by
  simp [reflectionCaustic_apply, mul_assoc]

@[simp, grind =]
theorem reflectionCaustic_apply_one (r : ℝ → ℝ²) (R : ℝ → ℝ) (θ : ℝ) :
    reflectionCaustic r R θ 1 = r θ 1 + (1 / 2) * R θ * Real.sin θ * Real.sin (2 * θ) := by
  simp [reflectionCaustic_apply, mul_assoc]

/-- Specialization of `conormalCaustic` to `reflectionTilt` (`φ' = -1`) equals
`reflectionCaustic`. -/
theorem conormalCaustic_reflectionTilt (r : ℝ → ℝ²) (R : ℝ → ℝ) (θ : ℝ) :
    conormalCaustic r R reflectionTilt (fun _ ↦ -1) θ = reflectionCaustic r R θ := by
  rw [conormalCaustic_apply, reflectionCaustic_apply, reflectionTilt_apply,
    Real.cos_pi_div_two_sub, conormalField_reflectionTilt]
  congr 2
  ring

/-- Length of the reflected ray segment between the mirror point `r θ` and the caustic point
`reflectionCaustic r R θ` equals `(1 / 2) * |R θ * sin θ|`. -/
theorem reflectionCaustic_ray_length (r : ℝ → ℝ²) (R : ℝ → ℝ) (θ : ℝ) :
    ‖reflectionCaustic r R θ - r θ‖ = (1 / 2) * |R θ * Real.sin θ| := by
  rw [reflectionCaustic_apply, add_sub_cancel_left, norm_smul, norm_unitTangent, mul_one,
    Real.norm_eq_abs, mul_assoc, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]

/-- Translation equivariance of `reflectionCaustic`. -/
theorem reflectionCaustic_add_const (r : ℝ → ℝ²) (R : ℝ → ℝ) (v₀ : ℝ²) (θ : ℝ) :
    reflectionCaustic (fun t ↦ r t + v₀) R θ = reflectionCaustic r R θ + v₀ := by
  rw [reflectionCaustic_apply, reflectionCaustic_apply]
  abel

/-- Derivative within `S` of `reflectionCaustic r R` at `θ` equals
`(2 * reflectionCausticRadius R R' θ) • unitTangent (2 * θ)`. -/
theorem hasDerivWithinAt_reflectionCaustic {r : ℝ → ℝ²} {R R' : ℝ → ℝ} {S : Set ℝ} {θ : ℝ}
    (hr : HasDerivWithinAt r (R θ • unitTangent θ) S θ)
    (hR : HasDerivWithinAt R (R' θ) S θ) :
    HasDerivWithinAt (reflectionCaustic r R)
      ((2 * reflectionCausticRadius R R' θ) • unitTangent (2 * θ)) S θ := by
  have hfun : reflectionCaustic r R = conormalCaustic r R reflectionTilt (fun _ ↦ -1) :=
    funext fun s ↦ (conormalCaustic_reflectionTilt r R s).symm
  rw [hfun]
  have hcon := hasDerivWithinAt_conormalCaustic (φ := reflectionTilt) (φ' := fun _ ↦ -1)
    (φ'' := fun _ ↦ 0) (by norm_num : (-1 : ℝ) ≠ 1) hr hR
    (hasDerivWithinAt_reflectionTilt S θ) (hasDerivWithinAt_const θ S (-1 : ℝ))
  convert hcon using 1
  rw [reflectionCausticAngle_eq, causticRadius_reflectionTilt]
  norm_num

/-- Derivative of `reflectionCaustic r R` at `θ` equals
`(2 * reflectionCausticRadius R R' θ) • unitTangent (2 * θ)`. -/
theorem hasDerivAt_reflectionCaustic {r : ℝ → ℝ²} {R R' : ℝ → ℝ} {θ : ℝ}
    (hr : HasDerivAt r (R θ • unitTangent θ) θ) (hR : HasDerivAt R (R' θ) θ) :
    HasDerivAt (reflectionCaustic r R)
      ((2 * reflectionCausticRadius R R' θ) • unitTangent (2 * θ)) θ := by
  rw [← hasDerivWithinAt_univ] at hr hR ⊢
  exact hasDerivWithinAt_reflectionCaustic hr hR

/-- Reparametrizing `reflectionCaustic r R` by `θ₁ ↦ θ₁ / 2` yields an inclination parametrization
on `S₁` whenever `(fun θ₁ ↦ θ₁ / 2)` maps `S₁` into `S`. -/
theorem reflectionCaustic_inclination_paramOn {r : ℝ → ℝ²} {R R' : ℝ → ℝ} {S S₁ : Set ℝ}
    (hr : IsInclinationParamOn S r R)
    (hR : ∀ θ ∈ S, HasDerivWithinAt R (R' θ) S θ)
    (hmap : Set.MapsTo (fun θ₁ ↦ θ₁ / 2) S₁ S) :
    IsInclinationParamOn S₁ (fun θ₁ ↦ reflectionCaustic r R (θ₁ / 2))
      (fun θ₁ ↦ reflectionCausticRadius R R' (θ₁ / 2)) := by
  have hfun : (fun θ₁ ↦ reflectionCaustic r R (θ₁ / 2)) =
      conormalCaustic r R reflectionTilt (fun _ ↦ -1) ∘ fun θ₁ ↦ θ₁ / 2 :=
    funext fun θ₁ ↦ (conormalCaustic_reflectionTilt r R (θ₁ / 2)).symm
  have hcaust := caustic_inclination_paramOn hr hR
    (fun θ _ ↦ hasDerivWithinAt_reflectionTilt S θ)
    (fun θ _ ↦ hasDerivWithinAt_const θ S (-1))
    (fun _ _ ↦ by norm_num) hmap
    (fun θ₁ _ ↦ by rw [reflectionCausticAngle_eq]; ring)
    (fun θ₁ _ ↦ ((differentiableAt_id.div_const 2).differentiableWithinAt))
  rw [hfun]
  convert hcaust using 2 with θ₁
  exact (causticRadius_reflectionTilt R R' (θ₁ / 2)).symm

/-- Global inclination parametrization of `θ₁ ↦ reflectionCaustic r R (θ₁ / 2)` with signed radius
of curvature `θ₁ ↦ reflectionCausticRadius R R' (θ₁ / 2)`. -/
theorem reflectionCaustic_inclination_param {r : ℝ → ℝ²} {R R' : ℝ → ℝ}
    (hr : IsInclinationParam r R) (hR : ∀ θ, HasDerivAt R (R' θ) θ) :
    IsInclinationParam (fun θ₁ ↦ reflectionCaustic r R (θ₁ / 2))
      (fun θ₁ ↦ reflectionCausticRadius R R' (θ₁ / 2)) := by
  rw [← isInclinationParamOn_univ_iff]
  exact reflectionCaustic_inclination_paramOn (hr.on Set.univ)
    (fun θ _ ↦ (hR θ).hasDerivWithinAt) (Set.mapsTo_univ _ _)

/-- The upper semicircle `circleCurve 1` on `Set.Icc 0 π` is a vertical mirror. -/
theorem isVerticalCurveOn_circleCurve_Icc : IsVerticalCurveOn (Set.Icc 0 π) (circleCurve 1) := by
  refine isVerticalCurveOn_of_strictMonoOn_y fun x hx y hy hxy ↦ ?_
  simpa [circleCurve_apply_one] using Real.strictAntiOn_cos hx hy hxy

/-- The open semicircle `circleCurve 1` on `Set.Ioo 0 π` is a vertical mirror. -/
theorem isVerticalCurveOn_circleCurve : IsVerticalCurveOn (Set.Ioo 0 π) (circleCurve 1) :=
  isVerticalCurveOn_circleCurve_Icc.mono Set.Ioo_subset_Icc_self

/-- Warm-up nephroid caustic radius of the unit circle `circleCurve 1` (`R = 1`):
`reflectionCausticRadius (fun _ ↦ 1) (fun _ ↦ 0) (θ₁ / 2) = (3 / 4) * cos (θ₁ / 2)`. -/
theorem reflectionCausticRadius_circleCurve (θ₁ : ℝ) :
    reflectionCausticRadius (fun _ ↦ 1) (fun _ ↦ 0) (θ₁ / 2) = (3 / 4) * Real.cos (θ₁ / 2) := by
  rw [reflectionCausticRadius_apply]
  ring

/-- The nephroid caustic of `circleCurve 1` has a cusp (`R₁ = 0`) at `θ₁ = π` (`θ = π / 2`). -/
theorem reflectionCausticRadius_circleCurve_pi :
    reflectionCausticRadius (fun _ ↦ 1) (fun _ ↦ 0) (π / 2) = 0 := by
  rw [reflectionCausticRadius_circleCurve, Real.cos_pi_div_two, mul_zero]

/-- The reparametrized reflection caustic of `circleCurve 1` is parametrized by inclination with
radius of curvature `(3 / 4) * cos (θ₁ / 2)` (nephroid). -/
theorem isInclinationParam_reflectionCaustic_circleCurve :
    IsInclinationParam (fun θ₁ ↦ reflectionCaustic (circleCurve 1) (fun _ ↦ 1) (θ₁ / 2))
      (fun θ₁ ↦ (3 / 4) * Real.cos (θ₁ / 2)) := by
  have h := reflectionCaustic_inclination_param (isInclinationParam_circleCurve 1)
    (fun θ ↦ hasDerivAt_const θ 1)
  convert h using 2 with θ₁
  exact (reflectionCausticRadius_circleCurve θ₁).symm

end ReflectionCaustic

/-! ### Section 3: Cusp Locations -/

section CuspLocations

private lemma hasDerivAt_nonneg_of_monotoneOn {a b : ℝ} {f f' : ℝ → ℝ}
    (hmono : MonotoneOn f (Set.Ioo a b))
    (hf : ∀ θ ∈ Set.Ioo a b, HasDerivAt f (f' θ) θ)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo a b) : 0 ≤ f' θ := by
  have htend := (hf θ hθ).tendsto_slope_zero_right
  have hmem : Set.Ioo a b ∈ 𝓝 θ := isOpen_Ioo.mem_nhds hθ
  have hadd : Tendsto (fun t : ℝ ↦ θ + t) (𝓝 0) (𝓝 θ) := by
    simpa using (tendsto_const_nhds (x := θ)).add (tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0))
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ t⁻¹ * (f (θ + t) - f θ) := by
    have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), θ + t ∈ Set.Ioo a b := hadd.eventually hmem
    filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with t ht1 ht2
    have hlt : θ < θ + t := lt_add_of_pos_right θ ht2
    exact mul_nonneg (inv_nonneg.mpr ht2.le) (sub_nonneg.mpr (hmono hθ ht1 hlt.le))
  exact ge_of_tendsto htend hev

private lemma hasDerivAt_nonpos_of_antitoneOn {a b : ℝ} {f f' : ℝ → ℝ}
    (hanti : AntitoneOn f (Set.Ioo a b))
    (hf : ∀ θ ∈ Set.Ioo a b, HasDerivAt f (f' θ) θ)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo a b) : f' θ ≤ 0 := by
  have hneg := hasDerivAt_nonneg_of_monotoneOn hanti.neg (fun t ht ↦ (hf t ht).neg) hθ
  linarith

private lemma hasDerivAt_mono_sign_const {a b : ℝ} {f f' : ℝ → ℝ}
    (hmono : MonotoneOn f (Set.Ioo a b) ∨ AntitoneOn f (Set.Ioo a b))
    (hf : ∀ θ ∈ Set.Ioo a b, HasDerivAt f (f' θ) θ) :
    (∀ θ ∈ Set.Ioo a b, 0 ≤ f' θ) ∨ (∀ θ ∈ Set.Ioo a b, f' θ ≤ 0) := by
  rcases hmono with hm | ha
  · exact Or.inl fun θ hθ ↦ hasDerivAt_nonneg_of_monotoneOn hm hf hθ
  · exact Or.inr fun θ hθ ↦ hasDerivAt_nonpos_of_antitoneOn ha hf hθ

private lemma eq_zero_of_continuousAt_sign_change {g : ℝ → ℝ} {θ₀ : ℝ}
    (hg : ContinuousAt g θ₀) (hpos : ∃ᶠ θ in 𝓝 θ₀, 0 < g θ)
    (hneg : ∃ᶠ θ in 𝓝 θ₀, g θ < 0) : g θ₀ = 0 := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hev : ∀ᶠ θ in 𝓝 θ₀, g θ < 0 := hg.eventually (Iio_mem_nhds hlt)
    exact hpos (hev.mono fun _ h ↦ not_lt_of_gt h)
  · have hev : ∀ᶠ θ in 𝓝 θ₀, 0 < g θ := hg.eventually (Ioi_mem_nhds hgt)
    exact hneg (hev.mono fun _ h ↦ not_lt_of_gt h)

private lemma mul_eq_zero_of_sign_change_mono {a b : ℝ} {f f' g h : ℝ → ℝ}
    (hmono : MonotoneOn f (Set.Ioo a b) ∨ AntitoneOn f (Set.Ioo a b))
    (hf : ∀ θ ∈ Set.Ioo a b, HasDerivAt f (f' θ) θ)
    (hf' : ∀ θ ∈ Set.Ioo a b, f' θ = g θ * h θ)
    {θ₀ : ℝ} (hθ₀ : θ₀ ∈ Set.Ioo a b) (hh_cont : ContinuousAt h θ₀)
    (hpos : ∃ᶠ θ in 𝓝 θ₀, 0 < g θ) (hneg : ∃ᶠ θ in 𝓝 θ₀, g θ < 0) : h θ₀ = 0 := by
  have hsign := hasDerivAt_mono_sign_const hmono hf
  by_contra hne
  have hnhds_Ioo : ∀ᶠ θ in 𝓝 θ₀, θ ∈ Set.Ioo a b := isOpen_Ioo.mem_nhds hθ₀
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hev_h : ∀ᶠ θ in 𝓝 θ₀, h θ < 0 := hh_cont.eventually (Iio_mem_nhds hlt)
    have hev : ∀ᶠ θ in 𝓝 θ₀, θ ∈ Set.Ioo a b ∧ h θ < 0 := hnhds_Ioo.and hev_h
    rcases hsign with hnn | hnp
    · obtain ⟨θ, hθg, hθIoo, hθh⟩ := (hpos.and_eventually hev).exists
      have h0 : 0 ≤ f' θ := hnn θ hθIoo
      rw [hf' θ hθIoo] at h0
      exact (mul_neg_of_pos_of_neg hθg hθh).not_ge h0
    · obtain ⟨θ, hθg, hθIoo, hθh⟩ := (hneg.and_eventually hev).exists
      have h0 : f' θ ≤ 0 := hnp θ hθIoo
      rw [hf' θ hθIoo] at h0
      exact (mul_pos_of_neg_of_neg hθg hθh).not_ge h0
  · have hev_h : ∀ᶠ θ in 𝓝 θ₀, 0 < h θ := hh_cont.eventually (Ioi_mem_nhds hgt)
    have hev : ∀ᶠ θ in 𝓝 θ₀, θ ∈ Set.Ioo a b ∧ 0 < h θ := hnhds_Ioo.and hev_h
    rcases hsign with hnn | hnp
    · obtain ⟨θ, hθg, hθIoo, hθh⟩ := (hneg.and_eventually hev).exists
      have h0 : 0 ≤ f' θ := hnn θ hθIoo
      rw [hf' θ hθIoo] at h0
      exact (mul_neg_of_neg_of_pos hθg hθh).not_ge h0
    · obtain ⟨θ, hθg, hθIoo, hθh⟩ := (hpos.and_eventually hev).exists
      have h0 : f' θ ≤ 0 := hnp θ hθIoo
      rw [hf' θ hθIoo] at h0
      exact (mul_pos hθg hθh).not_ge h0

private lemma sign_change_of_hasDerivAt_zero {g : ℝ → ℝ} {g' θ₀ : ℝ}
    (hg : HasDerivAt g g' θ₀) (hg0 : g θ₀ = 0) (hg' : g' ≠ 0) :
    ((∀ᶠ θ in 𝓝[<] θ₀, 0 < g θ) ∧ (∀ᶠ θ in 𝓝[>] θ₀, g θ < 0)) ∨
      ((∀ᶠ θ in 𝓝[<] θ₀, g θ < 0) ∧ (∀ᶠ θ in 𝓝[>] θ₀, 0 < g θ)) := by
  have hsl := hasDerivAt_iff_tendsto_slope.mp hg
  have hL : ∀ {p : ℝ → Prop}, (∀ᶠ θ in 𝓝[≠] θ₀, p θ) → ∀ᶠ θ in 𝓝[<] θ₀, p θ :=
    fun h ↦ h.filter_mono (nhdsWithin_mono θ₀ fun _ hlt ↦ ne_of_lt hlt)
  have hR : ∀ {p : ℝ → Prop}, (∀ᶠ θ in 𝓝[≠] θ₀, p θ) → ∀ᶠ θ in 𝓝[>] θ₀, p θ :=
    fun h ↦ h.filter_mono (nhdsWithin_mono θ₀ fun _ hgt ↦ ne_of_gt hgt)
  have hmul : ∀ θ, θ ≠ θ₀ → slope g θ₀ θ * (θ - θ₀) = g θ := fun θ hne ↦ by
    rw [slope_def_field, hg0, sub_zero, div_mul_cancel₀ _ (sub_ne_zero.mpr hne)]
  rcases lt_or_gt_of_ne hg' with hneg | hpos
  · have hev := hsl.eventually (Iio_mem_nhds hneg)
    exact .inl ⟨((hL hev).and self_mem_nhdsWithin).mono fun θ ⟨hθ, h⟩ ↦ by
        nlinarith [hmul θ h.ne, sub_neg.mpr h],
      ((hR hev).and self_mem_nhdsWithin).mono fun θ ⟨hθ, h⟩ ↦ by
        nlinarith [hmul θ h.ne', sub_pos.mpr h]⟩
  · have hev := hsl.eventually (Ioi_mem_nhds hpos)
    exact .inr ⟨((hL hev).and self_mem_nhdsWithin).mono fun θ ⟨hθ, h⟩ ↦ by
        nlinarith [hmul θ h.ne, sub_neg.mpr h],
      ((hR hev).and self_mem_nhdsWithin).mono fun θ ⟨hθ, h⟩ ↦ by
        nlinarith [hmul θ h.ne', sub_pos.mpr h]⟩

private lemma frequently_pos_neg_of_sign_change {g : ℝ → ℝ} {θ₀ : ℝ}
    (hchg : ((∀ᶠ θ in 𝓝[<] θ₀, 0 < g θ) ∧ (∀ᶠ θ in 𝓝[>] θ₀, g θ < 0)) ∨
      ((∀ᶠ θ in 𝓝[<] θ₀, g θ < 0) ∧ (∀ᶠ θ in 𝓝[>] θ₀, 0 < g θ))) :
    (∃ᶠ θ in 𝓝 θ₀, 0 < g θ) ∧ (∃ᶠ θ in 𝓝 θ₀, g θ < 0) := by
  rcases hchg with ⟨hp, hn⟩ | ⟨hn, hp⟩ <;>
    exact ⟨hp.frequently.filter_mono nhdsWithin_le_nhds,
      hn.frequently.filter_mono nhdsWithin_le_nhds⟩

private lemma sign_reversal_of_mul_mono {a b θ₀ : ℝ} {f f' g h : ℝ → ℝ}
    (hmono : MonotoneOn f (Set.Ioo a b) ∨ AntitoneOn f (Set.Ioo a b))
    (hf : ∀ θ ∈ Set.Ioo a b, HasDerivAt f (f' θ) θ)
    (hf' : ∀ θ ∈ Set.Ioo a b, f' θ = g θ * h θ) (hθ₀ : θ₀ ∈ Set.Ioo a b)
    (hchg : ((∀ᶠ θ in 𝓝[<] θ₀, 0 < g θ) ∧ (∀ᶠ θ in 𝓝[>] θ₀, g θ < 0)) ∨
      ((∀ᶠ θ in 𝓝[<] θ₀, g θ < 0) ∧ (∀ᶠ θ in 𝓝[>] θ₀, 0 < g θ)))
    (hne : ∀ᶠ θ in 𝓝[≠] θ₀, h θ ≠ 0) :
    ((∀ᶠ θ in 𝓝[<] θ₀, 0 < h θ) ∧ (∀ᶠ θ in 𝓝[>] θ₀, h θ < 0)) ∨
      ((∀ᶠ θ in 𝓝[<] θ₀, h θ < 0) ∧ (∀ᶠ θ in 𝓝[>] θ₀, 0 < h θ)) := by
  have hL₀ : ∀ᶠ θ in 𝓝[<] θ₀, θ ∈ Set.Ioo a b ∧ h θ ≠ 0 := Filter.Eventually.and
    (nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds hθ₀)) (nhdsWithin_mono θ₀ (fun _ h ↦ ne_of_lt h) hne)
  have hR₀ : ∀ᶠ θ in 𝓝[>] θ₀, θ ∈ Set.Ioo a b ∧ h θ ≠ 0 := Filter.Eventually.and
    (nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds hθ₀)) (nhdsWithin_mono θ₀ (fun _ h ↦ ne_of_gt h) hne)
  have hp : ∀ {x y : ℝ}, 0 ≤ x * y → y ≠ 0 → 0 < x → 0 < y := fun hxy hy hx ↦
    (lt_or_gt_of_ne hy).resolve_left fun h ↦ (mul_neg_of_pos_of_neg hx h).not_ge hxy
  have hn : ∀ {x y : ℝ}, 0 ≤ x * y → y ≠ 0 → x < 0 → y < 0 := fun hxy hy hx ↦
    (lt_or_gt_of_ne hy).resolve_right fun h ↦ (mul_neg_of_neg_of_pos hx h).not_ge hxy
  rcases hasDerivAt_mono_sign_const hmono hf with hnn | hnp <;> rcases hchg with ⟨hL, hR⟩ | ⟨hL, hR⟩
  · exact .inl ⟨(hL₀.and hL).mono fun θ ⟨⟨hi, h0⟩, hg⟩ ↦ hp (hf' θ hi ▸ hnn θ hi) h0 hg,
      (hR₀.and hR).mono fun θ ⟨⟨hi, h0⟩, hg⟩ ↦ hn (hf' θ hi ▸ hnn θ hi) h0 hg⟩
  · exact .inr ⟨(hL₀.and hL).mono fun θ ⟨⟨hi, h0⟩, hg⟩ ↦ hn (hf' θ hi ▸ hnn θ hi) h0 hg,
      (hR₀.and hR).mono fun θ ⟨⟨hi, h0⟩, hg⟩ ↦ hp (hf' θ hi ▸ hnn θ hi) h0 hg⟩
  · exact .inr ⟨(hL₀.and hL).mono fun θ ⟨⟨hi, h0⟩, hg⟩ ↦
        hn (by linarith [hf' θ hi ▸ hnp θ hi] : 0 ≤ (-g θ) * h θ) h0 (neg_lt_zero.mpr hg),
      (hR₀.and hR).mono fun θ ⟨⟨hi, h0⟩, hg⟩ ↦
        hp (by linarith [hf' θ hi ▸ hnp θ hi] : 0 ≤ (-g θ) * h θ) h0 (neg_pos.mpr hg)⟩
  · exact .inl ⟨(hL₀.and hL).mono fun θ ⟨⟨hi, h0⟩, hg⟩ ↦
        hp (by linarith [hf' θ hi ▸ hnp θ hi] : 0 ≤ (-g θ) * h θ) h0 (neg_pos.mpr hg),
      (hR₀.and hR).mono fun θ ⟨⟨hi, h0⟩, hg⟩ ↦
        hn (by linarith [hf' θ hi ▸ hnp θ hi] : 0 ≤ (-g θ) * h θ) h0 (neg_lt_zero.mpr hg)⟩

private lemma sin_sign_change_at_mul_pi (n : ℤ) :
    ((∀ᶠ θ in 𝓝[<] ((n : ℝ) * π), 0 < Real.sin θ) ∧
      (∀ᶠ θ in 𝓝[>] ((n : ℝ) * π), Real.sin θ < 0)) ∨
    ((∀ᶠ θ in 𝓝[<] ((n : ℝ) * π), Real.sin θ < 0) ∧
      (∀ᶠ θ in 𝓝[>] ((n : ℝ) * π), 0 < Real.sin θ)) :=
  sign_change_of_hasDerivAt_zero (Real.hasDerivAt_sin ((n : ℝ) * π)) (Real.sin_int_mul_pi n)
    (by rw [Real.cos_int_mul_pi]; exact zpow_ne_zero n (by norm_num))

private lemma two_mul_sin_two_mul_sign_change_at_half_mul_pi (m : ℤ) :
    ((∀ᶠ θ in 𝓝[<] ((m : ℝ) * (π / 2)), 0 < 2 * Real.sin (2 * θ)) ∧
      (∀ᶠ θ in 𝓝[>] ((m : ℝ) * (π / 2)), 2 * Real.sin (2 * θ) < 0)) ∨
    ((∀ᶠ θ in 𝓝[<] ((m : ℝ) * (π / 2)), 2 * Real.sin (2 * θ) < 0) ∧
      (∀ᶠ θ in 𝓝[>] ((m : ℝ) * (π / 2)), 0 < 2 * Real.sin (2 * θ))) := by
  have harg : 2 * ((m : ℝ) * (π / 2)) = (m : ℝ) * π := by ring
  have hd : HasDerivAt (fun θ ↦ 2 * Real.sin (2 * θ))
      (4 * Real.cos (2 * ((m : ℝ) * (π / 2)))) ((m : ℝ) * (π / 2)) :=
    (((Real.hasDerivAt_sin (2 * ((m : ℝ) * (π / 2)))).comp ((m : ℝ) * (π / 2))
      ((hasDerivAt_id _).const_mul (2 : ℝ))).const_mul (2 : ℝ)).congr_deriv (by ring)
  exact sign_change_of_hasDerivAt_zero hd (by rw [harg, Real.sin_int_mul_pi, mul_zero])
    (by rw [harg, Real.cos_int_mul_pi]
        exact mul_ne_zero (by norm_num) (zpow_ne_zero m (by norm_num)))

/-- If a vertical mirror (`y`-coordinate monotone on `Set.Ioo a b`) is inclination-parametrized by
continuous `R`, and `R` changes sign in every neighborhood of `θ₀ ∈ Set.Ioo a b`, then
`sin θ₀ = 0`, `θ₀ = n * π` for some `n : ℤ`, and `R θ₀ = 0` (horizontal cusp). -/
theorem vertical_mirror_sign_change_at_mul_pi {a b θ₀ : ℝ} {r : ℝ → ℝ²} {R : ℝ → ℝ}
    (hr : IsInclinationParamOn (Set.Ioo a b) r R)
    (hR : ContinuousOn R (Set.Ioo a b))
    (hmono : MonotoneOn (fun θ ↦ r θ 1) (Set.Ioo a b) ∨
      AntitoneOn (fun θ ↦ r θ 1) (Set.Ioo a b))
    (hθ₀ : θ₀ ∈ Set.Ioo a b)
    (hpos : ∃ᶠ θ in 𝓝 θ₀, 0 < R θ) (hneg : ∃ᶠ θ in 𝓝 θ₀, R θ < 0) :
    Real.sin θ₀ = 0 ∧ (∃ n : ℤ, θ₀ = (n : ℝ) * π) ∧ R θ₀ = 0 := by
  have hy : ∀ θ ∈ Set.Ioo a b, HasDerivAt (fun t ↦ r t 1) (R θ * Real.sin θ) θ :=
    fun θ hθ ↦ (hasDerivWithinAt_y_of_isInclinationParamOn hr hθ).hasDerivAt
      (isOpen_Ioo.mem_nhds hθ)
  have hsin : Real.sin θ₀ = 0 :=
    mul_eq_zero_of_sign_change_mono hmono hy (fun _ _ ↦ rfl) hθ₀ Real.continuous_sin.continuousAt
      hpos hneg
  obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp hsin
  have hR0 : R θ₀ = 0 :=
    eq_zero_of_continuousAt_sign_change (hR.continuousAt (isOpen_Ioo.mem_nhds hθ₀)) hpos hneg
  exact ⟨hsin, ⟨n, hn.symm⟩, hR0⟩

/-- At any interior multiple `n * π ∈ Set.Ioo a b`, a vertical mirror with continuous signed radius
`R` satisfies `R (n * π) = 0` and has vanishing velocity `HasDerivAt r 0 (n * π)`. -/
theorem vertical_mirror_radius_eq_zero_at_mul_pi {a b : ℝ} {r : ℝ → ℝ²} {R : ℝ → ℝ} {n : ℤ}
    (hθ₀ : (n : ℝ) * π ∈ Set.Ioo a b) (hr : IsInclinationParamOn (Set.Ioo a b) r R)
    (hR_cont : ContinuousOn R (Set.Ioo a b))
    (hvert : MonotoneOn (fun θ ↦ r θ 1) (Set.Ioo a b) ∨
      AntitoneOn (fun θ ↦ r θ 1) (Set.Ioo a b)) :
    R ((n : ℝ) * π) = 0 ∧ HasDerivAt r 0 ((n : ℝ) * π) := by
  obtain ⟨hpos, hneg⟩ := frequently_pos_neg_of_sign_change (sin_sign_change_at_mul_pi n)
  have hR0 : R ((n : ℝ) * π) = 0 := mul_eq_zero_of_sign_change_mono hvert
    (fun _ hθ ↦ (hasDerivWithinAt_y_of_isInclinationParamOn hr hθ).hasDerivAt
      (isOpen_Ioo.mem_nhds hθ))
    (fun θ _ ↦ mul_comm (R θ) (Real.sin θ)) hθ₀
    (hR_cont.continuousAt (isOpen_Ioo.mem_nhds hθ₀)) hpos hneg
  exact ⟨hR0, by
    simpa [hR0] using (isInclinationParamOn_iff.mp hr ((n : ℝ) * π) hθ₀).hasDerivAt
      (isOpen_Ioo.mem_nhds hθ₀)⟩

/-- If `R` is eventually nonzero on `𝓝[≠] (n * π)` for a vertical mirror on `Set.Ioo a b`, then
`R` strictly changes sign across `n * π`. -/
theorem vertical_mirror_sign_reversal_at_mul_pi {a b : ℝ} {r : ℝ → ℝ²} {R : ℝ → ℝ} {n : ℤ}
    (hθ₀ : (n : ℝ) * π ∈ Set.Ioo a b) (hr : IsInclinationParamOn (Set.Ioo a b) r R)
    (hvert : MonotoneOn (fun θ ↦ r θ 1) (Set.Ioo a b) ∨
      AntitoneOn (fun θ ↦ r θ 1) (Set.Ioo a b))
    (hne : ∀ᶠ θ in 𝓝[≠] ((n : ℝ) * π), R θ ≠ 0) :
    ((∀ᶠ θ in 𝓝[<] ((n : ℝ) * π), 0 < R θ) ∧ (∀ᶠ θ in 𝓝[>] ((n : ℝ) * π), R θ < 0)) ∨
    ((∀ᶠ θ in 𝓝[<] ((n : ℝ) * π), R θ < 0) ∧ (∀ᶠ θ in 𝓝[>] ((n : ℝ) * π), 0 < R θ)) :=
  sign_reversal_of_mul_mono hvert
    (fun _ hθ ↦ (hasDerivWithinAt_y_of_isInclinationParamOn hr hθ).hasDerivAt
      (isOpen_Ioo.mem_nhds hθ))
    (fun θ _ ↦ mul_comm (R θ) (Real.sin θ)) hθ₀ (sin_sign_change_at_mul_pi n) hne

private lemma exists_Ioo_subset_avoiding_int_mul {x z p : ℝ} (hxz : x < z) (hp : 0 < p) :
    ∃ u v, x ≤ u ∧ u < v ∧ v ≤ z ∧ ∀ t ∈ Set.Ioo u v, ∀ n : ℤ, t ≠ (n : ℝ) * p := by
  let d : ℝ := min z (x + p / 2)
  have hxd : x < d := lt_min hxz (by linarith)
  have hdz : d ≤ z := min_le_left _ _
  have hd_sub : d - x ≤ p / 2 := by linarith [min_le_right z (x + p / 2)]
  by_cases hex : ∃ n : ℤ, (n : ℝ) * p ∈ Set.Ioo x d
  · obtain ⟨n, hnx, hnd⟩ := hex
    refine ⟨x, (n : ℝ) * p, le_rfl, hnx, hnd.le.trans hdz, fun t ht m hm ↦ ?_⟩
    have hm_lt : m < n := by
      have : (m : ℝ) * p < (n : ℝ) * p := hm ▸ ht.2
      exact Int.cast_lt.mp (lt_of_mul_lt_mul_right this hp.le)
    have hge : (1 : ℝ) * p ≤ ((n - m : ℤ) : ℝ) * p := by
      have h1 : (1 : ℝ) ≤ ((n - m : ℤ) : ℝ) := by exact_mod_cast (by omega : (1 : ℤ) ≤ n - m)
      exact mul_le_mul_of_nonneg_right h1 hp.le
    have hdiff : p ≤ (n : ℝ) * p - t := by
      rw [hm]
      calc p = (1 : ℝ) * p := (one_mul p).symm
        _ ≤ ((n - m : ℤ) : ℝ) * p := hge
        _ = (n : ℝ) * p - (m : ℝ) * p := by push_cast; ring
    have hlt_p : (n : ℝ) * p - t < p / 2 := by
      linarith [ht.1, hnd, hd_sub]
    linarith
  · refine ⟨x, d, le_rfl, hxd, hdz, fun t ht n hn ↦ hex ⟨n, hn ▸ ht⟩⟩

private lemma strictMonoOn_Ioo_of_nonneg_pos_avoiding {a b p : ℝ} {f f' : ℝ → ℝ}
    (hp : 0 < p) (hf : ∀ θ ∈ Set.Ioo a b, HasDerivWithinAt f (f' θ) (Set.Ioo a b) θ)
    (hnn : ∀ θ ∈ Set.Ioo a b, 0 ≤ f' θ)
    (hpos : ∀ θ ∈ Set.Ioo a b, (∀ n : ℤ, θ ≠ (n : ℝ) * p) → 0 < f' θ) :
    StrictMonoOn f (Set.Ioo a b) := by
  have hcont : ContinuousOn f (Set.Ioo a b) := fun θ hθ ↦ (hf θ hθ).continuousWithinAt
  have hmono : MonotoneOn f (Set.Ioo a b) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioo a b) hcont
      (by simpa [interior_Ioo] using hf) (by simpa [interior_Ioo] using hnn)
  intro x hx z hz hxz
  obtain ⟨u, v, hxu, huv, hvz, havoid⟩ := exists_Ioo_subset_avoiding_int_mul hxz hp
  have huv_sub : Set.Ioo u v ⊆ Set.Ioo a b :=
    fun t ht ↦ ⟨lt_of_le_of_lt (hx.1.le.trans hxu) ht.1, lt_of_lt_of_le ht.2 (hvz.trans hz.2.le)⟩
  have hsmono : StrictMonoOn f (Set.Ioo u v) :=
    strictMonoOn_of_hasDerivWithinAt_pos (convex_Ioo u v) (hcont.mono huv_sub)
      (by simpa [interior_Ioo] using fun t ht ↦ (hf t (huv_sub ht)).mono huv_sub)
      (by simpa [interior_Ioo] using fun t ht ↦ hpos t (huv_sub ht) (havoid t ht))
  let w₁ : ℝ := u + (v - u) / 3
  let w₂ : ℝ := u + 2 * (v - u) / 3
  have hw₁ : w₁ ∈ Set.Ioo u v := by dsimp [w₁]; constructor <;> linarith
  have hw₂ : w₂ ∈ Set.Ioo u v := by dsimp [w₂]; constructor <;> linarith
  have hw₁₂ : w₁ < w₂ := by dsimp [w₁, w₂]; linarith
  calc f x ≤ f w₁ := hmono hx (huv_sub hw₁) (by linarith [hw₁.1])
    _ < f w₂ := hsmono hw₁ hw₂ hw₁₂
    _ ≤ f z := hmono (huv_sub hw₂) hz (by linarith [hw₂.2])

/-- If `r` is inclination-parametrized by `R` on `Set.Ioo a b` and `0 < R θ * sin θ` away from
multiples of `π`, then `θ ↦ r θ 1` is strictly increasing on `Set.Ioo a b`. -/
theorem strictMonoOn_y_of_pos_away_from_mul_pi {a b : ℝ} {r : ℝ → ℝ²} {R : ℝ → ℝ}
    (hr : IsInclinationParamOn (Set.Ioo a b) r R)
    (hpos : ∀ θ ∈ Set.Ioo a b, Real.sin θ ≠ 0 → 0 < R θ * Real.sin θ) :
    StrictMonoOn (fun θ ↦ r θ 1) (Set.Ioo a b) := by
  have hy : ∀ θ ∈ Set.Ioo a b,
      HasDerivWithinAt (fun t ↦ r t 1) (R θ * Real.sin θ) (Set.Ioo a b) θ :=
    fun θ hθ ↦ hasDerivWithinAt_y_of_isInclinationParamOn hr hθ
  exact strictMonoOn_Ioo_of_nonneg_pos_avoiding Real.pi_pos hy
    (fun θ hθ ↦ by
      by_cases hs : Real.sin θ = 0
      · simp [hs]
      · exact (hpos θ hθ hs).le)
    (fun θ hθ hav ↦ hpos θ hθ fun hs ↦ by
      obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp hs
      exact hav n hn.symm)

/-- If `r` is inclination-parametrized by `R` on `Set.Ioo a b` and `R θ * sin θ < 0` away from
multiples of `π`, then `θ ↦ r θ 1` is strictly decreasing on `Set.Ioo a b`. -/
theorem strictAntiOn_y_of_neg_away_from_mul_pi {a b : ℝ} {r : ℝ → ℝ²} {R : ℝ → ℝ}
    (hr : IsInclinationParamOn (Set.Ioo a b) r R)
    (hneg : ∀ θ ∈ Set.Ioo a b, Real.sin θ ≠ 0 → R θ * Real.sin θ < 0) :
    StrictAntiOn (fun θ ↦ r θ 1) (Set.Ioo a b) := by
  have hy : ∀ θ ∈ Set.Ioo a b,
      HasDerivWithinAt (fun t ↦ r t 1) (R θ * Real.sin θ) (Set.Ioo a b) θ :=
    fun θ hθ ↦ hasDerivWithinAt_y_of_isInclinationParamOn hr hθ
  have hsm_neg : StrictMonoOn (fun θ ↦ -(r θ 1)) (Set.Ioo a b) :=
    strictMonoOn_Ioo_of_nonneg_pos_avoiding Real.pi_pos (fun θ hθ ↦ (hy θ hθ).neg)
      (fun θ hθ ↦ by
        by_cases hs : Real.sin θ = 0
        · simp [hs]
        · linarith [hneg θ hθ hs])
      (fun θ hθ hav ↦ by
        have hs : Real.sin θ ≠ 0 := fun hs ↦ by
          obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp hs
          exact hav n hn.symm
        linarith [hneg θ hθ hs])
  exact fun x hx y hy hxy ↦ neg_lt_neg_iff.mp (hsm_neg hx hy hxy)

/-- Converse cusp-location criterion: if `r` is inclination-parametrized by `R` on `Set.Ioo a b`
and `R θ * sin θ` is strictly positive (or strictly negative) everywhere away from multiples of `π`,
then `θ ↦ r θ 1` is strictly monotone on `Set.Ioo a b` and `r` is a vertical curve on
`Set.Ioo a b`. -/
theorem vertical_mirror_of_sign_alternating {a b : ℝ} {r : ℝ → ℝ²} {R : ℝ → ℝ}
    (hr : IsInclinationParamOn (Set.Ioo a b) r R)
    (hsign : (∀ θ ∈ Set.Ioo a b, Real.sin θ ≠ 0 → 0 < R θ * Real.sin θ) ∨
      (∀ θ ∈ Set.Ioo a b, Real.sin θ ≠ 0 → R θ * Real.sin θ < 0)) :
    (StrictMonoOn (fun θ ↦ r θ 1) (Set.Ioo a b) ∨
      StrictAntiOn (fun θ ↦ r θ 1) (Set.Ioo a b)) ∧ IsVerticalCurveOn (Set.Ioo a b) r := by
  rcases hsign with hpos | hneg
  · have hsm := strictMonoOn_y_of_pos_away_from_mul_pi hr hpos
    exact ⟨Or.inl hsm, isVerticalCurveOn_of_strictMonoOn_y hsm⟩
  · have hsa := strictAntiOn_y_of_neg_away_from_mul_pi hr hneg
    exact ⟨Or.inr hsa, isVerticalCurveOn_of_strictAntiOn_y hsa⟩

/-- Reconstructing a mirror from continuous `R` whose sign alternates with `sin θ` on
`Set.Ioo a b` produces a vertical mirror on `Set.Ioo a b`. -/
theorem reconstructCurve_vertical_of_sign_alternating {a b θ₀ : ℝ} {R : ℝ → ℝ}
    (hR : ContinuousOn R (Set.Ioo a b)) (hθ₀ : θ₀ ∈ Set.Ioo a b) (r₀ : ℝ²)
    (hsign : (∀ θ ∈ Set.Ioo a b, Real.sin θ ≠ 0 → 0 < R θ * Real.sin θ) ∨
      (∀ θ ∈ Set.Ioo a b, Real.sin θ ≠ 0 → R θ * Real.sin θ < 0)) :
    IsVerticalCurveOn (Set.Ioo a b) (reconstructCurve R θ₀ r₀) :=
  (vertical_mirror_of_sign_alternating (isInclinationParamOn_reconstructCurve hR hθ₀ r₀) hsign).2

/-- At `θ = n * π` (horizontal tangents/cusps of the mirror), the caustic by reflection coincides
with the mirror point `r (n * π)`. -/
@[simp, grind =]
theorem reflectionCaustic_at_mul_pi (r : ℝ → ℝ²) (R : ℝ → ℝ) (n : ℤ) :
    reflectionCaustic r R ((n : ℝ) * π) = r ((n : ℝ) * π) := by
  rw [reflectionCaustic_apply, Real.sin_int_mul_pi, mul_zero, zero_smul, add_zero]

/-- At `θ = 0`, the caustic by reflection coincides with `r 0`. -/
@[simp, grind =]
theorem reflectionCaustic_at_zero (r : ℝ → ℝ²) (R : ℝ → ℝ) :
    reflectionCaustic r R 0 = r 0 := by
  simpa using reflectionCaustic_at_mul_pi r R 0

/-- At vertical tangency points `θ = (n + 1 / 2) * π` of the mirror:
1) `reflectionCaustic r R θ` has the same `y`-coordinate as `r θ`,
2) the horizontal offset and Euclidean distance to `r θ` equal `(1 / 2) * |R θ|`, and
3) `reflectionCaustic r R θ` is the midpoint of `r θ` and the center of curvature
   `evoluteCurve r R θ`. -/
theorem reflectionCaustic_at_half_pi (r : ℝ → ℝ²) (R : ℝ → ℝ) (n : ℤ) :
    let θ := ((n : ℝ) + 1 / 2) * π
    reflectionCaustic r R θ 1 = r θ 1 ∧
      |reflectionCaustic r R θ 0 - r θ 0| = (1 / 2) * |R θ| ∧
      ‖reflectionCaustic r R θ - r θ‖ = (1 / 2) * |R θ| ∧
      reflectionCaustic r R θ = (1 / 2 : ℝ) • (r θ + evoluteCurve r R θ) := by
  intro θ
  have hθ_add : θ = (n : ℝ) * π + π / 2 := by dsimp [θ]; ring
  have h2θ : 2 * θ = ((2 * n + 1 : ℤ) : ℝ) * π := by dsimp [θ]; push_cast; ring
  have hsin_θ : Real.sin θ = (-1 : ℝ) ^ n := by
    rw [hθ_add, Real.sin_add_pi_div_two, Real.cos_int_mul_pi]
  have hcos_θ : Real.cos θ = 0 := by
    rw [hθ_add, Real.cos_add_pi_div_two, Real.sin_int_mul_pi, neg_zero]
  have hsin_2θ : Real.sin (2 * θ) = 0 := by
    rw [h2θ, Real.sin_int_mul_pi]
  have hcos_2θ : Real.cos (2 * θ) = -1 := by
    rw [h2θ, Real.cos_int_mul_pi, zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_mul,
      show (-1 : ℝ) ^ (2 : ℤ) = 1 by norm_num, one_zpow, zpow_one, one_mul]
  have habs_sin : |Real.sin θ| = 1 := by
    rw [hsin_θ]
    simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [reflectionCaustic_apply_one, hsin_2θ]
  · rw [reflectionCaustic_apply_zero, hcos_2θ]
    have hdiff : r θ 0 + (1 / 2) * R θ * Real.sin θ * (-1) - r θ 0 =
        -((1 / 2) * R θ * Real.sin θ) := by ring
    rw [hdiff, abs_neg, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), habs_sin,
      mul_one]
  · rw [reflectionCaustic_ray_length, abs_mul, habs_sin, mul_one]
  · ext i; fin_cases i
    · simp only [Fin.zero_eta, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul,
        reflectionCaustic_apply_zero, evoluteCurve_apply_zero, hcos_2θ]
      ring
    · simp only [Fin.mk_one, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul,
        reflectionCaustic_apply_one, evoluteCurve_apply_one, hsin_2θ, hcos_θ]
      ring

/-- If a mirror's caustic by reflection has monotone `y`-coordinate on `Set.Ioo a b`, `R` is `C¹`
with continuous derivative `R'`, and `reflectionCausticRadius R R'` changes sign at
`θ₀ ∈ Set.Ioo a b`, then `sin (2 * θ₀) = 0`, `θ₀ = m * (π / 2)` for some `m : ℤ` (mirror cusp or
vertical tangency), and `reflectionCausticRadius R R' θ₀ = 0`. -/
theorem vertical_reflectionCaustic_cusp_locs {a b θ₀ : ℝ} {r : ℝ → ℝ²} {R R' : ℝ → ℝ}
    (hr : IsInclinationParamOn (Set.Ioo a b) r R)
    (hR : ∀ θ ∈ Set.Ioo a b, HasDerivWithinAt R (R' θ) (Set.Ioo a b) θ)
    (hR' : ContinuousOn R' (Set.Ioo a b))
    (hmono : MonotoneOn (fun θ ↦ reflectionCaustic r R θ 1) (Set.Ioo a b) ∨
      AntitoneOn (fun θ ↦ reflectionCaustic r R θ 1) (Set.Ioo a b))
    (hθ₀ : θ₀ ∈ Set.Ioo a b)
    (hpos : ∃ᶠ θ in 𝓝 θ₀, 0 < reflectionCausticRadius R R' θ)
    (hneg : ∃ᶠ θ in 𝓝 θ₀, reflectionCausticRadius R R' θ < 0) :
    Real.sin (2 * θ₀) = 0 ∧ (∃ m : ℤ, θ₀ = (m : ℝ) * (π / 2)) ∧
      reflectionCausticRadius R R' θ₀ = 0 := by
  have hy : ∀ θ ∈ Set.Ioo a b, HasDerivAt (fun t ↦ reflectionCaustic r R t 1)
      (2 * reflectionCausticRadius R R' θ * Real.sin (2 * θ)) θ := fun θ hθ ↦ by
    have hcaust := (hasDerivWithinAt_reflectionCaustic
      (isInclinationParamOn_iff.mp hr θ hθ) (hR θ hθ)).hasDerivAt (isOpen_Ioo.mem_nhds hθ)
    have hc := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1).hasFDerivAt.comp_hasDerivAt θ hcaust
    convert hc using 1
    · rfl
    · simp
  have hsin2 : Real.sin (2 * θ₀) = 0 :=
    mul_eq_zero_of_sign_change_mono (g := fun θ ↦ 2 * reflectionCausticRadius R R' θ)
      hmono hy (fun θ _ ↦ rfl) hθ₀
      (Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousAt
      (hpos.mono fun _ h ↦ mul_pos two_pos h)
      (hneg.mono fun _ h ↦ mul_neg_of_pos_of_neg two_pos h)
  obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.mp hsin2
  have hR_contOn : ContinuousOn R (Set.Ioo a b) := fun θ hθ ↦ (hR θ hθ).continuousWithinAt
  have hR_cont : ContinuousAt R θ₀ := hR_contOn.continuousAt (isOpen_Ioo.mem_nhds hθ₀)
  have hR'_cont : ContinuousAt R' θ₀ := hR'.continuousAt (isOpen_Ioo.mem_nhds hθ₀)
  have hrad_cont : ContinuousAt (reflectionCausticRadius R R') θ₀ := by
    rw [reflectionCausticRadius_def]
    exact (((continuousAt_const.mul Real.continuous_cos.continuousAt).mul hR_cont).add
      (Real.continuous_sin.continuousAt.mul hR'_cont)).div_const 4
  have hrad0 : reflectionCausticRadius R R' θ₀ = 0 :=
    eq_zero_of_continuousAt_sign_change hrad_cont hpos hneg
  exact ⟨hsin2, ⟨m, by linarith⟩, hrad0⟩

private lemma hasDerivAt_reflectionCaustic_y {a b : ℝ} {r : ℝ → ℝ²} {R R' : ℝ → ℝ}
    (hr : IsInclinationParamOn (Set.Ioo a b) r R)
    (hR : ∀ θ ∈ Set.Ioo a b, HasDerivAt R (R' θ) θ) {θ : ℝ} (hθ : θ ∈ Set.Ioo a b) :
    HasDerivAt (fun t ↦ reflectionCaustic r R t 1)
      ((2 * Real.sin (2 * θ)) * reflectionCausticRadius R R' θ) θ := by
  have hc := hasDerivAt_reflectionCaustic
    ((isInclinationParamOn_iff.mp hr θ hθ).hasDerivAt (isOpen_Ioo.mem_nhds hθ)) (hR θ hθ)
  exact ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1).hasFDerivAt.comp_hasDerivAt θ hc).congr_deriv
    (by simp [mul_comm, mul_assoc, mul_left_comm])

/-- Forward cusp existence for vertical caustics by reflection at any interior `m * (π / 2)`:
`reflectionCausticRadius R R' (m * (π / 2)) = 0` and `HasDerivAt (reflectionCaustic r R) 0`. -/
theorem vertical_reflectionCaustic_cusp_at_half_mul_pi {a b : ℝ} {r : ℝ → ℝ²} {R R' : ℝ → ℝ}
    {m : ℤ} (hθ₀ : (m : ℝ) * (π / 2) ∈ Set.Ioo a b) (hr : IsInclinationParamOn (Set.Ioo a b) r R)
    (hR : ∀ θ ∈ Set.Ioo a b, HasDerivAt R (R' θ) θ) (hR'_cont : ContinuousOn R' (Set.Ioo a b))
    (hc_vert : MonotoneOn (fun θ ↦ reflectionCaustic r R θ 1) (Set.Ioo a b) ∨
      AntitoneOn (fun θ ↦ reflectionCaustic r R θ 1) (Set.Ioo a b)) :
    reflectionCausticRadius R R' ((m : ℝ) * (π / 2)) = 0 ∧
      HasDerivAt (reflectionCaustic r R) 0 ((m : ℝ) * (π / 2)) := by
  set θ₀ : ℝ := (m : ℝ) * (π / 2)
  have hrad_cont : ContinuousAt (reflectionCausticRadius R R') θ₀ := by
    rw [reflectionCausticRadius_def]
    exact (((continuousAt_const.mul Real.continuous_cos.continuousAt).mul
      (hR θ₀ hθ₀).continuousAt).add (Real.continuous_sin.continuousAt.mul
        (hR'_cont.continuousAt (isOpen_Ioo.mem_nhds hθ₀)))).div_const 4
  obtain ⟨hpos, hneg⟩ :=
    frequently_pos_neg_of_sign_change (two_mul_sin_two_mul_sign_change_at_half_mul_pi m)
  have hrad0 : reflectionCausticRadius R R' θ₀ = 0 :=
    mul_eq_zero_of_sign_change_mono hc_vert (fun _ hθ ↦ hasDerivAt_reflectionCaustic_y hr hR hθ)
      (fun _ _ ↦ rfl) hθ₀ hrad_cont hpos hneg
  refine ⟨hrad0, ?_⟩
  simpa [hrad0] using hasDerivAt_reflectionCaustic
    ((isInclinationParamOn_iff.mp hr θ₀ hθ₀).hasDerivAt (isOpen_Ioo.mem_nhds hθ₀)) (hR θ₀ hθ₀)

/-- Specialization of `vertical_reflectionCaustic_cusp_at_half_mul_pi` to even multiples `n * π`:
both caustic and mirror have cusps (`R₁ = 0`, `R = 0`) and coincide (`c (n * π) = r (n * π)`). -/
theorem vertical_reflectionCaustic_cusp_at_mul_pi {a b : ℝ} {r : ℝ → ℝ²} {R R' : ℝ → ℝ} {n : ℤ}
    (hθ₀ : (n : ℝ) * π ∈ Set.Ioo a b) (hr : IsInclinationParamOn (Set.Ioo a b) r R)
    (hR : ∀ θ ∈ Set.Ioo a b, HasDerivAt R (R' θ) θ) (hR'_cont : ContinuousOn R' (Set.Ioo a b))
    (hc_vert : MonotoneOn (fun θ ↦ reflectionCaustic r R θ 1) (Set.Ioo a b) ∨
      AntitoneOn (fun θ ↦ reflectionCaustic r R θ 1) (Set.Ioo a b)) :
    reflectionCausticRadius R R' ((n : ℝ) * π) = 0 ∧
      HasDerivAt (reflectionCaustic r R) 0 ((n : ℝ) * π) ∧
      R ((n : ℝ) * π) = 0 ∧ reflectionCaustic r R ((n : ℝ) * π) = r ((n : ℝ) * π) := by
  have heq : ((2 * n : ℤ) : ℝ) * (π / 2) = (n : ℝ) * π := by push_cast; ring
  have ⟨hrad0, hdc⟩ := vertical_reflectionCaustic_cusp_at_half_mul_pi
    (m := 2 * n) (heq.symm ▸ hθ₀) hr hR hR'_cont hc_vert
  rw [heq] at hrad0 hdc
  refine ⟨hrad0, hdc, ?_, reflectionCaustic_at_mul_pi r R n⟩
  rw [reflectionCausticRadius_apply, Real.sin_int_mul_pi, Real.cos_int_mul_pi] at hrad0
  exact (mul_eq_zero.mp (by linarith : 3 * (-1 : ℝ) ^ n * R ((n : ℝ) * π) = 0)).resolve_left
    (mul_ne_zero (by norm_num) (zpow_ne_zero n (by norm_num)))

/-- Specialization of `vertical_reflectionCaustic_cusp_at_half_mul_pi` to `(n + 1 / 2) * π`:
`R₁ = 0`, vanishing velocity, `R' θ₀ = 0`, same `y`-coordinate, horizontal offset `|R θ₀| / 2`. -/
theorem vertical_reflectionCaustic_cusp_at_half_pi {a b : ℝ} {r : ℝ → ℝ²} {R R' : ℝ → ℝ} {n : ℤ}
    (hθ₀ : ((n : ℝ) + 1 / 2) * π ∈ Set.Ioo a b) (hr : IsInclinationParamOn (Set.Ioo a b) r R)
    (hR : ∀ θ ∈ Set.Ioo a b, HasDerivAt R (R' θ) θ) (hR'_cont : ContinuousOn R' (Set.Ioo a b))
    (hc_vert : MonotoneOn (fun θ ↦ reflectionCaustic r R θ 1) (Set.Ioo a b) ∨
      AntitoneOn (fun θ ↦ reflectionCaustic r R θ 1) (Set.Ioo a b)) :
    let θ₀ := ((n : ℝ) + 1 / 2) * π
    reflectionCausticRadius R R' θ₀ = 0 ∧ HasDerivAt (reflectionCaustic r R) 0 θ₀ ∧
      R' θ₀ = 0 ∧ reflectionCaustic r R θ₀ 1 = r θ₀ 1 ∧
      |reflectionCaustic r R θ₀ 0 - r θ₀ 0| = (1 / 2) * |R θ₀| := by
  intro θ₀
  have heq : ((2 * n + 1 : ℤ) : ℝ) * (π / 2) = θ₀ := by dsimp [θ₀]; push_cast; ring
  have ⟨hrad0, hdc⟩ := vertical_reflectionCaustic_cusp_at_half_mul_pi
    (m := 2 * n + 1) (heq.symm ▸ hθ₀) hr hR hR'_cont hc_vert
  rw [heq] at hrad0 hdc
  have ⟨hy, hx, _, _⟩ := reflectionCaustic_at_half_pi r R n
  refine ⟨hrad0, hdc, ?_, hy, hx⟩
  have hθ_add : θ₀ = (n : ℝ) * π + π / 2 := by dsimp [θ₀]; ring
  rw [reflectionCausticRadius_apply, show Real.cos θ₀ = 0 by
      rw [hθ_add, Real.cos_add_pi_div_two, Real.sin_int_mul_pi, neg_zero],
    show Real.sin θ₀ = (-1 : ℝ) ^ n by
      rw [hθ_add, Real.sin_add_pi_div_two, Real.cos_int_mul_pi]] at hrad0
  exact (mul_eq_zero.mp (by linarith : (-1 : ℝ) ^ n * R' θ₀ = 0)).resolve_left
    (zpow_ne_zero n (by norm_num))

/-- Sign-reversal companion for vertical caustics by reflection across `m * (π / 2)`. -/
theorem vertical_reflectionCaustic_sign_reversal_at_half_mul_pi {a b : ℝ} {r : ℝ → ℝ²}
    {R R' : ℝ → ℝ} {m : ℤ} (hθ₀ : (m : ℝ) * (π / 2) ∈ Set.Ioo a b)
    (hr : IsInclinationParamOn (Set.Ioo a b) r R) (hR : ∀ θ ∈ Set.Ioo a b, HasDerivAt R (R' θ) θ)
    (hc_vert : MonotoneOn (fun θ ↦ reflectionCaustic r R θ 1) (Set.Ioo a b) ∨
      AntitoneOn (fun θ ↦ reflectionCaustic r R θ 1) (Set.Ioo a b))
    (hne : ∀ᶠ θ in 𝓝[≠] ((m : ℝ) * (π / 2)), reflectionCausticRadius R R' θ ≠ 0) :
    ((∀ᶠ θ in 𝓝[<] ((m : ℝ) * (π / 2)), 0 < reflectionCausticRadius R R' θ) ∧
      (∀ᶠ θ in 𝓝[>] ((m : ℝ) * (π / 2)), reflectionCausticRadius R R' θ < 0)) ∨
    ((∀ᶠ θ in 𝓝[<] ((m : ℝ) * (π / 2)), reflectionCausticRadius R R' θ < 0) ∧
      (∀ᶠ θ in 𝓝[>] ((m : ℝ) * (π / 2)), 0 < reflectionCausticRadius R R' θ)) :=
  sign_reversal_of_mul_mono hc_vert (fun _ hθ ↦ hasDerivAt_reflectionCaustic_y hr hR hθ)
    (fun _ _ ↦ rfl) hθ₀ (two_mul_sin_two_mul_sign_change_at_half_mul_pi m) hne

/-- Concrete non-degenerate witness on `circleCurve 1` over `Set.Ioo 0 π` at `θ₀ = π / 2`
instantiating `vertical_reflectionCaustic_cusp_at_half_mul_pi`, `_at_half_pi`, and
`_sign_reversal_at_half_mul_pi`. -/
theorem circleCurve_reflectionCaustic_cusp_witness :
    let r := circleCurve 1; let R : ℝ → ℝ := fun _ ↦ 1; let R' : ℝ → ℝ := fun _ ↦ 0
    reflectionCausticRadius R R' (π / 2) = 0 ∧ HasDerivAt (reflectionCaustic r R) 0 (π / 2) ∧
      reflectionCaustic r R (π / 2) 1 = r (π / 2) 1 ∧
      |reflectionCaustic r R (π / 2) 0 - r (π / 2) 0| = 1 / 2 ∧
      (((∀ᶠ θ in 𝓝[<] (π / 2), 0 < reflectionCausticRadius R R' θ) ∧
        (∀ᶠ θ in 𝓝[>] (π / 2), reflectionCausticRadius R R' θ < 0)) ∨
       ((∀ᶠ θ in 𝓝[<] (π / 2), reflectionCausticRadius R R' θ < 0) ∧
        (∀ᶠ θ in 𝓝[>] (π / 2), 0 < reflectionCausticRadius R R' θ))) := by
  intro r R R'
  have hr : IsInclinationParamOn (Set.Ioo 0 π) r R := (isInclinationParam_circleCurve 1).on _
  have hR : ∀ θ ∈ Set.Ioo 0 π, HasDerivAt R (R' θ) θ := fun θ _ ↦ hasDerivAt_const θ 1
  have hθ₀ : ((1 : ℤ) : ℝ) * (π / 2) ∈ Set.Ioo 0 π := by simp [Set.mem_Ioo, Real.pi_pos]
  have hθ₀_eq : (((0 : ℤ) : ℝ) + 1 / 2) * π = π / 2 := by push_cast; ring
  have hmono : MonotoneOn (fun θ ↦ reflectionCaustic r R θ 1) (Set.Ioo 0 π) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioo 0 π)
      (fun _ hθ ↦ (hasDerivAt_reflectionCaustic_y hr hR hθ).continuousAt.continuousWithinAt)
      (by simpa [interior_Ioo] using fun _ hθ ↦
        (hasDerivAt_reflectionCaustic_y hr hR hθ).hasDerivWithinAt)
      fun θ hθ ↦ by
        rw [interior_Ioo] at hθ; rw [reflectionCausticRadius_apply, Real.sin_two_mul]
        have hsin : 0 < Real.sin θ := Real.sin_pos_of_mem_Ioo hθ
        have : 2 * (2 * Real.sin θ * Real.cos θ) * ((3 * Real.cos θ * 1 + Real.sin θ * 0) / 4) =
            3 * Real.sin θ * Real.cos θ ^ 2 := by ring
        rw [this]; positivity
  have hne : ∀ᶠ θ in 𝓝[≠] (((1 : ℤ) : ℝ) * (π / 2)), reflectionCausticRadius R R' θ ≠ 0 :=
    (Filter.Eventually.and (nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds hθ₀))
      self_mem_nhdsWithin).mono fun θ ⟨hIoo, hneθ⟩ h0 ↦ by
        rw [reflectionCausticRadius_apply] at h0
        exact (by simpa using hneθ : θ ≠ π / 2) <| Real.strictAntiOn_cos.injOn
          (Set.Ioo_subset_Icc_self hIoo) ⟨by positivity, half_le_self Real.pi_pos.le⟩
          ((by linarith : Real.cos θ = 0).trans Real.cos_pi_div_two.symm)
  have h1 := vertical_reflectionCaustic_cusp_at_half_mul_pi hθ₀ hr hR continuousOn_const
    (.inl hmono)
  have h2 := vertical_reflectionCaustic_cusp_at_half_pi (n := 0)
    (by rw [hθ₀_eq]; simpa using hθ₀) hr hR continuousOn_const (.inl hmono)
  have h3 := vertical_reflectionCaustic_sign_reversal_at_half_mul_pi hθ₀ hr hR (.inl hmono) hne
  simp only [Int.cast_one, one_mul] at h1 h3; rw [hθ₀_eq] at h2
  exact ⟨h1.1, h1.2, h2.2.2.2.1, by simpa [R] using h2.2.2.2.2, h3⟩

/-- Concrete non-degenerate witness on the cycloidal mirror `R(θ) = sin θ` over
`Set.Ioo (-(π / 2)) (π / 2)` at `θ₀ = 0`. -/
theorem cycloid_vertical_mirror_cusp_witness :
    let r := reconstructCurve Real.sin 0 0
    Real.sin 0 = 0 ∧ HasDerivAt r 0 0 ∧
      (((∀ᶠ θ in 𝓝[<] (0 : ℝ), 0 < Real.sin θ) ∧ (∀ᶠ θ in 𝓝[>] (0 : ℝ), Real.sin θ < 0)) ∨
       ((∀ᶠ θ in 𝓝[<] (0 : ℝ), Real.sin θ < 0) ∧ (∀ᶠ θ in 𝓝[>] (0 : ℝ), 0 < Real.sin θ))) := by
  intro r
  have hθ₀ : ((0 : ℤ) : ℝ) * π ∈ Set.Ioo (-(π / 2)) (π / 2) := by simp [Set.mem_Ioo, Real.pi_pos]
  have hr : IsInclinationParamOn (Set.Ioo (-(π / 2)) (π / 2)) r Real.sin :=
    isInclinationParamOn_reconstructCurve Real.continuous_sin.continuousOn (by simpa using hθ₀) 0
  have hmono : MonotoneOn (fun θ ↦ r θ 1) (Set.Ioo (-(π / 2)) (π / 2)) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioo _ _)
      (fun _ hθ ↦ (hasDerivWithinAt_y_of_isInclinationParamOn hr hθ).continuousWithinAt)
      (by simpa [interior_Ioo] using fun _ hθ ↦ hasDerivWithinAt_y_of_isInclinationParamOn hr hθ)
      fun θ _ ↦ mul_self_nonneg (Real.sin θ)
  have hne : ∀ᶠ θ in 𝓝[≠] (((0 : ℤ) : ℝ) * π), Real.sin θ ≠ 0 :=
    (Filter.Eventually.and (nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds hθ₀))
      self_mem_nhdsWithin).mono fun θ ⟨hIoo, hneθ⟩ h0 ↦ (by simpa using hneθ : θ ≠ 0) <|
        Real.strictMonoOn_sin.injOn (Set.Ioo_subset_Icc_self hIoo)
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (h0.trans Real.sin_zero.symm)
  have h1 := vertical_mirror_radius_eq_zero_at_mul_pi hθ₀ hr Real.continuous_sin.continuousOn
    (.inl hmono)
  have h2 := vertical_mirror_sign_reversal_at_mul_pi hθ₀ hr (.inl hmono) hne
  simp only [Int.cast_zero, zero_mul] at h1 h2; exact ⟨h1.1, h1.2, h2⟩

end CuspLocations

/-! ### Section 4: Parabolic Mirror (`a = 0`) -/

section ParabolicMirror

/-- Signed radius of curvature `R(θ) = A / sin θ ^ 3` of the parabolic mirror with latus rectum
`2 * A`. -/
noncomputable def parabolaRadius (A θ : ℝ) : ℝ :=
  A / Real.sin θ ^ 3

/-- Definitional unfolding of `Papers.arxiv_2206_09510.parabolaRadius`. -/
theorem parabolaRadius_def (A : ℝ) : parabolaRadius A = fun θ ↦ A / Real.sin θ ^ 3 := by
  rfl

/-- Pointwise evaluation of `Papers.arxiv_2206_09510.parabolaRadius`. -/
theorem parabolaRadius_apply (A θ : ℝ) : parabolaRadius A θ = A / Real.sin θ ^ 3 := by
  rfl

/-- Inclination-parametrized horizontal parabola
`r(θ) = (-A / (2 * sin θ ^ 2), -A * cos θ / sin θ)`. -/
noncomputable def parabolaCurve (A θ : ℝ) : ℝ² :=
  WithLp.toLp 2 ![-(A / (2 * Real.sin θ ^ 2)), -A * (Real.cos θ / Real.sin θ)]

/-- Definitional unfolding of `Papers.arxiv_2206_09510.parabolaCurve`. -/
theorem parabolaCurve_def (A θ : ℝ) :
    parabolaCurve A θ =
      WithLp.toLp 2 ![-(A / (2 * Real.sin θ ^ 2)), -A * (Real.cos θ / Real.sin θ)] := by
  rfl

@[simp, grind =]
theorem parabolaCurve_apply_zero (A θ : ℝ) :
    parabolaCurve A θ 0 = -(A / (2 * Real.sin θ ^ 2)) := by
  simp [parabolaCurve_def]

@[simp, grind =]
theorem parabolaCurve_apply_one (A θ : ℝ) :
    parabolaCurve A θ 1 = -A * (Real.cos θ / Real.sin θ) := by
  simp [parabolaCurve_def]

private lemma hasDerivAt_toLp_fin2' {f g : ℝ → ℝ} {f' g' t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s ↦ WithLp.toLp 2 ![f s, g s]) (WithLp.toLp 2 ![f', g']) t := by
  have hfun : (fun s ↦ WithLp.toLp 2 ![f s, g s]) =
      fun s ↦ f s • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
        g s • EuclideanSpace.basisFun (Fin 2) ℝ 1 := by
    ext s i; fin_cases i <;> simp [EuclideanSpace.basisFun_apply]
  have hval : WithLp.toLp 2 ![f', g'] =
      f' • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
        g' • EuclideanSpace.basisFun (Fin 2) ℝ 1 := by
    ext i; fin_cases i <;> simp [EuclideanSpace.basisFun_apply]
  rw [hfun, hval]
  exact (hf.smul_const _).add (hg.smul_const _)

/-- `parabolaCurve A` is parametrized by inclination on `Set.Ioo 0 π` with signed radius of
curvature `parabolaRadius A`. -/
theorem isInclinationParamOn_parabolaCurve (A : ℝ) :
    IsInclinationParamOn (Set.Ioo 0 π) (parabolaCurve A) (parabolaRadius A) := by
  rw [isInclinationParamOn_iff]
  intro θ hθ
  have hsin : Real.sin θ ≠ 0 := (Real.sin_pos_of_mem_Ioo hθ).ne'
  have hsq : HasDerivAt (fun t ↦ 2 * Real.sin t ^ 2) (4 * Real.sin θ * Real.cos θ) θ := by
    have h := ((Real.hasDerivAt_sin θ).pow 2).const_mul (2 : ℝ)
    convert h using 1
    ring
  have hd0 : HasDerivAt (fun t ↦ -(A / (2 * Real.sin t ^ 2)))
      (parabolaRadius A θ * Real.cos θ) θ := by
    have hdiv := ((hasDerivAt_const θ A).div hsq (by positivity [Real.sin_pos_of_mem_Ioo hθ])).neg
    convert hdiv using 1
    rw [parabolaRadius_apply]
    field_simp [hsin]
    ring
  have hcot : HasDerivAt (fun t ↦ Real.cos t / Real.sin t) (-(1 / Real.sin θ ^ 2)) θ := by
    have hdiv := (Real.hasDerivAt_cos θ).div (Real.hasDerivAt_sin θ) hsin
    convert hdiv using 1
    have htrig : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
    field_simp [hsin]
    linarith
  have hd1 : HasDerivAt (fun t ↦ -A * (Real.cos t / Real.sin t))
      (parabolaRadius A θ * Real.sin θ) θ := by
    have hmul := hcot.const_mul (-A)
    convert hmul using 1
    rw [parabolaRadius_apply]
    field_simp [hsin]
  have hfun : parabolaCurve A =
      fun t ↦ WithLp.toLp 2 ![-(A / (2 * Real.sin t ^ 2)), -A * (Real.cos t / Real.sin t)] :=
    funext (parabolaCurve_def A)
  rw [hfun]
  refine (hasDerivAt_toLp_fin2' hd0 hd1).hasDerivWithinAt.congr_deriv ?_
  ext i; fin_cases i <;> simp

/-- For `0 < A`, the `y`-coordinate of `parabolaCurve A` is strictly increasing on
`Set.Ioo 0 π`. -/
theorem strictMonoOn_y_parabolaCurve_of_pos {A : ℝ} (hA : 0 < A) :
    StrictMonoOn (fun θ ↦ parabolaCurve A θ 1) (Set.Ioo 0 π) :=
  strictMonoOn_y_of_pos_deriv (isInclinationParamOn_parabolaCurve A) fun θ hθ ↦ by
    have hsin : 0 < Real.sin θ := Real.sin_pos_of_mem_Ioo hθ
    rw [parabolaRadius_apply, div_mul_eq_mul_div,
      show A * Real.sin θ / Real.sin θ ^ 3 = A / Real.sin θ ^ 2 by field_simp [hsin.ne']]
    positivity

/-- For `A < 0`, the `y`-coordinate of `parabolaCurve A` is strictly decreasing on
`Set.Ioo 0 π`. -/
theorem strictAntiOn_y_parabolaCurve_of_neg {A : ℝ} (hA : A < 0) :
    StrictAntiOn (fun θ ↦ parabolaCurve A θ 1) (Set.Ioo 0 π) :=
  strictAntiOn_y_of_neg_deriv (isInclinationParamOn_parabolaCurve A) fun θ hθ ↦ by
    have hsin : 0 < Real.sin θ := Real.sin_pos_of_mem_Ioo hθ
    rw [parabolaRadius_apply, div_mul_eq_mul_div,
      show A * Real.sin θ / Real.sin θ ^ 3 = A / Real.sin θ ^ 2 by field_simp [hsin.ne']]
    exact div_neg_of_neg_of_pos hA (sq_pos_of_pos hsin)

/-- `parabolaCurve A` is a vertical mirror on `Set.Ioo 0 π` for every `A : ℝ`. -/
theorem isVerticalCurveOn_parabolaCurve (A : ℝ) :
    IsVerticalCurveOn (Set.Ioo 0 π) (parabolaCurve A) := by
  rcases lt_trichotomy A 0 with hneg | rfl | hpos
  · exact isVerticalCurveOn_of_strictAntiOn_y (strictAntiOn_y_parabolaCurve_of_neg hneg)
  · refine isVerticalCurveOn_iff.mpr ⟨fun _ ↦ 0, fun θ _ ↦ ?_⟩
    simp [parabolaCurve_apply_zero]
  · exact isVerticalCurveOn_of_strictMonoOn_y (strictMonoOn_y_parabolaCurve_of_pos hpos)

/-- Cartesian equation `y ^ 2 + 2 * A * x = -A ^ 2` of `parabolaCurve A` on `Set.Ioo 0 π`. -/
theorem parabolaCurve_cartesian (A : ℝ) {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 π) :
    parabolaCurve A θ 1 ^ 2 + 2 * A * parabolaCurve A θ 0 = -A ^ 2 := by
  have hsin : Real.sin θ ≠ 0 := (Real.sin_pos_of_mem_Ioo hθ).ne'
  rw [parabolaCurve_apply_one, parabolaCurve_apply_zero]
  have htrig : Real.cos θ ^ 2 - 1 = -Real.sin θ ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq θ]
  calc (-A * (Real.cos θ / Real.sin θ)) ^ 2 + 2 * A * -(A / (2 * Real.sin θ ^ 2))
      = A ^ 2 * ((Real.cos θ ^ 2 - 1) / Real.sin θ ^ 2) := by field_simp [hsin]; ring
    _ = A ^ 2 * (-Real.sin θ ^ 2 / Real.sin θ ^ 2) := by rw [htrig]
    _ = -A ^ 2 := by field_simp [hsin]

/-- Canonical focus–directrix characterization of `parabolaCurve A` on `Set.Ioo 0 π`: every point
`parabolaCurve A θ` lies on `EuclideanGeometry.focusDirectrixConic` with focus `(-A, 0)`,
directrix `{x = 0}`, and eccentricity `1`. -/
theorem parabolaCurve_mem_focusDirectrixConic (A : ℝ) {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 π) :
    parabolaCurve A θ ∈
      focusDirectrixConic (WithLp.toLp 2 ![-A, 0])
        (perpLine 0 (EuclideanSpace.basisFun (Fin 2) ℝ 0)) 1 := by
  set V : ℝ² := WithLp.toLp 2 ![-A / 2, 0]
  set u : ℝ² := EuclideanSpace.basisFun (Fin 2) ℝ 0
  set p : ℝ := -A / 2
  have hu : ‖u‖ = 1 := by
    simp [u]
  have hF : (WithLp.toLp 2 ![-A, 0] : ℝ²) = V + p • u := by
    ext i; fin_cases i <;> simp [V, u, p, EuclideanSpace.basisFun_apply]
  have hD : (0 : ℝ²) = V - p • u := by
    ext i; fin_cases i <;> simp [V, u, p, EuclideanSpace.basisFun_apply]
  rw [hF, hD, mem_focusDirectrixConic_iff_parabola hu p]
  have hy : ⟪parabolaCurve A θ - V, rot90 u⟫_ℝ = parabolaCurve A θ 1 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp [V, u, EuclideanSpace.basisFun_apply]
  have hx : ⟪parabolaCurve A θ - V, u⟫_ℝ = parabolaCurve A θ 0 + A / 2 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp [V, u, EuclideanSpace.basisFun_apply]
    ring
  rw [hy, hx]
  have hcart := parabolaCurve_cartesian A hθ
  dsimp [p]
  linarith

/-- Every reflected ray from `parabolaCurve A` (`θ ∈ Set.Ioo 0 π`) focuses at the single focal
point `WithLp.toLp 2 ![-A, 0]` of the parabola `y ^ 2 + 2 * A * x = -A ^ 2`. -/
theorem reflectionCaustic_parabolaCurve (A : ℝ) {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 π) :
    reflectionCaustic (parabolaCurve A) (parabolaRadius A) θ = WithLp.toLp 2 ![-A, 0] := by
  have hsin : Real.sin θ ≠ 0 := (Real.sin_pos_of_mem_Ioo hθ).ne'
  ext i; fin_cases i
  · simp only [Fin.zero_eta, reflectionCaustic_apply_zero, parabolaCurve_apply_zero,
      parabolaRadius_apply, Matrix.cons_val_zero, Real.cos_two_mul']
    field_simp [hsin]
    linear_combination A * Real.sin_sq_add_cos_sq θ
  · simp [parabolaRadius_apply, Real.sin_two_mul]
    field_simp [hsin]
    ring

/-- Translating `parabolaCurve A` by `(A, 0)` places the focal point at the origin `0`. -/
theorem reflectionCaustic_shifted_parabolaCurve (A : ℝ) {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 π) :
    reflectionCaustic (fun t ↦ parabolaCurve A t + WithLp.toLp 2 ![A, 0])
      (parabolaRadius A) θ = 0 := by
  rw [reflectionCaustic_add_const, reflectionCaustic_parabolaCurve A hθ]
  ext i; fin_cases i <;> simp

end ParabolicMirror

end Papers.arxiv_2206_09510
