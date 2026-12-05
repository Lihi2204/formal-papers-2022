module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chongyang Deng, Tsung-wei Hu, Ming-Jun Lai,
   "The Harmonic GBC Function Map is a Bijection if the Target Domain is Convex",
   arXiv:2204.09769, https://arxiv.org/abs/2204.09769. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2204_09769.BoundaryAndSurjectivity
public import TauCeti.Analysis.Contour.Winding.AbsolutelyContinuous.Jordan

import PaperLib.Geometry.MeanCurvatureBernstein.HopfUmlaufsatz
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Complex.PlaneSeparation.Inside
import TauCeti.Analysis.Contour.Winding.Number.Degree

/-!
# Orientation-Preserving `C¹` Boundaries and the `C¹` Hopf Umlaufsatz

Boundary regularity interface and self-contained proof of the `C¹` Hopf Umlaufsatz under standard
Lean axioms via the continuous triangle secant homotopy on `0 ≤ s ≤ t ≤ 2π`.

## Main declarations

* `Papers.«arxiv-2204.09769».IsC1OrientationPreservingBoundary`,
  `Papers.«arxiv-2204.09769».isC1OrientationPreservingBoundary_id`: orientation-preserving `C¹`
  boundary parameterization onto a Jordan domain `D`, with the identity witness on
  `ball (0 : ℂ) 1`.
* `Papers.«arxiv-2204.09769».unitTangentMap`,
  `Papers.«arxiv-2204.09769».coe_unitTangentMap_exp`,
  `Papers.«arxiv-2204.09769».unitTangentMap_exp`: normalized unit tangent map
  `Circle.exp θ ↦ deriv γ θ / ‖deriv γ θ‖` for a `2π`-periodic `C¹` regular curve.
* `Papers.«arxiv-2204.09769».circleDegree_unitTangent_eq_one`: the `C¹` Hopf Umlaufsatz
  (`(unitTangentMap γ hγ hper hreg).circleDegree = 1`) for positively oriented simple closed
  `C¹` regular curves.

## Source correspondence

* `DHLpaper.tex` (`arXiv:2204.09769`):
  - Section 3, Remark 2 (`lines 777-799`, `\label{keycondition}`):
    `IsC1OrientationPreservingBoundary` and the `C¹` Hopf Umlaufsatz prerequisite
    `circleDegree_unitTangent_eq_one` used in `Papers/arxiv-2204.09769/AlessandriniNesi.lean`.
-/

public section

namespace Papers.arxiv_2204_09769

open Complex Filter InnerProductSpace Metric Real Set TauCeti Topology
open scoped ContDiff unitInterval

/-! ### Orientation-preserving `C¹` boundary parameterization -/

/-- `U : ℂ → ℂ` has an **orientation-preserving `C¹` boundary parameterization** onto a Jordan
domain `D` if `D` is a Jordan domain, `U` is `C¹` on `closedBall (0 : ℂ) 1`, `U` restricts to an
orientation-preserving boundary homeomorphism from `ball (0 : ℂ) 1` to `D`, and the tangential
derivative `fderivWithin ℝ U (closedBall (0 : ℂ) 1) u (I * u)` is nonzero on `Circle`. -/
def IsC1OrientationPreservingBoundary (D : Set ℂ) (U : ℂ → ℂ) : Prop :=
  IsJordanDomain D ∧ ContDiffOn ℝ 1 U (closedBall (0 : ℂ) 1) ∧
    IsOrientationPreservingOnBoundary (ball (0 : ℂ) 1) D U ∧
    ∀ u : Circle, fderivWithin ℝ U (closedBall (0 : ℂ) 1) (u : ℂ) (Complex.I * (u : ℂ)) ≠ 0

/-- Definitional unfolding of `IsC1OrientationPreservingBoundary`. -/
theorem isC1OrientationPreservingBoundary_def (D : Set ℂ) (U : ℂ → ℂ) :
    IsC1OrientationPreservingBoundary D U =
      (IsJordanDomain D ∧ ContDiffOn ℝ 1 U (closedBall (0 : ℂ) 1) ∧
        IsOrientationPreservingOnBoundary (ball (0 : ℂ) 1) D U ∧
        ∀ u : Circle,
          fderivWithin ℝ U (closedBall (0 : ℂ) 1) (u : ℂ) (Complex.I * (u : ℂ)) ≠ 0) := by
  rfl

/-- Logical characterization of `IsC1OrientationPreservingBoundary`. -/
@[simp]
theorem isC1OrientationPreservingBoundary_iff {D : Set ℂ} {U : ℂ → ℂ} :
    IsC1OrientationPreservingBoundary D U ↔
      IsJordanDomain D ∧ ContDiffOn ℝ 1 U (closedBall (0 : ℂ) 1) ∧
        IsOrientationPreservingOnBoundary (ball (0 : ℂ) 1) D U ∧
        ∀ u : Circle,
          fderivWithin ℝ U (closedBall (0 : ℂ) 1) (u : ℂ) (Complex.I * (u : ℂ)) ≠ 0 := by
  rfl

/-- Target Jordan domain property from `IsC1OrientationPreservingBoundary`. -/
theorem IsC1OrientationPreservingBoundary.isJordanDomain {D : Set ℂ} {U : ℂ → ℂ}
    (h : IsC1OrientationPreservingBoundary D U) : IsJordanDomain D := h.1

/-- `C¹` regularity on `closedBall (0 : ℂ) 1` from `IsC1OrientationPreservingBoundary`. -/
theorem IsC1OrientationPreservingBoundary.contDiffOn {D : Set ℂ} {U : ℂ → ℂ}
    (h : IsC1OrientationPreservingBoundary D U) : ContDiffOn ℝ 1 U (closedBall (0 : ℂ) 1) := h.2.1

/-- Boundary orientation-preservation from `IsC1OrientationPreservingBoundary`. -/
theorem IsC1OrientationPreservingBoundary.isOrientationPreservingOnBoundary
    {D : Set ℂ} {U : ℂ → ℂ} (h : IsC1OrientationPreservingBoundary D U) :
    IsOrientationPreservingOnBoundary (ball (0 : ℂ) 1) D U := h.2.2.1

/-- Nonvanishing tangential derivative along `Circle` from `IsC1OrientationPreservingBoundary`. -/
theorem IsC1OrientationPreservingBoundary.fderivWithin_tangent_ne_zero
    {D : Set ℂ} {U : ℂ → ℂ} (h : IsC1OrientationPreservingBoundary D U) (u : Circle) :
    fderivWithin ℝ U (closedBall (0 : ℂ) 1) (u : ℂ) (Complex.I * (u : ℂ)) ≠ 0 := h.2.2.2 u

/-- The closed unit disk `closedBall (0 : ℂ) 1` has unique `ℝ`-differentiability. -/
theorem uniqueDiffOn_closedBall_one : UniqueDiffOn ℝ (closedBall (0 : ℂ) 1) :=
  uniqueDiffOn_convex (convex_closedBall (0 : ℂ) 1) <| by
    rw [interior_closedBall (0 : ℂ) one_ne_zero]; exact ⟨0, mem_ball_self one_pos⟩

/-- On `closedBall (0 : ℂ) 1`, `fderivWithin` agrees with `fderiv` at differentiable points. -/
theorem fderivWithin_closedBall_eq_fderiv {U : ℂ → ℂ} {z : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) 1) (hd : DifferentiableAt ℝ U z) :
    fderivWithin ℝ U (closedBall (0 : ℂ) 1) z = fderiv ℝ U z :=
  hd.fderivWithin (uniqueDiffOn_closedBall_one z hz)

/-- At interior points `z ∈ ball (0 : ℂ) 1`, `fderivWithin` on `closedBall 0 1` equals
`fderiv`. -/
theorem fderivWithin_closedBall_eq_fderiv_of_mem_ball {U : ℂ → ℂ} {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    fderivWithin ℝ U (closedBall (0 : ℂ) 1) z = fderiv ℝ U z :=
  fderivWithin_of_mem_nhds (closedBall_mem_nhds_of_mem hz)

/-- The identity map on the unit disk `ball (0 : ℂ) 1` satisfies
`IsC1OrientationPreservingBoundary`, witnessing joint non-vacuity. -/
theorem isC1OrientationPreservingBoundary_id :
    IsC1OrientationPreservingBoundary (ball (0 : ℂ) 1) id := by
  refine ⟨isJordanDomain_ball 0 one_pos, contDiffOn_id,
    isOrientationPreservingOnBoundary_id (isJordanDomain_ball 0 one_pos), fun u ↦ ?_⟩
  rw [fderivWithin_id (uniqueDiffOn_closedBall_one (u : ℂ) (sphere_subset_closedBall u.2))]
  exact mul_ne_zero Complex.I_ne_zero (Circle.coe_ne_zero u)

/-! ### Unit tangent map and the `C¹` Hopf Umlaufsatz -/

private lemma hasDerivAt_comp_add_const {γ : ℝ → ℂ} (hd : Differentiable ℝ γ) (θ s : ℝ) :
    HasDerivAt (fun x : ℝ ↦ γ (x + s)) (deriv γ (θ + s)) θ := by
  simpa [Function.comp_def] using
    (hd (θ + s)).hasDerivAt.hasFDerivAt.comp_hasDerivAt_of_eq θ
      ((hasDerivAt_id θ).add_const s) rfl

private lemma deriv_comp_add_const {γ : ℝ → ℂ} (hd : Differentiable ℝ γ) (θ s : ℝ) :
    deriv (fun x : ℝ ↦ γ (x + s)) θ = deriv γ (θ + s) :=
  (hasDerivAt_comp_add_const hd θ s).deriv

private lemma periodic_deriv_of_periodic {γ : ℝ → ℂ} {T : ℝ}
    (hd : Differentiable ℝ γ) (hper : Function.Periodic γ T) :
    Function.Periodic (deriv γ) T := fun θ ↦ by
  have hcomp := hasDerivAt_comp_add_const hd θ T
  rw [show (fun x : ℝ ↦ γ (x + T)) = γ from funext hper] at hcomp
  exact hcomp.deriv.symm

private noncomputable def toCircleUnit (w : ℂ) (hw : w ≠ 0) : Circle :=
  ⟨w / (‖w‖ : ℂ), mem_sphere_zero_iff_norm.mpr <| by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr hw)]⟩

@[simp]
private lemma coe_toCircleUnit (w : ℂ) (hw : w ≠ 0) :
    (toCircleUnit w hw : ℂ) = w / (‖w‖ : ℂ) := rfl

private lemma toCircleUnit_pos_mul {r : ℝ} (hr : 0 < r) {w : ℂ} (hw : w ≠ 0) :
    toCircleUnit ((r : ℂ) * w) (mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') hw) =
      toCircleUnit w hw := by
  ext
  simp only [coe_toCircleUnit, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le,
    Complex.ofReal_mul]
  exact mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr hr.ne')

private noncomputable def unitTangentLoop (γ : ℝ → ℂ) (hγ : ContDiff ℝ 1 γ)
    (hper : Function.Periodic γ (2 * Real.pi)) (hreg : ∀ θ : ℝ, deriv γ θ ≠ 0) :
    Path (toCircleUnit (deriv γ 0) (hreg 0)) (toCircleUnit (deriv γ 0) (hreg 0)) where
  toFun t := toCircleUnit (deriv γ (2 * Real.pi * (t : ℝ))) (hreg _)
  continuous_toFun := by
    have hd_cont : Continuous fun t : I ↦ deriv γ (2 * Real.pi * (t : ℝ)) :=
      (hγ.continuous_deriv le_rfl).comp (continuous_const.mul continuous_subtype_val)
    exact Continuous.subtype_mk
      (hd_cont.div (Complex.continuous_ofReal.comp hd_cont.norm) fun _ ↦
        Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hreg _))) _
  source' := by ext; simp
  target' := by
    have hd2pi : deriv γ (2 * Real.pi) = deriv γ 0 := by
      simpa using periodic_deriv_of_periodic (hγ.differentiable one_ne_zero) hper 0
    ext; dsimp; rw [mul_one, hd2pi]

/-- Normalized unit tangent circle map `Circle → Circle` of a `2π`-periodic `C¹` regular curve
`γ : ℝ → ℂ`, sending `Circle.exp θ` to `deriv γ θ / ‖deriv γ θ‖`. -/
noncomputable def unitTangentMap (γ : ℝ → ℂ) (hγ : ContDiff ℝ 1 γ)
    (hper : Function.Periodic γ (2 * Real.pi)) (hreg : ∀ θ : ℝ, deriv γ θ ≠ 0) :
    C(Circle, Circle) :=
  (unitTangentLoop γ hγ hper hreg).toCircle

/-- Evaluating `unitTangentMap` at `Circle.exp θ` in `ℂ` yields `deriv γ θ / ‖deriv γ θ‖`. -/
@[simp]
theorem coe_unitTangentMap_exp (γ : ℝ → ℂ) (hγ : ContDiff ℝ 1 γ)
    (hper : Function.Periodic γ (2 * Real.pi)) (hreg : ∀ θ : ℝ, deriv γ θ ≠ 0) (θ : ℝ) :
    (unitTangentMap γ hγ hper hreg (Circle.exp θ) : ℂ) = deriv γ θ / ‖deriv γ θ‖ := by
  let k : ℤ := ⌊θ / (2 * Real.pi)⌋
  let u : ℝ := Int.fract (θ / (2 * Real.pi))
  have hu_mem : u ∈ I := ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  have huf : u + (k : ℝ) = θ / (2 * Real.pi) := Int.fract_add_floor (θ / (2 * Real.pi))
  have hθ_eq : θ = 2 * Real.pi * u + (k : ℝ) * (2 * Real.pi) := by
    calc θ = (θ / (2 * Real.pi)) * (2 * Real.pi) := (div_mul_cancel₀ θ Real.two_pi_pos.ne').symm
      _ = (u + (k : ℝ)) * (2 * Real.pi) := by rw [← huf]
      _ = 2 * Real.pi * u + (k : ℝ) * (2 * Real.pi) := by ring
  have hexp : Circle.exp θ = Circle.exp (2 * Real.pi * u) := by
    ext; rw [Circle.coe_exp, Circle.coe_exp, hθ_eq]; push_cast
    rw [add_mul, Complex.exp_add, mul_assoc (k : ℂ), Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hd_eq : deriv γ θ = deriv γ (2 * Real.pi * u) := by
    rw [hθ_eq]
    exact (periodic_deriv_of_periodic (hγ.differentiable one_ne_zero) hper).int_mul k _
  change ((unitTangentLoop γ hγ hper hreg).toCircle (Circle.exp θ) : ℂ) = _
  rw [hexp, hd_eq]
  exact congrArg Subtype.val ((unitTangentLoop γ hγ hper hreg).toCircle_exp ⟨u, hu_mem⟩)

/-- Evaluating `unitTangentMap` at `Circle.exp θ` as an element of `Circle`. -/
theorem unitTangentMap_exp (γ : ℝ → ℂ) (hγ : ContDiff ℝ 1 γ)
    (hper : Function.Periodic γ (2 * Real.pi)) (hreg : ∀ θ : ℝ, deriv γ θ ≠ 0) (θ : ℝ) :
    unitTangentMap γ hγ hper hreg (Circle.exp θ) =
      ⟨deriv γ θ / ‖deriv γ θ‖,
        mem_sphere_zero_iff_norm.mpr (by
          rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
            div_self (norm_ne_zero_iff.mpr (hreg θ))])⟩ := by
  ext; exact coe_unitTangentMap_exp γ hγ hper hreg θ

/-- Reducing `x : ℝ` modulo `2π` places `x - ⌊x / (2π)⌋ * (2π)` into `[0, 2π)`. -/
theorem sub_floor_two_pi_mem_Ico (x : ℝ) :
    x - (⌊x / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi) ∈ Ico 0 (2 * Real.pi) := by
  have h1 := (le_div_iff₀ Real.two_pi_pos).mp (Int.floor_le (x / (2 * Real.pi)))
  have h2 := (div_lt_iff₀ Real.two_pi_pos).mp (Int.lt_floor_add_one (x / (2 * Real.pi)))
  exact ⟨by linarith, by linarith⟩

/-- Two elements `a, b ∈ [0, 2π)` whose difference is an integer multiple of `2π` have `m = 0`. -/
theorem eq_zero_of_Ico_diff_eq_int_mul_two_pi {a b : ℝ} {m : ℤ}
    (ha : a ∈ Ico 0 (2 * Real.pi)) (hb : b ∈ Ico 0 (2 * Real.pi))
    (h : a - b = (m : ℝ) * (2 * Real.pi)) : m = 0 := by
  have hlt : (m : ℝ) * (2 * Real.pi) < 1 * (2 * Real.pi) := by linarith [ha.1, ha.2, hb.1, hb.2]
  have hgt : (-1 : ℝ) * (2 * Real.pi) < (m : ℝ) * (2 * Real.pi) := by
    linarith [ha.1, ha.2, hb.1, hb.2]
  have hm1 : m < 1 := by exact_mod_cast lt_of_mul_lt_mul_right hlt Real.two_pi_pos.le
  have hm2 : -1 < m := by exact_mod_cast lt_of_mul_lt_mul_right hgt Real.two_pi_pos.le
  omega

/-- Subtracting an integer multiple of `2π` preserves values of a `2π`-periodic function. -/
theorem periodic_sub_int_mul_two_pi {f : ℝ → ℂ} (hper : Function.Periodic f (2 * Real.pi))
    (t : ℝ) (k : ℤ) : f (t - (k : ℝ) * (2 * Real.pi)) = f t := by
  rw [show t - (k : ℝ) * (2 * Real.pi) = t + ((-k : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring]
  exact hper.int_mul (-k) t

private lemma injOn_Ico_comp_add {γ : ℝ → ℂ} (hper : Function.Periodic γ (2 * Real.pi))
    (hinj : InjOn γ (Ico 0 (2 * Real.pi))) (s : ℝ) :
    InjOn (fun t ↦ γ (t + s)) (Ico 0 (2 * Real.pi)) := by
  intro t₁ ht₁ t₂ ht₂ hEq
  have hEq' : γ (t₁ + s) = γ (t₂ + s) := hEq
  let r₁ := (t₁ + s) - (⌊(t₁ + s) / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi)
  let r₂ := (t₂ + s) - (⌊(t₂ + s) / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi)
  have hr_eq : r₁ = r₂ := hinj (sub_floor_two_pi_mem_Ico (t₁ + s))
    (sub_floor_two_pi_mem_Ico (t₂ + s))
    (by rw [periodic_sub_int_mul_two_pi hper (t₁ + s),
      periodic_sub_int_mul_two_pi hper (t₂ + s), hEq'])
  set m : ℤ := ⌊(t₁ + s) / (2 * Real.pi)⌋ - ⌊(t₂ + s) / (2 * Real.pi)⌋
  have hdiff : t₁ - t₂ = (m : ℝ) * (2 * Real.pi) := by
    dsimp [r₁, r₂, m] at hr_eq ⊢; push_cast; linarith
  have hm0 := eq_zero_of_Ico_diff_eq_int_mul_two_pi ht₁ ht₂ hdiff
  rw [hm0, Int.cast_zero, zero_mul] at hdiff; linarith

private lemma image_comp_add_uIcc_two_pi {γ : ℝ → ℂ} (hper : Function.Periodic γ (2 * Real.pi))
    (s : ℝ) : (fun t ↦ γ (t + s)) '' uIcc 0 (2 * Real.pi) = γ '' uIcc 0 (2 * Real.pi) := by
  rw [uIcc_of_le Real.two_pi_pos.le]
  ext w; constructor
  · rintro ⟨t, _, rfl⟩
    exact ⟨(t + s) - (⌊(t + s) / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi),
      Ico_subset_Icc_self (sub_floor_two_pi_mem_Ico (t + s)),
      periodic_sub_int_mul_two_pi hper (t + s) _⟩
  · rintro ⟨t, _, rfl⟩
    refine ⟨(t - s) - (⌊(t - s) / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi),
      Ico_subset_Icc_self (sub_floor_two_pi_mem_Ico (t - s)), ?_⟩
    dsimp only
    rw [show (t - s) - (⌊(t - s) / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi) + s =
      t - (⌊(t - s) / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi) by ring]
    exact periodic_sub_int_mul_two_pi hper t _

private lemma jordanSign_eq_one_comp_add_two_pi {γ : ℝ → ℂ} (hγ : ContDiff ℝ 1 γ)
    (hper : Function.Periodic γ (2 * Real.pi)) (s : ℝ)
    (hsign : Contour.jordanSign γ 0 (2 * Real.pi) = 1) :
    Contour.jordanSign (fun t ↦ γ (t + s)) 0 (2 * Real.pi) = 1 := by
  obtain ⟨hne, hwn⟩ := Contour.jordanSign_eq_one_iff.mp hsign
  rw [Contour.jordanSign_eq_one_iff, image_comp_add_uIcc_two_pi hper s]
  exact ⟨hne, fun z hz ↦
    (TauCeti.windingNumber_comp_add Real.two_pi_pos hγ hper s hz.2).trans (hwn z hz)⟩

private lemma circleDegree_unitTangentMap_comp_add {γ : ℝ → ℂ} (hγ : ContDiff ℝ 1 γ)
    (hper : Function.Periodic γ (2 * Real.pi)) (hreg : ∀ θ : ℝ, deriv γ θ ≠ 0) (s : ℝ)
    (hγs : ContDiff ℝ 1 fun θ ↦ γ (θ + s))
    (hpers : Function.Periodic (fun θ ↦ γ (θ + s)) (2 * Real.pi))
    (hregs : ∀ θ : ℝ, deriv (fun x ↦ γ (x + s)) θ ≠ 0) :
    (unitTangentMap (fun θ ↦ γ (θ + s)) hγs hpers hregs).circleDegree =
      (unitTangentMap γ hγ hper hreg).circleDegree := by
  let rot : C(Circle, Circle) := ⟨fun u ↦ u * Circle.exp s, continuous_id.mul continuous_const⟩
  have hrot_hom : rot.Homotopic (ContinuousMap.id Circle) :=
    ⟨{ toFun := fun p ↦ p.2 * Circle.exp ((1 - (p.1 : ℝ)) * s)
       continuous_toFun := continuous_snd.mul (Circle.exp.continuous.comp
         ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
           continuous_const))
       map_zero_left := fun u ↦ by simp [rot]
       map_one_left := fun u ↦ by simp }⟩
  have hrot_deg : rot.circleDegree = 1 := by
    rw [ContinuousMap.circleDegree_eq_of_homotopic hrot_hom, ContinuousMap.circleDegree_id]
  have hcomp_eq :
      unitTangentMap (fun θ ↦ γ (θ + s)) hγs hpers hregs =
        (unitTangentMap γ hγ hper hreg).comp rot := by
    ext u; obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
    have hrot_exp : rot (Circle.exp θ) = Circle.exp (θ + s) := by simp [rot, Circle.exp_add]
    change (unitTangentMap (fun θ ↦ γ (θ + s)) hγs hpers hregs (Circle.exp θ) : ℂ) =
      (unitTangentMap γ hγ hper hreg (rot (Circle.exp θ)) : ℂ)
    rw [hrot_exp, coe_unitTangentMap_exp, coe_unitTangentMap_exp,
      deriv_comp_add_const (hγ.differentiable one_ne_zero) θ s]
  rw [hcomp_eq, ContinuousMap.circleDegree_comp, hrot_deg, mul_one]

/-- Continuous secant/tangent field on `ℝ × ℝ` extending `((t - s)(2π - (t - s)))⁻¹ • (γ t - γ s)`
across `s = t` and `(s, t) = (0, 2π)` via integral remainders. -/
private noncomputable def secantField (γ : ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  if p.2 - p.1 < 2 * Real.pi then
    (((2 * Real.pi - (p.2 - p.1))⁻¹ : ℝ) : ℂ) *
      ∫ u in (0 : ℝ)..1, deriv γ (p.1 + u * (p.2 - p.1))
  else
    ((-(p.2 - p.1)⁻¹ : ℝ) : ℂ) *
      ∫ u in (0 : ℝ)..1,
        deriv γ ((p.2 - 2 * Real.pi) + u * (2 * Real.pi - (p.2 - p.1)))

private lemma mul_integral_deriv_segment {γ : ℝ → ℂ} (hγ : ContDiff ℝ 1 γ) (a h : ℝ) :
    (h : ℂ) * (∫ u in (0 : ℝ)..1, deriv γ (a + u * h)) = γ (a + h) - γ a := by
  have hd_all (u : ℝ) : HasDerivAt (fun x : ℝ ↦ γ (a + x * h)) (h • deriv γ (a + u * h)) u := by
    have hlin : HasDerivAt (fun x : ℝ ↦ a + x * h) h u := by
      simpa using ((hasDerivAt_id u).mul_const h).const_add a
    have hda := (hγ.differentiable one_ne_zero (a + u * h)).hasDerivAt
    simpa [Function.comp_def, mul_comm, Complex.real_smul] using
      hda.hasFDerivAt.comp_hasDerivAt_of_eq u hlin rfl
  have hcont_d : Continuous fun u : ℝ ↦ h • deriv γ (a + u * h) := by fun_prop
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hd_all u)
    (hcont_d.intervalIntegrable 0 1)
  rw [← Complex.real_smul, ← intervalIntegral.integral_smul, hint]; simp

private lemma secantBranch_eq {γ : ℝ → ℂ} (hγ : ContDiff ℝ 1 γ)
    (hper : Function.Periodic γ (2 * Real.pi)) {p : ℝ × ℝ}
    (h0 : p.2 - p.1 ≠ 0) (h2pi : p.2 - p.1 ≠ 2 * Real.pi) :
    ((((2 * Real.pi - (p.2 - p.1))⁻¹ : ℝ) : ℂ) *
        ∫ u in (0 : ℝ)..1, deriv γ (p.1 + u * (p.2 - p.1))) =
      ((((p.2 - p.1) * (2 * Real.pi - (p.2 - p.1)))⁻¹ : ℝ) : ℂ) * (γ p.2 - γ p.1) ∧
    (((-(p.2 - p.1)⁻¹ : ℝ) : ℂ) *
        ∫ u in (0 : ℝ)..1,
          deriv γ ((p.2 - 2 * Real.pi) + u * (2 * Real.pi - (p.2 - p.1)))) =
      ((((p.2 - p.1) * (2 * Real.pi - (p.2 - p.1)))⁻¹ : ℝ) : ℂ) * (γ p.2 - γ p.1) := by
  have hd1 : ((p.2 - p.1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h0
  have hd2 : ((2 * Real.pi - (p.2 - p.1) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr h2pi.symm)
  constructor
  · have hftc := mul_integral_deriv_segment hγ p.1 (p.2 - p.1)
    rw [show p.1 + (p.2 - p.1) = p.2 by ring] at hftc
    have hI : (∫ u in (0 : ℝ)..1, deriv γ (p.1 + u * (p.2 - p.1))) =
        (γ p.2 - γ p.1) / ((p.2 - p.1 : ℝ) : ℂ) :=
      eq_div_of_mul_eq hd1 (by rw [mul_comm]; exact hftc)
    rw [hI]; push_cast; field_simp [hd1, hd2]
  · have hftc := mul_integral_deriv_segment hγ (p.2 - 2 * Real.pi) (2 * Real.pi - (p.2 - p.1))
    have hper_sub : γ (p.2 - 2 * Real.pi) = γ p.2 := by
      simpa using periodic_sub_int_mul_two_pi hper p.2 1
    rw [show (p.2 - 2 * Real.pi) + (2 * Real.pi - (p.2 - p.1)) = p.1 by ring, hper_sub] at hftc
    have hI : (∫ u in (0 : ℝ)..1,
        deriv γ ((p.2 - 2 * Real.pi) + u * (2 * Real.pi - (p.2 - p.1)))) =
        (γ p.1 - γ p.2) / ((2 * Real.pi - (p.2 - p.1) : ℝ) : ℂ) :=
      eq_div_of_mul_eq hd2 (by rw [mul_comm]; exact hftc)
    rw [hI]; push_cast; field_simp [hd1, hd2]; ring

private lemma secantField_eq_secant {γ : ℝ → ℂ} (hγ : ContDiff ℝ 1 γ)
    (hper : Function.Periodic γ (2 * Real.pi)) {p : ℝ × ℝ}
    (h0 : p.2 - p.1 ≠ 0) (h2pi : p.2 - p.1 ≠ 2 * Real.pi) :
    secantField γ p =
      ((((p.2 - p.1) * (2 * Real.pi - (p.2 - p.1)))⁻¹ : ℝ) : ℂ) * (γ p.2 - γ p.1) := by
  dsimp [secantField]; split_ifs
  · exact (secantBranch_eq hγ hper h0 h2pi).1
  · exact (secantBranch_eq hγ hper h0 h2pi).2

private lemma continuous_secantField {γ : ℝ → ℂ} (hγ : ContDiff ℝ 1 γ)
    (hper : Function.Periodic γ (2 * Real.pi)) : Continuous (secantField γ) := by
  let F₁ : ℝ × ℝ → ℂ := fun p ↦ (((2 * Real.pi - (p.2 - p.1))⁻¹ : ℝ) : ℂ) *
    ∫ u in (0 : ℝ)..1, deriv γ (p.1 + u * (p.2 - p.1))
  let F₂ : ℝ × ℝ → ℂ := fun p ↦ ((-(p.2 - p.1)⁻¹ : ℝ) : ℂ) *
    ∫ u in (0 : ℝ)..1, deriv γ ((p.2 - 2 * Real.pi) + u * (2 * Real.pi - (p.2 - p.1)))
  have hI₁_cont : Continuous fun p : ℝ × ℝ ↦
      ∫ u in (0 : ℝ)..1, deriv γ (p.1 + u * (p.2 - p.1)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (p : ℝ × ℝ) (u : ℝ) ↦ deriv γ (p.1 + u * (p.2 - p.1)))
      ((hγ.continuous_deriv le_rfl).comp ((continuous_fst.comp continuous_fst).add
        (continuous_snd.mul ((continuous_snd.comp continuous_fst).sub
          (continuous_fst.comp continuous_fst))))) 0 1
  have hI₂_cont : Continuous fun p : ℝ × ℝ ↦
      ∫ u in (0 : ℝ)..1, deriv γ ((p.2 - 2 * Real.pi) + u * (2 * Real.pi - (p.2 - p.1))) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (p : ℝ × ℝ) (u : ℝ) ↦
        deriv γ ((p.2 - 2 * Real.pi) + u * (2 * Real.pi - (p.2 - p.1))))
      ((hγ.continuous_deriv le_rfl).comp (((continuous_snd.comp continuous_fst).sub
        continuous_const).add (continuous_snd.mul (continuous_const.sub
          ((continuous_snd.comp continuous_fst).sub
            (continuous_fst.comp continuous_fst)))))) 0 1
  refine continuous_iff_continuousAt.mpr fun p ↦ ?_
  by_cases hp : p.2 - p.1 < 2 * Real.pi
  · have hopen : IsOpen {q : ℝ × ℝ | q.2 - q.1 < 2 * Real.pi} :=
      isOpen_lt (continuous_snd.sub continuous_fst) continuous_const
    have hev : secantField γ =ᶠ[𝓝 p] F₁ := by
      filter_upwards [hopen.mem_nhds hp] with q hq
      exact ite_eq_left_iff.mpr fun h ↦ absurd hq h
    exact (((Complex.continuous_ofReal.continuousAt.comp
      ((continuous_const.sub (continuous_snd.sub continuous_fst)).continuousAt.inv₀
        (sub_ne_zero.mpr hp.ne'))).mul hI₁_cont.continuousAt)).congr hev.symm
  · have hp_pos : 0 < p.2 - p.1 := by linarith [Real.two_pi_pos]
    have hopen : IsOpen {q : ℝ × ℝ | 0 < q.2 - q.1} :=
      isOpen_lt continuous_const (continuous_snd.sub continuous_fst)
    have hev : secantField γ =ᶠ[𝓝 p] F₂ := by
      filter_upwards [hopen.mem_nhds hp_pos] with q hq
      by_cases hq2 : q.2 - q.1 < 2 * Real.pi
      · obtain ⟨hb1, hb2⟩ := secantBranch_eq hγ hper (ne_of_gt hq) hq2.ne
        dsimp [secantField, F₂]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hq2 h, hb1, hb2]
      · exact ite_eq_right_iff.mpr fun h ↦ absurd h hq2
    exact (((Complex.continuous_ofReal.continuousAt.comp
      (((continuous_snd.sub continuous_fst).continuousAt.inv₀ hp_pos.ne').neg)).mul
        hI₂_cont.continuousAt)).congr hev.symm

private lemma secantField_diag (γ : ℝ → ℂ) (s : ℝ) :
    secantField γ (s, s) = (((2 * Real.pi)⁻¹ : ℝ) : ℂ) * deriv γ s := by
  dsimp [secantField]
  rw [sub_self, ite_eq_left_iff.mpr fun h ↦ absurd Real.two_pi_pos h, sub_zero]; simp

private lemma secantField_corner (γ : ℝ → ℂ) :
    secantField γ (0, 2 * Real.pi) = -((((2 * Real.pi)⁻¹ : ℝ) : ℂ) * deriv γ 0) := by
  dsimp [secantField]
  rw [sub_zero, ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl _)]; simp

private lemma secantField_ne_zero {γ : ℝ → ℂ} (hγ : ContDiff ℝ 1 γ)
    (hper : Function.Periodic γ (2 * Real.pi))
    (hinj : InjOn γ (Ico 0 (2 * Real.pi))) (hreg : ∀ θ : ℝ, deriv γ θ ≠ 0)
    {p : ℝ × ℝ} (hp1 : 0 ≤ p.1) (hp12 : p.1 ≤ p.2) (hp2 : p.2 ≤ 2 * Real.pi) :
    secantField γ p ≠ 0 := by
  rcases eq_or_lt_of_le hp12 with hEq | hlt
  · obtain ⟨s, t⟩ := p; dsimp at hEq; subst hEq; rw [secantField_diag]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (inv_ne_zero Real.two_pi_pos.ne')) (hreg s)
  · by_cases h2pi : p.2 - p.1 = 2 * Real.pi
    · rw [show p = (0, 2 * Real.pi) by ext <;> linarith, secantField_corner, neg_ne_zero]
      exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (inv_ne_zero Real.two_pi_pos.ne')) (hreg 0)
    · rw [secantField_eq_secant hγ hper (sub_ne_zero.mpr hlt.ne') h2pi]
      refine mul_ne_zero (Complex.ofReal_ne_zero.mpr (inv_ne_zero
        (mul_ne_zero (sub_ne_zero.mpr hlt.ne') (sub_ne_zero.mpr (Ne.symm h2pi)))))
        (sub_ne_zero.mpr fun hEq ↦ ?_)
      rcases eq_or_lt_of_le hp2 with hp2_eq | hp2_lt
      · have hp1_pos : 0 < p.1 := by
          by_contra hle; exact h2pi (by linarith [le_antisymm (not_lt.mp hle) hp1])
        rw [hp2_eq, show γ (2 * Real.pi) = γ 0 by simpa using hper 0] at hEq
        exact hp1_pos.ne (hinj ⟨le_rfl, Real.two_pi_pos⟩ ⟨hp1, by linarith⟩ hEq)
      · exact hlt.ne' (hinj ⟨hp1.trans hlt.le, hp2_lt⟩ ⟨hp1, lt_trans hlt hp2_lt⟩ hEq)

private lemma mem_slitPlane_of_re_nonneg {z : ℂ} (hz : z ≠ 0) (hre : 0 ≤ z.re) :
    z ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_cases hgt : 0 < z.re
  · exact Or.inl hgt
  · exact Or.inr fun him0 ↦ hz (Complex.ext (le_antisymm (not_lt.mp hgt) hre) him0)

private lemma exp_arg_eq_toCircleUnit {z : ℂ} (hz : z ≠ 0) :
    Circle.exp (Complex.arg z) = toCircleUnit z hz := by
  ext; rw [Circle.coe_exp, coe_toCircleUnit]
  exact (eq_div_iff (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz))).mpr
    (by rw [mul_comm]; exact Complex.norm_mul_exp_arg_mul_I z)

private lemma circle_exp_pi : Circle.exp Real.pi = -1 := by
  ext; simp [Circle.coe_exp, Complex.exp_pi_mul_I]

private lemma arg_pos_mul_pure_im {r c : ℝ} (hr : 0 < r) (hc : 0 < c) :
    Complex.arg ((r : ℂ) * (⟨0, c⟩ : ℂ)) = Real.pi / 2 := by
  rw [show (r : ℂ) * (⟨0, c⟩ : ℂ) = ((r * c : ℝ) : ℂ) * Complex.I by apply Complex.ext <;> simp,
    Complex.arg_real_mul Complex.I (mul_pos hr hc), Complex.arg_I]

private lemma arg_neg_mul_pure_im {r c : ℝ} (hr : 0 < r) (hc : 0 < c) :
    Complex.arg (-((r : ℂ) * (⟨0, c⟩ : ℂ))) = -(Real.pi / 2) := by
  rw [show -((r : ℂ) * (⟨0, c⟩ : ℂ)) = ((r * c : ℝ) : ℂ) * (-Complex.I) by
      apply Complex.ext <;> simp,
    Complex.arg_real_mul (-Complex.I) (mul_pos hr hc), Complex.arg_neg_I]

/-- **`C¹` Hopf Umlaufsatz**: for any positively oriented (`jordanSign γ 0 (2π) = 1`),
`2π`-periodic `C¹` simple closed regular curve `γ : ℝ → ℂ`, the normalized unit tangent circle map
`unitTangentMap γ` has mapping degree `1`. -/
theorem circleDegree_unitTangent_eq_one {γ : ℝ → ℂ} (hγ : ContDiff ℝ 1 γ)
    (hper : Function.Periodic γ (2 * Real.pi)) (hinj : InjOn γ (Ico 0 (2 * Real.pi)))
    (hreg : ∀ θ : ℝ, deriv γ θ ≠ 0) (hsign : Contour.jordanSign γ 0 (2 * Real.pi) = 1) :
    (unitTangentMap γ hγ hper hreg).circleDegree = 1 := by
  obtain ⟨θ₀, _, hmax_Icc⟩ := isCompact_Icc.exists_isMaxOn
    ⟨0, left_mem_Icc.mpr Real.two_pi_pos.le⟩
    (Complex.continuous_re.comp hγ.continuous).continuousOn
  have hmax_all (θ : ℝ) : (γ θ).re ≤ (γ θ₀).re := by
    rw [← periodic_sub_int_mul_two_pi hper θ ⌊θ / (2 * Real.pi)⌋]
    exact hmax_Icc (Ico_subset_Icc_self (sub_floor_two_pi_mem_Ico θ))
  let γ₁ : ℝ → ℂ := fun θ ↦ γ (θ + θ₀)
  have hγ₁ : ContDiff ℝ 1 γ₁ := hγ.comp (contDiff_id.add contDiff_const)
  have hper₁ : Function.Periodic γ₁ (2 * Real.pi) := fun θ ↦ by
    simpa [γ₁, add_right_comm] using hper (θ + θ₀)
  have hinj₁ : InjOn γ₁ (Ico 0 (2 * Real.pi)) := injOn_Ico_comp_add hper hinj θ₀
  have hd₁_eq (θ : ℝ) : deriv γ₁ θ = deriv γ (θ + θ₀) :=
    deriv_comp_add_const (hγ.differentiable one_ne_zero) θ θ₀
  have hreg₁ (θ : ℝ) : deriv γ₁ θ ≠ 0 := by rw [hd₁_eq]; exact hreg (θ + θ₀)
  rw [← circleDegree_unitTangentMap_comp_add hγ hper hreg θ₀ hγ₁ hper₁ hreg₁]
  have hmax₁ (θ : ℝ) : (γ₁ θ).re ≤ (γ₁ 0).re := by simpa [γ₁] using hmax_all (θ + θ₀)
  have hv₀_re : (deriv γ₁ 0).re = 0 := by
    have h0 : deriv (fun t ↦ (γ₁ t).re) 0 = 0 := by
      have hloc : IsLocalMax (fun t ↦ (γ₁ t).re) 0 :=
        Filter.eventually_of_mem Filter.univ_mem fun t _ ↦ hmax₁ t
      exact hloc.deriv_eq_zero
    have hd_re := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0
      (hγ₁.differentiable one_ne_zero 0).hasDerivAt).deriv
    change deriv (fun t ↦ (γ₁ t).re) 0 = (deriv γ₁ 0).re at hd_re; linarith
  have hv₀_im_ne : (deriv γ₁ 0).im ≠ 0 := fun him ↦ hreg₁ 0 (Complex.ext hv₀_re him)
  have hv₀_im_pos : 0 < (deriv γ₁ 0).im := by
    let γ₂ : ℝ → ℂ := fun t ↦ γ (t + (θ₀ - Real.pi))
    have hγ₂_ac : AbsolutelyContinuousOnInterval γ₂ 0 (2 * Real.pi) :=
      (hγ.comp (contDiff_id.add contDiff_const)).contDiffOn.absolutelyContinuousOnInterval
    have hclosed₂ : γ₂ 0 = γ₂ (2 * Real.pi) := by
      dsimp [γ₂]; rw [zero_add, ← hper (θ₀ - Real.pi), add_comm (2 * Real.pi)]
    have hd₂ : HasDerivAt γ₂ (deriv γ₁ 0) Real.pi := by
      have h1 := hasDerivAt_comp_add_const (hγ.differentiable one_ne_zero) Real.pi (θ₀ - Real.pi)
      rw [show Real.pi + (θ₀ - Real.pi) = 0 + θ₀ by ring, ← hd₁_eq 0] at h1; exact h1
    have hev := (hγ₂_ac.jordanSign_eq_one_iff_eventually_mem_filledHull_sdiff
      hclosed₂ (injOn_Ico_comp_add hper hinj (θ₀ - Real.pi))
      ⟨Real.pi_pos, by linarith [Real.pi_pos]⟩ hd₂ (hreg₁ 0)).mp
      (jordanSign_eq_one_comp_add_two_pi hγ hper (θ₀ - Real.pi) hsign)
    obtain ⟨h, hh_mem, hh_pos⟩ := (hev.and self_mem_nhdsWithin).exists
    rw [show γ₂ Real.pi = γ₁ 0 by dsimp [γ₂, γ₁]; congr 1; ring] at hh_mem
    let K : Set ℂ := γ₂ '' uIcc 0 (2 * Real.pi)
    let H : Set ℂ := {z : ℂ | z.re ≤ (γ₁ 0).re}
    have hKH : K ⊆ H := by
      rintro _ ⟨t, _, rfl⟩; simpa [H, γ₂, γ₁] using hmax_all (t + (θ₀ - Real.pi))
    have hfh_sub : filledHull K ⊆ H :=
      (TauCeti.filledHull_subset_closedConvexHull (K := K)
        ⟨γ₂ 0, Set.mem_image_of_mem γ₂ left_mem_uIcc⟩).trans
        (closedConvexHull_min hKH
          ((convex_Iic (γ₁ 0).re).linear_preimage Complex.reCLM.toLinearMap)
          (isClosed_le Complex.continuous_re continuous_const))
    have hw_re : (γ₁ 0 + h • (Complex.I * deriv γ₁ 0)).re ≤ (γ₁ 0).re := hfh_sub hh_mem.1
    have hcalc : (γ₁ 0 + h • (Complex.I * deriv γ₁ 0)).re = (γ₁ 0).re - h * (deriv γ₁ 0).im := by
      simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, sub_zero, hv₀_re]; ring
    rw [hcalc] at hw_re
    refine lt_of_le_of_ne ?_ hv₀_im_ne.symm
    by_contra hneg
    linarith [mul_pos_of_neg_of_neg (neg_lt_zero.mpr (hh_pos : 0 < h)) (not_le.mp hneg)]
  let Δ : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ 2 * Real.pi}
  let normW : Δ → Circle := fun q ↦
    toCircleUnit (secantField γ₁ q.1)
      (secantField_ne_zero hγ₁ hper₁ hinj₁ hreg₁ q.2.1 q.2.2.1 q.2.2.2)
  have hnormW_cont : Continuous normW := by
    have hW_cont : Continuous fun q : Δ ↦ secantField γ₁ q.1 :=
      (continuous_secantField hγ₁ hper₁).comp continuous_subtype_val
    exact Continuous.subtype_mk
      (hW_cont.div (Complex.continuous_ofReal.comp hW_cont.norm) fun q ↦
        Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr
          (secantField_ne_zero hγ₁ hper₁ hinj₁ hreg₁ q.2.1 q.2.2.1 q.2.2.2))) _
  let pA : Path ((0 : ℝ), (0 : ℝ)) (0, 2 * Real.pi) :=
    { toFun := fun t ↦ (0, 2 * Real.pi * (t : ℝ))
      continuous_toFun := continuous_const.prodMk (continuous_const.mul continuous_subtype_val)
      source' := by simp
      target' := by simp }
  let pB : Path ((0 : ℝ), 2 * Real.pi) (2 * Real.pi, 2 * Real.pi) :=
    { toFun := fun t ↦ (2 * Real.pi * (t : ℝ), 2 * Real.pi)
      continuous_toFun := (continuous_const.mul continuous_subtype_val).prodMk continuous_const
      source' := by simp
      target' := by simp }
  have hpA_mem (t : I) : pA t ∈ Δ :=
    ⟨le_rfl, mul_nonneg Real.two_pi_pos.le t.2.1,
      by dsimp [pA]; nlinarith [Real.two_pi_pos, t.2.2]⟩
  have hpB_mem (t : I) : pB t ∈ Δ :=
    ⟨mul_nonneg Real.two_pi_pos.le t.2.1,
      by dsimp [pB]; nlinarith [Real.two_pi_pos, t.2.2], le_rfl⟩
  let pBroken := pA.trans pB
  have hpBroken_mem (t : I) : pBroken t ∈ Δ := by
    change (pA.trans pB) t ∈ Δ; rw [Path.trans_apply]; split_ifs
    · exact hpA_mem _
    · exact hpB_mem _
  let pDiag : I → ℝ × ℝ := fun t ↦ (2 * Real.pi * (t : ℝ), 2 * Real.pi * (t : ℝ))
  have hpDiag_mem (t : I) : pDiag t ∈ Δ :=
    ⟨mul_nonneg Real.two_pi_pos.le t.2.1, le_rfl,
      by dsimp [pDiag]; nlinarith [Real.two_pi_pos, t.2.2]⟩
  let triHom : I × I → Δ := fun q ↦
    ⟨(1 - (q.1 : ℝ)) • pDiag q.2 + (q.1 : ℝ) • pBroken q.2, by
      have hd := hpDiag_mem q.2; have hb := hpBroken_mem q.2
      have h0 : 0 ≤ (q.1 : ℝ) := q.1.2.1; have h1 : 0 ≤ 1 - (q.1 : ℝ) := sub_nonneg.mpr q.1.2.2
      refine ⟨by dsimp; nlinarith [hd.1, hb.1], by dsimp; nlinarith [hd.2.1, hb.2.1], ?_⟩
      dsimp; nlinarith [hd.2.2, hb.2.2]⟩
  have htriHom_cont : Continuous triHom :=
    Continuous.subtype_mk
      (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
        (((continuous_const.mul (continuous_subtype_val.comp continuous_snd)).prodMk
          (continuous_const.mul (continuous_subtype_val.comp continuous_snd))))).add
        ((continuous_subtype_val.comp continuous_fst).smul
          (pBroken.continuous.comp continuous_snd))) _
  let H : C(I × I, Circle) := ⟨fun q ↦ normW (triHom q), hnormW_cont.comp htriHom_cont⟩
  let x₀ : Circle := toCircleUnit (deriv γ₁ 0) (hreg₁ 0)
  let y₀ : Circle := toCircleUnit (-deriv γ₁ 0) (neg_ne_zero.mpr (hreg₁ 0))
  have hx₀_eq : normW ⟨(0, 0), ⟨le_rfl, le_rfl, Real.two_pi_pos.le⟩⟩ = x₀ := by
    ext; dsimp [normW, x₀]; rw [secantField_diag]
    exact congrArg Subtype.val (toCircleUnit_pos_mul (inv_pos.mpr Real.two_pi_pos) (hreg₁ 0))
  have hx₁_eq : normW ⟨(2 * Real.pi, 2 * Real.pi),
      ⟨Real.two_pi_pos.le, le_rfl, le_rfl⟩⟩ = x₀ := by
    have hd2pi : deriv γ₁ (2 * Real.pi) = deriv γ₁ 0 := by
      simpa using periodic_deriv_of_periodic (hγ₁.differentiable one_ne_zero) hper₁ 0
    ext; dsimp [normW, x₀]; rw [secantField_diag, hd2pi]
    exact congrArg Subtype.val (toCircleUnit_pos_mul (inv_pos.mpr Real.two_pi_pos) (hreg₁ 0))
  have hy₀_eq : normW ⟨(0, 2 * Real.pi), ⟨le_rfl, Real.two_pi_pos.le, le_rfl⟩⟩ = y₀ := by
    ext; dsimp [normW, y₀]; rw [secantField_corner, ← mul_neg]
    exact congrArg Subtype.val
      (toCircleUnit_pos_mul (inv_pos.mpr Real.two_pi_pos) (neg_ne_zero.mpr (hreg₁ 0)))
  let γA : Path x₀ y₀ :=
    { toFun := fun t ↦ normW ⟨pA t, hpA_mem t⟩
      continuous_toFun := hnormW_cont.comp (Continuous.subtype_mk pA.continuous _)
      source' := by simpa [pA] using hx₀_eq
      target' := by simpa [pA] using hy₀_eq }
  let γB : Path y₀ x₀ :=
    { toFun := fun t ↦ normW ⟨pB t, hpB_mem t⟩
      continuous_toFun := hnormW_cont.comp (Continuous.subtype_mk pB.continuous _)
      source' := by simpa [pB] using hy₀_eq
      target' := by simpa [pB] using hx₁_eq }
  let γDiag := unitTangentLoop γ₁ hγ₁ hper₁ hreg₁
  have hdeg_hom : Circle.degree γDiag = Circle.degree (γA.trans γB) := by
    refine Circle.degree_eq_of_homotopy γDiag (γA.trans γB) H ?_ ?_ ?_
    · intro t; ext
      have hpt : (triHom (0, t) : ℝ × ℝ) = (2 * Real.pi * (t : ℝ), 2 * Real.pi * (t : ℝ)) := by
        simp [triHom, pDiag]
      change (normW (triHom (0, t)) : ℂ) = (unitTangentLoop γ₁ hγ₁ hper₁ hreg₁ t : ℂ)
      rw [show normW (triHom (0, t)) = normW ⟨pDiag t, hpDiag_mem t⟩ from
        congrArg normW (Subtype.ext hpt)]
      dsimp [normW, unitTangentLoop, pDiag]; rw [secantField_diag]
      exact congrArg Subtype.val (toCircleUnit_pos_mul (inv_pos.mpr Real.two_pi_pos) (hreg₁ _))
    · intro t
      have hpt : (triHom (1, t) : ℝ × ℝ) = pBroken t := by simp [triHom]
      change normW (triHom (1, t)) = (γA.trans γB) t
      rw [show normW (triHom (1, t)) = normW ⟨pBroken t, hpBroken_mem t⟩ from
        congrArg normW (Subtype.ext hpt)]
      change normW ⟨(pA.trans pB) t, hpBroken_mem t⟩ = (γA.trans γB) t
      simp only [Path.trans_apply]; split_ifs <;> rfl
    · intro s
      have hs0 : (triHom (s, 0) : ℝ × ℝ) = (0, 0) := by simp [triHom, pDiag, pBroken, pA]
      have hs1 : (triHom (s, 1) : ℝ × ℝ) = (2 * Real.pi, 2 * Real.pi) := by
        ext <;> simp [triHom, pDiag, pBroken, pB] <;> ring
      change normW (triHom (s, 0)) = normW (triHom (s, 1))
      rw [show normW (triHom (s, 0)) = normW ⟨(0, 0), ⟨le_rfl, le_rfl, Real.two_pi_pos.le⟩⟩ from
          congrArg normW (Subtype.ext hs0),
        show normW (triHom (s, 1)) =
            normW ⟨(2 * Real.pi, 2 * Real.pi), ⟨Real.two_pi_pos.le, le_rfl, le_rfl⟩⟩ from
          congrArg normW (Subtype.ext hs1),
        hx₀_eq, hx₁_eq]
  have hv₀_eq : deriv γ₁ 0 = (⟨0, (deriv γ₁ 0).im⟩ : ℂ) := Complex.ext hv₀_re rfl
  have hA_slit (t : I) : -secantField γ₁ (pA t) ∈ Complex.slitPlane := by
    have hmA := hpA_mem t
    refine mem_slitPlane_of_re_nonneg
      (neg_ne_zero.mpr (secantField_ne_zero hγ₁ hper₁ hinj₁ hreg₁ hmA.1 hmA.2.1 hmA.2.2)) ?_
    simp only [Complex.neg_re, Right.nonneg_neg_iff]
    rcases eq_or_lt_of_le t.2.1 with ht0 | ht0
    · rw [show pA t = (0, 0) by change (0, 2 * Real.pi * (t : ℝ)) = (0, 0); simp [← ht0],
        secantField_diag]; simp [hv₀_re]
    · rcases eq_or_lt_of_le t.2.2 with ht1 | ht1
      · rw [show pA t = (0, 2 * Real.pi) by
            change (0, 2 * Real.pi * (t : ℝ)) = (0, 2 * Real.pi); simp [ht1], secantField_corner]
        simp [hv₀_re]
      · have hpA_val : pA t = (0, 2 * Real.pi * (t : ℝ)) := rfl
        rw [secantField_eq_secant hγ₁ hper₁ (by rw [hpA_val]; dsimp; nlinarith [Real.two_pi_pos])
          (by rw [hpA_val]; dsimp; nlinarith [Real.two_pi_pos]), hpA_val]; dsimp
        have hpos_c : 0 ≤ (2 * Real.pi * (t : ℝ) * (2 * Real.pi - 2 * Real.pi * (t : ℝ)))⁻¹ :=
          inv_nonneg.mpr (mul_nonneg (by nlinarith [Real.two_pi_pos])
            (by nlinarith [Real.two_pi_pos]))
        simp only [sub_zero, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, Complex.sub_re]
        exact mul_nonpos_of_nonneg_of_nonpos hpos_c (sub_nonpos.mpr (hmax₁ _))
  let θA : I → ℝ := fun t ↦ Complex.arg (-secantField γ₁ (pA t)) + Real.pi
  have hθA_cont : Continuous θA := by
    have hinner : Continuous fun t : I ↦ -secantField γ₁ (pA t) :=
      ((continuous_secantField hγ₁ hper₁).comp pA.continuous).neg
    exact Continuous.add (continuous_iff_continuousAt.mpr fun t ↦
      (Complex.continuousAt_arg (hA_slit t)).comp_of_eq hinner.continuousAt rfl) continuous_const
  have hθA_lift (t : I) : Circle.exp (θA t) = γA t := by
    have hmA := hpA_mem t
    have hne := secantField_ne_zero hγ₁ hper₁ hinj₁ hreg₁ hmA.1 hmA.2.1 hmA.2.2
    ext; change (Circle.exp (Complex.arg (-secantField γ₁ (pA t)) + Real.pi) : ℂ) =
      secantField γ₁ (pA t) / ‖secantField γ₁ (pA t)‖
    rw [Circle.exp_add, circle_exp_pi, exp_arg_eq_toCircleUnit (neg_ne_zero.mpr hne)]
    simp [neg_div]
  have hangA : Circle.angleChange γA = Real.pi := by
    rw [Circle.angleChange_eq_sub γA hθA_cont hθA_lift]; dsimp [θA]
    rw [show pA 0 = (0, 0) by simp [pA], show pA 1 = (0, 2 * Real.pi) by simp [pA],
      secantField_diag, secantField_corner, neg_neg, hv₀_eq,
      arg_pos_mul_pure_im (inv_pos.mpr Real.two_pi_pos) hv₀_im_pos,
      arg_neg_mul_pure_im (inv_pos.mpr Real.two_pi_pos) hv₀_im_pos]; ring
  have hB_slit (t : I) : secantField γ₁ (pB t) ∈ Complex.slitPlane := by
    have hmB := hpB_mem t
    refine mem_slitPlane_of_re_nonneg
      (secantField_ne_zero hγ₁ hper₁ hinj₁ hreg₁ hmB.1 hmB.2.1 hmB.2.2) ?_
    rcases eq_or_lt_of_le t.2.1 with ht0 | ht0
    · rw [show pB t = (0, 2 * Real.pi) by
          change (2 * Real.pi * (t : ℝ), 2 * Real.pi) = (0, 2 * Real.pi); simp [← ht0],
        secantField_corner]; simp [hv₀_re]
    · rcases eq_or_lt_of_le t.2.2 with ht1 | ht1
      · have hd2pi : deriv γ₁ (2 * Real.pi) = deriv γ₁ 0 := by
          simpa using periodic_deriv_of_periodic (hγ₁.differentiable one_ne_zero) hper₁ 0
        rw [show pB t = (2 * Real.pi, 2 * Real.pi) by
            change (2 * Real.pi * (t : ℝ), 2 * Real.pi) = (2 * Real.pi, 2 * Real.pi); simp [ht1],
          secantField_diag, hd2pi]; simp [hv₀_re]
      · have hpB_val : pB t = (2 * Real.pi * (t : ℝ), 2 * Real.pi) := rfl
        rw [secantField_eq_secant hγ₁ hper₁ (by rw [hpB_val]; dsimp; nlinarith [Real.two_pi_pos])
          (by rw [hpB_val]; dsimp; nlinarith [Real.two_pi_pos]), hpB_val]; dsimp
        rw [show γ₁ (2 * Real.pi) = γ₁ 0 by simpa using hper₁ 0]
        have hpos_c : 0 ≤ ((2 * Real.pi - 2 * Real.pi * (t : ℝ)) *
            (2 * Real.pi - (2 * Real.pi - 2 * Real.pi * (t : ℝ))))⁻¹ :=
          inv_nonneg.mpr (mul_nonneg (by nlinarith [Real.two_pi_pos])
            (by nlinarith [Real.two_pi_pos]))
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero, Complex.sub_re]
        exact mul_nonneg hpos_c (sub_nonneg.mpr (hmax₁ _))
  let θB : I → ℝ := fun t ↦ Complex.arg (secantField γ₁ (pB t))
  have hθB_cont : Continuous θB := by
    have hinner : Continuous fun t : I ↦ secantField γ₁ (pB t) :=
      (continuous_secantField hγ₁ hper₁).comp pB.continuous
    exact continuous_iff_continuousAt.mpr fun t ↦
      (Complex.continuousAt_arg (hB_slit t)).comp_of_eq hinner.continuousAt rfl
  have hθB_lift (t : I) : Circle.exp (θB t) = γB t :=
    exp_arg_eq_toCircleUnit
      (secantField_ne_zero hγ₁ hper₁ hinj₁ hreg₁ (hpB_mem t).1 (hpB_mem t).2.1 (hpB_mem t).2.2)
  have hangB : Circle.angleChange γB = Real.pi := by
    rw [Circle.angleChange_eq_sub γB hθB_cont hθB_lift]; dsimp [θB]
    have hd2pi : deriv γ₁ (2 * Real.pi) = deriv γ₁ 0 := by
      simpa using periodic_deriv_of_periodic (hγ₁.differentiable one_ne_zero) hper₁ 0
    rw [show pB 0 = (0, 2 * Real.pi) by simp [pB],
      show pB 1 = (2 * Real.pi, 2 * Real.pi) by simp [pB],
      secantField_corner, secantField_diag, hd2pi, hv₀_eq,
      arg_pos_mul_pure_im (inv_pos.mpr Real.two_pi_pos) hv₀_im_pos,
      arg_neg_mul_pure_im (inv_pos.mpr Real.two_pi_pos) hv₀_im_pos]; ring
  have hang_tot : (Circle.degree (γA.trans γB) : ℝ) * (2 * Real.pi) = 2 * Real.pi := by
    rw [← Circle.angleChange_eq_degree_mul, Circle.angleChange_trans, hangA, hangB]; ring
  have hdeg_one : Circle.degree (γA.trans γB) = 1 := by
    have h1 : ((Circle.degree (γA.trans γB) : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by
      rw [Int.cast_one]
      exact mul_right_cancel₀ Real.two_pi_pos.ne' (by rw [one_mul]; exact hang_tot)
    exact Int.cast_inj.mp h1
  change γDiag.toCircle.circleDegree = 1
  rw [ContinuousMap.circleDegree_toCircle, hdeg_hom, hdeg_one]

private lemma contDiff_coe_circleExp : ContDiff ℝ ⊤ (fun θ : ℝ ↦ (Circle.exp θ : ℂ)) := by
  rw [show (fun θ : ℝ ↦ (Circle.exp θ : ℂ)) = fun θ : ℝ ↦ Complex.exp ((θ : ℂ) * Complex.I) from
    funext fun θ ↦ by simp [Circle.coe_exp]]
  exact ((Complex.contDiff_exp : ContDiff ℂ ⊤ Complex.exp).restrict_scalars ℝ).comp
    (Complex.ofRealCLM.contDiff.mul contDiff_const)

private lemma hasDerivAt_coe_circleExp (θ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (Circle.exp t : ℂ)) (Complex.I * (Circle.exp θ : ℂ)) θ := by
  rw [show (fun t : ℝ ↦ (Circle.exp t : ℂ)) = fun t : ℝ ↦ Complex.exp ((t : ℂ) * Complex.I) from
    funext fun t ↦ by simp [Circle.coe_exp]]
  simpa [Circle.coe_exp, mul_comm] using
    (((hasDerivAt_id θ).ofReal_comp).mul_const Complex.I).cexp

/-- Chain rule for `θ ↦ U (Circle.exp θ)` when `U` is `C¹` on `closedBall (0 : ℂ) 1`. -/
theorem hasDerivAt_comp_circleExp {U : ℂ → ℂ}
    (hcd : ContDiffOn ℝ 1 U (closedBall (0 : ℂ) 1)) (θ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ U (Circle.exp t))
      (fderivWithin ℝ U (closedBall (0 : ℂ) 1) (Circle.exp θ)
        (Complex.I * (Circle.exp θ : ℂ))) θ := by
  have hmem : (Circle.exp θ : ℂ) ∈ closedBall (0 : ℂ) 1 :=
    sphere_subset_closedBall (Circle.exp θ).2
  exact (hcd.differentiableOn one_ne_zero (Circle.exp θ) hmem).hasFDerivWithinAt.comp_hasDerivAt θ
    (hasDerivAt_coe_circleExp θ)
    (Filter.Eventually.of_forall fun t ↦ sphere_subset_closedBall (Circle.exp t).2)

/-- Pulling back a `C¹` function on `closedBall (0 : ℂ) 1` along `Circle.exp` gives a `C¹`
curve. -/
theorem contDiff_comp_circleExp {U : ℂ → ℂ}
    (hcd : ContDiffOn ℝ 1 U (closedBall (0 : ℂ) 1)) :
    ContDiff ℝ 1 (fun θ : ℝ ↦ U (Circle.exp θ)) :=
  hcd.comp_contDiff (contDiff_coe_circleExp.of_le le_top)
    fun θ ↦ sphere_subset_closedBall (Circle.exp θ).2

end Papers.arxiv_2204_09769
