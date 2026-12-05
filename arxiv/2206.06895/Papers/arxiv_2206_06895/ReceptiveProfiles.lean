module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Sarti, Mattia Galeotti, and
   Giovanna Citti, "The cortical V1 transform as a heterogeneous Poisson problem",
   arXiv:2206.06895 (v2), https://arxiv.org/abs/2206.06895. Original paper copyright (c) 2022-2023
   the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import TauCeti.Analysis.PDE.HeatKernel.Derivatives

/-!
# Horizontal Tangent Frames, Receptive Profiles, and Cortical Orientation Maps

This module formalizes the horizontal tangent distribution, directional differential operators,
Gaussian receptive profiles, and orientation maps of primary visual cortex V1 on
`EuclideanSpace ℝ (Fin 2)` from Sections 2.1, 2.2, and 4.2 of Alessandro Sarti, Mattia Galeotti,
and Giovanna Citti, *The cortical V1 transform as a heterogeneous Poisson problem*
(`arXiv:2206.06895v2`).

## Main declarations

* `Papers.arxiv_2206_06895.horizVec1`, `Papers.arxiv_2206_06895.horizVec2`,
  `Papers.arxiv_2206_06895.sum_inner_horizVec_sq`: rotated planar orthonormal frame & Parseval.
* `Papers.arxiv_2206_06895.dirDeriv`, `Papers.arxiv_2206_06895.dirDeriv1`,
  `Papers.arxiv_2206_06895.dirDeriv2`, `Papers.arxiv_2206_06895.varDirDeriv1`,
  `Papers.arxiv_2206_06895.varDirDeriv2`, `Papers.arxiv_2206_06895.partialX1`,
  `Papers.arxiv_2206_06895.partialX2`, `Papers.arxiv_2206_06895.planarLaplacian`: directional
  derivatives, rotational invariance
  `Papers.arxiv_2206_06895.dirDeriv1_sq_add_dirDeriv2_sq_eq_planarLaplacian`, and `π`-periodicity.
* `Papers.arxiv_2206_06895.horizGen1`, `Papers.arxiv_2206_06895.horizGen2`,
  `Papers.arxiv_2206_06895.horizontalSubspace`, `Papers.arxiv_2206_06895.horizGradient`,
  `Papers.arxiv_2206_06895.norm_horizGradient_sq`: horizontal generators, subspace rank, gradient.
* `Papers.arxiv_2206_06895.gaussian2D`, `Papers.arxiv_2206_06895.mexicanHatProfile`,
  `Papers.arxiv_2206_06895.simpleCellProfile`, `Papers.arxiv_2206_06895.pinwheelWave`,
  `Papers.arxiv_2206_06895.pinwheelOrientation`,
  `Papers.arxiv_2206_06895.IsSaltAndPepperOrientation`: V1 receptive profiles & orientation maps.

## Source correspondence

* Section 2.1: `Papers.arxiv_2206_06895.gaussian2D`,
  `Papers.arxiv_2206_06895.mexicanHatProfile`, `Papers.arxiv_2206_06895.mexicanHatProfile_eq`,
  `Papers.arxiv_2206_06895.integral_mexicanHatProfile`, `Papers.arxiv_2206_06895.dirDeriv1`,
  `Papers.arxiv_2206_06895.simpleCellProfile`,
  `Papers.arxiv_2206_06895.simpleCellProfile_add_pi`.
* Section 2.2: `Papers.arxiv_2206_06895.pinwheelWave`,
  `Papers.arxiv_2206_06895.pinwheelOrientation`,
  `Papers.arxiv_2206_06895.planarLaplacian_re_pinwheelWave`,
  `Papers.arxiv_2206_06895.IsSaltAndPepperOrientation`,
  `Papers.arxiv_2206_06895.exists_nontrivial_saltAndPepperOrientation`.
* Section 4.2 (`\label{soliti2}`, lines 444--457):
  `Papers.arxiv_2206_06895.horizVec1`, `Papers.arxiv_2206_06895.horizVec2`,
  `Papers.arxiv_2206_06895.dirDeriv2`, `Papers.arxiv_2206_06895.varDirDeriv1`,
  `Papers.arxiv_2206_06895.varDirDeriv2`, `Papers.arxiv_2206_06895.horizGen1`,
  `Papers.arxiv_2206_06895.horizGen2`, `Papers.arxiv_2206_06895.horizontalSubspace`,
  `Papers.arxiv_2206_06895.finrank_horizontalSubspace_eq_two_iff`,
  `Papers.arxiv_2206_06895.finrank_horizontalSubspace_eq_one_iff`,
  `Papers.arxiv_2206_06895.finrank_horizontalSubspace_eq_zero_iff`,
  `Papers.arxiv_2206_06895.horizGradient`, `Papers.arxiv_2206_06895.norm_horizGradient_sq`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2206_06895

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Pointwise RealInnerProductSpace Topology

/-! ### 1. Horizontal Orthonormal Frame, Generators, and Directional Derivatives -/

/-- The primary unit horizontal vector `(cos θ, sin θ)` in `ℝ²` at orientation angle `θ`. -/
def horizVec1 (θ : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![Real.cos θ, Real.sin θ]
/-- Definitional expansion of `horizVec1`. -/
theorem horizVec1_def (θ : ℝ) : horizVec1 θ = WithLp.toLp 2 ![Real.cos θ, Real.sin θ] := rfl
/-- First coordinate of `horizVec1 θ`. -/
@[simp, grind =] theorem horizVec1_apply_zero (θ : ℝ) : horizVec1 θ 0 = Real.cos θ := rfl
/-- Second coordinate of `horizVec1 θ`. -/
@[simp, grind =] theorem horizVec1_apply_one (θ : ℝ) : horizVec1 θ 1 = Real.sin θ := rfl
/-- The orthogonal unit horizontal vector `(-sin θ, cos θ)` in `ℝ²` at orientation angle `θ`. -/
def horizVec2 (θ : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-Real.sin θ, Real.cos θ]
/-- Definitional expansion of `horizVec2`. -/
theorem horizVec2_def (θ : ℝ) : horizVec2 θ = WithLp.toLp 2 ![-Real.sin θ, Real.cos θ] := rfl
/-- First coordinate of `horizVec2 θ`. -/
@[simp, grind =] theorem horizVec2_apply_zero (θ : ℝ) : horizVec2 θ 0 = -Real.sin θ := rfl
/-- Second coordinate of `horizVec2 θ`. -/
@[simp, grind =] theorem horizVec2_apply_one (θ : ℝ) : horizVec2 θ 1 = Real.cos θ := rfl

/-- At `θ = 0`, `horizVec1 0` is the first standard basis vector `e₀ = (1, 0)`. -/
theorem horizVec1_zero_eq_single : horizVec1 0 = EuclideanSpace.single 0 (1 : ℝ) := by
  ext i; fin_cases i <;> simp [EuclideanSpace.single]
/-- At `θ = 0`, `horizVec2 0` is the second standard basis vector `e₁ = (0, 1)`. -/
theorem horizVec2_zero_eq_single : horizVec2 0 = EuclideanSpace.single 1 (1 : ℝ) := by
  ext i; fin_cases i <;> simp [EuclideanSpace.single]
/-- Decomposition of `horizVec1 θ` in the standard coordinate frame `(horizVec1 0, horizVec2 0)`. -/
theorem horizVec1_eq_smul (θ : ℝ) :
    horizVec1 θ = Real.cos θ • horizVec1 0 + Real.sin θ • horizVec2 0 := by
  ext i; fin_cases i <;> simp
/-- Decomposition of `horizVec2 θ` in the standard coordinate frame `(horizVec1 0, horizVec2 0)`. -/
theorem horizVec2_eq_smul (θ : ℝ) :
    horizVec2 θ = (-Real.sin θ) • horizVec1 0 + Real.cos θ • horizVec2 0 := by
  ext i; fin_cases i <;> simp
/-- `horizVec1 θ` has unit Euclidean norm for every angle `θ`. -/
@[simp] theorem norm_horizVec1 (θ : ℝ) : ‖horizVec1 θ‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [horizVec1_apply_zero, horizVec1_apply_one, Real.norm_eq_abs, sq_abs, one_pow]
  exact Real.cos_sq_add_sin_sq θ
/-- `horizVec2 θ` has unit Euclidean norm for every angle `θ`. -/
@[simp] theorem norm_horizVec2 (θ : ℝ) : ‖horizVec2 θ‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [horizVec2_apply_zero, horizVec2_apply_one, Real.norm_eq_abs, sq_abs, neg_sq, one_pow]
  linarith [Real.cos_sq_add_sin_sq θ]
/-- `horizVec1 θ` and `horizVec2 θ` are orthogonal in `EuclideanSpace ℝ (Fin 2)`. -/
@[simp] theorem inner_horizVec1_horizVec2 (θ : ℝ) : ⟪horizVec1 θ, horizVec2 θ⟫_ℝ = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [horizVec1_apply_zero, horizVec2_apply_zero, horizVec1_apply_one, horizVec2_apply_one,
    RCLike.inner_apply, conj_trivial]; ring
/-- Shifting orientation by `π` reverses `horizVec1`. -/
@[simp] theorem horizVec1_add_pi (θ : ℝ) : horizVec1 (θ + Real.pi) = -horizVec1 θ := by
  ext i; fin_cases i <;> simp [Real.cos_add_pi, Real.sin_add_pi]
/-- Shifting orientation by `π` reverses `horizVec2`. -/
@[simp] theorem horizVec2_add_pi (θ : ℝ) : horizVec2 (θ + Real.pi) = -horizVec2 θ := by
  ext i; fin_cases i <;> simp [Real.cos_add_pi, Real.sin_add_pi]

/-- Parseval identity in the rotated horizontal frame `(horizVec1 θ, horizVec2 θ)`. -/
theorem sum_inner_horizVec_sq (θ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    ⟪v, horizVec1 θ⟫_ℝ ^ 2 + ⟪v, horizVec2 θ⟫_ℝ ^ 2 = ‖v‖ ^ 2 := by
  rw [PiLp.inner_apply, PiLp.inner_apply, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
    Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [horizVec1_apply_zero, horizVec1_apply_one, horizVec2_apply_zero, horizVec2_apply_one,
    RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs]
  linear_combination (v 0 ^ 2 + v 1 ^ 2) * Real.cos_sq_add_sin_sq θ

/-- Directional derivative of a planar scalar function `u` along a constant vector `w`. -/
def dirDeriv (w : EuclideanSpace ℝ (Fin 2)) (u : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ := fderiv ℝ u x w
/-- Definitional expansion of `dirDeriv`. -/
theorem dirDeriv_def (w : EuclideanSpace ℝ (Fin 2)) (u : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : dirDeriv w u x = fderiv ℝ u x w := rfl
/-- At a point where `u` is differentiable, `dirDeriv w u x` agrees with `lineDeriv ℝ u x w`. -/
theorem dirDeriv_eq_lineDeriv {u : EuclideanSpace ℝ (Fin 2) → ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hu : DifferentiableAt ℝ u x) (w : EuclideanSpace ℝ (Fin 2)) :
    dirDeriv w u x = lineDeriv ℝ u x w := hu.lineDeriv_eq_fderiv.symm
/-- Directional derivative along the zero vector vanishes. -/
@[simp, grind =] theorem dirDeriv_zero_left (u : EuclideanSpace ℝ (Fin 2) → ℝ) : dirDeriv 0 u = 0 :=
  by ext x; simp [dirDeriv_def]
/-- Reversing the direction negates `dirDeriv`. -/
@[simp, grind =] theorem dirDeriv_neg_left (w : EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 2) → ℝ) : dirDeriv (-w) u = -dirDeriv w u := by
  ext x; simp [dirDeriv_def]
/-- Negating the scalar function negates `dirDeriv`. -/
@[simp, grind =] theorem dirDeriv_neg_right (w : EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 2) → ℝ) : dirDeriv w (-u) = -dirDeriv w u := by
  ext x; simp [dirDeriv_def, fderiv_neg]
/-- Directional derivative of the zero function vanishes. -/
@[simp, grind =] theorem dirDeriv_zero_right (w : EuclideanSpace ℝ (Fin 2)) : dirDeriv w 0 = 0 := by
  ext x; simp [dirDeriv_def]
/-- Directional derivative of a constant function vanishes. -/
@[simp] theorem dirDeriv_const (w : EuclideanSpace ℝ (Fin 2)) (c : ℝ) :
    dirDeriv w (fun _ ↦ c) = 0 := by ext x; simp [dirDeriv_def]
/-- Adding a constant to `u` leaves `dirDeriv w` invariant. -/
@[simp] theorem dirDeriv_add_const (w : EuclideanSpace ℝ (Fin 2)) (u : EuclideanSpace ℝ (Fin 2) → ℝ)
    (c : ℝ) : dirDeriv w (fun y ↦ u y + c) = dirDeriv w u := by
  ext x; simp [dirDeriv_def, fderiv_add_const]

/-- Directional derivative along the primary horizontal direction `horizVec1 θ`. -/
def dirDeriv1 (θ : ℝ) : (EuclideanSpace ℝ (Fin 2) → ℝ) → EuclideanSpace ℝ (Fin 2) → ℝ :=
  dirDeriv (horizVec1 θ)
/-- Definitional expansion of `dirDeriv1`. -/
theorem dirDeriv1_def (θ : ℝ) : dirDeriv1 θ = dirDeriv (horizVec1 θ) := rfl
/-- Pointwise evaluation of `dirDeriv1 θ u x`. -/
@[simp, grind =] theorem dirDeriv1_apply (θ : ℝ) (u : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : dirDeriv1 θ u x = dirDeriv (horizVec1 θ) u x := rfl
/-- Directional derivative along the orthogonal horizontal direction `horizVec2 θ`. -/
def dirDeriv2 (θ : ℝ) : (EuclideanSpace ℝ (Fin 2) → ℝ) → EuclideanSpace ℝ (Fin 2) → ℝ :=
  dirDeriv (horizVec2 θ)
/-- Definitional expansion of `dirDeriv2`. -/
theorem dirDeriv2_def (θ : ℝ) : dirDeriv2 θ = dirDeriv (horizVec2 θ) := rfl
/-- Pointwise evaluation of `dirDeriv2 θ u x`. -/
@[simp, grind =] theorem dirDeriv2_apply (θ : ℝ) (u : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : dirDeriv2 θ u x = dirDeriv (horizVec2 θ) u x := rfl

/-- Variable-orientation horizontal derivative `X_{θ(x), 1} u(x)` at each cortical point `x`. -/
def varDirDeriv1 (θ u : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  dirDeriv1 (θ x) u x
/-- Definitional expansion of `varDirDeriv1`. -/
theorem varDirDeriv1_def (θ u : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    varDirDeriv1 θ u x = dirDeriv1 (θ x) u x := rfl
/-- Pointwise evaluation of `varDirDeriv1` via `dirDeriv`. -/
@[simp, grind =] theorem varDirDeriv1_apply (θ u : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : varDirDeriv1 θ u x = dirDeriv (horizVec1 (θ x)) u x := rfl
/-- Variable-orientation orthogonal derivative `X_{θ(x), 2} u(x)` at each cortical point `x`. -/
def varDirDeriv2 (θ u : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  dirDeriv2 (θ x) u x
/-- Definitional expansion of `varDirDeriv2`. -/
theorem varDirDeriv2_def (θ u : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    varDirDeriv2 θ u x = dirDeriv2 (θ x) u x := rfl
/-- Pointwise evaluation of `varDirDeriv2` via `dirDeriv`. -/
@[simp, grind =] theorem varDirDeriv2_apply (θ u : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : varDirDeriv2 θ u x = dirDeriv (horizVec2 (θ x)) u x := rfl

/-- First coordinate partial derivative `∂_{x₁} = X_{0, 1}`. -/
def partialX1 : (EuclideanSpace ℝ (Fin 2) → ℝ) → EuclideanSpace ℝ (Fin 2) → ℝ := dirDeriv1 0
/-- Definitional expansion of `partialX1`. -/
theorem partialX1_def : partialX1 = dirDeriv1 0 := rfl
/-- Pointwise evaluation of `partialX1`. -/
theorem partialX1_apply (u : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    partialX1 u x = dirDeriv (horizVec1 0) u x := rfl
/-- Second coordinate partial derivative `∂_{x₂} = X_{0, 2}`. -/
def partialX2 : (EuclideanSpace ℝ (Fin 2) → ℝ) → EuclideanSpace ℝ (Fin 2) → ℝ := dirDeriv2 0
/-- Definitional expansion of `partialX2`. -/
theorem partialX2_def : partialX2 = dirDeriv2 0 := rfl
/-- Pointwise evaluation of `partialX2`. -/
theorem partialX2_apply (u : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    partialX2 u x = dirDeriv (horizVec2 0) u x := rfl

/-- Coordinate expansion `X_{θ, 1} u = cos θ ∂_{x₁} u + sin θ ∂_{x₂} u`. -/
theorem dirDeriv1_eq_cos_sin (θ : ℝ) (u : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    dirDeriv1 θ u x = Real.cos θ * partialX1 u x + Real.sin θ * partialX2 u x := by
  simp only [dirDeriv1_apply, partialX1_apply, partialX2_apply, dirDeriv_def,
    horizVec1_eq_smul θ, map_add, map_smul, smul_eq_mul]
/-- Coordinate expansion `X_{θ, 2} u = -sin θ ∂_{x₁} u + cos θ ∂_{x₂} u`. -/
theorem dirDeriv2_eq_neg_sin_cos (θ : ℝ) (u : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    dirDeriv2 θ u x = -Real.sin θ * partialX1 u x + Real.cos θ * partialX2 u x := by
  simp only [dirDeriv2_apply, partialX1_apply, partialX2_apply, dirDeriv_def,
    horizVec2_eq_smul θ, map_add, map_smul, smul_eq_mul]

/-- Primary weighted horizontal generator `z₁(x) = a₁(x) (cos θ(x), sin θ(x))` of `Λ_x`. -/
def horizGen1 (a₁ θ : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) := a₁ x • horizVec1 (θ x)
/-- Definitional expansion of `horizGen1`. -/
theorem horizGen1_def (a₁ θ : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    horizGen1 a₁ θ x = a₁ x • horizVec1 (θ x) := rfl
/-- First coordinate of `horizGen1`. -/
@[simp, grind =] theorem horizGen1_apply_zero (a₁ θ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : horizGen1 a₁ θ x 0 = a₁ x * Real.cos (θ x) := rfl
/-- Second coordinate of `horizGen1`. -/
@[simp, grind =] theorem horizGen1_apply_one (a₁ θ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : horizGen1 a₁ θ x 1 = a₁ x * Real.sin (θ x) := rfl
/-- Euclidean norm of `horizGen1 a₁ θ x`. -/
@[simp] theorem norm_horizGen1 (a₁ θ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ‖horizGen1 a₁ θ x‖ = |a₁ x| := by
  rw [horizGen1_def, norm_smul, Real.norm_eq_abs, norm_horizVec1, mul_one]
/-- `horizGen1 a₁ θ x` vanishes if and only if `a₁ x = 0`. -/
@[simp] theorem horizGen1_eq_zero_iff (a₁ θ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : horizGen1 a₁ θ x = 0 ↔ a₁ x = 0 := by
  rw [← norm_eq_zero, norm_horizGen1, abs_eq_zero]
/-- Orthogonal weighted horizontal generator `z₂(x) = a₂(x) (-sin θ(x), cos θ(x))` of `Λ_x`. -/
def horizGen2 (a₂ θ : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) := a₂ x • horizVec2 (θ x)
/-- Definitional expansion of `horizGen2`. -/
theorem horizGen2_def (a₂ θ : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    horizGen2 a₂ θ x = a₂ x • horizVec2 (θ x) := rfl
/-- First coordinate of `horizGen2`. -/
@[simp, grind =] theorem horizGen2_apply_zero (a₂ θ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : horizGen2 a₂ θ x 0 = -(a₂ x * Real.sin (θ x)) := by
  simp [horizGen2_def, mul_neg]
/-- Second coordinate of `horizGen2`. -/
@[simp, grind =] theorem horizGen2_apply_one (a₂ θ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : horizGen2 a₂ θ x 1 = a₂ x * Real.cos (θ x) := rfl
/-- Euclidean norm of `horizGen2 a₂ θ x`. -/
@[simp] theorem norm_horizGen2 (a₂ θ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ‖horizGen2 a₂ θ x‖ = |a₂ x| := by
  rw [horizGen2_def, norm_smul, Real.norm_eq_abs, norm_horizVec2, mul_one]
/-- `horizGen2 a₂ θ x` vanishes if and only if `a₂ x = 0`. -/
@[simp] theorem horizGen2_eq_zero_iff (a₂ θ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : horizGen2 a₂ θ x = 0 ↔ a₂ x = 0 := by
  rw [← norm_eq_zero, norm_horizGen2, abs_eq_zero]
/-- Pointwise orthogonality of `horizGen1` and `horizGen2`. -/
@[simp] theorem inner_horizGen1_horizGen2 (a₁ a₂ θ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ⟪horizGen1 a₁ θ x, horizGen2 a₂ θ x⟫_ℝ = 0 := by
  simp [horizGen1_def, horizGen2_def, real_inner_smul_left, real_inner_smul_right]

/-- Horizontal tangent subspace `H_x = span_ℝ {z₁(x), z₂(x)}` generated by `Λ_x` in `ℝ²`. -/
def horizontalSubspace (a₁ a₂ θ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) :=
  Submodule.span ℝ {horizGen1 a₁ θ x, horizGen2 a₂ θ x}
/-- Definitional expansion of `horizontalSubspace`. -/
theorem horizontalSubspace_def (a₁ a₂ θ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    horizontalSubspace a₁ a₂ θ x = Submodule.span ℝ {horizGen1 a₁ θ x, horizGen2 a₂ θ x} := rfl

private theorem finrank_horizontalSubspace_of_ne_zero {a₁ a₂ θ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (ha₁ : a₁ x ≠ 0) (ha₂ : a₂ x ≠ 0) :
    Module.finrank ℝ (horizontalSubspace a₁ a₂ θ x) = 2 := by
  have htop : horizontalSubspace a₁ a₂ θ x = ⊤ := by
    rw [Submodule.eq_top_iff']; intro v
    have hm1 : horizVec1 (θ x) ∈ horizontalSubspace a₁ a₂ θ x := by
      simpa [horizGen1_def, inv_smul_smul₀ ha₁] using (horizontalSubspace a₁ a₂ θ x).smul_mem
        (a₁ x)⁻¹ (Submodule.subset_span (a := horizGen1 a₁ θ x) (by simp))
    have hm2 : horizVec2 (θ x) ∈ horizontalSubspace a₁ a₂ θ x := by
      simpa [horizGen2_def, inv_smul_smul₀ ha₂] using (horizontalSubspace a₁ a₂ θ x).smul_mem
        (a₂ x)⁻¹ (Submodule.subset_span (a := horizGen2 a₂ θ x) (by simp))
    have hcs := Real.cos_sq_add_sin_sq (θ x)
    have hv : v = ⟪v, horizVec1 (θ x)⟫_ℝ • horizVec1 (θ x) +
        ⟪v, horizVec2 (θ x)⟫_ℝ • horizVec2 (θ x) := by
      ext i; fin_cases i <;>
        simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, PiLp.add_apply, PiLp.smul_apply,
          PiLp.inner_apply, Fin.sum_univ_two, horizVec1_apply_zero, horizVec1_apply_one,
          horizVec2_apply_zero, horizVec2_apply_one, RCLike.inner_apply, conj_trivial, smul_eq_mul]
      · linear_combination -v 0 * hcs
      · linear_combination -v 1 * hcs
    rw [hv]; exact (horizontalSubspace a₁ a₂ θ x).add_mem
      ((horizontalSubspace a₁ a₂ θ x).smul_mem _ hm1)
      ((horizontalSubspace a₁ a₂ θ x).smul_mem _ hm2)
  rw [htop, finrank_top, finrank_euclideanSpace_fin]

private theorem finrank_horizontalSubspace_of_xor {a₁ a₂ θ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (h : (a₁ x ≠ 0 ∧ a₂ x = 0) ∨ (a₁ x = 0 ∧ a₂ x ≠ 0)) :
    Module.finrank ℝ (horizontalSubspace a₁ a₂ θ x) = 1 := by
  rcases h with ⟨ha₁, ha₂⟩ | ⟨ha₁, ha₂⟩
  · rw [horizontalSubspace_def, (horizGen2_eq_zero_iff a₂ θ x).mpr ha₂, Set.pair_comm,
      Submodule.span_insert_zero]
    exact finrank_span_singleton ((horizGen1_eq_zero_iff a₁ θ x).not.mpr ha₁)
  · rw [horizontalSubspace_def, (horizGen1_eq_zero_iff a₁ θ x).mpr ha₁, Submodule.span_insert_zero]
    exact finrank_span_singleton ((horizGen2_eq_zero_iff a₂ θ x).not.mpr ha₂)

private theorem finrank_horizontalSubspace_of_eq_zero {a₁ a₂ θ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (ha₁ : a₁ x = 0) (ha₂ : a₂ x = 0) :
    Module.finrank ℝ (horizontalSubspace a₁ a₂ θ x) = 0 := by
  rw [horizontalSubspace_def, (horizGen1_eq_zero_iff a₁ θ x).mpr ha₁,
    (horizGen2_eq_zero_iff a₂ θ x).mpr ha₂, Set.pair_eq_singleton, Submodule.span_zero_singleton,
    finrank_bot]

/-- `horizontalSubspace a₁ a₂ θ x` has dimension `2` iff both `a₁ x ≠ 0` and `a₂ x ≠ 0`. -/
theorem finrank_horizontalSubspace_eq_two_iff (a₁ a₂ θ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    Module.finrank ℝ (horizontalSubspace a₁ a₂ θ x) = 2 ↔ a₁ x ≠ 0 ∧ a₂ x ≠ 0 := by
  by_cases ha₁ : a₁ x = 0 <;> by_cases ha₂ : a₂ x = 0 <;>
    simp [ha₁, ha₂, finrank_horizontalSubspace_of_eq_zero, finrank_horizontalSubspace_of_xor,
      finrank_horizontalSubspace_of_ne_zero]
/-- `horizontalSubspace a₁ a₂ θ x` has dimension `1` iff exactly one of `a₁ x`, `a₂ x` vanishes. -/
theorem finrank_horizontalSubspace_eq_one_iff (a₁ a₂ θ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    Module.finrank ℝ (horizontalSubspace a₁ a₂ θ x) = 1 ↔
      (a₁ x ≠ 0 ∧ a₂ x = 0) ∨ (a₁ x = 0 ∧ a₂ x ≠ 0) := by
  by_cases ha₁ : a₁ x = 0 <;> by_cases ha₂ : a₂ x = 0 <;>
    simp [ha₁, ha₂, finrank_horizontalSubspace_of_eq_zero, finrank_horizontalSubspace_of_xor,
      finrank_horizontalSubspace_of_ne_zero]
/-- `horizontalSubspace a₁ a₂ θ x` has dimension `0` iff `a₁ x = 0` and `a₂ x = 0`. -/
theorem finrank_horizontalSubspace_eq_zero_iff (a₁ a₂ θ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    Module.finrank ℝ (horizontalSubspace a₁ a₂ θ x) = 0 ↔ a₁ x = 0 ∧ a₂ x = 0 := by
  by_cases ha₁ : a₁ x = 0 <;> by_cases ha₂ : a₂ x = 0 <;>
    simp [ha₁, ha₂, finrank_horizontalSubspace_of_eq_zero, finrank_horizontalSubspace_of_xor,
      finrank_horizontalSubspace_of_ne_zero]

/-- Horizontal gradient `∇_Λ u(x) = X_{θ(x), 1} u(x) X_{θ(x), 1} + X_{θ(x), 2} u(x) X_{θ(x), 2}`
expressed in the horizontal orthonormal frame `(horizVec1 (θ x), horizVec2 (θ x))`. -/
def horizGradient (θ u : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  varDirDeriv1 θ u x • horizVec1 (θ x) + varDirDeriv2 θ u x • horizVec2 (θ x)
/-- Definitional expansion of `horizGradient`. -/
theorem horizGradient_def (θ u : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    horizGradient θ u x =
      varDirDeriv1 θ u x • horizVec1 (θ x) + varDirDeriv2 θ u x • horizVec2 (θ x) := rfl
/-- Projection of `horizGradient θ u x` onto `horizVec1 (θ x)`. -/
@[simp] theorem inner_horizGradient_horizVec1 (θ u : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    ⟪horizGradient θ u x, horizVec1 (θ x)⟫_ℝ = varDirDeriv1 θ u x := by
  rw [horizGradient_def, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, norm_horizVec1, real_inner_comm (horizVec1 (θ x)),
    inner_horizVec1_horizVec2]; ring
/-- Projection of `horizGradient θ u x` onto `horizVec2 (θ x)`. -/
@[simp] theorem inner_horizGradient_horizVec2 (θ u : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    ⟪horizGradient θ u x, horizVec2 (θ x)⟫_ℝ = varDirDeriv2 θ u x := by
  rw [horizGradient_def, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    inner_horizVec1_horizVec2, real_inner_self_eq_norm_sq, norm_horizVec2]; ring
/-- Parseval norm-square identity `‖∇_Λ u(x)‖² = (X_{θ(x), 1} u(x))² + (X_{θ(x), 2} u(x))²`. -/
theorem norm_horizGradient_sq (θ u : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    ‖horizGradient θ u x‖ ^ 2 = varDirDeriv1 θ u x ^ 2 + varDirDeriv2 θ u x ^ 2 := by
  rw [← sum_inner_horizVec_sq (θ x), inner_horizGradient_horizVec1, inner_horizGradient_horizVec2]

/-- The Euclidean Laplacian `Δ u = ∂²_{x₁ x₁} u + ∂²_{x₂ x₂} u` on `EuclideanSpace ℝ (Fin 2)`. -/
def planarLaplacian (u : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  partialX1 (partialX1 u) x + partialX2 (partialX2 u) x
/-- Defining formula for `planarLaplacian`. -/
theorem planarLaplacian_def (u : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    planarLaplacian u x = partialX1 (partialX1 u) x + partialX2 (partialX2 u) x := rfl

private theorem dirDeriv_dirDeriv_eq_fderiv_fderiv {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hu : ContDiffAt ℝ 2 u x)
    (v w : EuclideanSpace ℝ (Fin 2)) :
    dirDeriv w (dirDeriv v u) x = fderiv ℝ (fderiv ℝ u) x w v := by
  have hd := (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  change fderiv ℝ (fun y ↦ fderiv ℝ u y v) x w = fderiv ℝ (fderiv ℝ u) x w v
  rw [fderiv_clm_apply hd (differentiableAt_const v)]; simp

/-- At any point where `u` is `C²`, `planarLaplacian u x` coincides with `Δ u x`. -/
theorem planarLaplacian_eq_laplacian_of_contDiffAt {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hu : ContDiffAt ℝ 2 u x) :
    planarLaplacian u x = Δ u x := by
  have hd := (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin 2) ℝ) hd,
    Fin.sum_univ_two]
  simp only [EuclideanSpace.basisFun_apply, ← horizVec1_zero_eq_single,
    ← horizVec2_zero_eq_single, planarLaplacian_def, partialX1_def, partialX2_def,
    dirDeriv1_def, dirDeriv2_def]; rfl
/-- For a `C²` function `u` on `ℝ²`, `planarLaplacian u` equals `Δ u` everywhere. -/
theorem planarLaplacian_eq_laplacian {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu : ContDiff ℝ 2 u) (x : EuclideanSpace ℝ (Fin 2)) :
    planarLaplacian u x = Δ u x := planarLaplacian_eq_laplacian_of_contDiffAt hu.contDiffAt

/-- Second-order coordinate expansion of `X²_{θ, 1}` on `C²` functions:
`X²_{θ, 1} u = cos² θ ∂²_{x₁ x₁} u + 2 cos θ sin θ ∂_{x₁} ∂_{x₂} u + sin² θ ∂²_{x₂ x₂} u`. -/
theorem dirDeriv1_dirDeriv1_eq {u : EuclideanSpace ℝ (Fin 2) → ℝ} (hu : ContDiff ℝ 2 u)
    (θ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    dirDeriv1 θ (dirDeriv1 θ u) x =
      Real.cos θ ^ 2 * partialX1 (partialX1 u) x +
        2 * Real.cos θ * Real.sin θ * partialX1 (partialX2 u) x +
        Real.sin θ ^ 2 * partialX2 (partialX2 u) x := by
  have hux : ContDiffAt ℝ 2 u x := hu.contDiffAt
  have hsymm := (hux.isSymmSndFDerivAt (by simp)).eq (horizVec2 0) (horizVec1 0)
  simp only [dirDeriv1_def, partialX1_def, partialX2_def, dirDeriv2_def]
  rw [dirDeriv_dirDeriv_eq_fderiv_fderiv hux, dirDeriv_dirDeriv_eq_fderiv_fderiv hux,
    dirDeriv_dirDeriv_eq_fderiv_fderiv hux, dirDeriv_dirDeriv_eq_fderiv_fderiv hux,
    horizVec1_eq_smul θ]
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hsymm]; ring

/-- Rotational invariance `X²_{θ, 1} u + X²_{θ, 2} u = Δ u` of the planar Laplacian on `C²` `u`. -/
theorem dirDeriv1_sq_add_dirDeriv2_sq_eq_planarLaplacian {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu : ContDiff ℝ 2 u) (θ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    dirDeriv1 θ (dirDeriv1 θ u) x + dirDeriv2 θ (dirDeriv2 θ u) x = planarLaplacian u x := by
  have hux : ContDiffAt ℝ 2 u x := hu.contDiffAt
  have hsymm := (hux.isSymmSndFDerivAt (by simp)).eq (horizVec2 0) (horizVec1 0)
  simp only [planarLaplacian_def, partialX1_def, partialX2_def, dirDeriv1_def, dirDeriv2_def]
  rw [dirDeriv_dirDeriv_eq_fderiv_fderiv hux, dirDeriv_dirDeriv_eq_fderiv_fderiv hux,
    dirDeriv_dirDeriv_eq_fderiv_fderiv hux, dirDeriv_dirDeriv_eq_fderiv_fderiv hux,
    horizVec1_eq_smul θ, horizVec2_eq_smul θ]
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hsymm]
  linear_combination (fderiv ℝ (fderiv ℝ u) x (horizVec1 0) (horizVec1 0) +
    fderiv ℝ (fderiv ℝ u) x (horizVec2 0) (horizVec2 0)) * Real.cos_sq_add_sin_sq θ

/-- The fourth-order sub-Riemannian operator `X⁴_{θ, 1}` factors as `(X²_{θ, 1})²`. -/
theorem iterate_four_dirDeriv1 (θ : ℝ) (u : EuclideanSpace ℝ (Fin 2) → ℝ) :
    (dirDeriv1 θ)^[4] u = (dirDeriv1 θ)^[2] ((dirDeriv1 θ)^[2] u) := by
  change (dirDeriv1 θ)^[2 + 2] u = _; rw [Function.iterate_add_apply]
/-- Iterating any directional derivative on `-u` pulls out the minus sign. -/
@[simp] theorem iterate_dirDeriv_neg_right (w : EuclideanSpace ℝ (Fin 2)) (k : ℕ)
    (u : EuclideanSpace ℝ (Fin 2) → ℝ) : (dirDeriv w)^[k] (-u) = -(dirDeriv w)^[k] u := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, dirDeriv_neg_right]
/-- Even-order horizontal directional derivatives `X^{2β}_{θ, 1}` are `π`-periodic in `θ`. -/
theorem iterate_even_dirDeriv1_add_pi (θ : ℝ) (β : ℕ) (u : EuclideanSpace ℝ (Fin 2) → ℝ) :
    (dirDeriv1 (θ + Real.pi))^[2 * β] u = (dirDeriv1 θ)^[2 * β] u := by
  have hstep : (dirDeriv1 (θ + Real.pi))^[2] = (dirDeriv1 θ)^[2] := by
    ext v x; simp [Function.iterate_succ_apply', dirDeriv1_def]
  rw [Function.iterate_mul, Function.iterate_mul, hstep]

/-- Taking a directional derivative along `w` preserves `C^∞` smoothness. -/
theorem contDiff_top_dirDeriv (w : EuclideanSpace ℝ (Fin 2))
    {u : EuclideanSpace ℝ (Fin 2) → ℝ} (hu : ContDiff ℝ ∞ u) : ContDiff ℝ ∞ (dirDeriv w u) :=
  (ContinuousLinearMap.apply ℝ ℝ w).contDiff.comp (hu.fderiv_right (by simp))
/-- Iterating `dirDeriv w` any finite number of times preserves `C^∞` smoothness. -/
theorem contDiff_top_iterate_dirDeriv (w : EuclideanSpace ℝ (Fin 2)) (k : ℕ)
    {u : EuclideanSpace ℝ (Fin 2) → ℝ} (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ ((dirDeriv w)^[k] u) := by
  induction k with
  | zero => exact hu
  | succ k ih => rw [Function.iterate_succ_apply']; exact contDiff_top_dirDeriv w ih

private theorem contDiff_iterate_dirDeriv (w : EuclideanSpace ℝ (Fin 2)) {m k : ℕ}
    {u : EuclideanSpace ℝ (Fin 2) → ℝ} (hu : ContDiff ℝ ((m + k : ℕ) : WithTop ℕ∞) u) :
    ContDiff ℝ m ((dirDeriv w)^[k] u) := by
  induction k generalizing m with
  | zero => simpa using hu
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have hu' : ContDiff ℝ ((m + 1 + k : ℕ) : WithTop ℕ∞) u := by convert hu using 2; omega
    exact (ContinuousLinearMap.apply ℝ ℝ w).contDiff.comp
      ((ih hu').fderiv_right (by exact_mod_cast le_rfl))

/-- Additivity of `k`-fold directional derivatives on `C^k` functions. -/
theorem iterate_dirDeriv_add (w : EuclideanSpace ℝ (Fin 2)) {k : ℕ}
    {u v : EuclideanSpace ℝ (Fin 2) → ℝ} (hu : ContDiff ℝ k u) (hv : ContDiff ℝ k v) :
    (dirDeriv w)^[k] (u + v) = (dirDeriv w)^[k] u + (dirDeriv w)^[k] v := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hu1 : ContDiff ℝ (1 : ℕ) ((dirDeriv w)^[k] u) :=
      contDiff_iterate_dirDeriv w (m := 1) (by simpa [Nat.add_comm] using hu)
    have hv1 : ContDiff ℝ (1 : ℕ) ((dirDeriv w)^[k] v) :=
      contDiff_iterate_dirDeriv w (m := 1) (by simpa [Nat.add_comm] using hv)
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply',
      ih (hu.of_le (by exact_mod_cast Nat.le_succ k)) (hv.of_le (by exact_mod_cast Nat.le_succ k))]
    ext x; simp only [Pi.add_apply, dirDeriv_def]
    change fderiv ℝ (fun y ↦ (dirDeriv w)^[k] u y + (dirDeriv w)^[k] v y) x w = _
    rw [fderiv_fun_add ((hu1.differentiable one_ne_zero) x) ((hv1.differentiable one_ne_zero) x)]
    simp
/-- Subtraction linearity of `k`-fold directional derivatives on `C^k` functions. -/
theorem iterate_dirDeriv_sub (w : EuclideanSpace ℝ (Fin 2)) {k : ℕ}
    {u v : EuclideanSpace ℝ (Fin 2) → ℝ} (hu : ContDiff ℝ k u) (hv : ContDiff ℝ k v) :
    (dirDeriv w)^[k] (u - v) = (dirDeriv w)^[k] u - (dirDeriv w)^[k] v := by
  have hv' : ContDiff ℝ k (-v) := hv.neg
  rw [sub_eq_add_neg, iterate_dirDeriv_add w hu hv', iterate_dirDeriv_neg_right, ← sub_eq_add_neg]

/-! ### 2. Two-Dimensional Gaussian and Receptive Profiles -/

/-- Normalized two-dimensional isotropic Gaussian `G_σ(x) = (2πσ)⁻¹ exp(-‖x‖² / (2σ))` on `ℝ²`. -/
def gaussian2D (σ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (2 * Real.pi * σ)⁻¹ * Real.exp (-‖x‖ ^ 2 / (2 * σ))
/-- Defining formula for `gaussian2D`. -/
theorem gaussian2D_def (σ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    gaussian2D σ x = (2 * Real.pi * σ)⁻¹ * Real.exp (-‖x‖ ^ 2 / (2 * σ)) := rfl

private theorem gaussian2D_eq_heatKernel {σ : ℝ} (hσ : 0 < σ) :
    gaussian2D σ = (TauCeti.heatKernel (σ / 2) : EuclideanSpace ℝ (Fin 2) → ℝ) := by
  have h2πσ : 0 ≤ 2 * Real.pi * σ := by positivity
  ext x; rw [gaussian2D_def, TauCeti.heatKernel_apply, finrank_euclideanSpace_fin]; push_cast
  rw [show (4 : ℝ) * Real.pi * (σ / 2) = 2 * Real.pi * σ by ring,
    show -(2 : ℝ) / 2 = -1 by norm_num, Real.rpow_neg h2πσ, Real.rpow_one,
    show -‖x‖ ^ 2 / (4 * (σ / 2)) = -‖x‖ ^ 2 / (2 * σ) by ring]

/-- For `0 < σ`, the 2D Gaussian is strictly positive at every point of the plane. -/
theorem gaussian2D_pos {σ : ℝ} (hσ : 0 < σ) (x : EuclideanSpace ℝ (Fin 2)) :
    0 < gaussian2D σ x := by rw [gaussian2D_def]; positivity
/-- Radial `O(2)` symmetry of `gaussian2D` under linear isometries. -/
@[simp] theorem gaussian2D_comp_linearIsometry (σ : ℝ)
    (L : EuclideanSpace ℝ (Fin 2) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) : gaussian2D σ (L x) = gaussian2D σ x := by simp [gaussian2D_def]
/-- `gaussian2D σ` is `C^∞` smooth on `EuclideanSpace ℝ (Fin 2)`. -/
theorem contDiff_gaussian2D (σ : ℝ) : ContDiff ℝ ∞ (gaussian2D σ) :=
  contDiff_const.mul (((contDiff_norm_sq ℝ).neg.div_const (2 * σ)).exp)
/-- For `0 < σ`, `gaussian2D σ` is integrable with respect to planar Lebesgue measure. -/
theorem integrable_gaussian2D {σ : ℝ} (hσ : 0 < σ) : Integrable (gaussian2D σ) volume := by
  rw [gaussian2D_eq_heatKernel hσ]; exact TauCeti.integrable_heatKernel (half_pos hσ)
/-- For `0 < σ`, `gaussian2D σ` has total integral `1` over `EuclideanSpace ℝ (Fin 2)`. -/
@[simp] theorem integral_gaussian2D {σ : ℝ} (hσ : 0 < σ) : ∫ x, gaussian2D σ x = 1 := by
  rw [gaussian2D_eq_heatKernel hσ]; exact TauCeti.integral_heatKernel (half_pos hσ)

/-- Classical center-surround Mexican-hat receptive profile `P_h = Δ G_σ` on `ℝ²`. -/
def mexicanHatProfile (σ : ℝ) : EuclideanSpace ℝ (Fin 2) → ℝ := planarLaplacian (gaussian2D σ)
/-- Defining formula for `mexicanHatProfile`. -/
theorem mexicanHatProfile_def (σ : ℝ) : mexicanHatProfile σ = planarLaplacian (gaussian2D σ) := rfl
/-- `mexicanHatProfile σ` is `C^∞` smooth on `EuclideanSpace ℝ (Fin 2)`. -/
theorem contDiff_mexicanHatProfile (σ : ℝ) : ContDiff ℝ ∞ (mexicanHatProfile σ) :=
  (contDiff_top_iterate_dirDeriv (horizVec1 0) 2 (contDiff_gaussian2D σ)).add
    (contDiff_top_iterate_dirDeriv (horizVec2 0) 2 (contDiff_gaussian2D σ))
/-- Closed-form radial formula `P_h(x) = ((‖x‖² - 2σ) / (2π σ³)) exp(-‖x‖² / (2σ))` (`0 < σ`). -/
theorem mexicanHatProfile_eq {σ : ℝ} (hσ : 0 < σ) (x : EuclideanSpace ℝ (Fin 2)) :
    mexicanHatProfile σ x =
      ((‖x‖ ^ 2 - 2 * σ) / (2 * Real.pi * σ ^ 3)) * Real.exp (-‖x‖ ^ 2 / (2 * σ)) := by
  rw [mexicanHatProfile_def,
    planarLaplacian_eq_laplacian ((contDiff_gaussian2D σ).of_le (by simp)),
    gaussian2D_eq_heatKernel hσ, TauCeti.laplacian_heatKernel,
    ← congrFun (gaussian2D_eq_heatKernel hσ) x, gaussian2D_def, finrank_euclideanSpace_fin]
  have hπ : Real.pi ≠ 0 := Real.pi_ne_zero; have hσ0 : σ ≠ 0 := hσ.ne'; field_simp; ring
/-- Radial `O(2)` invariance of the Mexican-hat receptive profile under linear isometries. -/
@[simp] theorem mexicanHatProfile_comp_linearIsometry (σ : ℝ)
    (L : EuclideanSpace ℝ (Fin 2) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) : mexicanHatProfile σ (L x) = mexicanHatProfile σ x := by
  let ρ : ℝ → ℝ := fun r ↦ (2 * Real.pi * σ)⁻¹ * Real.exp (-r / (2 * σ))
  have hρ : ContDiff ℝ 2 ρ := contDiff_const.mul ((contDiff_id.neg.div_const (2 * σ)).exp)
  have hg : gaussian2D σ = fun y : EuclideanSpace ℝ (Fin 2) ↦ ρ (‖y‖ ^ 2) := rfl
  have hg2 : ContDiff ℝ 2 (gaussian2D σ) := (contDiff_gaussian2D σ).of_le (by simp)
  rw [mexicanHatProfile_def, planarLaplacian_eq_laplacian hg2, planarLaplacian_eq_laplacian hg2,
    hg, hρ.laplacian_comp_norm_sq, hρ.laplacian_comp_norm_sq, L.norm_map]
/-- Zero-mean balance of the Mexican-hat receptive profile (`0 < σ`): `∫ P_h(x) dx = 0`. -/
theorem integral_mexicanHatProfile {σ : ℝ} (hσ : 0 < σ) : ∫ x, mexicanHatProfile σ x = 0 := by
  have ht : 0 < σ / 2 := half_pos hσ
  have hEq : mexicanHatProfile σ =
      Δ (TauCeti.heatKernel (σ / 2) : EuclideanSpace ℝ (Fin 2) → ℝ) := by
    ext x; rw [mexicanHatProfile_def,
      planarLaplacian_eq_laplacian ((contDiff_gaussian2D σ).of_le (by simp)),
      gaussian2D_eq_heatKernel hσ]
  let T : ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 2)) ℝ →L[ℝ] ℝ :=
    ∑ i, ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 2)) ℝ
      ![stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin 2)) i,
        stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin 2)) i]
  have hT : Δ (TauCeti.heatKernel (σ / 2) : EuclideanSpace ℝ (Fin 2) → ℝ) =
      fun x ↦ T (iteratedFDeriv ℝ 2 (TauCeti.heatKernel (σ / 2)) x) :=
    funext (TauCeti.laplacian_eq_traceL_iteratedFDeriv _)
  rw [hEq, hT, T.integral_comp_comm (TauCeti.integrable_iteratedFDeriv_heatKernel ht 2),
    TauCeti.integral_iteratedFDeriv_heatKernel_eq_zero ht (by norm_num), map_zero]

/-- Classical V1 simple-cell receptive profile `P_s = X^{2β}_{θ, 1} G_σ` of even order `2β`. -/
def simpleCellProfile (σ θ : ℝ) (β : ℕ) : EuclideanSpace ℝ (Fin 2) → ℝ :=
  (dirDeriv1 θ)^[2 * β] (gaussian2D σ)
/-- Defining formula for `simpleCellProfile`. -/
theorem simpleCellProfile_def (σ θ : ℝ) (β : ℕ) :
    simpleCellProfile σ θ β = (dirDeriv1 θ)^[2 * β] (gaussian2D σ) := rfl
/-- `simpleCellProfile σ θ β` is `C^∞` smooth on `EuclideanSpace ℝ (Fin 2)`. -/
theorem contDiff_simpleCellProfile (σ θ : ℝ) (β : ℕ) :
    ContDiff ℝ ∞ (simpleCellProfile σ θ β) :=
  contDiff_top_iterate_dirDeriv (horizVec1 θ) (2 * β) (contDiff_gaussian2D σ)
/-- Orientation `π`-periodicity of the simple-cell receptive profile `P_s`. -/
@[simp] theorem simpleCellProfile_add_pi (σ θ : ℝ) (β : ℕ) :
    simpleCellProfile σ (θ + Real.pi) β = simpleCellProfile σ θ β :=
  iterate_even_dirDeriv1_add_pi θ β (gaussian2D σ)

/-! ### 3. Orientation Maps: Pinwheel Wave Superposition and Salt-and-Pepper Fields -/

/-- Petitot's complex plane-wave superposition generating pinwheel hypercolumnar orientation maps:
`W(x₁, x₂) = ∑_{k=1}^N c_k exp(2π i (x₁ cos(2π k / N) + x₂ sin(2π k / N)))`. -/
def pinwheelWave (N : ℕ) (c : Fin N → ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  ∑ k : Fin N, (c k : ℂ) *
    Complex.exp (2 * Real.pi * Complex.I *
      ((x 0 : ℂ) * Real.cos (2 * Real.pi * (((k : ℕ) + 1 : ℝ) / N)) +
        (x 1 : ℂ) * Real.sin (2 * Real.pi * (((k : ℕ) + 1 : ℝ) / N))))
/-- Defining formula for `pinwheelWave`. -/
theorem pinwheelWave_def (N : ℕ) (c : Fin N → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    pinwheelWave N c x =
      ∑ k : Fin N, (c k : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I *
          ((x 0 : ℂ) * Real.cos (2 * Real.pi * (((k : ℕ) + 1 : ℝ) / N)) +
            (x 1 : ℂ) * Real.sin (2 * Real.pi * (((k : ℕ) + 1 : ℝ) / N)))) := rfl
/-- Pinwheel orientation map `θ₁(x) = arg W(x)` extracted as the principal complex argument. -/
def pinwheelOrientation (N : ℕ) (c : Fin N → ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Complex.arg (pinwheelWave N c x)
/-- Defining formula for `pinwheelOrientation`. -/
theorem pinwheelOrientation_def (N : ℕ) (c : Fin N → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    pinwheelOrientation N c x = Complex.arg (pinwheelWave N c x) := rfl
/-- Real-part expansion of `pinwheelWave` as a sum of oriented cosines. -/
theorem re_pinwheelWave_eq_sum (N : ℕ) (c : Fin N → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    (pinwheelWave N c x).re =
      ∑ k : Fin N, c k *
        Real.cos (2 * Real.pi * ⟪x, horizVec1 (2 * Real.pi * (((k : ℕ) + 1 : ℝ) / N))⟫_ℝ) := by
  rw [pinwheelWave_def, Complex.re_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  set α : ℝ := 2 * Real.pi * (((k : ℕ) + 1 : ℝ) / N)
  have hinner : x 0 * Real.cos α + x 1 * Real.sin α = ⟪x, horizVec1 α⟫_ℝ := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [horizVec1_apply_zero, horizVec1_apply_one, RCLike.inner_apply, conj_trivial]; ring
  have hexp : 2 * (Real.pi : ℂ) * Complex.I * ((x 0 : ℂ) * Real.cos α + (x 1 : ℂ) * Real.sin α) =
      ((2 * Real.pi * ⟪x, horizVec1 α⟫_ℝ : ℝ) : ℂ) * Complex.I := by rw [← hinner]; push_cast; ring
  rw [hexp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.exp_ofReal_mul_I_re]
private theorem planarMode_contDiff_and_laplacian (a α : ℝ) :
    ContDiff ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 2) ↦
        a * Real.cos (2 * Real.pi * ⟪y, horizVec1 α⟫_ℝ)) ∧
      ∀ x : EuclideanSpace ℝ (Fin 2),
        planarLaplacian (fun y ↦ a * Real.cos (2 * Real.pi * ⟪y, horizVec1 α⟫_ℝ)) x =
          -(4 * Real.pi ^ 2) * (a * Real.cos (2 * Real.pi * ⟪x, horizVec1 α⟫_ℝ)) := by
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := (2 * Real.pi) • innerSL ℝ (horizVec1 α)
  have hL_apply (y) : L y = 2 * Real.pi * ⟪y, horizVec1 α⟫_ℝ := by simp [L, real_inner_comm]
  have hcd : ContDiff ℝ ∞ (fun y ↦ a * Real.cos (L y)) :=
    contDiff_const.mul (Real.contDiff_cos.comp L.contDiff)
  refine ⟨by simpa only [hL_apply] using hcd, fun x ↦ ?_⟩
  set g : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ a * Real.cos (L y)
  have hL1 : L (horizVec1 α) = 2 * Real.pi := by
    rw [hL_apply, real_inner_self_eq_norm_sq, norm_horizVec1, one_pow, mul_one]
  have hL2 : L (horizVec2 α) = 0 := by simp [hL_apply, real_inner_comm]
  have hfderiv_g : ∀ y, HasFDerivAt g ((-a * Real.sin (L y)) • L) y := fun y ↦
    (((Real.hasDerivAt_cos (L y)).comp_hasFDerivAt y L.hasFDerivAt).const_mul a).congr_fderiv
      (by ext v; simp only [smul_apply, smul_eq_mul]; ring)
  have hd1 : dirDeriv1 α g = fun y ↦ -(2 * Real.pi * a) * Real.sin (L y) := by
    ext y; rw [dirDeriv1_apply, dirDeriv_def, (hfderiv_g y).fderiv, smul_apply, hL1, smul_eq_mul]
    ring
  have hd11 : dirDeriv1 α (dirDeriv1 α g) x = -(4 * Real.pi ^ 2) * g x := by
    rw [hd1]
    have hfd : HasFDerivAt (fun y ↦ -(2 * Real.pi * a) * Real.sin (L y))
        ((-(2 * Real.pi * a) * Real.cos (L x)) • L) x :=
      (((Real.hasDerivAt_sin (L x)).comp_hasFDerivAt x L.hasFDerivAt).const_mul
        (-(2 * Real.pi * a))).congr_fderiv (by ext v; simp only [smul_apply, smul_eq_mul]; ring)
    rw [dirDeriv1_apply, dirDeriv_def, hfd.fderiv, smul_apply, hL1, smul_eq_mul]
    simp only [g]; ring
  have hd2 : dirDeriv2 α g = 0 := by
    ext y; rw [dirDeriv2_apply, dirDeriv_def, (hfderiv_g y).fderiv, smul_apply, hL2, smul_zero,
      Pi.zero_apply]
  have hrot := (dirDeriv1_sq_add_dirDeriv2_sq_eq_planarLaplacian (hcd.of_le (by simp)) α x).symm
  simp only [g, hL_apply] at hrot hd11 hd2
  rw [hrot, hd11, hd2, dirDeriv2_apply, dirDeriv_zero_right, Pi.zero_apply, add_zero]

/-- Helmholtz eigenfunction theorem `Δ (Re W) = -(4π²) Re W` for Petitot's pinwheel wave. -/
theorem planarLaplacian_re_pinwheelWave (N : ℕ) (c : Fin N → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    planarLaplacian (fun y ↦ (pinwheelWave N c y).re) x =
      -(4 * Real.pi ^ 2) * (pinwheelWave N c x).re := by
  let mode : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ := fun k y ↦
    c k * Real.cos (2 * Real.pi * ⟪y, horizVec1 (2 * Real.pi * (((k : ℕ) + 1 : ℝ) / N))⟫_ℝ)
  have hmode_cd : ∀ k, ContDiff ℝ ∞ (mode k) := fun _ ↦ (planarMode_contDiff_and_laplacian _ _).1
  have hsum_eq : (fun y ↦ (pinwheelWave N c y).re) = ∑ k : Fin N, mode k := by
    ext y; rw [re_pinwheelWave_eq_sum, Finset.sum_apply]
  have hlin : ∀ s : Finset (Fin N), ContDiff ℝ ∞ (∑ k ∈ s, mode k) ∧
      planarLaplacian (∑ k ∈ s, mode k) x = ∑ k ∈ s, planarLaplacian (mode k) x := by
    intro s; classical
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨contDiff_const, by
        simp [planarLaplacian_def, partialX1_def, partialX2_def, dirDeriv1_def, dirDeriv2_def]⟩
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      refine ⟨(hmode_cd a).add ih.1, ?_⟩
      have hx1 := congrFun (iterate_dirDeriv_add (horizVec1 0) (k := 2)
        ((hmode_cd a).of_le (by simp)) (ih.1.of_le (by simp))) x
      have hx2 := congrFun (iterate_dirDeriv_add (horizVec2 0) (k := 2)
        ((hmode_cd a).of_le (by simp)) (ih.1.of_le (by simp))) x
      simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, Pi.add_apply] at hx1 hx2
      rw [← ih.2, planarLaplacian_def, planarLaplacian_def, planarLaplacian_def]
      simp only [partialX1_def, partialX2_def, dirDeriv1_def, dirDeriv2_def]
      rw [hx1, hx2]; ring
  rw [hsum_eq, (hlin Finset.univ).2, re_pinwheelWave_eq_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ (planarMode_contDiff_and_laplacian _ _).2 x

/-- The pinwheel orientation `pinwheelOrientation N c x` takes values in `(-π, π]`. -/
theorem pinwheelOrientation_mem_Ioc (N : ℕ) (c : Fin N → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    pinwheelOrientation N c x ∈ Set.Ioc (-Real.pi) Real.pi :=
  ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩
/-- For `1 ≤ N`, the uniform-weight pinwheel wave `pinwheelWave N (fun _ ↦ 1)` is nonzero. -/
theorem exists_re_pinwheelWave_ne_zero {N : ℕ} (hN : 1 ≤ N) :
    ∃ x : EuclideanSpace ℝ (Fin 2), (pinwheelWave N (fun _ ↦ 1) x).re ≠ 0 := by
  refine ⟨0, ?_⟩; rw [re_pinwheelWave_eq_sum]
  simp only [inner_zero_left, mul_zero, Real.cos_zero, mul_one, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]; positivity

/-- Predicate modeling a rodent V1 salt-and-pepper orientation field: a jointly measurable random
field `d : Ω → ℝ² → ℝ` taking orientation values in `[0, π]`. -/
def IsSaltAndPepperOrientation {Ω : Type*} [MeasurableSpace Ω]
    (d : Ω → EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  Measurable (Function.uncurry d) ∧ ∀ s x, d s x ∈ Set.Icc 0 Real.pi
/-- Defining formula for `IsSaltAndPepperOrientation`. -/
theorem isSaltAndPepperOrientation_def {Ω : Type*} [MeasurableSpace Ω]
    (d : Ω → EuclideanSpace ℝ (Fin 2) → ℝ) :
    IsSaltAndPepperOrientation d =
      (Measurable (Function.uncurry d) ∧ ∀ s x, d s x ∈ Set.Icc 0 Real.pi) := rfl
/-- Characterization of `IsSaltAndPepperOrientation` as joint measurability and range `[0, π]`. -/
@[simp, grind =] theorem isSaltAndPepperOrientation_iff {Ω : Type*} [MeasurableSpace Ω]
    (d : Ω → EuclideanSpace ℝ (Fin 2) → ℝ) :
    IsSaltAndPepperOrientation d ↔
      Measurable (Function.uncurry d) ∧ ∀ s x, d s x ∈ Set.Icc 0 Real.pi := Iff.rfl

/-- Non-constant product-measurable witness for `IsSaltAndPepperOrientation` on `Ω = ℝ`. -/
theorem exists_nontrivial_saltAndPepperOrientation :
    ∃ d : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ,
      IsSaltAndPepperOrientation d ∧
        (∃ s₁ s₂, d s₁ 0 ≠ d s₂ 0) ∧ (∃ x₁ x₂, d 0 x₁ ≠ d 0 x₂) := by
  let d : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun s x ↦ (Real.pi / 2) * (1 + Real.sin (s + x 0 + 2 * x 1))
  refine ⟨d, ⟨?_, fun s x ↦ ⟨by dsimp only [d]; nlinarith [Real.neg_one_le_sin (s + x 0 + 2 * x 1),
      Real.pi_pos], by dsimp only [d]; nlinarith [Real.sin_le_one (s + x 0 + 2 * x 1),
      Real.pi_pos]⟩⟩, ⟨0, Real.pi / 2, ?_⟩, ⟨0, (Real.pi / 2) • horizVec1 0, ?_⟩⟩
  · exact (show Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
      (Real.pi / 2) * (1 + Real.sin (p.1 + p.2 0 + 2 * p.2 1))) by fun_prop).measurable
  · intro heq; simp [d] at heq
  · intro heq; simp [d] at heq

end Papers.arxiv_2206_06895

end
