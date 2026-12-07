module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Q. Rieck, "Related Problems in
   Spherical and Solid Geometry", arXiv:2212.14017, https://arxiv.org/abs/2212.14017v2. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_14017.SphericalSolid
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Sullivan's Construction and Rigid-Motion Circle Analysis

First half of Section 3 of Michael Q. Rieck, *Related Problems in Spherical and Solid Geometry*,
`arXiv:2212.14017v2`, formalized on `EuclideanSpace ℝ (Fin 3)`:
coordinate frame lines `ℓ₁` and `ℓ₂`, side lengths `b` and `c`, Sullivan's planar and 3D-rotated
points `A₀, B₀, C₀, A₁, B₁, C₁, A, B, C', C'', F, Ĉ`, congruence of all five triangles,
exhaustive parameterization of line-constrained congruent triangles, the circle `OAB`, planar
rigid motion `T_θ` and its inverse, and the Inscribed Angle Theorem.

## Main declarations

* `Papers.arxiv_2212_14017.mkEuc3`, `Papers.arxiv_2212_14017.euc3_ext`,
  `Papers.arxiv_2212_14017.dist_sq_euc3`, `Papers.arxiv_2212_14017.unitAngle`,
  `Papers.arxiv_2212_14017.cos_sin_unitAngle`,
  `Papers.arxiv_2212_14017.sullivanLine1`, `Papers.arxiv_2212_14017.sullivanLine2`,
  `Papers.arxiv_2212_14017.sullivanSideB`, `Papers.arxiv_2212_14017.sullivanSideC`,
  `Papers.arxiv_2212_14017.sullivanSide_trig_identities`.
* `Papers.arxiv_2212_14017.sullivanA0`, `Papers.arxiv_2212_14017.sullivanB0`,
  `Papers.arxiv_2212_14017.sullivanC0`, `Papers.arxiv_2212_14017.sullivanA1`,
  `Papers.arxiv_2212_14017.sullivanB1`, `Papers.arxiv_2212_14017.sullivanC1`,
  `Papers.arxiv_2212_14017.sullivanA`, `Papers.arxiv_2212_14017.sullivanB`,
  `Papers.arxiv_2212_14017.sullivanC'`, `Papers.arxiv_2212_14017.sullivanC''`,
  `Papers.arxiv_2212_14017.sullivanF`, `Papers.arxiv_2212_14017.sullivanC_hat`.
* `Papers.arxiv_2212_14017.sullivanF_orth_projection_and_reflection`,
  `Papers.arxiv_2212_14017.sullivan_triangle_A0B0C0`,
  `Papers.arxiv_2212_14017.sullivan_triangle_A1B1C1`,
  `Papers.arxiv_2212_14017.sullivan_triangle_ABC'`,
  `Papers.arxiv_2212_14017.sullivan_triangle_ABC''`,
  `Papers.arxiv_2212_14017.sullivan_triangle_ABC_hat`,
  `Papers.arxiv_2212_14017.sullivan_exhaustive_parameterization`.
* `Papers.arxiv_2212_14017.oabCircle`, `Papers.arxiv_2212_14017.oabClosedDisk`,
  `Papers.arxiv_2212_14017.sullivanRigidMotion`,
  `Papers.arxiv_2212_14017.sullivanRigidMotionInv`,
  `Papers.arxiv_2212_14017.sullivanRigidMotion_affine`,
  `Papers.arxiv_2212_14017.oabCircle_inscribed_angle`.

## Source correspondence

Section 3 of `Rieck_Spherical_and_Solid_Geometry.tex` (lines 136–184; line 205).

## Formalization notes

* Line 171: the `y`-coordinate of `C₁` is printed as `c sin(∠A + γ + θ)` instead of
  `b sin(∠A + γ + θ)` (counterexample `printed_sullivanC1_dist_ne`).
* Line 205: the inverse planar rigid motion includes an extra translation term
  `+ c csc γ sin θ` in its first coordinate
  (counterexample `printed_sullivanRigidMotionInv_not_mem_oabCircle0`).
-/

public section
noncomputable section

namespace Papers.arxiv_2212_14017

open scoped RealInnerProductSpace
open EuclideanGeometry

local notation "Euc3" => EuclideanSpace ℝ (Fin 3)
local notation "Sphere2" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-! ### 1. Coordinate Constructor, Frame Lines, and Side Lengths -/

/-- Construct a vector `(x, y, z)` in `EuclideanSpace ℝ (Fin 3)`. -/
@[expose] def mkEuc3 (x y z : ℝ) : Euc3 := WithLp.toLp 2 ![x, y, z]
theorem mkEuc3_def (x y z : ℝ) : mkEuc3 x y z = WithLp.toLp 2 ![x, y, z] := rfl
@[simp] theorem mkEuc3_zero (x y z : ℝ) : (mkEuc3 x y z) 0 = x := rfl
@[simp] theorem mkEuc3_one (x y z : ℝ) : (mkEuc3 x y z) 1 = y := rfl
@[simp] theorem mkEuc3_two (x y z : ℝ) : (mkEuc3 x y z) 2 = z := rfl

/-- Coordinate-wise extensionality for `EuclideanSpace ℝ (Fin 3)`. -/
theorem euc3_ext {p q : Euc3} (h0 : p 0 = q 0) (h1 : p 1 = q 1) (h2 : p 2 = q 2) : p = q := by
  ext i; fin_cases i <;> assumption

private lemma norm_sq_euc3 (p : Euc3) : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial]; ring

theorem dist_sq_euc3 (p q : Euc3) :
    dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 + (p 2 - q 2) ^ 2 := by
  rw [dist_eq_norm, norm_sq_euc3]; rfl

private lemma rot2d_sq (x y φ : ℝ) :
    (x * Real.cos φ + y * Real.sin φ) ^ 2 + (-x * Real.sin φ + y * Real.cos φ) ^ 2 =
      x ^ 2 + y ^ 2 := by
  linear_combination (x ^ 2 + y ^ 2) * Real.sin_sq_add_cos_sq φ

private lemma rot2d_inv_x (x y φ : ℝ) :
    (x * Real.cos φ + y * Real.sin φ) * Real.cos φ -
      (-x * Real.sin φ + y * Real.cos φ) * Real.sin φ = x := by
  linear_combination x * Real.sin_sq_add_cos_sq φ

private lemma rot2d_inv_y (x y φ : ℝ) :
    (x * Real.cos φ + y * Real.sin φ) * Real.sin φ +
      (-x * Real.sin φ + y * Real.cos φ) * Real.cos φ = y := by
  linear_combination y * Real.sin_sq_add_cos_sq φ

/-- Canonical angle `θ` with `(cos θ, sin θ) = (x, y)` on the unit circle. -/
def unitAngle (x y : ℝ) : ℝ :=
  if 0 < x then Real.arctan (y / x)
  else if x < 0 then Real.arctan (y / x) + Real.pi
  else if 0 ≤ y then Real.pi / 2 else -(Real.pi / 2)

theorem cos_sin_unitAngle {x y : ℝ} (h : x ^ 2 + y ^ 2 = 1) :
    Real.cos (unitAngle x y) = x ∧ Real.sin (unitAngle x y) = y := by
  unfold unitAngle
  split_ifs with hx_pos hx_neg hy_nonneg
  · have hx0 : x ≠ 0 := hx_pos.ne'
    have h1 : 1 + (y / x) ^ 2 = (1 / x) ^ 2 := by field_simp; linear_combination h
    rw [Real.cos_arctan, Real.sin_arctan, h1, Real.sqrt_sq (by positivity)]
    exact ⟨one_div_one_div x, by field_simp⟩
  · have hx0 : x ≠ 0 := hx_neg.ne
    have h1 : 1 + (y / x) ^ 2 = (-1 / x) ^ 2 := by field_simp; linear_combination h
    have hnonneg : 0 ≤ -1 / x := by
      rw [neg_div, neg_nonneg]; exact div_nonpos_of_nonneg_of_nonpos zero_le_one hx_neg.le
    rw [Real.cos_add_pi, Real.sin_add_pi, Real.cos_arctan, Real.sin_arctan, h1,
      Real.sqrt_sq hnonneg]
    exact ⟨by field_simp, by field_simp⟩
  · have hx0 : x = 0 := le_antisymm (not_lt.1 hx_pos) (not_lt.1 hx_neg)
    have hy1 : y = 1 := by nlinarith
    subst hx0; subst hy1; simp
  · have hx0 : x = 0 := le_antisymm (not_lt.1 hx_pos) (not_lt.1 hx_neg)
    have hy1 : y = -1 := by nlinarith
    subst hx0; subst hy1; simp

/-- The first coordinate frame line `ℓ₁` (the `x`-axis in `ℝ³`). -/
def sullivanLine1 : Submodule ℝ Euc3 := originLine (mkEuc3 1 0 0)
theorem sullivanLine1_def : sullivanLine1 = originLine (mkEuc3 1 0 0) := by
  unfold sullivanLine1; rfl

/-- The second coordinate frame line `ℓ₂` in the `xy`-plane at angle `γ`. -/
def sullivanLine2 (γ : ℝ) : Submodule ℝ Euc3 := originLine (mkEuc3 (Real.cos γ) (Real.sin γ) 0)
theorem sullivanLine2_def (γ : ℝ) :
    sullivanLine2 γ = originLine (mkEuc3 (Real.cos γ) (Real.sin γ) 0) := by
  unfold sullivanLine2; rfl

/-- Side length `b = a * sin ∠B / sin ∠A` in Sullivan's construction. -/
def sullivanSideB (a angA angB : ℝ) : ℝ := a * Real.sin angB / Real.sin angA
theorem sullivanSideB_def (a angA angB : ℝ) :
    sullivanSideB a angA angB = a * Real.sin angB / Real.sin angA := by unfold sullivanSideB; rfl

/-- Side length `c = a * sin ∠C / sin ∠A` in Sullivan's construction. -/
def sullivanSideC (a angA angC : ℝ) : ℝ := a * Real.sin angC / Real.sin angA
theorem sullivanSideC_def (a angA angC : ℝ) :
    sullivanSideC a angA angC = a * Real.sin angC / Real.sin angA := by unfold sullivanSideC; rfl

theorem sullivanSideB_pos {a angA angB angC : ℝ} (ha : 0 < a) (hA : 0 < angA) (hB : 0 < angB)
    (hC : 0 < angC) (hsum : angA + angB + angC = Real.pi) : 0 < sullivanSideB a angA angB := by
  rw [sullivanSideB_def]; have := Real.sin_pos_of_pos_of_lt_pi hA (by linarith)
  have := Real.sin_pos_of_pos_of_lt_pi hB (by linarith); positivity

theorem sullivanSideC_pos {a angA angB angC : ℝ} (ha : 0 < a) (hA : 0 < angA) (hB : 0 < angB)
    (hC : 0 < angC) (hsum : angA + angB + angC = Real.pi) : 0 < sullivanSideC a angA angC := by
  rw [sullivanSideC_def]; have := Real.sin_pos_of_pos_of_lt_pi hA (by linarith)
  have := Real.sin_pos_of_pos_of_lt_pi hC (by linarith); positivity

theorem sullivanSide_trig_identities {a angA angB angC : ℝ} (hA : 0 < angA) (hB : 0 < angB)
    (hC : 0 < angC) (hsum : angA + angB + angC = Real.pi) :
    let b := sullivanSideB a angA angB; let c := sullivanSideC a angA angC
    b * Real.sin angA = a * Real.sin angB ∧ c * Real.sin angA = a * Real.sin angC ∧
      a = b * Real.cos angC + c * Real.cos angB ∧
      b = a * Real.cos angC + c * Real.cos angA ∧
      c = a * Real.cos angB + b * Real.cos angA ∧
      a ^ 2 = b ^ 2 + c ^ 2 - 2 * b * c * Real.cos angA ∧
      b ^ 2 = c ^ 2 + a ^ 2 - 2 * c * a * Real.cos angB ∧
      c ^ 2 = a ^ 2 + b ^ 2 - 2 * a * b * Real.cos angC := by
  intro b c
  have hsA : Real.sin angA ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hA (by linarith)).ne'
  have hbA : b * Real.sin angA = a * Real.sin angB := by
    dsimp [b]; rw [sullivanSideB_def]; exact div_mul_cancel₀ _ hsA
  have hcA : c * Real.sin angA = a * Real.sin angC := by
    dsimp [c]; rw [sullivanSideC_def]; exact div_mul_cancel₀ _ hsA
  have hs1 : Real.sin angA = Real.sin angB * Real.cos angC + Real.cos angB * Real.sin angC := by
    rw [show angA = Real.pi - (angB + angC) by linarith, Real.sin_pi_sub, Real.sin_add]
  have hs2 : Real.sin angB = Real.sin angA * Real.cos angC + Real.cos angA * Real.sin angC := by
    rw [show angB = Real.pi - (angA + angC) by linarith, Real.sin_pi_sub, Real.sin_add]
  have hs3 : Real.sin angC = Real.sin angA * Real.cos angB + Real.cos angA * Real.sin angB := by
    rw [show angC = Real.pi - (angA + angB) by linarith, Real.sin_pi_sub, Real.sin_add]
  have ha_eq : a = b * Real.cos angC + c * Real.cos angB := mul_right_cancel₀ hsA <| by
    calc a * Real.sin angA = (a * Real.sin angB) * Real.cos angC +
          (a * Real.sin angC) * Real.cos angB := by rw [hs1]; ring
      _ = (b * Real.cos angC + c * Real.cos angB) * Real.sin angA := by rw [← hbA, ← hcA]; ring
  have hb_eq : b = a * Real.cos angC + c * Real.cos angA := mul_right_cancel₀ hsA <| by
    calc b * Real.sin angA = a * Real.cos angC * Real.sin angA +
          (a * Real.sin angC) * Real.cos angA := by rw [hbA, hs2]; ring
      _ = (a * Real.cos angC + c * Real.cos angA) * Real.sin angA := by rw [← hcA]; ring
  have hc_eq : c = a * Real.cos angB + b * Real.cos angA := mul_right_cancel₀ hsA <| by
    calc c * Real.sin angA = a * Real.cos angB * Real.sin angA +
          (a * Real.sin angB) * Real.cos angA := by rw [hcA, hs3]; ring
      _ = (a * Real.cos angB + b * Real.cos angA) * Real.sin angA := by rw [← hbA]; ring
  refine ⟨hbA, hcA, ha_eq, hb_eq, hc_eq, ?_, ?_, ?_⟩
  · linear_combination a * ha_eq - b * hb_eq - c * hc_eq
  · linear_combination -a * ha_eq + b * hb_eq - c * hc_eq
  · linear_combination -a * ha_eq - b * hb_eq + c * hc_eq

/-! ### 2. Points of Sullivan's Construction and Triangle Congruence -/

/-- Initial vertex `A₀ = O` of Sullivan's reference triangle. -/
def sullivanA0 : Euc3 := mkEuc3 0 0 0
theorem sullivanA0_def : sullivanA0 = mkEuc3 0 0 0 := by unfold sullivanA0; rfl

/-- Initial vertex `B₀ = (c cos γ, c sin γ, 0)` on `ℓ₂`. -/
def sullivanB0 (a angA angC γ : ℝ) : Euc3 :=
  let c := sullivanSideC a angA angC; mkEuc3 (c * Real.cos γ) (c * Real.sin γ) 0
theorem sullivanB0_def (a angA angC γ : ℝ) : sullivanB0 a angA angC γ =
    mkEuc3 (sullivanSideC a angA angC * Real.cos γ) (sullivanSideC a angA angC * Real.sin γ) 0 := by
  unfold sullivanB0; rfl

/-- Initial vertex `C₀ = (b cos(∠A + γ), b sin(∠A + γ), 0)` in the `xy`-plane. -/
def sullivanC0 (a angA angB γ : ℝ) : Euc3 :=
  let b := sullivanSideB a angA angB; mkEuc3 (b * Real.cos (angA + γ)) (b * Real.sin (angA + γ)) 0
theorem sullivanC0_def (a angA angB γ : ℝ) : sullivanC0 a angA angB γ =
    mkEuc3 (sullivanSideB a angA angB * Real.cos (angA + γ))
      (sullivanSideB a angA angB * Real.sin (angA + γ)) 0 := by unfold sullivanC0; rfl

/-- Rotated origin vertex `A₁ = O`. -/
def sullivanA1 : Euc3 := mkEuc3 0 0 0
theorem sullivanA1_def : sullivanA1 = mkEuc3 0 0 0 := by unfold sullivanA1; rfl

/-- Vertex `B₁(θ)` obtained by rotating `B₀` by `θ` around the origin. -/
def sullivanB1 (a angA angC γ θ : ℝ) : Euc3 :=
  let c := sullivanSideC a angA angC; mkEuc3 (c * Real.cos (γ + θ)) (c * Real.sin (γ + θ)) 0
theorem sullivanB1_def (a angA angC γ θ : ℝ) : sullivanB1 a angA angC γ θ =
    mkEuc3 (sullivanSideC a angA angC * Real.cos (γ + θ))
      (sullivanSideC a angA angC * Real.sin (γ + θ)) 0 := by unfold sullivanB1; rfl

/-- Vertex `C₁(θ)` obtained by rotating `C₀` by `θ` around the origin. -/
def sullivanC1 (a angA angB γ θ : ℝ) : Euc3 :=
  let b := sullivanSideB a angA angB
  mkEuc3 (b * Real.cos (angA + γ + θ)) (b * Real.sin (angA + γ + θ)) 0
theorem sullivanC1_def (a angA angB γ θ : ℝ) : sullivanC1 a angA angB γ θ =
    mkEuc3 (sullivanSideB a angA angB * Real.cos (angA + γ + θ))
      (sullivanSideB a angA angB * Real.sin (angA + γ + θ)) 0 := by unfold sullivanC1; rfl

/-- Moving vertex `A(θ)` on `ℓ₁` (`x`-axis). -/
def sullivanA (a angA angC γ θ : ℝ) : Euc3 :=
  mkEuc3 (sullivanSideC a angA angC / Real.sin γ * Real.sin θ) 0 0
theorem sullivanA_def (a angA angC γ θ : ℝ) : sullivanA a angA angC γ θ =
    mkEuc3 (sullivanSideC a angA angC / Real.sin γ * Real.sin θ) 0 0 := by unfold sullivanA; rfl
@[simp] theorem sullivanA_zero (a angA angC γ θ : ℝ) :
    (sullivanA a angA angC γ θ) 0 = sullivanSideC a angA angC / Real.sin γ * Real.sin θ := by
  simp [sullivanA_def]
@[simp] theorem sullivanA_one (a angA angC γ θ : ℝ) : (sullivanA a angA angC γ θ) 1 = 0 := by
  simp [sullivanA_def]
@[simp] theorem sullivanA_two (a angA angC γ θ : ℝ) : (sullivanA a angA angC γ θ) 2 = 0 := by
  simp [sullivanA_def]

/-- Moving vertex `B(θ)` on `ℓ₂`. -/
def sullivanB (a angA angC γ θ : ℝ) : Euc3 :=
  let c := sullivanSideC a angA angC
  mkEuc3 (c * Real.cos (γ + θ) + c / Real.sin γ * Real.sin θ) (c * Real.sin (γ + θ)) 0
theorem sullivanB_def (a angA angC γ θ : ℝ) : sullivanB a angA angC γ θ =
    mkEuc3 (sullivanSideC a angA angC * Real.cos (γ + θ) +
        sullivanSideC a angA angC / Real.sin γ * Real.sin θ)
      (sullivanSideC a angA angC * Real.sin (γ + θ)) 0 := by unfold sullivanB; rfl
@[simp] theorem sullivanB_zero (a angA angC γ θ : ℝ) :
    (sullivanB a angA angC γ θ) 0 = sullivanSideC a angA angC * Real.cos (γ + θ) +
      sullivanSideC a angA angC / Real.sin γ * Real.sin θ := by simp [sullivanB_def]
@[simp] theorem sullivanB_one (a angA angC γ θ : ℝ) :
    (sullivanB a angA angC γ θ) 1 = sullivanSideC a angA angC * Real.sin (γ + θ) := by
  simp [sullivanB_def]
@[simp] theorem sullivanB_two (a angA angC γ θ : ℝ) : (sullivanB a angA angC γ θ) 2 = 0 := by
  simp [sullivanB_def]

/-- Planar moving vertex `C'(θ)` in the `xy`-plane. -/
def sullivanC' (a angA angB angC γ θ : ℝ) : Euc3 :=
  let b := sullivanSideB a angA angB; let c := sullivanSideC a angA angC
  mkEuc3 (b * Real.cos (angA + γ + θ) + c / Real.sin γ * Real.sin θ)
    (b * Real.sin (angA + γ + θ)) 0
theorem sullivanC'_def (a angA angB angC γ θ : ℝ) : sullivanC' a angA angB angC γ θ =
    mkEuc3 (sullivanSideB a angA angB * Real.cos (angA + γ + θ) +
        sullivanSideC a angA angC / Real.sin γ * Real.sin θ)
      (sullivanSideB a angA angB * Real.sin (angA + γ + θ)) 0 := by unfold sullivanC'; rfl
@[simp] theorem sullivanC'_zero (a angA angB angC γ θ : ℝ) :
    (sullivanC' a angA angB angC γ θ) 0 = sullivanSideB a angA angB * Real.cos (angA + γ + θ) +
      sullivanSideC a angA angC / Real.sin γ * Real.sin θ := by simp [sullivanC'_def]
@[simp] theorem sullivanC'_one (a angA angB angC γ θ : ℝ) :
    (sullivanC' a angA angB angC γ θ) 1 =
      sullivanSideB a angA angB * Real.sin (angA + γ + θ) := by simp [sullivanC'_def]
@[simp] theorem sullivanC'_two (a angA angB angC γ θ : ℝ) :
    (sullivanC' a angA angB angC γ θ) 2 = 0 := by simp [sullivanC'_def]

/-- Reflected vertex `C''(θ)` across the line `AB`. -/
def sullivanC'' (a angA angB angC γ θ : ℝ) : Euc3 :=
  let b := sullivanSideB a angA angB; let c := sullivanSideC a angA angC
  mkEuc3 (b * Real.cos (-angA + γ + θ) + c / Real.sin γ * Real.sin θ)
    (b * Real.sin (-angA + γ + θ)) 0
theorem sullivanC''_def (a angA angB angC γ θ : ℝ) : sullivanC'' a angA angB angC γ θ =
    mkEuc3 (sullivanSideB a angA angB * Real.cos (-angA + γ + θ) +
        sullivanSideC a angA angC / Real.sin γ * Real.sin θ)
      (sullivanSideB a angA angB * Real.sin (-angA + γ + θ)) 0 := by unfold sullivanC''; rfl
@[simp] theorem sullivanC''_zero (a angA angB angC γ θ : ℝ) :
    (sullivanC'' a angA angB angC γ θ) 0 = sullivanSideB a angA angB * Real.cos (-angA + γ + θ) +
      sullivanSideC a angA angC / Real.sin γ * Real.sin θ := by simp [sullivanC''_def]
@[simp] theorem sullivanC''_one (a angA angB angC γ θ : ℝ) :
    (sullivanC'' a angA angB angC γ θ) 1 =
      sullivanSideB a angA angB * Real.sin (-angA + γ + θ) := by simp [sullivanC''_def]
@[simp] theorem sullivanC''_two (a angA angB angC γ θ : ℝ) :
    (sullivanC'' a angA angB angC γ θ) 2 = 0 := by simp [sullivanC''_def]

/-- Orthogonal projection `F(θ)` of `C'(θ)` onto the line `AB`. -/
def sullivanF (a angA angB angC γ θ : ℝ) : Euc3 :=
  let b := sullivanSideB a angA angB; let c := sullivanSideC a angA angC
  mkEuc3 (b * Real.cos angA * Real.cos (γ + θ) + c / Real.sin γ * Real.sin θ)
    (b * Real.cos angA * Real.sin (γ + θ)) 0
theorem sullivanF_def (a angA angB angC γ θ : ℝ) : sullivanF a angA angB angC γ θ =
    mkEuc3 (sullivanSideB a angA angB * Real.cos angA * Real.cos (γ + θ) +
        sullivanSideC a angA angC / Real.sin γ * Real.sin θ)
      (sullivanSideB a angA angB * Real.cos angA * Real.sin (γ + θ)) 0 := by unfold sullivanF; rfl
@[simp] theorem sullivanF_zero (a angA angB angC γ θ : ℝ) :
    (sullivanF a angA angB angC γ θ) 0 =
      sullivanSideB a angA angB * Real.cos angA * Real.cos (γ + θ) +
        sullivanSideC a angA angC / Real.sin γ * Real.sin θ := by simp [sullivanF_def]
@[simp] theorem sullivanF_one (a angA angB angC γ θ : ℝ) :
    (sullivanF a angA angB angC γ θ) 1 =
      sullivanSideB a angA angB * Real.cos angA * Real.sin (γ + θ) := by simp [sullivanF_def]
@[simp] theorem sullivanF_two (a angA angB angC γ θ : ℝ) :
    (sullivanF a angA angB angC γ θ) 2 = 0 := by simp [sullivanF_def]

/-- Rotated 3D vertex `Ĉ(θ, ψ)` obtained by rotating `C'(θ)` by `ψ` about `AB`. -/
def sullivanC_hat (a angA angB angC γ θ ψ : ℝ) : Euc3 :=
  let b := sullivanSideB a angA angB; let c := sullivanSideC a angA angC
  mkEuc3 (b * Real.cos angA * Real.cos (γ + θ) + c / Real.sin γ * Real.sin θ -
      b * Real.sin angA * Real.sin (γ + θ) * Real.cos ψ)
    (b * Real.cos angA * Real.sin (γ + θ) + b * Real.sin angA * Real.cos (γ + θ) * Real.cos ψ)
    (b * Real.sin angA * Real.sin ψ)
theorem sullivanC_hat_def (a angA angB angC γ θ ψ : ℝ) :
    sullivanC_hat a angA angB angC γ θ ψ =
      mkEuc3 (sullivanSideB a angA angB * Real.cos angA * Real.cos (γ + θ) +
          sullivanSideC a angA angC / Real.sin γ * Real.sin θ -
          sullivanSideB a angA angB * Real.sin angA * Real.sin (γ + θ) * Real.cos ψ)
        (sullivanSideB a angA angB * Real.cos angA * Real.sin (γ + θ) +
          sullivanSideB a angA angB * Real.sin angA * Real.cos (γ + θ) * Real.cos ψ)
        (sullivanSideB a angA angB * Real.sin angA * Real.sin ψ) := by unfold sullivanC_hat; rfl
@[simp] theorem sullivanC_hat_apply_zero (a angA angB angC γ θ ψ : ℝ) :
    (sullivanC_hat a angA angB angC γ θ ψ) 0 =
      sullivanSideB a angA angB * Real.cos angA * Real.cos (γ + θ) +
        sullivanSideC a angA angC / Real.sin γ * Real.sin θ -
        sullivanSideB a angA angB * Real.sin angA * Real.sin (γ + θ) * Real.cos ψ := by
  simp [sullivanC_hat_def]
@[simp] theorem sullivanC_hat_apply_one (a angA angB angC γ θ ψ : ℝ) :
    (sullivanC_hat a angA angB angC γ θ ψ) 1 =
      sullivanSideB a angA angB * Real.cos angA * Real.sin (γ + θ) +
        sullivanSideB a angA angB * Real.sin angA * Real.cos (γ + θ) * Real.cos ψ := by
  simp [sullivanC_hat_def]
@[simp] theorem sullivanC_hat_apply_two (a angA angB angC γ θ ψ : ℝ) :
    (sullivanC_hat a angA angB angC γ θ ψ) 2 =
      sullivanSideB a angA angB * Real.sin angA * Real.sin ψ := by simp [sullivanC_hat_def]

theorem sullivanA_mem_sullivanLine1 (a angA angC γ θ : ℝ) :
    sullivanA a angA angC γ θ ∈ sullivanLine1 := by
  rw [sullivanLine1_def, mem_originLine]
  refine ⟨sullivanSideC a angA angC / Real.sin γ * Real.sin θ, euc3_ext ?_ ?_ ?_⟩ <;> simp

theorem sullivanB_mem_sullivanLine2 {γ : ℝ} (hγ : Real.sin γ ≠ 0) (a angA angC θ : ℝ) :
    sullivanB a angA angC γ θ ∈ sullivanLine2 γ := by
  rw [sullivanLine2_def, mem_originLine]
  refine ⟨sullivanSideC a angA angC / Real.sin γ * Real.sin (γ + θ), euc3_ext ?_ ?_ ?_⟩
  · simp only [PiLp.smul_apply, smul_eq_mul, mkEuc3_zero, sullivanB_zero]
    have hs : Real.sin θ = Real.sin (γ + θ) * Real.cos γ - Real.cos (γ + θ) * Real.sin γ := by
      conv_lhs => rw [show θ = (γ + θ) - γ by ring]
      rw [Real.sin_sub]
    rw [hs]; field_simp [hγ]; ring
  · simp only [PiLp.smul_apply, smul_eq_mul, mkEuc3_one, sullivanB_one]; field_simp [hγ]
  · simp

@[simp] theorem sullivanC_hat_zero (a angA angB angC γ θ : ℝ) :
    sullivanC_hat a angA angB angC γ θ 0 = sullivanC' a angA angB angC γ θ := by
  refine euc3_ext ?_ ?_ (by simp)
  · simp only [sullivanC_hat_apply_zero, sullivanC'_zero, Real.cos_zero, mul_one]
    rw [show angA + γ + θ = (γ + θ) + angA by ring, Real.cos_add (γ + θ) angA]; ring
  · simp only [sullivanC_hat_apply_one, sullivanC'_one, Real.cos_zero, mul_one]
    rw [show angA + γ + θ = (γ + θ) + angA by ring, Real.sin_add (γ + θ) angA]; ring

@[simp] theorem sullivanC_hat_pi (a angA angB angC γ θ : ℝ) :
    sullivanC_hat a angA angB angC γ θ Real.pi = sullivanC'' a angA angB angC γ θ := by
  refine euc3_ext ?_ ?_ (by simp)
  · simp only [sullivanC_hat_apply_zero, sullivanC''_zero, Real.cos_pi, mul_neg_one,
      sub_neg_eq_add]
    rw [show -angA + γ + θ = (γ + θ) - angA by ring, Real.cos_sub (γ + θ) angA]; ring
  · simp only [sullivanC_hat_apply_one, sullivanC''_one, Real.cos_pi, mul_neg_one]
    rw [show -angA + γ + θ = (γ + θ) - angA by ring, Real.sin_sub (γ + θ) angA]; ring

theorem sullivanF_mem_segment (a angA angB angC γ θ : ℝ) :
    sullivanF a angA angB angC γ θ ∈
      segment ℝ (sullivanC' a angA angB angC γ θ) (sullivanC'' a angA angB angC γ θ) := by
  rw [segment_eq_image]
  refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, euc3_ext ?_ ?_ (by simp)⟩
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, sullivanC'_zero, sullivanC''_zero,
      sullivanF_zero]
    rw [show angA + γ + θ = (γ + θ) + angA by ring,
      show -angA + γ + θ = (γ + θ) - angA by ring, Real.cos_add, Real.cos_sub]; ring
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, sullivanC'_one, sullivanC''_one,
      sullivanF_one]
    rw [show angA + γ + θ = (γ + θ) + angA by ring,
      show -angA + γ + θ = (γ + θ) - angA by ring, Real.sin_add, Real.sin_sub]; ring

/-- `F(θ)` is the orthogonal projection of `C'(θ)` onto `AB(θ)` and the midpoint of
`C'(θ)C''(θ)`, so `C''(θ)` is the reflection of `C'(θ)` across the line `AB(θ)`. -/
theorem sullivanF_orth_projection_and_reflection (a angA angB angC γ θ : ℝ) :
    let A := sullivanA a angA angC γ θ
    let B := sullivanB a angA angC γ θ
    let C' := sullivanC' a angA angB angC γ θ
    let C'' := sullivanC'' a angA angB angC γ θ
    let F := sullivanF a angA angB angC γ θ
    midpoint ℝ C' C'' = F ∧
      ⟪C' - F, B - A⟫ = 0 ∧
      ⟪C'' - F, B - A⟫ = 0 ∧
      (sullivanSideC a angA angC ≠ 0 →
        ∃ t : ℝ, F = (1 - t) • A + t • B) := by
  intro A B C' C'' F
  have hmid : midpoint ℝ C' C'' = F := by
    rw [midpoint_eq_smul_add, invOf_eq_inv]
    refine euc3_ext ?_ ?_ (by simp [C', C'', F])
    · simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, C', C'', F,
        sullivanC'_zero, sullivanC''_zero, sullivanF_zero]
      rw [show angA + γ + θ = (γ + θ) + angA by ring,
        show -angA + γ + θ = (γ + θ) - angA by ring,
        Real.cos_add (γ + θ) angA, Real.cos_sub (γ + θ) angA]
      ring
    · simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, C', C'', F,
        sullivanC'_one, sullivanC''_one, sullivanF_one]
      rw [show angA + γ + θ = (γ + θ) + angA by ring,
        show -angA + γ + θ = (γ + θ) - angA by ring,
        Real.sin_add (γ + θ) angA, Real.sin_sub (γ + θ) angA]
      ring
  have horth1 : ⟪C' - F, B - A⟫ = 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp only [RCLike.inner_apply, conj_trivial, PiLp.sub_apply, C', F, B, A,
      sullivanC'_zero, sullivanC'_one, sullivanC'_two,
      sullivanF_zero, sullivanF_one, sullivanF_two,
      sullivanB_zero, sullivanB_one, sullivanB_two,
      sullivanA_zero, sullivanA_one, sullivanA_two]
    rw [show angA + γ + θ = (γ + θ) + angA by ring,
      Real.cos_add (γ + θ) angA, Real.sin_add (γ + θ) angA]
    ring
  have hneg : C'' - F = -(C' - F) := by
    have hadd : C' + C'' = F + F := by rw [← hmid, midpoint_add_self]
    calc C'' - F = (C' + C'') - C' - F := by abel
      _ = (F + F) - C' - F := by rw [hadd]
      _ = -(C' - F) := by abel
  have horth2 : ⟪C'' - F, B - A⟫ = 0 := by
    rw [hneg, inner_neg_left, horth1, neg_zero]
  refine ⟨hmid, horth1, horth2, fun hc ↦ ?_⟩
  refine ⟨sullivanSideB a angA angB * Real.cos angA / sullivanSideC a angA angC,
    euc3_ext ?_ ?_ (by simp [F, A, B])⟩
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, F, A, B,
      sullivanF_zero, sullivanA_zero, sullivanB_zero]
    have htc : sullivanSideB a angA angB * Real.cos angA / sullivanSideC a angA angC *
        sullivanSideC a angA angC = sullivanSideB a angA angB * Real.cos angA :=
      div_mul_cancel₀ _ hc
    linear_combination -Real.cos (γ + θ) * htc
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, F, A, B,
      sullivanF_one, sullivanA_one, sullivanB_one]
    have htc : sullivanSideB a angA angB * Real.cos angA / sullivanSideC a angA angC *
        sullivanSideC a angA angC = sullivanSideB a angA angB * Real.cos angA :=
      div_mul_cancel₀ _ hc
    linear_combination -Real.sin (γ + θ) * htc

theorem xyProj_sullivanC_hat_mem_segment (a angA angB angC γ θ ψ : ℝ) :
    mkEuc3 ((sullivanC_hat a angA angB angC γ θ ψ) 0)
      ((sullivanC_hat a angA angB angC γ θ ψ) 1) 0 ∈
      segment ℝ (sullivanC' a angA angB angC γ θ) (sullivanC'' a angA angB angC γ θ) := by
  rw [segment_eq_image]
  refine ⟨(1 - Real.cos ψ) / 2,
    ⟨by linarith [Real.cos_le_one ψ], by linarith [Real.neg_one_le_cos ψ]⟩,
    euc3_ext ?_ ?_ (by simp)⟩
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkEuc3_zero, sullivanC'_zero,
      sullivanC''_zero, sullivanC_hat_apply_zero]
    rw [show angA + γ + θ = (γ + θ) + angA by ring,
      show -angA + γ + θ = (γ + θ) - angA by ring, Real.cos_add, Real.cos_sub]; ring
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkEuc3_one, sullivanC'_one,
      sullivanC''_one, sullivanC_hat_apply_one]
    rw [show angA + γ + θ = (γ + θ) + angA by ring,
      show -angA + γ + θ = (γ + θ) - angA by ring, Real.sin_add, Real.sin_sub]; ring

theorem exists_psi_xyProj_sullivanC_hat_eq (a angA angB angC γ θ : ℝ) {P : Euc3}
    (hP : P ∈ segment ℝ (sullivanC' a angA angB angC γ θ) (sullivanC'' a angA angB angC γ θ)) :
    ∃ ψ : ℝ, mkEuc3 ((sullivanC_hat a angA angB angC γ θ ψ) 0)
      ((sullivanC_hat a angA angB angC γ θ ψ) 1) 0 = P := by
  rw [segment_eq_image] at hP
  obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hP
  have hcos : Real.cos (Real.arccos (1 - 2 * t)) = 1 - 2 * t :=
    Real.cos_arccos (by linarith) (by linarith)
  refine ⟨Real.arccos (1 - 2 * t), euc3_ext ?_ ?_ (by simp)⟩
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkEuc3_zero, sullivanC'_zero,
      sullivanC''_zero, sullivanC_hat_apply_zero, hcos]
    rw [show angA + γ + θ = (γ + θ) + angA by ring,
      show -angA + γ + θ = (γ + θ) - angA by ring,
      Real.cos_add (γ + θ) angA, Real.cos_sub (γ + θ) angA]; ring
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkEuc3_one, sullivanC'_one,
      sullivanC''_one, sullivanC_hat_apply_one, hcos]
    rw [show angA + γ + θ = (γ + θ) + angA by ring,
      show -angA + γ + θ = (γ + θ) - angA by ring,
      Real.sin_add (γ + θ) angA, Real.sin_sub (γ + θ) angA]; ring

private lemma triangle_angles_of_side_lengths {a angA angB angC : ℝ} {P Q R : Euc3}
    (ha : 0 < a) (hA : 0 < angA) (hB : 0 < angB) (hC : 0 < angC)
    (hsum : angA + angB + angC = Real.pi)
    (hQR : dist Q R = a) (hRP : dist R P = sullivanSideB a angA angB)
    (hPQ : dist P Q = sullivanSideC a angA angC) :
    P ≠ Q ∧ Q ≠ R ∧ R ≠ P ∧ ∠ R P Q = angA ∧ ∠ P Q R = angB ∧ ∠ Q R P = angC := by
  have hb := sullivanSideB_pos ha hA hB hC hsum
  have hc := sullivanSideC_pos ha hA hB hC hsum
  obtain ⟨_, _, _, _, _, hcosA, hcosB, hcosC⟩ := sullivanSide_trig_identities (a := a) hA hB hC hsum
  have hang : ∀ {X Y Z : Euc3} {s₁ s₂ s₃ θ : ℝ}, 0 < s₁ → 0 < s₂ → 0 < θ → θ < Real.pi →
      dist X Z = s₁ → dist Y Z = s₂ → dist X Y = s₃ →
      s₃ ^ 2 = s₁ ^ 2 + s₂ ^ 2 - 2 * s₁ * s₂ * Real.cos θ → ∠ X Z Y = θ := by
    intro X Y Z s₁ s₂ s₃ θ hs₁ hs₂ hθ0 hθpi hXZ hYZ hXY hlaw
    have hsub : X - Y = (X - Z) - (Y - Z) := by abel
    have hnorm : ‖X - Y‖ ^ 2 = ‖X - Z‖ ^ 2 + ‖Y - Z‖ ^ 2 - 2 * ⟪X - Z, Y - Z⟫ := by
      rw [hsub, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
        ← real_inner_self_eq_norm_sq]
      simp only [inner_sub_left, inner_sub_right]
      rw [real_inner_comm Y X, real_inner_comm Z X, real_inner_comm Z Y]; ring
    rw [← dist_eq_norm, ← dist_eq_norm, ← dist_eq_norm, hXY, hXZ, hYZ, hlaw] at hnorm
    have hinner : ⟪X - Z, Y - Z⟫ = s₁ * s₂ * Real.cos θ := by linarith
    have hcos_eq : Real.cos (∠ X Z Y) = Real.cos θ := by
      change Real.cos (InnerProductGeometry.angle (X - Z) (Y - Z)) = Real.cos θ
      rw [InnerProductGeometry.cos_angle, ← dist_eq_norm, ← dist_eq_norm, hXZ, hYZ, hinner]
      field_simp [hs₁.ne', hs₂.ne']
    exact Real.injOn_cos
      ⟨InnerProductGeometry.angle_nonneg _ _, InnerProductGeometry.angle_le_pi _ _⟩
      ⟨hθ0.le, hθpi.le⟩ hcos_eq
  refine ⟨fun h ↦ by subst h; simp at hPQ; linarith,
    fun h ↦ by subst h; simp at hQR; linarith,
    fun h ↦ by subst h; simp at hRP; linarith,
    hang hb hc hA (by linarith) hRP ((dist_comm Q P).trans hPQ) ((dist_comm R Q).trans hQR) hcosA,
    hang hc ha hB (by linarith) hPQ ((dist_comm R Q).trans hQR) ((dist_comm P R).trans hRP) hcosB,
    hang ha hb hC (by linarith) hQR ((dist_comm P R).trans hRP) ((dist_comm Q P).trans hPQ) hcosC⟩

/-- Congruence of `ΔABĈ(θ, ψ)` with `(a, b, c)` and interior angles `(∠A, ∠B, ∠C)`. -/
theorem sullivan_triangle_ABC_hat {a angA angB angC : ℝ} (γ θ ψ : ℝ)
    (ha : 0 < a) (hA : 0 < angA) (hB : 0 < angB) (hC : 0 < angC)
    (hsum : angA + angB + angC = Real.pi) :
    let A := sullivanA a angA angC γ θ; let B := sullivanB a angA angC γ θ
    let C := sullivanC_hat a angA angB angC γ θ ψ
    dist B C = a ∧ dist C A = sullivanSideB a angA angB ∧ dist A B = sullivanSideC a angA angC ∧
      A ≠ B ∧ B ≠ C ∧ C ≠ A ∧ ∠ C A B = angA ∧ ∠ A B C = angB ∧ ∠ B C A = angC := by
  intro A B C
  have hb := sullivanSideB_pos ha hA hB hC hsum
  have hc := sullivanSideC_pos ha hA hB hC hsum
  obtain ⟨_, _, _, _, _, hcosA, _, _⟩ := sullivanSide_trig_identities (a := a) hA hB hC hsum
  have hAB_sq : dist A B ^ 2 = sullivanSideC a angA angC ^ 2 := by
    rw [dist_sq_euc3]; simp only [A, B, sullivanA_zero, sullivanA_one, sullivanA_two,
      sullivanB_zero, sullivanB_one, sullivanB_two]
    set c := sullivanSideC a angA angC; linear_combination c ^ 2 * Real.sin_sq_add_cos_sq (γ + θ)
  have hCA_sq : dist C A ^ 2 = sullivanSideB a angA angB ^ 2 := by
    rw [dist_sq_euc3]; simp only [C, A, sullivanC_hat_apply_zero, sullivanC_hat_apply_one,
      sullivanC_hat_apply_two, sullivanA_zero, sullivanA_one, sullivanA_two]
    set b := sullivanSideB a angA angB
    linear_combination b ^ 2 * Real.cos angA ^ 2 * Real.sin_sq_add_cos_sq (γ + θ) +
      b ^ 2 * Real.sin angA ^ 2 * Real.cos ψ ^ 2 * Real.sin_sq_add_cos_sq (γ + θ) +
      b ^ 2 * Real.sin angA ^ 2 * Real.sin_sq_add_cos_sq ψ + b ^ 2 * Real.sin_sq_add_cos_sq angA
  have hBC_sq : dist B C ^ 2 = a ^ 2 := by
    rw [dist_sq_euc3]; simp only [B, C, sullivanB_zero, sullivanB_one, sullivanB_two,
      sullivanC_hat_apply_zero, sullivanC_hat_apply_one, sullivanC_hat_apply_two]
    set b := sullivanSideB a angA angB; set c := sullivanSideC a angA angC
    linear_combination -hcosA + (b * Real.cos angA - c) ^ 2 * Real.sin_sq_add_cos_sq (γ + θ) +
      b ^ 2 * Real.sin angA ^ 2 * Real.cos ψ ^ 2 * Real.sin_sq_add_cos_sq (γ + θ) +
      b ^ 2 * Real.sin angA ^ 2 * Real.sin_sq_add_cos_sq ψ + b ^ 2 * Real.sin_sq_add_cos_sq angA
  have hAB : dist A B = sullivanSideC a angA angC := by
    nlinarith [dist_nonneg (x := A) (y := B), hc]
  have hCA : dist C A = sullivanSideB a angA angB := by
    nlinarith [dist_nonneg (x := C) (y := A), hb]
  have hBC : dist B C = a := by nlinarith [dist_nonneg (x := B) (y := C), ha]
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := triangle_angles_of_side_lengths ha hA hB hC hsum hBC hCA hAB
  exact ⟨hBC, hCA, hAB, h1, h2, h3, h4, h5, h6⟩

theorem sullivan_triangle_ABC' {a angA angB angC : ℝ} (γ θ : ℝ)
    (ha : 0 < a) (hA : 0 < angA) (hB : 0 < angB) (hC : 0 < angC)
    (hsum : angA + angB + angC = Real.pi) :
    let A := sullivanA a angA angC γ θ; let B := sullivanB a angA angC γ θ
    let C := sullivanC' a angA angB angC γ θ
    dist B C = a ∧ dist C A = sullivanSideB a angA angB ∧ dist A B = sullivanSideC a angA angC ∧
      A ≠ B ∧ B ≠ C ∧ C ≠ A ∧ ∠ C A B = angA ∧ ∠ A B C = angB ∧ ∠ B C A = angC := by
  simpa [sullivanC_hat_zero] using sullivan_triangle_ABC_hat γ θ 0 ha hA hB hC hsum

theorem sullivan_triangle_ABC'' {a angA angB angC : ℝ} (γ θ : ℝ)
    (ha : 0 < a) (hA : 0 < angA) (hB : 0 < angB) (hC : 0 < angC)
    (hsum : angA + angB + angC = Real.pi) :
    let A := sullivanA a angA angC γ θ; let B := sullivanB a angA angC γ θ
    let C := sullivanC'' a angA angB angC γ θ
    dist B C = a ∧ dist C A = sullivanSideB a angA angB ∧ dist A B = sullivanSideC a angA angC ∧
      A ≠ B ∧ B ≠ C ∧ C ≠ A ∧ ∠ C A B = angA ∧ ∠ A B C = angB ∧ ∠ B C A = angC := by
  simpa [sullivanC_hat_pi] using sullivan_triangle_ABC_hat γ θ Real.pi ha hA hB hC hsum

theorem sullivan_triangle_A1B1C1 {a angA angB angC : ℝ} (γ θ : ℝ)
    (ha : 0 < a) (hA : 0 < angA) (hB : 0 < angB) (hC : 0 < angC)
    (hsum : angA + angB + angC = Real.pi) :
    let B₁ := sullivanB1 a angA angC γ θ; let C₁ := sullivanC1 a angA angB γ θ
    dist B₁ C₁ = a ∧ dist C₁ sullivanA1 = sullivanSideB a angA angB ∧
      dist sullivanA1 B₁ = sullivanSideC a angA angC ∧
      sullivanA1 ≠ B₁ ∧ B₁ ≠ C₁ ∧ C₁ ≠ sullivanA1 ∧
      ∠ C₁ sullivanA1 B₁ = angA ∧ ∠ sullivanA1 B₁ C₁ = angB ∧ ∠ B₁ C₁ sullivanA1 = angC := by
  obtain ⟨hBC, hCA, hAB, _⟩ := sullivan_triangle_ABC' γ θ ha hA hB hC hsum
  rw [dist_eq_norm] at hBC hCA hAB
  have hdBC : dist (sullivanB1 a angA angC γ θ) (sullivanC1 a angA angB γ θ) = a := by
    rw [dist_eq_norm]; refine (congrArg norm (euc3_ext ?_ ?_ ?_)).trans hBC <;>
      simp [sullivanB1_def, sullivanC1_def]
  have hdCA : dist (sullivanC1 a angA angB γ θ) sullivanA1 = sullivanSideB a angA angB := by
    rw [dist_eq_norm]; refine (congrArg norm (euc3_ext ?_ ?_ ?_)).trans hCA <;>
      simp [sullivanC1_def, sullivanA1_def]
  have hdAB : dist sullivanA1 (sullivanB1 a angA angC γ θ) = sullivanSideC a angA angC := by
    rw [dist_eq_norm]; refine (congrArg norm (euc3_ext ?_ ?_ ?_)).trans hAB <;>
      simp [sullivanB1_def, sullivanA1_def]
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ :=
    triangle_angles_of_side_lengths ha hA hB hC hsum hdBC hdCA hdAB
  exact ⟨hdBC, hdCA, hdAB, h1, h2, h3, h4, h5, h6⟩

theorem sullivan_triangle_A0B0C0 {a angA angB angC : ℝ} (γ : ℝ)
    (ha : 0 < a) (hA : 0 < angA) (hB : 0 < angB) (hC : 0 < angC)
    (hsum : angA + angB + angC = Real.pi) :
    let B₀ := sullivanB0 a angA angC γ; let C₀ := sullivanC0 a angA angB γ
    dist B₀ C₀ = a ∧ dist C₀ sullivanA0 = sullivanSideB a angA angB ∧
      dist sullivanA0 B₀ = sullivanSideC a angA angC ∧
      sullivanA0 ≠ B₀ ∧ B₀ ≠ C₀ ∧ C₀ ≠ sullivanA0 ∧
      ∠ C₀ sullivanA0 B₀ = angA ∧ ∠ sullivanA0 B₀ C₀ = angB ∧ ∠ B₀ C₀ sullivanA0 = angC := by
  simpa [sullivanA0_def, sullivanB0_def, sullivanC0_def, sullivanA1_def, sullivanB1_def,
    sullivanC1_def] using sullivan_triangle_A1B1C1 γ 0 ha hA hB hC hsum

/-- Exhaustive parameterization: every triangle `(P, Q, R)` with `P ∈ ℓ₁`, `Q ∈ ℓ₂`, and side
lengths `(a, b, c)` arises as `(A(θ), B(θ), Ĉ(θ, ψ))` for some `θ, ψ : ℝ`. -/
theorem sullivan_exhaustive_parameterization {a angA angB angC γ : ℝ} {P Q R : Euc3}
    (ha : 0 < a) (hA : 0 < angA) (hB : 0 < angB) (hC : 0 < angC)
    (hsum : angA + angB + angC = Real.pi) (hγ : Real.sin γ ≠ 0)
    (hP : P ∈ sullivanLine1) (hQ : Q ∈ sullivanLine2 γ)
    (hQR : dist Q R = a) (hRP : dist R P = sullivanSideB a angA angB)
    (hPQ : dist P Q = sullivanSideC a angA angC) :
    ∃ θ ψ : ℝ, sullivanA a angA angC γ θ = P ∧ sullivanB a angA angC γ θ = Q ∧
      sullivanC_hat a angA angB angC γ θ ψ = R := by
  have hb := sullivanSideB_pos ha hA hB hC hsum
  have hc := sullivanSideC_pos ha hA hB hC hsum
  obtain ⟨_, _, _, _, _, hcosA, _, _⟩ := sullivanSide_trig_identities (a := a) hA hB hC hsum
  set b := sullivanSideB a angA angB; set c := sullivanSideC a angA angC
  obtain ⟨xP, rfl⟩ := mem_originLine.1 (sullivanLine1_def ▸ hP)
  obtain ⟨rQ, rfl⟩ := mem_originLine.1 (sullivanLine2_def γ ▸ hQ)
  have hPQ_sq : ((rQ * Real.cos γ - xP) / c) ^ 2 + (rQ * Real.sin γ / c) ^ 2 = 1 := by
    have hd : dist (xP • mkEuc3 1 0 0) (rQ • mkEuc3 (Real.cos γ) (Real.sin γ) 0) ^ 2 = c ^ 2 := by
      rw [hPQ]
    rw [dist_sq_euc3] at hd; simp only [PiLp.smul_apply, smul_eq_mul, mkEuc3_zero, mkEuc3_one,
      mkEuc3_two, mul_one, mul_zero, zero_sub] at hd
    field_simp [hc.ne']; linear_combination hd
  obtain ⟨hcosφ, hsinφ⟩ := cos_sin_unitAngle hPQ_sq
  set φ := unitAngle ((rQ * Real.cos γ - xP) / c) (rQ * Real.sin γ / c); set θ := φ - γ
  have hφ : γ + θ = φ := by dsimp [θ]; ring
  have hrQ : rQ = c / Real.sin γ * Real.sin (γ + θ) := by
    rw [hφ, hsinφ]; field_simp [hγ, hc.ne']
  have hcos_diff : rQ * Real.cos γ - xP = c * Real.cos (γ + θ) := by
    rw [hφ, hcosφ]; field_simp [hc.ne']
  have hxP : xP = c / Real.sin γ * Real.sin θ := by
    have hs : Real.sin θ = Real.sin (γ + θ) * Real.cos γ - Real.cos (γ + θ) * Real.sin γ := by
      conv_lhs => rw [show θ = (γ + θ) - γ by ring]
      rw [Real.sin_sub]
    have hrQ' : rQ * Real.sin γ = c * Real.sin (γ + θ) := by
      rw [hrQ]; field_simp [hγ]
    have hx : xP * Real.sin γ = c * Real.sin θ := by
      rw [hs]; linear_combination -Real.sin γ * hcos_diff + Real.cos γ * hrQ'
    calc xP = (xP * Real.sin γ) / Real.sin γ := (mul_div_cancel_right₀ _ hγ).symm
      _ = c / Real.sin γ * Real.sin θ := by rw [hx]; ring
  have hA_eq : sullivanA a angA angC γ θ = xP • mkEuc3 1 0 0 := by
    refine euc3_ext ?_ (by simp) (by simp)
    simp only [sullivanA_zero, PiLp.smul_apply, smul_eq_mul, mkEuc3_zero, mul_one]; exact hxP.symm
  have hB_eq : sullivanB a angA angC γ θ = rQ • mkEuc3 (Real.cos γ) (Real.sin γ) 0 := by
    refine euc3_ext ?_ ?_ (by simp)
    · simp only [sullivanB_zero, PiLp.smul_apply, smul_eq_mul, mkEuc3_zero]
      change c * Real.cos (γ + θ) + c / Real.sin γ * Real.sin θ = rQ * Real.cos γ
      rw [← hxP]; linarith [hcos_diff]
    · simp only [sullivanB_one, PiLp.smul_apply, smul_eq_mul, mkEuc3_one, hrQ]
      change c * Real.sin (γ + θ) = c / Real.sin γ * Real.sin (γ + θ) * Real.sin γ
      rw [mul_right_comm, div_mul_cancel₀ _ hγ]
  set A := sullivanA a angA angC γ θ; set B := sullivanB a angA angC γ θ
  set α₁ := (R 0 - A 0) * Real.cos (γ + θ) + (R 1 - A 1) * Real.sin (γ + θ)
  set α₂ := -(R 0 - A 0) * Real.sin (γ + θ) + (R 1 - A 1) * Real.cos (γ + θ)
  have hdRA : (R 0 - A 0) ^ 2 + (R 1 - A 1) ^ 2 + (R 2 - A 2) ^ 2 = b ^ 2 := by
    rw [← dist_sq_euc3, hA_eq, hRP]
  have hdRB : (R 0 - B 0) ^ 2 + (R 1 - B 1) ^ 2 + (R 2 - B 2) ^ 2 = a ^ 2 := by
    rw [← dist_sq_euc3, hB_eq, dist_comm, hQR]
  have hA1 : A 1 = 0 := by simp [A]
  have hA2 : A 2 = 0 := by simp [A]
  have hB0 : B 0 = A 0 + c * Real.cos (γ + θ) := by
    simp only [A, B, sullivanA_zero, sullivanB_zero]; dsimp [c]; ring
  have hB1 : B 1 = c * Real.sin (γ + θ) := rfl
  have hB2 : B 2 = 0 := by simp [B]
  have hα₁ : α₁ = b * Real.cos angA := by
    have hdiff : (R 0 - A 0) ^ 2 + (R 1 - A 1) ^ 2 + (R 2 - A 2) ^ 2 -
        ((R 0 - B 0) ^ 2 + (R 1 - B 1) ^ 2 + (R 2 - B 2) ^ 2) = b ^ 2 - a ^ 2 := by
      linear_combination hdRA - hdRB
    rw [hA1, hA2, hB0, hB1, hB2] at hdiff
    have hlin : 2 * c * α₁ - c ^ 2 = b ^ 2 - a ^ 2 := by
      dsimp [α₁]; rw [hA1]; linear_combination hdiff + c ^ 2 * Real.sin_sq_add_cos_sq (γ + θ)
    exact mul_left_cancel₀ (mul_ne_zero two_ne_zero hc.ne') (by linear_combination hlin - hcosA)
  have hα₂₃ : α₂ ^ 2 + R 2 ^ 2 = (b * Real.sin angA) ^ 2 := by
    have hsum_sq : α₁ ^ 2 + α₂ ^ 2 = (R 0 - A 0) ^ 2 + (R 1 - A 1) ^ 2 :=
      rot2d_sq (R 0 - A 0) (R 1 - A 1) (γ + θ)
    rw [hα₁] at hsum_sq; rw [hA2, sub_zero] at hdRA
    linear_combination hdRA + hsum_sq - b ^ 2 * Real.sin_sq_add_cos_sq angA
  have hsA : 0 < b * Real.sin angA := mul_pos hb (Real.sin_pos_of_pos_of_lt_pi hA (by linarith))
  have hunit : (α₂ / (b * Real.sin angA)) ^ 2 + (R 2 / (b * Real.sin angA)) ^ 2 = 1 := by
    rw [div_pow, div_pow, ← add_div, div_eq_iff (sq_pos_of_pos hsA).ne', one_mul]; exact hα₂₃
  obtain ⟨hcosψ, hsinψ⟩ := cos_sin_unitAngle hunit
  set ψ := unitAngle (α₂ / (b * Real.sin angA)) (R 2 / (b * Real.sin angA))
  have hα₂_eq : b * Real.sin angA * Real.cos ψ = α₂ := by
    rw [hcosψ]; exact mul_div_cancel₀ _ hsA.ne'
  refine ⟨θ, ψ, hA_eq, hB_eq, euc3_ext ?_ ?_ ?_⟩
  · simp only [sullivanC_hat_apply_zero]
    change b * Real.cos angA * Real.cos (γ + θ) + c / Real.sin γ * Real.sin θ -
      b * Real.sin angA * Real.sin (γ + θ) * Real.cos ψ = R 0
    rw [show b * Real.sin angA * Real.sin (γ + θ) * Real.cos ψ =
      (b * Real.sin angA * Real.cos ψ) * Real.sin (γ + θ) by ring, hα₂_eq, ← hα₁]
    have hA0 : A 0 = c / Real.sin γ * Real.sin θ := rfl
    linarith [rot2d_inv_x (R 0 - A 0) (R 1 - A 1) (γ + θ), hA0]
  · simp only [sullivanC_hat_apply_one]
    change b * Real.cos angA * Real.sin (γ + θ) +
      b * Real.sin angA * Real.cos (γ + θ) * Real.cos ψ = R 1
    rw [show b * Real.sin angA * Real.cos (γ + θ) * Real.cos ψ =
      (b * Real.sin angA * Real.cos ψ) * Real.cos (γ + θ) by ring, hα₂_eq, ← hα₁]
    linarith [rot2d_inv_y (R 0 - A 0) (R 1 - A 1) (γ + θ), hA1]
  · simp only [sullivanC_hat_apply_two, hsinψ]; exact mul_div_cancel₀ _ hsA.ne'

/-! ### 3. Circle `OAB`, Planar Rigid Motion `T_θ`, and Inscribed Angle Theorem -/

/-- Circle `OAB` in the `xy`-plane: `x² + y² = c csc γ (sin θ x + cos θ y)` and `z = 0`. -/
def oabCircle (a angA angC γ θ : ℝ) : Set Euc3 :=
  {p | p 2 = 0 ∧ p 0 ^ 2 + p 1 ^ 2 =
    sullivanSideC a angA angC / Real.sin γ * (Real.sin θ * p 0 + Real.cos θ * p 1)}
theorem oabCircle_def (a angA angC γ θ : ℝ) : oabCircle a angA angC γ θ =
    {p : Euc3 | p 2 = 0 ∧ p 0 ^ 2 + p 1 ^ 2 =
      sullivanSideC a angA angC / Real.sin γ * (Real.sin θ * p 0 + Real.cos θ * p 1)} := by
  unfold oabCircle; rfl
@[simp] theorem mem_oabCircle {a angA angC γ θ : ℝ} {p : Euc3} :
    p ∈ oabCircle a angA angC γ θ ↔ p 2 = 0 ∧ p 0 ^ 2 + p 1 ^ 2 =
      sullivanSideC a angA angC / Real.sin γ * (Real.sin θ * p 0 + Real.cos θ * p 1) := by
  rw [oabCircle_def]; rfl

/-- Closed disk bounded by `oabCircle` in the `xy`-plane. -/
def oabClosedDisk (a angA angC γ θ : ℝ) : Set Euc3 :=
  {p | p 2 = 0 ∧ p 0 ^ 2 + p 1 ^ 2 ≤
    sullivanSideC a angA angC / Real.sin γ * (Real.sin θ * p 0 + Real.cos θ * p 1)}
theorem oabClosedDisk_def (a angA angC γ θ : ℝ) : oabClosedDisk a angA angC γ θ =
    {p : Euc3 | p 2 = 0 ∧ p 0 ^ 2 + p 1 ^ 2 ≤
      sullivanSideC a angA angC / Real.sin γ * (Real.sin θ * p 0 + Real.cos θ * p 1)} := by
  unfold oabClosedDisk; rfl
@[simp] theorem mem_oabClosedDisk {a angA angC γ θ : ℝ} {p : Euc3} :
    p ∈ oabClosedDisk a angA angC γ θ ↔ p 2 = 0 ∧ p 0 ^ 2 + p 1 ^ 2 ≤
      sullivanSideC a angA angC / Real.sin γ * (Real.sin θ * p 0 + Real.cos θ * p 1) := by
  rw [oabClosedDisk_def]; rfl

theorem zero_mem_oabCircle (a angA angC γ θ : ℝ) : (0 : Euc3) ∈ oabCircle a angA angC γ θ := by
  simp

theorem sullivanA_mem_oabCircle (a angA angC γ θ : ℝ) :
    sullivanA a angA angC γ θ ∈ oabCircle a angA angC γ θ := by simp; ring

/-- Planar rigid motion `T_θ` carrying the `θ = 0` configuration to parameter `θ`. -/
def sullivanRigidMotion (a angA angC γ θ : ℝ) (p : Euc3) : Euc3 :=
  let s := sullivanSideC a angA angC / Real.sin γ * Real.sin θ
  mkEuc3 (p 0 * Real.cos θ - p 1 * Real.sin θ + s) (p 0 * Real.sin θ + p 1 * Real.cos θ) (p 2)
theorem sullivanRigidMotion_def (a angA angC γ θ : ℝ) (p : Euc3) :
    sullivanRigidMotion a angA angC γ θ p =
      mkEuc3 (p 0 * Real.cos θ - p 1 * Real.sin θ +
          sullivanSideC a angA angC / Real.sin γ * Real.sin θ)
        (p 0 * Real.sin θ + p 1 * Real.cos θ) (p 2) := by unfold sullivanRigidMotion; rfl
@[simp] theorem sullivanRigidMotion_zero (a angA angC γ θ : ℝ) (p : Euc3) :
    (sullivanRigidMotion a angA angC γ θ p) 0 = p 0 * Real.cos θ - p 1 * Real.sin θ +
      sullivanSideC a angA angC / Real.sin γ * Real.sin θ := by simp [sullivanRigidMotion_def]
@[simp] theorem sullivanRigidMotion_one (a angA angC γ θ : ℝ) (p : Euc3) :
    (sullivanRigidMotion a angA angC γ θ p) 1 = p 0 * Real.sin θ + p 1 * Real.cos θ := by
  simp [sullivanRigidMotion_def]
@[simp] theorem sullivanRigidMotion_two (a angA angC γ θ : ℝ) (p : Euc3) :
    (sullivanRigidMotion a angA angC γ θ p) 2 = p 2 := by simp [sullivanRigidMotion_def]

/-- Inverse planar rigid motion `T_θ⁻¹`. -/
def sullivanRigidMotionInv (a angA angC γ θ : ℝ) (p : Euc3) : Euc3 :=
  let s := sullivanSideC a angA angC / Real.sin γ * Real.sin θ
  mkEuc3 ((p 0 - s) * Real.cos θ + p 1 * Real.sin θ)
    (-(p 0 - s) * Real.sin θ + p 1 * Real.cos θ) (p 2)
theorem sullivanRigidMotionInv_def (a angA angC γ θ : ℝ) (p : Euc3) :
    sullivanRigidMotionInv a angA angC γ θ p =
      mkEuc3 ((p 0 - sullivanSideC a angA angC / Real.sin γ * Real.sin θ) * Real.cos θ +
          p 1 * Real.sin θ)
        (-(p 0 - sullivanSideC a angA angC / Real.sin γ * Real.sin θ) * Real.sin θ +
          p 1 * Real.cos θ) (p 2) := by unfold sullivanRigidMotionInv; rfl
@[simp] theorem sullivanRigidMotionInv_zero (a angA angC γ θ : ℝ) (p : Euc3) :
    (sullivanRigidMotionInv a angA angC γ θ p) 0 =
      (p 0 - sullivanSideC a angA angC / Real.sin γ * Real.sin θ) * Real.cos θ +
        p 1 * Real.sin θ := by simp [sullivanRigidMotionInv_def]
@[simp] theorem sullivanRigidMotionInv_one (a angA angC γ θ : ℝ) (p : Euc3) :
    (sullivanRigidMotionInv a angA angC γ θ p) 1 =
      -(p 0 - sullivanSideC a angA angC / Real.sin γ * Real.sin θ) * Real.sin θ +
        p 1 * Real.cos θ := by simp [sullivanRigidMotionInv_def]
@[simp] theorem sullivanRigidMotionInv_two (a angA angC γ θ : ℝ) (p : Euc3) :
    (sullivanRigidMotionInv a angA angC γ θ p) 2 = p 2 := by simp [sullivanRigidMotionInv_def]

@[simp] theorem sullivanRigidMotionInv_apply_sullivanRigidMotion
    (a angA angC γ θ : ℝ) (p : Euc3) :
    sullivanRigidMotionInv a angA angC γ θ (sullivanRigidMotion a angA angC γ θ p) = p := by
  refine euc3_ext ?_ ?_ (by simp)
  · simp only [sullivanRigidMotionInv_zero, sullivanRigidMotion_zero, sullivanRigidMotion_one]
    linear_combination p 0 * Real.sin_sq_add_cos_sq θ
  · simp only [sullivanRigidMotionInv_one, sullivanRigidMotion_zero, sullivanRigidMotion_one]
    linear_combination p 1 * Real.sin_sq_add_cos_sq θ

@[simp] theorem sullivanRigidMotion_apply_sullivanRigidMotionInv
    (a angA angC γ θ : ℝ) (p : Euc3) :
    sullivanRigidMotion a angA angC γ θ (sullivanRigidMotionInv a angA angC γ θ p) = p := by
  refine euc3_ext ?_ ?_ (by simp)
  · simp only [sullivanRigidMotion_zero, sullivanRigidMotionInv_zero, sullivanRigidMotionInv_one]
    linear_combination (p 0 - sullivanSideC a angA angC / Real.sin γ * Real.sin θ) *
      Real.sin_sq_add_cos_sq θ
  · simp only [sullivanRigidMotion_one, sullivanRigidMotionInv_zero, sullivanRigidMotionInv_one]
    linear_combination p 1 * Real.sin_sq_add_cos_sq θ

theorem isometry_sullivanRigidMotion (a angA angC γ θ : ℝ) :
    Isometry (sullivanRigidMotion a angA angC γ θ) := by
  refine Isometry.of_dist_eq fun p q ↦ ?_
  have hsq : dist (sullivanRigidMotion a angA angC γ θ p)
      (sullivanRigidMotion a angA angC γ θ q) ^ 2 = dist p q ^ 2 := by
    rw [dist_sq_euc3, dist_sq_euc3]; simp only [sullivanRigidMotion_zero, sullivanRigidMotion_one,
      sullivanRigidMotion_two]
    linear_combination ((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2) * Real.sin_sq_add_cos_sq θ
  nlinarith [dist_nonneg (x := sullivanRigidMotion a angA angC γ θ p)
    (y := sullivanRigidMotion a angA angC γ θ q), dist_nonneg (x := p) (y := q)]

theorem sullivanRigidMotion_affine (a angA angC γ θ t : ℝ) (p q : Euc3) :
    sullivanRigidMotion a angA angC γ θ ((1 - t) • p + t • q) =
      (1 - t) • sullivanRigidMotion a angA angC γ θ p +
        t • sullivanRigidMotion a angA angC γ θ q := by
  refine euc3_ext ?_ ?_ (by simp) <;> simp <;> ring

theorem sullivanRigidMotion_points (a angA angB angC γ θ : ℝ) :
    sullivanRigidMotion a angA angC γ θ sullivanA0 = sullivanA a angA angC γ θ ∧
      sullivanRigidMotion a angA angC γ θ (sullivanB0 a angA angC γ) =
        sullivanB a angA angC γ θ ∧
      sullivanRigidMotion a angA angC γ θ (sullivanC' a angA angB angC γ 0) =
        sullivanC' a angA angB angC γ θ ∧
      sullivanRigidMotion a angA angC γ θ (sullivanC'' a angA angB angC γ 0) =
        sullivanC'' a angA angB angC γ θ ∧
      sullivanRigidMotion a angA angC γ θ (sullivanF a angA angB angC γ 0) =
        sullivanF a angA angB angC γ θ := by
  refine ⟨euc3_ext (by simp [sullivanA0_def]) (by simp [sullivanA0_def]) (by simp [sullivanA0_def]),
    euc3_ext (by simp [sullivanB0_def, Real.cos_add]; ring)
      (by simp [sullivanB0_def, Real.sin_add]; ring) (by simp [sullivanB0_def]),
    euc3_ext ?_ ?_ (by simp), euc3_ext ?_ ?_ (by simp),
    euc3_ext (by simp [Real.cos_add]; ring) (by simp [Real.sin_add]; ring) (by simp)⟩
  · simp only [sullivanRigidMotion_zero, sullivanC'_zero, sullivanC'_one, Real.sin_zero,
      mul_zero, add_zero]
    rw [show angA + γ + θ = (angA + γ) + θ by ring, Real.cos_add (angA + γ) θ]; ring
  · simp only [sullivanRigidMotion_one, sullivanC'_zero, sullivanC'_one, Real.sin_zero,
      mul_zero, add_zero]
    rw [show angA + γ + θ = (angA + γ) + θ by ring, Real.sin_add (angA + γ) θ]; ring
  · simp only [sullivanRigidMotion_zero, sullivanC''_zero, sullivanC''_one, Real.sin_zero,
      mul_zero, add_zero]
    rw [show -angA + γ + θ = (-angA + γ) + θ by ring, Real.cos_add (-angA + γ) θ]; ring
  · simp only [sullivanRigidMotion_one, sullivanC''_zero, sullivanC''_one, Real.sin_zero,
      mul_zero, add_zero]
    rw [show -angA + γ + θ = (-angA + γ) + θ by ring, Real.sin_add (-angA + γ) θ]; ring

private lemma sullivanRigidMotion_quad_eq (a angA angC γ θ : ℝ) (p : Euc3) :
    let q := sullivanRigidMotion a angA angC γ θ p
    let s₀ := sullivanSideC a angA angC / Real.sin γ
    q 0 ^ 2 + q 1 ^ 2 - s₀ * (Real.sin θ * q 0 + Real.cos θ * q 1) =
      p 0 ^ 2 + p 1 ^ 2 - s₀ * p 1 := by
  intro q s₀; simp only [q, sullivanRigidMotion_zero, sullivanRigidMotion_one]
  linear_combination (p 0 ^ 2 + p 1 ^ 2 - s₀ * p 1) * Real.sin_sq_add_cos_sq θ

theorem sullivanRigidMotion_mem_oabCircle_iff (a angA angC γ θ : ℝ) (p : Euc3) :
    sullivanRigidMotion a angA angC γ θ p ∈ oabCircle a angA angC γ θ ↔
      p ∈ oabCircle a angA angC γ 0 := by
  have hq := sullivanRigidMotion_quad_eq a angA angC γ θ p
  simp only [mem_oabCircle, sullivanRigidMotion_two, Real.sin_zero, Real.cos_zero,
    zero_mul, one_mul, zero_add] at hq ⊢
  constructor <;> rintro ⟨hz, he⟩ <;> refine ⟨hz, ?_⟩ <;> linarith

theorem sullivanB_mem_oabCircle {γ : ℝ} (hγ : Real.sin γ ≠ 0) (a angA angC θ : ℝ) :
    sullivanB a angA angC γ θ ∈ oabCircle a angA angC γ θ := by
  obtain ⟨_, hTB0, _, _, _⟩ := sullivanRigidMotion_points a angA angA angC γ θ
  rw [← hTB0, sullivanRigidMotion_mem_oabCircle_iff]
  simp only [mem_oabCircle, sullivanB0_def, mkEuc3_zero, mkEuc3_one, mkEuc3_two,
    Real.sin_zero, Real.cos_zero, zero_mul, one_mul, zero_add, true_and]
  set c := sullivanSideC a angA angC
  field_simp [hγ]; linear_combination c ^ 2 * Real.sin_sq_add_cos_sq γ

theorem sullivanRigidMotion_mem_oabClosedDisk_iff (a angA angC γ θ : ℝ) (p : Euc3) :
    sullivanRigidMotion a angA angC γ θ p ∈ oabClosedDisk a angA angC γ θ ↔
      p ∈ oabClosedDisk a angA angC γ 0 := by
  have hq := sullivanRigidMotion_quad_eq a angA angC γ θ p
  simp only [mem_oabClosedDisk, sullivanRigidMotion_two, Real.sin_zero, Real.cos_zero,
    zero_mul, one_mul, zero_add] at hq ⊢
  constructor <;> rintro ⟨hz, he⟩ <;> refine ⟨hz, ?_⟩ <;> linarith

theorem sullivanRigidMotionInv_zero_mem_oabCircle0 (a angA angC γ θ : ℝ) :
    sullivanRigidMotionInv a angA angC γ θ 0 ∈ oabCircle a angA angC γ 0 := by
  rw [← sullivanRigidMotion_mem_oabCircle_iff, sullivanRigidMotion_apply_sullivanRigidMotionInv]
  exact zero_mem_oabCircle a angA angC γ θ

theorem exists_theta_sullivanRigidMotionInv_zero_eq {a angA angC γ : ℝ} {G : Euc3}
    (hs₀ : 0 < sullivanSideC a angA angC / Real.sin γ) (hG : G ∈ oabCircle a angA angC γ 0) :
    ∃ θ : ℝ, sullivanRigidMotionInv a angA angC γ θ 0 = G := by
  simp only [mem_oabCircle, Real.sin_zero, Real.cos_zero, zero_mul, one_mul, zero_add] at hG
  obtain ⟨hG2, hG01⟩ := hG
  set s₀ := sullivanSideC a angA angC / Real.sin γ
  by_cases hy0 : G 1 = 0
  · have hx0 : G 0 = 0 := by rw [hy0] at hG01; nlinarith
    refine ⟨0, euc3_ext ?_ ?_ (by simp [hG2])⟩ <;> simp [hx0, hy0]
  · have hy_pos : 0 < G 1 := by
      have : 0 ≤ s₀ * G 1 := by nlinarith [sq_nonneg (G 0), sq_nonneg (G 1)]
      exact lt_of_le_of_ne ((mul_nonneg_iff_of_pos_left hs₀).1 this) (Ne.symm hy0)
    have hr2_pos : 0 < G 0 ^ 2 + G 1 ^ 2 := by positivity
    set r := Real.sqrt (G 0 ^ 2 + G 1 ^ 2)
    have hr_pos : 0 < r := Real.sqrt_pos.2 hr2_pos
    have hunit : (-G 0 / r) ^ 2 + (G 1 / r) ^ 2 = 1 := by
      field_simp [hr_pos.ne']; rw [Real.sq_sqrt hr2_pos.le]
    obtain ⟨hcosθ, hsinθ⟩ := cos_sin_unitAngle hunit
    set θ := unitAngle (-G 0 / r) (G 1 / r)
    have hsθ : sullivanSideC a angA angC / Real.sin γ * Real.sin θ = r := by
      rw [hsinθ]; change s₀ * (G 1 / r) = r; field_simp [hr_pos.ne']
      linarith [Real.sq_sqrt hr2_pos.le]
    refine ⟨θ, euc3_ext ?_ ?_ (by simp [hG2])⟩
    · simp only [sullivanRigidMotionInv_zero, PiLp.zero_apply, zero_sub, neg_mul, hcosθ, hsθ]
      field_simp [hr_pos.ne']; ring
    · simp only [sullivanRigidMotionInv_one, PiLp.zero_apply, zero_sub, neg_neg, hsθ]
      rw [hsinθ, mul_div_cancel₀ _ hr_pos.ne']; ring

private lemma angle_eq_of_isometry {f : Euc3 → Euc3} (hf : Isometry f) (X Y Z : Euc3) :
    ∠ (f X) (f Y) (f Z) = ∠ X Y Z := by
  change InnerProductGeometry.angle (f X - f Y) (f Z - f Y) =
    InnerProductGeometry.angle (X - Y) (Z - Y)
  have h1 : ‖f X - f Y‖ = ‖X - Y‖ := by rw [← dist_eq_norm, ← dist_eq_norm, hf.dist_eq]
  have h2 : ‖f Z - f Y‖ = ‖Z - Y‖ := by rw [← dist_eq_norm, ← dist_eq_norm, hf.dist_eq]
  have h3 : ‖f X - f Z‖ = ‖X - Z‖ := by rw [← dist_eq_norm, ← dist_eq_norm, hf.dist_eq]
  have hi : ⟪f X - f Y, f Z - f Y⟫ = ⟪X - Y, Z - Y⟫ := by
    have hlaw : ∀ a b : Euc3, 2 * ⟪a, b⟫ = ‖a‖ ^ 2 + ‖b‖ ^ 2 - ‖a - b‖ ^ 2 := fun a b ↦ by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
        ← real_inner_self_eq_norm_sq]
      simp only [inner_sub_left, inner_sub_right, real_inner_comm b a]; ring
    have hfsub : (f X - f Y) - (f Z - f Y) = f X - f Z := by abel
    have hsub : (X - Y) - (Z - Y) = X - Z := by abel
    have e1 := hlaw (f X - f Y) (f Z - f Y); have e2 := hlaw (X - Y) (Z - Y)
    rw [hfsub, h1, h2, h3] at e1; rw [hsub] at e2; linarith
  by_cases h0 : ‖X - Y‖ * ‖Z - Y‖ = 0
  · rcases mul_eq_zero.1 h0 with ha | hb
    · have ha' : X - Y = 0 := norm_eq_zero.1 ha
      have ha'' : f X - f Y = 0 := norm_eq_zero.1 (h1.trans ha)
      rw [ha', ha'', InnerProductGeometry.angle_zero_left, InnerProductGeometry.angle_zero_left]
    · have hb' : Z - Y = 0 := norm_eq_zero.1 hb
      have hb'' : f Z - f Y = 0 := norm_eq_zero.1 (h2.trans hb)
      rw [hb', hb'', InnerProductGeometry.angle_zero_right, InnerProductGeometry.angle_zero_right]
  · exact Real.injOn_cos
      ⟨InnerProductGeometry.angle_nonneg _ _, InnerProductGeometry.angle_le_pi _ _⟩
      ⟨InnerProductGeometry.angle_nonneg _ _, InnerProductGeometry.angle_le_pi _ _⟩
      (by rw [InnerProductGeometry.cos_angle, InnerProductGeometry.cos_angle, h1, h2, hi])

/-- **Inscribed Angle Theorem** on `oabCircle`: for `P ∈ oabCircle` distinct from `A` and `B`,
`∠ A P B` equals `γ` or `π - γ`. -/
theorem oabCircle_inscribed_angle {a angA angB angC γ θ : ℝ} {P : Euc3}
    (ha : 0 < a) (hA : 0 < angA) (hB : 0 < angB) (hC : 0 < angC)
    (hsum : angA + angB + angC = Real.pi) (hγ0 : 0 < γ) (hγpi : γ < Real.pi)
    (hP : P ∈ oabCircle a angA angC γ θ)
    (hPA : P ≠ sullivanA a angA angC γ θ) (hPB : P ≠ sullivanB a angA angC γ θ) :
    ∠ (sullivanA a angA angC γ θ) P (sullivanB a angA angC γ θ) = γ ∨
      ∠ (sullivanA a angA angC γ θ) P (sullivanB a angA angC γ θ) = Real.pi - γ := by
  set P' := sullivanRigidMotionInv a angA angC γ θ P
  have hTP' : sullivanRigidMotion a angA angC γ θ P' = P :=
    sullivanRigidMotion_apply_sullivanRigidMotionInv a angA angC γ θ P
  obtain ⟨hTA0, hTB0, _, _, _⟩ := sullivanRigidMotion_points a angA angB angC γ θ
  have hang_eq : ∠ (sullivanA a angA angC γ θ) P (sullivanB a angA angC γ θ) =
      ∠ sullivanA0 P' (sullivanB0 a angA angC γ) := by
    rw [← hTA0, ← hTB0, ← hTP']
    exact angle_eq_of_isometry (isometry_sullivanRigidMotion _ _ _ _ _) _ _ _
  rw [hang_eq]
  have hP' : P' ∈ oabCircle a angA angC γ 0 :=
    (sullivanRigidMotion_mem_oabCircle_iff a angA angC γ θ P').1 (hTP'.symm ▸ hP)
  have hP'A0 : P' ≠ sullivanA0 := fun h ↦ hPA (by rw [← hTP', h, hTA0])
  have hP'B0 : P' ≠ sullivanB0 a angA angC γ := fun h ↦ hPB (by rw [← hTP', h, hTB0])
  have hsγ : 0 < Real.sin γ := Real.sin_pos_of_pos_of_lt_pi hγ0 hγpi
  have hc := sullivanSideC_pos ha hA hB hC hsum
  simp only [mem_oabCircle, Real.sin_zero, Real.cos_zero, zero_mul, one_mul, zero_add] at hP'
  obtain ⟨hP'2, hP'01⟩ := hP'
  set c := sullivanSideC a angA angC
  have hcirc : (P' 0 ^ 2 + P' 1 ^ 2) * Real.sin γ = c * P' 1 := by
    rw [hP'01]; change sullivanSideC a angA angC / Real.sin γ * P' 1 * Real.sin γ =
      sullivanSideC a angA angC * P' 1; field_simp [hsγ.ne']
  set u := sullivanA0 - P'; set v := sullivanB0 a angA angC γ - P'
  have hu_ne : u ≠ 0 := sub_ne_zero.2 hP'A0.symm
  have hv_ne : v ≠ 0 := sub_ne_zero.2 hP'B0.symm
  set d := P' 1 * Real.cos γ - P' 0 * Real.sin γ
  have hinner_eq : Real.sin γ * ⟪u, v⟫ = c * Real.cos γ * d := by
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp only [RCLike.inner_apply, conj_trivial, u, v, d, PiLp.sub_apply, sullivanA0_def,
      sullivanB0_def, mkEuc3_zero, mkEuc3_one, mkEuc3_two, hP'2]
    dsimp [c] at hcirc ⊢
    linear_combination hcirc - sullivanSideC a angA angC * P' 1 * (Real.sin_sq_add_cos_sq γ)
  have hnorm_sq : (Real.sin γ * (‖u‖ * ‖v‖)) ^ 2 = (c * d) ^ 2 := by
    have h1 : ‖u‖ ^ 2 = P' 0 ^ 2 + P' 1 ^ 2 := by
      rw [norm_sq_euc3]; simp only [u, PiLp.sub_apply, sullivanA0_def, mkEuc3_zero, mkEuc3_one,
        mkEuc3_two, hP'2]; ring
    have h2 : ‖v‖ ^ 2 = (c * Real.cos γ - P' 0) ^ 2 + (c * Real.sin γ - P' 1) ^ 2 := by
      rw [norm_sq_euc3]; simp only [v, PiLp.sub_apply, sullivanB0_def, mkEuc3_zero, mkEuc3_one,
        mkEuc3_two, hP'2]; ring
    calc (Real.sin γ * (‖u‖ * ‖v‖)) ^ 2 = Real.sin γ ^ 2 * ‖u‖ ^ 2 * ‖v‖ ^ 2 := by ring
      _ = Real.sin γ * ((P' 0 ^ 2 + P' 1 ^ 2) * Real.sin γ) *
            ((c * Real.cos γ - P' 0) ^ 2 + (c * Real.sin γ - P' 1) ^ 2) := by rw [h1, h2]; ring
      _ = Real.sin γ * (c * P' 1) *
            ((c * Real.cos γ - P' 0) ^ 2 + (c * Real.sin γ - P' 1) ^ 2) := by rw [hcirc]
      _ = (c * d) ^ 2 := by
          dsimp [d]
          have hq_sin : Real.sin γ * ((c * Real.cos γ - P' 0) ^ 2 + (c * Real.sin γ - P' 1) ^ 2) =
              c ^ 2 * Real.sin γ - 2 * c * Real.sin γ * (P' 0 * Real.cos γ + P' 1 * Real.sin γ) +
                c * P' 1 := by
            linear_combination c ^ 2 * Real.sin γ * Real.sin_sq_add_cos_sq γ + hcirc
          have hd_sin : (P' 1 * Real.cos γ - P' 0 * Real.sin γ) ^ 2 =
              P' 1 * (c * Real.sin γ -
                2 * Real.sin γ * (P' 0 * Real.cos γ + P' 1 * Real.sin γ) + P' 1) := by
            linear_combination Real.sin γ * hcirc + P' 1 ^ 2 * Real.sin_sq_add_cos_sq γ
          calc Real.sin γ * (c * P' 1) *
                ((c * Real.cos γ - P' 0) ^ 2 + (c * Real.sin γ - P' 1) ^ 2)
              = (c * P' 1) * (Real.sin γ *
                ((c * Real.cos γ - P' 0) ^ 2 + (c * Real.sin γ - P' 1) ^ 2)) := by ring
            _ = c ^ 2 * (P' 1 * (c * Real.sin γ -
                2 * Real.sin γ * (P' 0 * Real.cos γ + P' 1 * Real.sin γ) + P' 1)) := by
              rw [hq_sin]; ring
            _ = (c * (P' 1 * Real.cos γ - P' 0 * Real.sin γ)) ^ 2 := by rw [← hd_sin]; ring
  have hpos_lhs : 0 < Real.sin γ * (‖u‖ * ‖v‖) :=
    mul_pos hsγ (mul_pos (norm_pos_iff.2 hu_ne) (norm_pos_iff.2 hv_ne))
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hnorm_sq with hpos | hneg
  · left; refine Real.injOn_cos
      ⟨InnerProductGeometry.angle_nonneg _ _, InnerProductGeometry.angle_le_pi _ _⟩
      ⟨hγ0.le, hγpi.le⟩ (mul_left_cancel₀ hsγ.ne' ?_)
    change Real.sin γ * Real.cos (InnerProductGeometry.angle u v) = Real.sin γ * Real.cos γ
    rw [InnerProductGeometry.cos_angle]
    calc Real.sin γ * (⟪u, v⟫ / (‖u‖ * ‖v‖)) = (Real.sin γ * ⟪u, v⟫) / (‖u‖ * ‖v‖) := by ring
      _ = Real.cos γ * (c * d) / (‖u‖ * ‖v‖) := by rw [hinner_eq]; ring
      _ = Real.cos γ * (Real.sin γ * (‖u‖ * ‖v‖)) / (‖u‖ * ‖v‖) := by rw [hpos]
      _ = Real.sin γ * Real.cos γ := by field_simp [(norm_pos_iff.2 hu_ne).ne',
            (norm_pos_iff.2 hv_ne).ne']
  · right; refine Real.injOn_cos
      ⟨InnerProductGeometry.angle_nonneg _ _, InnerProductGeometry.angle_le_pi _ _⟩
      ⟨by linarith, by linarith⟩ (mul_left_cancel₀ hsγ.ne' ?_)
    change Real.sin γ * Real.cos (InnerProductGeometry.angle u v) =
      Real.sin γ * Real.cos (Real.pi - γ)
    rw [InnerProductGeometry.cos_angle, Real.cos_pi_sub]
    calc Real.sin γ * (⟪u, v⟫ / (‖u‖ * ‖v‖)) = -Real.cos γ * (-(c * d)) / (‖u‖ * ‖v‖) := by
          rw [show Real.sin γ * (⟪u, v⟫ / (‖u‖ * ‖v‖)) =
            (Real.sin γ * ⟪u, v⟫) / (‖u‖ * ‖v‖) by ring, hinner_eq]; ring
      _ = -Real.cos γ * (Real.sin γ * (‖u‖ * ‖v‖)) / (‖u‖ * ‖v‖) := by rw [hneg]
      _ = Real.sin γ * -Real.cos γ := by field_simp [(norm_pos_iff.2 hu_ne).ne',
            (norm_pos_iff.2 hv_ne).ne']

/-! ### 4. Counterexamples to Printed Coordinate Typos in Section 3 -/

/-- Counterexample to the printed `C₁` formula at `Rieck_Spherical_and_Solid_Geometry.tex:171`
(`(b cos(∠A + γ + θ), c sin(∠A + γ + θ), 0)`): for the valid right-triangle parameters
`a = 1`, `∠A = π/3`, `∠B = π/6`, `∠C = π/2`, `γ = π/2`, `θ = 0`, the printed point does not lie
at distance `b` from `A₁ = O` (whereas `sullivanC1` with `b sin(∠A + γ + θ)` does). -/
theorem printed_sullivanC1_dist_ne :
    let a : ℝ := 1
    let angA : ℝ := Real.pi / 3
    let angB : ℝ := Real.pi / 6
    let angC : ℝ := Real.pi / 2
    let γ : ℝ := Real.pi / 2
    let θ : ℝ := 0
    let b := sullivanSideB a angA angB
    let c := sullivanSideC a angA angC
    let C₁_printed :=
      mkEuc3 (b * Real.cos (angA + γ + θ)) (c * Real.sin (angA + γ + θ)) 0
    dist C₁_printed sullivanA1 ≠ b := by
  intro a angA angB angC γ θ b c C₁_printed hEq
  have hb_pos : 0 < b := sullivanSideB_pos (angC := angC) zero_lt_one
    (by dsimp only [angA]; positivity) (by dsimp only [angB]; positivity)
    (by dsimp only [angC]; positivity) (by dsimp only [angA, angB, angC]; ring)
  have hc_eq : c = 2 * b := by
    dsimp only [b, c, a, angA, angB, angC]
    rw [sullivanSideB_def, sullivanSideC_def, Real.sin_pi_div_two, Real.sin_pi_div_six]
    ring
  have hcos : Real.cos (angA + γ + θ) = -Real.sin (Real.pi / 3) := by
    dsimp only [angA, γ, θ]
    rw [add_zero, Real.cos_add_pi_div_two]
  have hsin : Real.sin (angA + γ + θ) = 1 / 2 := by
    dsimp only [angA, γ, θ]
    rw [add_zero, Real.sin_add_pi_div_two, Real.cos_pi_div_three]
  have hsq : dist C₁_printed sullivanA1 ^ 2 = b ^ 2 := by rw [hEq]
  rw [dist_sq_euc3] at hsq
  simp only [C₁_printed, sullivanA1_def, mkEuc3_zero, mkEuc3_one, mkEuc3_two, sub_zero,
    zero_pow two_ne_zero, add_zero, hcos, hsin, hc_eq] at hsq
  have hsin3_sq : Real.sin (Real.pi / 3) ^ 2 = 3 / 4 := by
    rw [Real.sin_pi_div_three]; ring_nf; norm_num
  have h74 : (b * -Real.sin (Real.pi / 3)) ^ 2 + (2 * b * (1 / 2)) ^ 2 = 7 / 4 * b ^ 2 := by
    linear_combination b ^ 2 * hsin3_sq
  nlinarith [sq_pos_of_pos hb_pos]

/-- Counterexample to the printed `T_θ⁻¹` formula at `Rieck_Spherical_and_Solid_Geometry.tex:205`
with an extra `+ c csc γ sin θ` in the first coordinate: for the valid equilateral parameters
`a = 1`, `∠A = ∠B = ∠C = π/3`, `γ = π/2`, `θ = π/2`, applying the printed formula to `0` produces
a point that neither lies on `oabCircle ... 0` nor inverts `sullivanRigidMotion`. -/
theorem printed_sullivanRigidMotionInv_not_mem_oabCircle0 :
    let a : ℝ := 1
    let angA : ℝ := Real.pi / 3
    let angC : ℝ := Real.pi / 3
    let γ : ℝ := Real.pi / 2
    let θ : ℝ := Real.pi / 2
    let s := sullivanSideC a angA angC / Real.sin γ * Real.sin θ
    let p_printed :=
      mkEuc3 ((0 - s) * Real.cos θ + 0 * Real.sin θ + s)
        (-(0 - s) * Real.sin θ + 0 * Real.cos θ) 0
    p_printed ∉ oabCircle a angA angC γ 0 ∧
      sullivanRigidMotion a angA angC γ θ p_printed ≠ 0 := by
  intro a angA angC γ θ s p_printed
  have hc1 : sullivanSideC a angA angC = 1 := by
    dsimp only [a, angA, angC]
    rw [sullivanSideC_def, one_mul,
      div_self (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])).ne']
  have hs1 : s = 1 := by
    dsimp only [s, γ, θ]
    rw [hc1, Real.sin_pi_div_two]; norm_num
  have hp_eq : p_printed = mkEuc3 1 1 0 := by
    refine euc3_ext ?_ ?_ (by simp [p_printed])
    · simp [p_printed, hs1, θ]
    · simp [p_printed, hs1, θ]
  refine ⟨?_, ?_⟩
  · intro hmem
    rw [hp_eq, mem_oabCircle] at hmem
    have h2 := hmem.2
    simp only [mkEuc3_zero, mkEuc3_one, hc1, γ, Real.sin_pi_div_two, Real.sin_zero,
      Real.cos_zero] at h2
    norm_num at h2
  · intro hzero
    have h1 := congrArg (fun q : Euc3 ↦ q 1) hzero
    simp only [hp_eq, sullivanRigidMotion_one, mkEuc3_zero, mkEuc3_one, PiLp.zero_apply,
      θ, Real.sin_pi_div_two, Real.cos_pi_div_two] at h1
    norm_num at h1

end Papers.arxiv_2212_14017
