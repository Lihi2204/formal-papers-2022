module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seiji Tomita, Oliver Couto, "Furthur
   developements regarding Euler equation xyz(x+y+z)=a", arXiv:2209.08157 (v1),
   https://arxiv.org/abs/2209.08157v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_08157.Defs
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Section 2 (Algebraic Derivation): Euler's Parametric Solution, `2P`, and `3P`

Formalizes the algebraic and elliptic-curve derivation in Section 2 ("Derive Euler's solution")
of Tomita–Couto (`arXiv:2209.08157v1`):
1. Specialization of Euler's general exponent ansatz to `eulerAnsatz` and equivalence of
   `x * y * z * (x + y + z) = a` with `EulerCubicCond`.
2. Equivalence between `EulerCubicCond` and the quartic curve `EulerQuarticEq`.
3. Birational equivalence between the Weierstrass curve `eulerCurve a s t` and `EulerQuarticEq`,
   together with the discriminant formula.
4. Nonsingularity of `P₁ = (4 s^4, 16 s^6 - 8 s^2 a t^4)`, explicit coordinates for `2 • P₁` and
   `3 • P₁`, and recovery of Euler's 1749 solution `eulerParamSol` and the `3P` solution
   `eulerThreePSol`.

## Main declarations

- `eulerGenAnsatz_specialize`, `eulerAnsatz_eq`, `eulerAnsatz_isEulerThreeSol_iff`: ansatz
  specialization and cubic condition.
- `eulerQuartic_iff_cubic`, `eulerCubic_of_eulerQuartic`: equivalence between cubic and quartic.
- `eulerCurve_equation_iff`, `eulerCurve_discriminant`, `eulerCurve_isElliptic`,
  `eulerQuartic_of_eulerCurve`, `eulerCurve_of_eulerQuartic`, `eulerQuartic_inv_roundtrip`:
  Weierstrass curve and birational equivalence with the quartic.
- `eulerBasePoint_equation`, `eulerBasePoint_nonsingular`, `eulerBasePoint`,
  `eulerBasePoint_double_coords`, `eulerQuarticU_double_basePoint`,
  `eulerSolOfCoords_double_basePoint`, `eulerParamSol_inEulerFamily`,
  `eulerParamSol_isEulerThreeSol`, `eulerBasePoint_triple_coords`,
  `eulerThreePSol_inEulerFamily`, `eulerThreePSol_isEulerThreeSol`: group-law derivation of
  `2P` and `3P` solutions.

## Source correspondence

- `main.tex` (`arXiv:2209.08157v1`), Section 2 (lines 50–125).

## Formalization Notes

- None.
-/

public section

namespace Papers.arxiv_2209_08157

open WeierstrassCurve WeierstrassCurve.Affine

/-! ### 2.1 Euler's Ansatz and the Homogeneous Cubic Condition -/

/-- Specializing `eulerGenAnsatz` at `(s₁, s₂, s₃) = (1, 5, -3)`, `(t₁, t₂, t₃) = (3, -1, -1)`,
and `(c₁, c₂, c₃) = (6, 3 / 2, 2 / 3)` yields `eulerAnsatz`. -/
theorem eulerGenAnsatz_specialize {K : Type*} [Field K] {s t : K} (hs : s ≠ 0) (ht : t ≠ 0)
    (a A B C : K) :
    eulerGenAnsatz a 6 (3 / 2) (2 / 3) 1 5 (-3) 3 (-1) (-1) s t A B C =
      eulerAnsatz a s t A B C := by
  simp only [eulerGenAnsatz_def, eulerAnsatz_def, zpow_one, zpow_neg]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> field_simp

/-- Substituting Euler's ansatz `(x, y, z) = eulerAnsatz a s t A B C` into
`x * y * z * (x + y + z)` yields `a * (36 a s^4 t^4 A^3 + 9 s^8 B^3 + 4 C^2 A) / (C^2 B)`. -/
theorem eulerAnsatz_eq {K : Type*} [Field K] [NeZero (2 : K)] [NeZero (3 : K)]
    {a s t A B C : K} (hs : s ≠ 0) (ht : t ≠ 0) (hA : A ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0) :
    let xyz := eulerAnsatz a s t A B C
    xyz.1 * xyz.2.1 * xyz.2.2 * (xyz.1 + xyz.2.1 + xyz.2.2) =
      a * (36 * a * s ^ 4 * t ^ 4 * A ^ 3 + 9 * s ^ 8 * B ^ 3 + 4 * C ^ 2 * A) /
        (C ^ 2 * B) := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne 2
  have h3 : (3 : K) ≠ 0 := NeZero.ne 3
  simp only [eulerAnsatz_fst, eulerAnsatz_snd_fst, eulerAnsatz_snd_snd]
  field_simp
  ring

/-- For `a ≠ 0` and nonzero `(s, t, A, B, C)`, `eulerAnsatz a s t A B C` solves
`x * y * z * (x + y + z) = a` if and only if `EulerCubicCond a s t A B C` holds. -/
theorem eulerAnsatz_isEulerThreeSol_iff {K : Type*} [Field K] [NeZero (2 : K)] [NeZero (3 : K)]
    {a s t A B C : K} (ha : a ≠ 0) (hs : s ≠ 0) (ht : t ≠ 0)
    (hA : A ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0) :
    let xyz := eulerAnsatz a s t A B C
    IsEulerThreeSol a xyz.1 xyz.2.1 xyz.2.2 ↔ EulerCubicCond a s t A B C := by
  simp only [isEulerThreeSol_iff, eulerAnsatz_eq hs ht hA hB hC, eulerCubicCond_iff]
  have hCB : C ^ 2 * B ≠ 0 := mul_ne_zero (pow_ne_zero 2 hC) hB
  rw [div_eq_iff hCB, mul_comm _ a]
  exact mul_right_inj' ha

/-! ### 2.2 Reduction from the Cubic Condition to the Quartic Curve -/

/-- Setting `U = A / B` and `V = (1 - 4 * U) * C / (3 * s^2 * B)` transforms
`EulerCubicCond a s t A B C` into `EulerQuarticEq a s t U V`. -/
theorem eulerQuartic_iff_cubic {K : Type*} [Field K] [NeZero (3 : K)]
    {a s t A B C : K} (hs : s ≠ 0) (hB : B ≠ 0) (hBA : B - 4 * A ≠ 0) :
    let U := A / B
    let V := (1 - 4 * U) * C / (3 * s ^ 2 * B)
    EulerCubicCond a s t A B C ↔ EulerQuarticEq a s t U V := by
  have h3 : (3 : K) ≠ 0 := NeZero.ne 3
  simp only [eulerCubicCond_iff, eulerQuarticEq_iff]
  constructor
  · intro h
    field_simp
    linear_combination -(B - 4 * A) * h
  · intro h
    have hV : ((1 - 4 * (A / B)) * C / (3 * s ^ 2 * B)) ^ 2 -
        (-16 * a * t ^ 4 * (A / B) ^ 4 + 4 * a * t ^ 4 * (A / B) ^ 3 -
          4 * s ^ 4 * (A / B) + s ^ 4) = 0 := sub_eq_zero.mpr h
    field_simp at hV
    have hmul : (B - 4 * A) *
        (36 * a * s ^ 4 * t ^ 4 * A ^ 3 + 9 * s ^ 8 * B ^ 3 + 4 * C ^ 2 * A - C ^ 2 * B) = 0 := by
      linear_combination -hV
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hBA)

/-- Inverse recovery of `EulerCubicCond` from a point `(U, V)` on `EulerQuarticEq` via
`A = U * B` and `C = 3 * s^2 * B * V / (1 - 4 * U)`. -/
theorem eulerCubic_of_eulerQuartic {K : Type*} [Field K]
    {a s t U V B : K} (hQ : EulerQuarticEq a s t U V) (hU : 1 - 4 * U ≠ 0) :
    EulerCubicCond a s t (U * B) B (3 * s ^ 2 * B * V / (1 - 4 * U)) := by
  rw [eulerQuarticEq_iff] at hQ
  rw [eulerCubicCond_iff]
  set C := 3 * s ^ 2 * B * V / (1 - 4 * U)
  have hC : C * (1 - 4 * U) = 3 * s ^ 2 * B * V := div_mul_cancel₀ _ hU
  apply mul_right_cancel₀ (pow_ne_zero 2 hU)
  have hid : (36 * a * s ^ 4 * t ^ 4 * (U * B) ^ 3 + 9 * s ^ 8 * B ^ 3 +
      4 * C ^ 2 * (U * B)) * (1 - 4 * U) ^ 2 - (C ^ 2 * B) * (1 - 4 * U) ^ 2 =
      -(1 - 4 * U) * (9 * s ^ 4 * B ^ 3 *
        (V ^ 2 - (-16 * a * t ^ 4 * U ^ 4 + 4 * a * t ^ 4 * U ^ 3 - 4 * s ^ 4 * U + s ^ 4))) := by
    calc
      (36 * a * s ^ 4 * t ^ 4 * (U * B) ^ 3 + 9 * s ^ 8 * B ^ 3 +
          4 * C ^ 2 * (U * B)) * (1 - 4 * U) ^ 2 - (C ^ 2 * B) * (1 - 4 * U) ^ 2 =
          9 * s ^ 4 * B ^ 3 * (1 - 4 * U) ^ 2 * (4 * a * t ^ 4 * U ^ 3 + s ^ 4) -
            (1 - 4 * U) * B * (C * (1 - 4 * U)) ^ 2 := by ring
      _ = 9 * s ^ 4 * B ^ 3 * (1 - 4 * U) ^ 2 * (4 * a * t ^ 4 * U ^ 3 + s ^ 4) -
            (1 - 4 * U) * B * (3 * s ^ 2 * B * V) ^ 2 := by rw [hC]
      _ = -(1 - 4 * U) * (9 * s ^ 4 * B ^ 3 *
            (V ^ 2 - (-16 * a * t ^ 4 * U ^ 4 + 4 * a * t ^ 4 * U ^ 3 -
              4 * s ^ 4 * U + s ^ 4))) := by ring
  rw [sub_eq_zero.mpr hQ, mul_zero, mul_zero, sub_eq_zero] at hid
  exact hid

/-! ### 2.3 Birational Equivalence with the Weierstrass Curve `E₁` -/

/-- Explicit expanded Weierstrass equation of `eulerCurve a s t`. -/
theorem eulerCurve_equation_iff {R : Type*} [CommRing R] (a s t X Y : R) :
    (eulerCurve a s t).toAffine.Equation X Y ↔
      Y ^ 2 - 4 * s ^ 2 * X * Y + 8 * s ^ 2 * a * t ^ 4 * Y =
        X ^ 3 - 4 * s ^ 4 * X ^ 2 + 64 * a * t ^ 4 * s ^ 4 * X - 256 * a * t ^ 4 * s ^ 8 := by
  rw [equation_iff]
  simp only [eulerCurve_a₁, eulerCurve_a₂, eulerCurve_a₃, eulerCurve_a₄, eulerCurve_a₆]
  constructor <;> intro h <;> linear_combination h

/-- The discriminant of `eulerCurve a s t` is
`-110592 * a^2 * s^8 * t^8 * (a * t^4 + 16 * s^4)^2`. -/
theorem eulerCurve_discriminant {R : Type*} [CommRing R] (a s t : R) :
    (eulerCurve a s t).Δ =
      -110592 * a ^ 2 * s ^ 8 * t ^ 8 * (a * t ^ 4 + 16 * s ^ 4) ^ 2 := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈, eulerCurve_a₁, eulerCurve_a₂,
    eulerCurve_a₃, eulerCurve_a₄, eulerCurve_a₆]
  ring

/-- Over a field of characteristic not `2` or `3`, `eulerCurve a s t` is an elliptic curve whenever
`a ≠ 0`, `s ≠ 0`, `t ≠ 0`, and `a * t^4 + 16 * s^4 ≠ 0`. -/
theorem eulerCurve_isElliptic {K : Type*} [Field K] [NeZero (2 : K)] [NeZero (3 : K)]
    {a s t : K} (ha : a ≠ 0) (hs : s ≠ 0) (ht : t ≠ 0) (hdisc : a * t ^ 4 + 16 * s ^ 4 ≠ 0) :
    (eulerCurve a s t).IsElliptic := by
  rw [isElliptic_iff, isUnit_iff_ne_zero, eulerCurve_discriminant]
  have h110592 : (-110592 : K) ≠ 0 := by
    have hnum : (-110592 : K) = -((2 : K) ^ 12 * (3 : K) ^ 3) := by norm_num
    rw [hnum]
    exact neg_ne_zero.mpr
      (mul_ne_zero (pow_ne_zero 12 (NeZero.ne 2)) (pow_ne_zero 3 (NeZero.ne 3)))
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h110592 (pow_ne_zero 2 ha))
    (pow_ne_zero 8 hs)) (pow_ne_zero 8 ht)) (pow_ne_zero 2 hdisc)

/-- The forward birational map `(X, Y) ↦ (eulerQuarticU s X Y, eulerQuarticV a s t X Y)` sends
affine points `(X, Y)` on `eulerCurve a s t` with `Y ≠ 0` to `EulerQuarticEq a s t`. -/
theorem eulerQuartic_of_eulerCurve {K : Type*} [Field K] {a s t X Y : K}
    (hE : (eulerCurve a s t).toAffine.Equation X Y) (hY : Y ≠ 0) :
    EulerQuarticEq a s t (eulerQuarticU s X Y) (eulerQuarticV a s t X Y) := by
  rw [eulerCurve_equation_iff] at hE
  have hY2 : Y ^ 2 = 4 * s ^ 2 * X * Y - 8 * s ^ 2 * a * t ^ 4 * Y +
      X ^ 3 - 4 * s ^ 4 * X ^ 2 + 64 * a * t ^ 4 * s ^ 4 * X - 256 * a * t ^ 4 * s ^ 8 := by
    linear_combination hE
  rw [eulerQuarticEq_iff, eulerQuarticU_def, eulerQuarticV_def]
  field_simp
  ring_nf
  simp only [show Y ^ 4 = (Y ^ 2) ^ 2 by ring, show Y ^ 3 = Y * Y ^ 2 by ring, hY2]
  ring_nf
  simp only [hY2]
  ring

/-- The inverse birational map `(U, V) ↦ (eulerCurveXOfQuartic s U V, eulerCurveYOfQuartic s U V)`
sends solutions of `EulerQuarticEq a s t` with `U ≠ 0` to affine points on `eulerCurve a s t`. -/
theorem eulerCurve_of_eulerQuartic {K : Type*} [Field K] {a s t U V : K}
    (hQ : EulerQuarticEq a s t U V) (hU : U ≠ 0) :
    (eulerCurve a s t).toAffine.Equation
      (eulerCurveXOfQuartic s U V) (eulerCurveYOfQuartic s U V) := by
  rw [eulerQuarticEq_iff] at hQ
  rw [eulerCurve_equation_iff, eulerCurveXOfQuartic_def, eulerCurveYOfQuartic_def]
  field_simp
  ring_nf
  simp only [show V ^ 3 = V * V ^ 2 by ring, hQ]
  ring

/-- Composing the forward and inverse birational maps recovers `(X, Y)` on `eulerCurve a s t`
whenever `Y ≠ 0` and `X ≠ 4 * s^4` (equivalently `eulerQuarticU s X Y ≠ 0`). -/
theorem eulerQuartic_inv_roundtrip {K : Type*} [Field K] [NeZero (2 : K)] {a s t X Y : K}
    (hs : s ≠ 0) (hE : (eulerCurve a s t).toAffine.Equation X Y)
    (hY : Y ≠ 0) (hX : X - 4 * s ^ 4 ≠ 0) :
    let U := eulerQuarticU s X Y
    let V := eulerQuarticV a s t X Y
    eulerCurveXOfQuartic s U V = X ∧ eulerCurveYOfQuartic s U V = Y := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne 2
  rw [eulerCurve_equation_iff] at hE
  have hY2 : Y ^ 2 = 4 * s ^ 2 * X * Y - 8 * s ^ 2 * a * t ^ 4 * Y +
      X ^ 3 - 4 * s ^ 4 * X ^ 2 + 64 * a * t ^ 4 * s ^ 4 * X - 256 * a * t ^ 4 * s ^ 8 := by
    linear_combination hE
  have hU_ne : 2 * s ^ 2 * (X - 4 * s ^ 4) ≠ 0 :=
    mul_ne_zero (mul_ne_zero h2 (pow_ne_zero 2 hs)) hX
  dsimp only
  rw [eulerCurveXOfQuartic_def, eulerCurveYOfQuartic_def, eulerQuarticU_def, eulerQuarticV_def]
  refine ⟨?_, ?_⟩
  · rw [div_pow, div_div_eq_mul_div, div_eq_iff (pow_ne_zero 2 hU_ne)]
    field_simp
    ring_nf
    simp only [hY2]
    ring
  · rw [div_pow _ _ 3, div_div_eq_mul_div, div_eq_iff (pow_ne_zero 3 hU_ne)]
    field_simp
    ring_nf
    simp only [hY2]
    ring

/-! ### 2.4 Base Point `P₁`, Doubling `2 • P₁`, Tripling `3 • P₁`, and Parametric Solutions -/

/-- The base point `P₁ = (4 s^4, 16 s^6 - 8 s^2 a t^4)` satisfies the equation of
`eulerCurve a s t`. -/
theorem eulerBasePoint_equation {R : Type*} [CommRing R] (a s t : R) :
    (eulerCurve a s t).toAffine.Equation
      (eulerCurveBaseCoords a s t).1 (eulerCurveBaseCoords a s t).2 := by
  rw [eulerCurve_equation_iff]
  simp only [eulerCurveBaseCoords_fst, eulerCurveBaseCoords_snd]
  ring

/-- Over a field of characteristic not `2` or `3`, `P₁` is a nonsingular affine point on
`eulerCurve a s t` whenever `s ≠ 0`. -/
theorem eulerBasePoint_nonsingular {K : Type*} [Field K] [NeZero (2 : K)] [NeZero (3 : K)]
    {a s t : K} (hs : s ≠ 0) :
    (eulerCurve a s t).toAffine.Nonsingular
      (eulerCurveBaseCoords a s t).1 (eulerCurveBaseCoords a s t).2 := by
  rw [nonsingular_iff]
  refine ⟨eulerBasePoint_equation a s t, ?_⟩
  simp only [eulerCurve_a₁, eulerCurve_a₂, eulerCurve_a₃, eulerCurve_a₄,
    eulerCurveBaseCoords_fst, eulerCurveBaseCoords_snd]
  by_cases h : a * t ^ 4 = 2 * s ^ 4
  · left
    intro heq
    have h144 : (144 : K) * s ^ 8 = 0 := by linear_combination -heq - 32 * s ^ 4 * h
    have h144_ne : (144 : K) ≠ 0 := by
      have : (144 : K) = (2 : K) ^ 4 * (3 : K) ^ 2 := by norm_num
      rw [this]
      exact mul_ne_zero (pow_ne_zero 4 (NeZero.ne 2)) (pow_ne_zero 2 (NeZero.ne 3))
    exact mul_ne_zero h144_ne (pow_ne_zero 8 hs) h144
  · right
    intro heq
    have h8 : -8 * s ^ 2 * (a * t ^ 4 - 2 * s ^ 4) = 0 := by linear_combination heq
    have h8_ne : (-8 : K) ≠ 0 := by
      have : (-8 : K) = -((2 : K) ^ 3) := by norm_num
      rw [this]
      exact neg_ne_zero.mpr (pow_ne_zero 3 (NeZero.ne 2))
    exact mul_ne_zero (mul_ne_zero h8_ne (pow_ne_zero 2 hs)) (sub_ne_zero.mpr h) h8

/-- The nonsingular rational base point `P₁ = (4 s^4, 16 s^6 - 8 s^2 a t^4)` on
`eulerCurve a s t`. -/
@[expose] def eulerBasePoint {K : Type*} [Field K] [NeZero (2 : K)] [NeZero (3 : K)]
    {a s t : K} (hs : s ≠ 0) : (eulerCurve a s t).toAffine.Point :=
  Point.some _ _ (eulerBasePoint_nonsingular hs)

theorem eulerBasePoint_def {K : Type*} [Field K] [NeZero (2 : K)] [NeZero (3 : K)]
    {a s t : K} (hs : s ≠ 0) :
    eulerBasePoint (a := a) (t := t) hs = Point.some _ _ (eulerBasePoint_nonsingular hs) :=
  rfl

/-- Doubling `P₁` on `eulerCurve a s t` when `a * t^4 - 2 * s^4 ≠ 0` yields the affine point with
coordinates `(4 s^4 (7 a^2 t^8 + 26 a s^4 t^4 + s^8) / (a t^4 - 2 s^4)^2,
24 s^6 (4 a t^4 + s^4) (2 a^2 t^8 + 10 a s^4 t^4 - s^8) / (a t^4 - 2 s^4)^3)`. -/
theorem eulerBasePoint_double_coords {K : Type*} [Field K] [DecidableEq K]
    [NeZero (2 : K)] [NeZero (3 : K)] {a s t : K}
    (hs : s ≠ 0) (hA : a * t ^ 4 - 2 * s ^ 4 ≠ 0) :
    ∃ hns : (eulerCurve a s t).toAffine.Nonsingular
        (4 * s ^ 4 * (7 * a ^ 2 * t ^ 8 + 26 * a * s ^ 4 * t ^ 4 + s ^ 8) /
          (a * t ^ 4 - 2 * s ^ 4) ^ 2)
        (24 * s ^ 6 * (4 * a * t ^ 4 + s ^ 4) *
          (2 * a ^ 2 * t ^ 8 + 10 * a * s ^ 4 * t ^ 4 - s ^ 8) /
          (a * t ^ 4 - 2 * s ^ 4) ^ 3),
      (2 : ℕ) • eulerBasePoint (a := a) (t := t) hs = Point.some _ _ hns := by
  have h8 : (-8 : K) ≠ 0 := by
    have : (-8 : K) = -((2 : K) ^ 3) := by norm_num
    rw [this]; exact neg_ne_zero.mpr (pow_ne_zero 3 (NeZero.ne 2))
  set x₁ := (eulerCurveBaseCoords a s t).1
  set y₁ := (eulerCurveBaseCoords a s t).2
  have hden_y : y₁ - (eulerCurve a s t).toAffine.negY x₁ y₁ =
      -8 * s ^ 2 * (a * t ^ 4 - 2 * s ^ 4) := by
    simp only [x₁, y₁, negY, eulerCurve_a₁, eulerCurve_a₃,
      eulerCurveBaseCoords_fst, eulerCurveBaseCoords_snd]; ring
  have hy : y₁ ≠ (eulerCurve a s t).toAffine.negY x₁ y₁ := by
    rw [← sub_ne_zero, hden_y]
    exact mul_ne_zero (mul_ne_zero h8 (pow_ne_zero 2 hs)) hA
  have hadd : (2 : ℕ) • eulerBasePoint (a := a) (t := t) hs =
      Point.some _ _ (nonsingular_add (eulerBasePoint_nonsingular hs)
        (eulerBasePoint_nonsingular hs) fun hxy ↦ hy hxy.2) := by
    rw [two_nsmul]; exact Point.add_self_of_Y_ne hy
  have hslope : (eulerCurve a s t).toAffine.slope x₁ x₁ y₁ y₁ =
      -2 * s ^ 2 * (2 * a * t ^ 4 + 5 * s ^ 4) / (a * t ^ 4 - 2 * s ^ 4) := by
    rw [slope_of_Y_ne rfl hy, hden_y,
      div_eq_div_iff (mul_ne_zero (mul_ne_zero h8 (pow_ne_zero 2 hs)) hA) hA]
    simp only [x₁, y₁, eulerCurve_a₁, eulerCurve_a₂, eulerCurve_a₄,
      eulerCurveBaseCoords_fst, eulerCurveBaseCoords_snd]; ring
  have hx_eq : (eulerCurve a s t).toAffine.addX x₁ x₁
      ((eulerCurve a s t).toAffine.slope x₁ x₁ y₁ y₁) =
      4 * s ^ 4 * (7 * a ^ 2 * t ^ 8 + 26 * a * s ^ 4 * t ^ 4 + s ^ 8) /
        (a * t ^ 4 - 2 * s ^ 4) ^ 2 := by
    rw [addX, hslope]
    simp only [x₁, eulerCurve_a₁, eulerCurve_a₂, eulerCurveBaseCoords_fst]
    field_simp; ring
  have hy_eq : (eulerCurve a s t).toAffine.addY x₁ x₁ y₁
      ((eulerCurve a s t).toAffine.slope x₁ x₁ y₁ y₁) =
      24 * s ^ 6 * (4 * a * t ^ 4 + s ^ 4) *
        (2 * a ^ 2 * t ^ 8 + 10 * a * s ^ 4 * t ^ 4 - s ^ 8) /
        (a * t ^ 4 - 2 * s ^ 4) ^ 3 := by
    rw [addY, negY, negAddY, hx_eq, hslope]
    simp only [x₁, y₁, eulerCurve_a₁, eulerCurve_a₃,
      eulerCurveBaseCoords_fst, eulerCurveBaseCoords_snd]
    field_simp; ring
  have hns : (eulerCurve a s t).toAffine.Nonsingular
      (4 * s ^ 4 * (7 * a ^ 2 * t ^ 8 + 26 * a * s ^ 4 * t ^ 4 + s ^ 8) /
        (a * t ^ 4 - 2 * s ^ 4) ^ 2)
      (24 * s ^ 6 * (4 * a * t ^ 4 + s ^ 4) *
        (2 * a ^ 2 * t ^ 8 + 10 * a * s ^ 4 * t ^ 4 - s ^ 8) /
        (a * t ^ 4 - 2 * s ^ 4) ^ 3) := by
    rw [← hx_eq, ← hy_eq]
    exact nonsingular_add (eulerBasePoint_nonsingular hs)
      (eulerBasePoint_nonsingular hs) fun hxy ↦ hy hxy.2
  exact ⟨hns, hadd.trans (Point.some.injEq _ _ _ _ _ _ |>.mpr ⟨hx_eq, hy_eq⟩)⟩

/-- Evaluating `eulerQuarticU` at the coordinates of `2 • P₁` yields
`(a * t^4 - 2 * s^4) / (4 * a * t^4 + s^4)`. -/
theorem eulerQuarticU_double_basePoint {K : Type*} [Field K] [NeZero (2 : K)] [NeZero (3 : K)]
    {a s t : K} (hs : s ≠ 0)
    (hA : a * t ^ 4 - 2 * s ^ 4 ≠ 0) (hB : 4 * a * t ^ 4 + s ^ 4 ≠ 0)
    (hC : 2 * a ^ 2 * t ^ 8 + 10 * a * s ^ 4 * t ^ 4 - s ^ 8 ≠ 0) :
    eulerQuarticU s
      (4 * s ^ 4 * (7 * a ^ 2 * t ^ 8 + 26 * a * s ^ 4 * t ^ 4 + s ^ 8) /
        (a * t ^ 4 - 2 * s ^ 4) ^ 2)
      (24 * s ^ 6 * (4 * a * t ^ 4 + s ^ 4) *
        (2 * a ^ 2 * t ^ 8 + 10 * a * s ^ 4 * t ^ 4 - s ^ 8) /
        (a * t ^ 4 - 2 * s ^ 4) ^ 3) =
    (a * t ^ 4 - 2 * s ^ 4) / (4 * a * t ^ 4 + s ^ 4) := by
  have h24 : (24 : K) ≠ 0 := by
    have : (24 : K) = (2 : K) ^ 3 * (3 : K) := by norm_num
    rw [this]; exact mul_ne_zero (pow_ne_zero 3 (NeZero.ne 2)) (NeZero.ne 3)
  have hY : 24 * s ^ 6 * (4 * a * t ^ 4 + s ^ 4) *
      (2 * a ^ 2 * t ^ 8 + 10 * a * s ^ 4 * t ^ 4 - s ^ 8) /
      (a * t ^ 4 - 2 * s ^ 4) ^ 3 ≠ 0 :=
    div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h24 (pow_ne_zero 6 hs)) hB) hC)
      (pow_ne_zero 3 hA)
  rw [eulerQuarticU_def, div_eq_div_iff hY hB]
  field_simp; ring

/-- Evaluating `eulerSolOfCoords` at the affine coordinates of `2 • P₁` recovers Euler's
1749 parametric solution `eulerParamSol a s t`. -/
theorem eulerSolOfCoords_double_basePoint {K : Type*} [Field K] [NeZero (2 : K)] [NeZero (3 : K)]
    {a s t : K} (hs : s ≠ 0)
    (hA : a * t ^ 4 - 2 * s ^ 4 ≠ 0) (hB : 4 * a * t ^ 4 + s ^ 4 ≠ 0)
    (hC : 2 * a ^ 2 * t ^ 8 + 10 * a * s ^ 4 * t ^ 4 - s ^ 8 ≠ 0) :
    eulerSolOfCoords a s t
      (4 * s ^ 4 * (7 * a ^ 2 * t ^ 8 + 26 * a * s ^ 4 * t ^ 4 + s ^ 8) /
        (a * t ^ 4 - 2 * s ^ 4) ^ 2)
      (24 * s ^ 6 * (4 * a * t ^ 4 + s ^ 4) *
        (2 * a ^ 2 * t ^ 8 + 10 * a * s ^ 4 * t ^ 4 - s ^ 8) /
        (a * t ^ 4 - 2 * s ^ 4) ^ 3) =
    eulerParamSol a s t := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne 2
  have h3 : (3 : K) ≠ 0 := NeZero.ne 3
  have h24 : (24 : K) ≠ 0 := by
    have : (24 : K) = (2 : K) ^ 3 * (3 : K) := by norm_num
    rw [this]; exact mul_ne_zero (pow_ne_zero 3 h2) h3
  set D := a * t ^ 4 - 2 * s ^ 4
  set N_x := 4 * s ^ 4 * (7 * a ^ 2 * t ^ 8 + 26 * a * s ^ 4 * t ^ 4 + s ^ 8)
  set N_y := 24 * s ^ 6 * (4 * a * t ^ 4 + s ^ 4) *
    (2 * a ^ 2 * t ^ 8 + 10 * a * s ^ 4 * t ^ 4 - s ^ 8)
  have hY : N_y / D ^ 3 ≠ 0 :=
    div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h24 (pow_ne_zero 6 hs)) hB) hC)
      (pow_ne_zero 3 hA)
  have hU := eulerQuarticU_double_basePoint hs hA hB hC
  have hV : eulerQuarticV a s t (N_x / D ^ 2) (N_y / D ^ 3) =
      3 * s ^ 2 * (2 * a ^ 2 * t ^ 8 + 10 * a * s ^ 4 * t ^ 4 - s ^ 8) /
        (4 * a * t ^ 4 + s ^ 4) ^ 2 := by
    rw [eulerQuarticV_def, div_eq_div_iff (pow_ne_zero 2 hY) (pow_ne_zero 2 hB)]
    apply mul_right_cancel₀ (pow_ne_zero 6 hA)
    have h1 : (N_x / D ^ 2) * D ^ 2 = N_x := div_mul_cancel₀ _ (pow_ne_zero 2 hA)
    have h2' : (N_x / D ^ 2) ^ 2 * D ^ 4 = N_x ^ 2 := by
      rw [div_pow, show (D ^ 2) ^ 2 = D ^ 4 by ring, div_mul_cancel₀ _ (pow_ne_zero 4 hA)]
    have h3' : (N_x / D ^ 2) ^ 3 * D ^ 6 = N_x ^ 3 := by
      rw [div_pow, show (D ^ 2) ^ 3 = D ^ 6 by ring, div_mul_cancel₀ _ (pow_ne_zero 6 hA)]
    have h4 : (N_y / D ^ 3) * D ^ 3 = N_y := div_mul_cancel₀ _ (pow_ne_zero 3 hA)
    have h5 : (N_y / D ^ 3) ^ 2 * D ^ 6 = N_y ^ 2 := by
      rw [div_pow, show (D ^ 3) ^ 2 = D ^ 6 by ring, div_mul_cancel₀ _ (pow_ne_zero 6 hA)]
    calc
      (s ^ 2 * (N_x / D ^ 2) ^ 3 - 12 * s ^ 6 * (N_x / D ^ 2) ^ 2 +
          32 * s ^ 6 * (s ^ 4 - 2 * a * t ^ 4) * (N_x / D ^ 2) +
          256 * a * s ^ 10 * t ^ 4 - 8 * s ^ 4 * (2 * s ^ 4 - a * t ^ 4) * (N_y / D ^ 3)) *
        (4 * a * t ^ 4 + s ^ 4) ^ 2 * D ^ 6
      _ = (s ^ 2 * ((N_x / D ^ 2) ^ 3 * D ^ 6) -
            12 * s ^ 6 * ((N_x / D ^ 2) ^ 2 * D ^ 4) * D ^ 2 +
            32 * s ^ 6 * (s ^ 4 - 2 * a * t ^ 4) * ((N_x / D ^ 2) * D ^ 2) * D ^ 4 +
            256 * a * s ^ 10 * t ^ 4 * D ^ 6 -
            8 * s ^ 4 * (2 * s ^ 4 - a * t ^ 4) * ((N_y / D ^ 3) * D ^ 3) * D ^ 3) *
          (4 * a * t ^ 4 + s ^ 4) ^ 2 := by ring
      _ = (s ^ 2 * N_x ^ 3 - 12 * s ^ 6 * N_x ^ 2 * D ^ 2 +
            32 * s ^ 6 * (s ^ 4 - 2 * a * t ^ 4) * N_x * D ^ 4 +
            256 * a * s ^ 10 * t ^ 4 * D ^ 6 -
            8 * s ^ 4 * (2 * s ^ 4 - a * t ^ 4) * N_y * D ^ 3) *
          (4 * a * t ^ 4 + s ^ 4) ^ 2 := by rw [h1, h2', h3', h4]
      _ = 3 * s ^ 2 * (2 * a ^ 2 * t ^ 8 + 10 * a * s ^ 4 * t ^ 4 - s ^ 8) * N_y ^ 2 := by
          dsimp only [D, N_x, N_y]; ring
      _ = 3 * s ^ 2 * (2 * a ^ 2 * t ^ 8 + 10 * a * s ^ 4 * t ^ 4 - s ^ 8) *
          ((N_y / D ^ 3) ^ 2 * D ^ 6) := by rw [h5]
      _ = 3 * s ^ 2 * (2 * a ^ 2 * t ^ 8 + 10 * a * s ^ 4 * t ^ 4 - s ^ 8) *
          (N_y / D ^ 3) ^ 2 * D ^ 6 := by ring
  rw [eulerSolOfCoords_def]
  dsimp only
  rw [hU, hV]
  have h14U : 1 - 4 * ((a * t ^ 4 - 2 * s ^ 4) / (4 * a * t ^ 4 + s ^ 4)) =
      9 * s ^ 4 / (4 * a * t ^ 4 + s ^ 4) := by
    rw [mul_div_assoc', one_sub_div hB]
    congr 1; ring
  have h9 : (9 : K) ≠ 0 := by
    rw [show (9 : K) = (3 : K) ^ 2 by norm_num]; exact pow_ne_zero 2 h3
  have hC_eq : 3 * s ^ 2 * (3 * s ^ 2 * (2 * a ^ 2 * t ^ 8 + 10 * a * s ^ 4 * t ^ 4 - s ^ 8) /
      (4 * a * t ^ 4 + s ^ 4) ^ 2) /
      (1 - 4 * ((a * t ^ 4 - 2 * s ^ 4) / (4 * a * t ^ 4 + s ^ 4))) =
      (2 * a ^ 2 * t ^ 8 + 10 * a * s ^ 4 * t ^ 4 - s ^ 8) / (4 * a * t ^ 4 + s ^ 4) := by
    rw [h14U, mul_div_assoc', div_div_div_eq,
      div_eq_div_iff (mul_ne_zero (pow_ne_zero 2 hB) (mul_ne_zero h9 (pow_ne_zero 4 hs))) hB]
    ring
  rw [hC_eq]
  simp only [eulerAnsatz_def, eulerParamSol_def]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> field_simp

private theorem eulerParamSol_eq_eulerAnsatz {K : Type*} [Field K] (a s t : K) :
    eulerParamSol a s t =
      eulerAnsatz a s t (eulerParamABC a s t).1
        (eulerParamABC a s t).2.1 (eulerParamABC a s t).2.2 := by
  ext <;> simp only [eulerParamSol_fst, eulerParamSol_snd_fst, eulerParamSol_snd_snd,
    eulerAnsatz_fst, eulerAnsatz_snd_fst, eulerAnsatz_snd_snd,
    eulerParamABC_fst, eulerParamABC_snd_fst, eulerParamABC_snd_snd] <;> ring

private theorem eulerParamABC_cubicCond {R : Type*} [CommRing R] (a s t : R) :
    EulerCubicCond a s t (eulerParamABC a s t).1
      (eulerParamABC a s t).2.1 (eulerParamABC a s t).2.2 := by
  rw [eulerCubicCond_iff]
  simp only [eulerParamABC_fst, eulerParamABC_snd_fst, eulerParamABC_snd_snd]
  ring

/-- Euler's 1749 parametric triple `eulerParamSol a s t` lies in `InEulerFamily a s t` whenever
all denominators are nonzero. -/
theorem eulerParamSol_inEulerFamily {K : Type*} [Field K] [NeZero (2 : K)] [NeZero (3 : K)]
    {a s t : K} (hs : s ≠ 0) (ht : t ≠ 0)
    (hA : a * t ^ 4 - 2 * s ^ 4 ≠ 0) (hB : 4 * a * t ^ 4 + s ^ 4 ≠ 0)
    (hC : 2 * a ^ 2 * t ^ 8 + 10 * a * s ^ 4 * t ^ 4 - s ^ 8 ≠ 0) :
    let sol := eulerParamSol a s t
    InEulerFamily a s t sol.1 sol.2.1 sol.2.2 := by
  have hA' : (eulerParamABC a s t).1 ≠ 0 := hA
  have hB' : (eulerParamABC a s t).2.1 ≠ 0 := hB
  have hC' : (eulerParamABC a s t).2.2 ≠ 0 := by
    simp only [eulerParamABC_snd_snd]; convert hC using 1; ring
  have heq := eulerParamSol_eq_eulerAnsatz a s t
  have hcub := (eulerCubicCond_iff _ _ _ _ _ _).mp (eulerParamABC_cubicCond a s t)
  refine ⟨(eulerParamABC a s t).1, (eulerParamABC a s t).2.1, (eulerParamABC a s t).2.2,
    hA', hB', hC', heq, ?_⟩
  rw [isEulerThreeSol_iff, congrArg Prod.fst heq, congrArg (fun p ↦ p.2.1) heq,
    congrArg (fun p ↦ p.2.2) heq, eulerAnsatz_eq hs ht hA' hB' hC', hcub,
    mul_div_cancel_right₀ a (mul_ne_zero (pow_ne_zero 2 hC') hB')]

/-- Euler's 1749 parametric triple `eulerParamSol a s t` solves `x * y * z * (x + y + z) = a`
whenever all denominators are nonzero. -/
theorem eulerParamSol_isEulerThreeSol {K : Type*} [Field K] [NeZero (2 : K)] [NeZero (3 : K)]
    {a s t : K} (hs : s ≠ 0) (ht : t ≠ 0)
    (hA : a * t ^ 4 - 2 * s ^ 4 ≠ 0) (hB : 4 * a * t ^ 4 + s ^ 4 ≠ 0)
    (hC : 2 * a ^ 2 * t ^ 8 + 10 * a * s ^ 4 * t ^ 4 - s ^ 8 ≠ 0) :
    let sol := eulerParamSol a s t
    IsEulerThreeSol a sol.1 sol.2.1 sol.2.2 :=
  (eulerParamSol_inEulerFamily hs ht hA hB hC).choose_spec.choose_spec.choose_spec.2.2.2.2

/-- Tripling `P₁` on `eulerCurve a s t` yields the explicit `3P` coordinates whenever
`a * t^4 - 2 * s^4 ≠ 0` and `2 * a^2 * t^8 + 10 * a * s^4 * t^4 - s^8 ≠ 0`. -/
theorem eulerBasePoint_triple_coords {K : Type*} [Field K] [DecidableEq K]
    [NeZero (2 : K)] [NeZero (3 : K)] {a s t : K}
    (hs : s ≠ 0) (hA : a * t ^ 4 - 2 * s ^ 4 ≠ 0)
    (hC : 2 * a ^ 2 * t ^ 8 + 10 * a * s ^ 4 * t ^ 4 - s ^ 8 ≠ 0) :
    let x₃ := 4 * (a ^ 6 * t ^ 24 + 24 * a ^ 5 * s ^ 4 * t ^ 20 +
        168 * a ^ 4 * s ^ 8 * t ^ 16 - 358 * a ^ 3 * s ^ 12 * t ^ 12 +
        1302 * a ^ 2 * s ^ 16 * t ^ 8 + 348 * a * s ^ 20 * t ^ 4 + s ^ 24) /
      (9 * s ^ 4 * (-2 * a ^ 2 * t ^ 8 - 10 * a * s ^ 4 * t ^ 4 + s ^ 8) ^ 2)
    let y₃ := 8 * (-a * t ^ 4 + 2 * s ^ 4) * (a * t ^ 4 + s ^ 4) *
      (a ^ 3 * t ^ 12 + 3 * a ^ 2 * s ^ 4 * t ^ 8 + 111 * a * s ^ 8 * t ^ 4 + s ^ 12) *
      (-a ^ 4 * t ^ 16 - 28 * a ^ 3 * s ^ 4 * t ^ 12 - 240 * a ^ 2 * s ^ 8 * t ^ 8 -
        130 * a * s ^ 12 * t ^ 4 + 2 * s ^ 16) /
      (27 * s ^ 6 * (-2 * a ^ 2 * t ^ 8 - 10 * a * s ^ 4 * t ^ 4 + s ^ 8) ^ 3)
    ∃ hns₃ : (eulerCurve a s t).toAffine.Nonsingular x₃ y₃,
      (3 : ℕ) • eulerBasePoint (a := a) (t := t) hs = Point.some _ _ hns₃ := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne 2
  have h3 : (3 : K) ≠ 0 := NeZero.ne 3
  have hn₂ : -2 * a ^ 2 * t ^ 8 - 10 * a * s ^ 4 * t ^ 4 + s ^ 8 ≠ 0 := by
    intro h; exact hC (by linear_combination -h)
  obtain ⟨hns₂, h2P⟩ := eulerBasePoint_double_coords (a := a) (t := t) hs hA
  set D := a * t ^ 4 - 2 * s ^ 4
  set Q := -2 * a ^ 2 * t ^ 8 - 10 * a * s ^ 4 * t ^ 4 + s ^ 8
  set x₁ := (eulerCurveBaseCoords a s t).1
  set y₁ := (eulerCurveBaseCoords a s t).2
  set x₂ := 4 * s ^ 4 * (7 * a ^ 2 * t ^ 8 + 26 * a * s ^ 4 * t ^ 4 + s ^ 8) / D ^ 2
  set y₂ := 24 * s ^ 6 * (4 * a * t ^ 4 + s ^ 4) *
    (2 * a ^ 2 * t ^ 8 + 10 * a * s ^ 4 * t ^ 4 - s ^ 8) / D ^ 3
  have hx₁₂ : x₁ ≠ x₂ := by
    intro h
    have hmul : x₁ * D ^ 2 = x₂ * D ^ 2 := congrArg (· * D ^ 2) h
    simp only [x₁, x₂, eulerCurveBaseCoords_fst, div_mul_cancel₀ _ (pow_ne_zero 2 hA)] at hmul
    have hzero : 12 * s ^ 4 * Q = 0 := by
      dsimp only [D, Q] at hmul ⊢
      linear_combination hmul
    have h12 : (12 : K) ≠ 0 := by
      rw [show (12 : K) = (2 : K) ^ 2 * (3 : K) by norm_num]
      exact mul_ne_zero (pow_ne_zero 2 h2) h3
    exact mul_ne_zero (mul_ne_zero h12 (pow_ne_zero 4 hs)) hn₂ hzero
  have h3P : (3 : ℕ) • eulerBasePoint (a := a) (t := t) hs =
      Point.some _ _ (nonsingular_add (eulerBasePoint_nonsingular hs) hns₂
        fun hxy ↦ hx₁₂ hxy.1) := by
    rw [show (3 : ℕ) = 1 + 2 by rfl, add_nsmul, one_nsmul, h2P]
    exact Point.add_of_X_ne hx₁₂
  set den₂ := 3 * s ^ 2 * (-a * t ^ 4 + 2 * s ^ 4) * Q
  set m := 2 * (a ^ 4 * t ^ 16 + 16 * a ^ 3 * s ^ 4 * t ^ 12 +
    150 * a ^ 2 * s ^ 8 * t ^ 8 - 14 * a * s ^ 12 * t ^ 4 + 13 * s ^ 16) / den₂
  have hden₂ : den₂ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero h3 (pow_ne_zero 2 hs))
      (by intro h; exact hA (by linear_combination -h))) hn₂
  have hslope : (eulerCurve a s t).toAffine.slope x₁ x₂ y₁ y₂ = m := by
    rw [slope_of_X_ne hx₁₂, div_eq_div_iff (sub_ne_zero.mpr hx₁₂) hden₂]
    apply mul_right_cancel₀ (pow_ne_zero 3 hA)
    dsimp only [x₁, y₁, x₂, y₂, m, den₂, eulerCurveBaseCoords_fst, eulerCurveBaseCoords_snd]
    have hx₂D : (4 * s ^ 4 * (7 * a ^ 2 * t ^ 8 + 26 * a * s ^ 4 * t ^ 4 + s ^ 8) / D ^ 2) *
        D ^ 3 = 4 * s ^ 4 * (7 * a ^ 2 * t ^ 8 + 26 * a * s ^ 4 * t ^ 4 + s ^ 8) * D := by
      rw [show D ^ 3 = D ^ 2 * D by ring, ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero 2 hA)]
    have hy₂D : (24 * s ^ 6 * (4 * a * t ^ 4 + s ^ 4) *
        (2 * a ^ 2 * t ^ 8 + 10 * a * s ^ 4 * t ^ 4 - s ^ 8) / D ^ 3) * D ^ 3 =
        24 * s ^ 6 * (4 * a * t ^ 4 + s ^ 4) *
          (2 * a ^ 2 * t ^ 8 + 10 * a * s ^ 4 * t ^ 4 - s ^ 8) :=
      div_mul_cancel₀ _ (pow_ne_zero 3 hA)
    calc
      (16 * s ^ 6 - 8 * s ^ 2 * a * t ^ 4 -
          24 * s ^ 6 * (4 * a * t ^ 4 + s ^ 4) *
            (2 * a ^ 2 * t ^ 8 + 10 * a * s ^ 4 * t ^ 4 - s ^ 8) / D ^ 3) *
        (3 * s ^ 2 * (-a * t ^ 4 + 2 * s ^ 4) * Q) * D ^ 3
      _ = ((16 * s ^ 6 - 8 * s ^ 2 * a * t ^ 4) * D ^ 3 -
            (24 * s ^ 6 * (4 * a * t ^ 4 + s ^ 4) *
              (2 * a ^ 2 * t ^ 8 + 10 * a * s ^ 4 * t ^ 4 - s ^ 8) / D ^ 3) * D ^ 3) *
          (3 * s ^ 2 * (-a * t ^ 4 + 2 * s ^ 4) * Q) := by ring
      _ = 2 * (a ^ 4 * t ^ 16 + 16 * a ^ 3 * s ^ 4 * t ^ 12 + 150 * a ^ 2 * s ^ 8 * t ^ 8 -
            14 * a * s ^ 12 * t ^ 4 + 13 * s ^ 16) *
          (4 * s ^ 4 * D ^ 3 -
            4 * s ^ 4 * (7 * a ^ 2 * t ^ 8 + 26 * a * s ^ 4 * t ^ 4 + s ^ 8) * D) := by
          rw [hy₂D]; dsimp only [D, Q]; ring
      _ = 2 * (a ^ 4 * t ^ 16 + 16 * a ^ 3 * s ^ 4 * t ^ 12 + 150 * a ^ 2 * s ^ 8 * t ^ 8 -
            14 * a * s ^ 12 * t ^ 4 + 13 * s ^ 16) *
          (4 * s ^ 4 -
            4 * s ^ 4 * (7 * a ^ 2 * t ^ 8 + 26 * a * s ^ 4 * t ^ 4 + s ^ 8) / D ^ 2) *
          D ^ 3 := by
          rw [← hx₂D]; ring
  set N₃ := 4 * (a ^ 6 * t ^ 24 + 24 * a ^ 5 * s ^ 4 * t ^ 20 +
    168 * a ^ 4 * s ^ 8 * t ^ 16 - 358 * a ^ 3 * s ^ 12 * t ^ 12 +
    1302 * a ^ 2 * s ^ 16 * t ^ 8 + 348 * a * s ^ 20 * t ^ 4 + s ^ 24)
  have hx_eq : (eulerCurve a s t).toAffine.addX x₁ x₂
      ((eulerCurve a s t).toAffine.slope x₁ x₂ y₁ y₂) = N₃ / (9 * s ^ 4 * Q ^ 2) := by
    rw [addX, hslope]
    apply mul_right_cancel₀ (mul_ne_zero (pow_ne_zero 2 hA) (pow_ne_zero 2 hden₂))
    have hm_mul : m ^ 2 * den₂ ^ 2 =
        (2 * (a ^ 4 * t ^ 16 + 16 * a ^ 3 * s ^ 4 * t ^ 12 + 150 * a ^ 2 * s ^ 8 * t ^ 8 -
          14 * a * s ^ 12 * t ^ 4 + 13 * s ^ 16)) ^ 2 := by
      dsimp only [m]; rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hden₂)]
    have hm1_mul : m * den₂ =
        2 * (a ^ 4 * t ^ 16 + 16 * a ^ 3 * s ^ 4 * t ^ 12 + 150 * a ^ 2 * s ^ 8 * t ^ 8 -
          14 * a * s ^ 12 * t ^ 4 + 13 * s ^ 16) := by
      dsimp only [m]; exact div_mul_cancel₀ _ hden₂
    have hx₂_mul : x₂ * D ^ 2 =
        4 * s ^ 4 * (7 * a ^ 2 * t ^ 8 + 26 * a * s ^ 4 * t ^ 4 + s ^ 8) := by
      dsimp only [x₂]; exact div_mul_cancel₀ _ (pow_ne_zero 2 hA)
    have hden₂_sq : den₂ ^ 2 = 9 * s ^ 4 * Q ^ 2 * D ^ 2 := by
      dsimp only [den₂, D, Q]; ring
    have hN₃_mul : (N₃ / (9 * s ^ 4 * Q ^ 2)) * (D ^ 2 * den₂ ^ 2) = N₃ * D ^ 4 := by
      rw [hden₂_sq, show D ^ 2 * (9 * s ^ 4 * Q ^ 2 * D ^ 2) =
        (9 * s ^ 4 * Q ^ 2) * D ^ 4 by ring, ← mul_assoc,
        div_mul_cancel₀ _ (mul_ne_zero (mul_ne_zero
          (by rw [show (9 : K) = (3 : K) ^ 2 by norm_num]; exact pow_ne_zero 2 h3)
          (pow_ne_zero 4 hs)) (pow_ne_zero 2 hn₂))]
    simp only [x₁, eulerCurve_a₁, eulerCurve_a₂, eulerCurveBaseCoords_fst]
    calc
      (m ^ 2 + -4 * s ^ 2 * m - -4 * s ^ 4 - 4 * s ^ 4 - x₂) * (D ^ 2 * den₂ ^ 2)
      _ = (m ^ 2 * den₂ ^ 2) * D ^ 2 +
            (-4 * s ^ 2) * (m * den₂) * den₂ * D ^ 2 -
            (x₂ * D ^ 2) * den₂ ^ 2 := by ring
      _ = N₃ * D ^ 4 := by
          rw [hm_mul, hm1_mul, hx₂_mul]; dsimp only [N₃, den₂, D, Q]; ring
      _ = (N₃ / (9 * s ^ 4 * Q ^ 2)) * (D ^ 2 * den₂ ^ 2) := hN₃_mul.symm
  have hy_eq : (eulerCurve a s t).toAffine.addY x₁ x₂ y₁
      ((eulerCurve a s t).toAffine.slope x₁ x₂ y₁ y₂) =
      8 * (-a * t ^ 4 + 2 * s ^ 4) * (a * t ^ 4 + s ^ 4) *
        (a ^ 3 * t ^ 12 + 3 * a ^ 2 * s ^ 4 * t ^ 8 + 111 * a * s ^ 8 * t ^ 4 + s ^ 12) *
        (-a ^ 4 * t ^ 16 - 28 * a ^ 3 * s ^ 4 * t ^ 12 - 240 * a ^ 2 * s ^ 8 * t ^ 8 -
          130 * a * s ^ 12 * t ^ 4 + 2 * s ^ 16) /
        (27 * s ^ 6 * Q ^ 3) := by
    rw [addY, negY, negAddY, hx_eq, hslope]
    apply mul_right_cancel₀ (pow_ne_zero 3 hden₂)
    have h9Q : 9 * s ^ 4 * Q ^ 2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero
        (by rw [show (9 : K) = (3 : K) ^ 2 by norm_num]; exact pow_ne_zero 2 h3)
        (pow_ne_zero 4 hs)) (pow_ne_zero 2 hn₂)
    have h27Q : 27 * s ^ 6 * Q ^ 3 ≠ 0 :=
      mul_ne_zero (mul_ne_zero
        (by rw [show (27 : K) = (3 : K) ^ 3 by norm_num]; exact pow_ne_zero 3 h3)
        (pow_ne_zero 6 hs)) (pow_ne_zero 3 hn₂)
    have hden₂_sq : den₂ ^ 2 = 9 * s ^ 4 * Q ^ 2 * (-a * t ^ 4 + 2 * s ^ 4) ^ 2 := by
      dsimp only [den₂]; ring
    have hden₂_cube : den₂ ^ 3 = 27 * s ^ 6 * (-a * t ^ 4 + 2 * s ^ 4) ^ 3 * Q ^ 3 := by
      dsimp only [den₂]; ring
    have hx₃_mul : (N₃ / (9 * s ^ 4 * Q ^ 2)) * den₂ ^ 2 =
        N₃ * (-a * t ^ 4 + 2 * s ^ 4) ^ 2 := by
      rw [hden₂_sq, ← mul_assoc, div_mul_cancel₀ _ h9Q]
    have hm_mul : m * den₂ =
        2 * (a ^ 4 * t ^ 16 + 16 * a ^ 3 * s ^ 4 * t ^ 12 + 150 * a ^ 2 * s ^ 8 * t ^ 8 -
          14 * a * s ^ 12 * t ^ 4 + 13 * s ^ 16) := by
      dsimp only [m]; exact div_mul_cancel₀ _ hden₂
    have hy₃_mul :
        (8 * (-a * t ^ 4 + 2 * s ^ 4) * (a * t ^ 4 + s ^ 4) *
          (a ^ 3 * t ^ 12 + 3 * a ^ 2 * s ^ 4 * t ^ 8 + 111 * a * s ^ 8 * t ^ 4 + s ^ 12) *
          (-a ^ 4 * t ^ 16 - 28 * a ^ 3 * s ^ 4 * t ^ 12 - 240 * a ^ 2 * s ^ 8 * t ^ 8 -
            130 * a * s ^ 12 * t ^ 4 + 2 * s ^ 16) / (27 * s ^ 6 * Q ^ 3)) * den₂ ^ 3 =
        8 * (-a * t ^ 4 + 2 * s ^ 4) ^ 4 * (a * t ^ 4 + s ^ 4) *
          (a ^ 3 * t ^ 12 + 3 * a ^ 2 * s ^ 4 * t ^ 8 + 111 * a * s ^ 8 * t ^ 4 + s ^ 12) *
          (-a ^ 4 * t ^ 16 - 28 * a ^ 3 * s ^ 4 * t ^ 12 - 240 * a ^ 2 * s ^ 8 * t ^ 8 -
            130 * a * s ^ 12 * t ^ 4 + 2 * s ^ 16) := by
      rw [hden₂_cube, show 27 * s ^ 6 * (-a * t ^ 4 + 2 * s ^ 4) ^ 3 * Q ^ 3 =
        (27 * s ^ 6 * Q ^ 3) * (-a * t ^ 4 + 2 * s ^ 4) ^ 3 by ring,
        ← mul_assoc, div_mul_cancel₀ _ h27Q]
      ring
    simp only [x₁, y₁, eulerCurve_a₁, eulerCurve_a₃,
      eulerCurveBaseCoords_fst, eulerCurveBaseCoords_snd]
    calc
      (-(m * (N₃ / (9 * s ^ 4 * Q ^ 2) - 4 * s ^ 4) + (16 * s ^ 6 - 8 * s ^ 2 * a * t ^ 4)) -
          -4 * s ^ 2 * (N₃ / (9 * s ^ 4 * Q ^ 2)) - 8 * s ^ 2 * a * t ^ 4) * den₂ ^ 3
      _ = -(m * den₂) * ((N₃ / (9 * s ^ 4 * Q ^ 2)) * den₂ ^ 2 - 4 * s ^ 4 * den₂ ^ 2) -
            (16 * s ^ 6 - 8 * s ^ 2 * a * t ^ 4) * den₂ ^ 3 +
            4 * s ^ 2 * ((N₃ / (9 * s ^ 4 * Q ^ 2)) * den₂ ^ 2) * den₂ -
            8 * s ^ 2 * a * t ^ 4 * den₂ ^ 3 := by ring
      _ = 8 * (-a * t ^ 4 + 2 * s ^ 4) ^ 4 * (a * t ^ 4 + s ^ 4) *
          (a ^ 3 * t ^ 12 + 3 * a ^ 2 * s ^ 4 * t ^ 8 + 111 * a * s ^ 8 * t ^ 4 + s ^ 12) *
          (-a ^ 4 * t ^ 16 - 28 * a ^ 3 * s ^ 4 * t ^ 12 - 240 * a ^ 2 * s ^ 8 * t ^ 8 -
            130 * a * s ^ 12 * t ^ 4 + 2 * s ^ 16) := by
          rw [hx₃_mul, hm_mul]; dsimp only [N₃, den₂, Q]; ring
      _ = (8 * (-a * t ^ 4 + 2 * s ^ 4) * (a * t ^ 4 + s ^ 4) *
            (a ^ 3 * t ^ 12 + 3 * a ^ 2 * s ^ 4 * t ^ 8 + 111 * a * s ^ 8 * t ^ 4 + s ^ 12) *
            (-a ^ 4 * t ^ 16 - 28 * a ^ 3 * s ^ 4 * t ^ 12 - 240 * a ^ 2 * s ^ 8 * t ^ 8 -
              130 * a * s ^ 12 * t ^ 4 + 2 * s ^ 16) / (27 * s ^ 6 * Q ^ 3)) * den₂ ^ 3 :=
          hy₃_mul.symm
  have hns₃ := nonsingular_add (eulerBasePoint_nonsingular (a := a) (t := t) hs) hns₂
    fun hxy ↦ hx₁₂ hxy.1
  rw [hx_eq, hy_eq] at hns₃
  refine ⟨hns₃, h3P.trans ?_⟩
  rw [Point.some.injEq]
  exact ⟨hx_eq, hy_eq⟩

/-- The higher-degree parametric triple `eulerThreePSol a s t` derived from `3 • P₁` solves
`x * y * z * (x + y + z) = a` and belongs to `InEulerFamily a s t` whenever all six polynomial
factors are nonzero. -/
theorem eulerThreePSol_inEulerFamily {K : Type*} [Field K] [NeZero (2 : K)] [NeZero (3 : K)]
    {a s t : K} (hs : s ≠ 0) (ht : t ≠ 0)
    (hn₁ : -2 * s ^ 4 + a * t ^ 4 ≠ 0)
    (hn₂ : -s ^ 8 + 10 * a * t ^ 4 * s ^ 4 + 2 * a ^ 2 * t ^ 8 ≠ 0)
    (hn₃ : a ^ 2 * t ^ 8 - 5 * s ^ 8 + 14 * a * t ^ 4 * s ^ 4 ≠ 0)
    (hd₁ : a * t ^ 4 + s ^ 4 ≠ 0)
    (hd₂ : a ^ 3 * t ^ 12 + 3 * s ^ 4 * a ^ 2 * t ^ 8 + 111 * a * t ^ 4 * s ^ 8 + s ^ 12 ≠ 0)
    (hd₃ : a ^ 6 * t ^ 24 + 6 * s ^ 4 * a ^ 5 * t ^ 20 - 255 * s ^ 8 * a ^ 4 * t ^ 16 -
      790 * a ^ 3 * t ^ 12 * s ^ 12 - 2253 * a ^ 2 * t ^ 8 * s ^ 16 -
      264 * s ^ 20 * a * t ^ 4 + s ^ 24 ≠ 0) :
    let sol := eulerThreePSol a s t
    InEulerFamily a s t sol.1 sol.2.1 sol.2.2 := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne 2
  have h3 : (3 : K) ≠ 0 := NeZero.ne 3
  set n₁ := -2 * s ^ 4 + a * t ^ 4
  set n₂ := -s ^ 8 + 10 * a * t ^ 4 * s ^ 4 + 2 * a ^ 2 * t ^ 8
  set n₃ := a ^ 2 * t ^ 8 - 5 * s ^ 8 + 14 * a * t ^ 4 * s ^ 4
  set d₁ := a * t ^ 4 + s ^ 4
  set d₂ := a ^ 3 * t ^ 12 + 3 * s ^ 4 * a ^ 2 * t ^ 8 + 111 * a * t ^ 4 * s ^ 8 + s ^ 12
  set d₃ := a ^ 6 * t ^ 24 + 6 * s ^ 4 * a ^ 5 * t ^ 20 - 255 * s ^ 8 * a ^ 4 * t ^ 16 -
    790 * a ^ 3 * t ^ 12 * s ^ 12 - 2253 * a ^ 2 * t ^ 8 * s ^ 16 -
    264 * s ^ 20 * a * t ^ 4 + s ^ 24
  set A := -3 * s ^ 4 * n₁ * n₂ * n₃
  set B := n₃ * d₁ * d₂
  set C := 3 * s ^ 4 * d₃
  have hA : A ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero
    (mul_ne_zero (neg_ne_zero.mpr h3) (pow_ne_zero 4 hs)) hn₁) hn₂) hn₃
  have hB : B ≠ 0 := mul_ne_zero (mul_ne_zero hn₃ hd₁) hd₂
  have hC : C ≠ 0 := mul_ne_zero (mul_ne_zero h3 (pow_ne_zero 4 hs)) hd₃
  have heq : eulerThreePSol a s t = eulerAnsatz a s t A B C := by
    rw [eulerThreePSol_def]
    ext
    · simp only [eulerAnsatz_fst, A, B, C]
      rw [div_eq_div_iff (mul_ne_zero (mul_ne_zero hd₁ hd₂) hd₃) (mul_ne_zero hB hC)]
      simp only [B, C]; ring
    · simp only [eulerAnsatz_snd_fst, A, B, C]
      have h6 : (6 : K) ≠ 0 := by
        have : (6 : K) = (2 : K) * (3 : K) := by norm_num
        rw [this]; exact mul_ne_zero h2 h3
      rw [div_eq_div_iff
        (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
          h6 (pow_ne_zero 3 hs)) ht) hn₁) hn₂) hd₃)
        (mul_ne_zero (mul_ne_zero (mul_ne_zero h2 ht) hA) hC)]
      simp only [A, C]; ring
    · simp only [eulerAnsatz_snd_snd, A, B, C]
      rw [div_eq_div_iff
        (mul_ne_zero (mul_ne_zero (mul_ne_zero hn₃ ht) hd₁) hd₂)
        (mul_ne_zero (mul_ne_zero (mul_ne_zero h3 (pow_ne_zero 3 hs)) ht) hB)]
      simp only [B]; ring
  have hcub : 36 * a * s ^ 4 * t ^ 4 * A ^ 3 + 9 * s ^ 8 * B ^ 3 + 4 * C ^ 2 * A = C ^ 2 * B := by
    simp only [A, B, C, n₁, n₂, n₃, d₁, d₂, d₃]; ring
  refine ⟨A, B, C, hA, hB, hC, heq, ?_⟩
  rw [isEulerThreeSol_iff, congrArg Prod.fst heq, congrArg (fun p ↦ p.2.1) heq,
    congrArg (fun p ↦ p.2.2) heq, eulerAnsatz_eq hs ht hA hB hC, hcub,
    mul_div_cancel_right₀ a (mul_ne_zero (pow_ne_zero 2 hC) hB)]

/-- The higher-degree parametric triple `eulerThreePSol a s t` solves
`x * y * z * (x + y + z) = a` whenever all six polynomial factors are nonzero. -/
theorem eulerThreePSol_isEulerThreeSol {K : Type*} [Field K] [NeZero (2 : K)] [NeZero (3 : K)]
    {a s t : K} (hs : s ≠ 0) (ht : t ≠ 0)
    (hn₁ : -2 * s ^ 4 + a * t ^ 4 ≠ 0)
    (hn₂ : -s ^ 8 + 10 * a * t ^ 4 * s ^ 4 + 2 * a ^ 2 * t ^ 8 ≠ 0)
    (hn₃ : a ^ 2 * t ^ 8 - 5 * s ^ 8 + 14 * a * t ^ 4 * s ^ 4 ≠ 0)
    (hd₁ : a * t ^ 4 + s ^ 4 ≠ 0)
    (hd₂ : a ^ 3 * t ^ 12 + 3 * s ^ 4 * a ^ 2 * t ^ 8 + 111 * a * t ^ 4 * s ^ 8 + s ^ 12 ≠ 0)
    (hd₃ : a ^ 6 * t ^ 24 + 6 * s ^ 4 * a ^ 5 * t ^ 20 - 255 * s ^ 8 * a ^ 4 * t ^ 16 -
      790 * a ^ 3 * t ^ 12 * s ^ 12 - 2253 * a ^ 2 * t ^ 8 * s ^ 16 -
      264 * s ^ 20 * a * t ^ 4 + s ^ 24 ≠ 0) :
    let sol := eulerThreePSol a s t
    IsEulerThreeSol a sol.1 sol.2.1 sol.2.2 := by
  rcases eulerThreePSol_inEulerFamily hs ht hn₁ hn₂ hn₃ hd₁ hd₂ hd₃ with
    ⟨_, _, _, _, _, _, _, h⟩
  exact h

end Papers.arxiv_2209_08157
