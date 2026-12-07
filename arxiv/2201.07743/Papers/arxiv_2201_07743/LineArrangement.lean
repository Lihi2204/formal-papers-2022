module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard Evan Schwartz, "Conway's Nightmare:
   Brahmagupta and Butterflies", arXiv:2201.07743 (v4), https://arxiv.org/abs/2201.07743.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_07743.PythagoreanMorphing
public import Papers.arxiv_2201_07743.CyclicQuad
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

import Mathlib.Geometry.Euclidean.Angle.Oriented.Rotation
import TauCeti.Analysis.InnerProductSpace.TwoDim

/-!
# The Line Arrangement Space $L(\rho, \sigma) \cong \mathbb{R}^2$ and Butterfly Degenerations

This module formalizes the 4-line arrangement construction of Richard Evan Schwartz's
*Conway's Nightmare: Brahmagupta and Butterflies* (`arXiv:2201.07743v4`, `brahma.tex`
lines 185--207 and 226--240, Figure `pic1.eps` panels 3--4):

* **The 4-line arrangement `L(ρ, σ)` parametrized by `(x, y) ∈ ℝ²`**: four lines
  `ℓ_a, ℓ_b, ℓ_c, ℓ_d` with slopes `ρ, σ, -ρ, -σ` such that `ℓ_a ∩ ℓ_c = (0, 0)` and
  `ℓ_b ∩ ℓ_d = (x, y)`. For `σ ^ 2 ≠ ρ ^ 2`, their pairwise intersections define a `4`-gon
  `arrangementQuad ρ σ x y : Polygon (EuclideanSpace ℝ (Fin 2)) 4` whose vertices lie on a common
  circle (`IsCospherical`) for every `(x, y) ∈ ℝ²`, and whose reversal lies in `IsConvexCyclicQuad`
  throughout the convex chamber `0 < ρ < σ`, `0 < x`, `ρ * x < y < σ * x` with interior angles
  determined purely by `Real.arctan ρ` and `Real.arctan σ`.
* **Linearity of signed side lengths**: the signed lengths `a(x, y), b(x, y), c(x, y), d(x, y)`
  along unit vectors on `ℓ_a, ℓ_b, ℓ_c, ℓ_d` are homogeneous linear functions of `(x, y)`,
  strictly positive and equal to the metric edge lengths in the convex chamber.
* **Degree-2 signed area and degree-4 Brahmagupta polynomial**: `A(x, y)` is quadratic in
  `(x, y)` and `B ^ 2(x, y) = (s - a)(s - b)(s - c)(s - d)` is quartic, satisfying
  `B ^ 2(x, y) = A(x, y) ^ 2` everywhere on `ℝ²`.
* **Butterfly degenerations (`x * y = 0`)**: along the coordinate axes `x = 0` or `y = 0`, the
  quadrilateral degenerates into two symmetric triangles meeting at `(x, y)` (a butterfly), with
  `A(x, y) = 0`, `|a| = |c|`, `|b| = |d|`, `a * b = -c * d`, and two linear factors of `B ^ 2`
  vanishing simultaneously.

## Main declarations

* `Papers.arxiv_2201_07743.arrangementQuad`: the `4`-gon in `L(ρ, σ)` associated to `(x, y)`.
* `Papers.arxiv_2201_07743.isCospherical_arrangementQuad`: cosphericality for `σ ^ 2 ≠ ρ ^ 2`.
* `Papers.arxiv_2201_07743.isConvexCyclicQuad_arrangementQuad_reverse`: strict positive convexity
  and cosphericality of `(arrangementQuad ρ σ x y).reverse` in the convex chamber.
* `Papers.arxiv_2201_07743.interiorAngle_arrangementQuad_reverse`: exact interior angles of
  `(arrangementQuad ρ σ x y).reverse` in terms of `Real.arctan ρ` and `Real.arctan σ`.
* `Papers.arxiv_2201_07743.signedSideA`, `signedSideB`, `signedSideC`, `signedSideD`: linear
  signed side-length functions on `L(ρ, σ) ≅ ℝ²`.
* `Papers.arxiv_2201_07743.signedArea_arrangementQuad`: `A(x, y) ∝ x * y`.
* `Papers.arxiv_2201_07743.butterfly_degeneration_of_mul_eq_zero`: butterfly vanishing and
  side-length pairing along `x * y = 0`.
* `Papers.arxiv_2201_07743.arrangement_brahmagupta_poly_eq`: `B ^ 2(x, y) = A(x, y) ^ 2` on `ℝ²`.

## Source correspondence

* `brahma.tex` lines 185--207 and 226--240 (`pic1.eps` panels 3--4):
  `arrangementQuad`, `arrangementQuad_mem_lines`, `isCospherical_arrangementQuad`,
  `signedSideA`, `signedSideB`, `signedSideC`, `signedSideD`,
  `signedSides_pos_of_chamber`, `signedArea_arrangementQuad`,
  `butterfly_degeneration_of_mul_eq_zero`, `arrangement_brahmagupta_poly_eq`,
  `arrangementQuad_brahmagupta_of_chamber`, `isConvexCyclicQuad_arrangementQuad_reverse`,
  `interiorAngle_arrangementQuad_reverse`.

## Formalization Notes

None.
-/

public section

open EuclideanGeometry
open scoped Real RealInnerProductSpace

namespace Papers.arxiv_2201_07743

private lemma inner_fin2 (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [Fin.isValue, RCLike.inner_apply, conj_trivial]
  ring

/-! ### The 4-Line Arrangement `L(ρ, σ)` and Its Vertices -/

/-- The `4`-gon `Q(x, y)` in `L(ρ, σ)` determined by the lines `ℓ_a : Y = ρ X`,
`ℓ_c : Y = -ρ X` (intersecting at `(0, 0)`) and `ℓ_b : Y - y = σ (X - x)`,
`ℓ_d : Y - y = -σ (X - x)` (intersecting at `(x, y)`), ordered as
`P₀ = ℓ_a ∩ ℓ_b`, `P₁ = ℓ_a ∩ ℓ_d`, `P₂ = ℓ_c ∩ ℓ_d`, `P₃ = ℓ_c ∩ ℓ_b`. -/
noncomputable def arrangementQuad (ρ σ x y : ℝ) :
    Polygon (EuclideanSpace ℝ (Fin 2)) 4 :=
  ⟨![!₂[(σ * x - y) / (σ - ρ), ρ * ((σ * x - y) / (σ - ρ))],
     !₂[(σ * x + y) / (σ + ρ), ρ * ((σ * x + y) / (σ + ρ))],
     !₂[(σ * x + y) / (σ - ρ), -ρ * ((σ * x + y) / (σ - ρ))],
     !₂[(σ * x - y) / (σ + ρ), -ρ * ((σ * x - y) / (σ + ρ))]]⟩

/-- Vertex `0` (`ℓ_a ∩ ℓ_b`) of `arrangementQuad ρ σ x y`. -/
@[simp, grind =] theorem arrangementQuad_zero (ρ σ x y : ℝ) :
    arrangementQuad ρ σ x y 0 = !₂[(σ * x - y) / (σ - ρ), ρ * ((σ * x - y) / (σ - ρ))] := by
  rfl

/-- Vertex `1` (`ℓ_a ∩ ℓ_d`) of `arrangementQuad ρ σ x y`. -/
@[simp, grind =] theorem arrangementQuad_one (ρ σ x y : ℝ) :
    arrangementQuad ρ σ x y 1 = !₂[(σ * x + y) / (σ + ρ), ρ * ((σ * x + y) / (σ + ρ))] := by
  rfl

/-- Vertex `2` (`ℓ_c ∩ ℓ_d`) of `arrangementQuad ρ σ x y`. -/
@[simp, grind =] theorem arrangementQuad_two (ρ σ x y : ℝ) :
    arrangementQuad ρ σ x y 2 = !₂[(σ * x + y) / (σ - ρ), -ρ * ((σ * x + y) / (σ - ρ))] := by
  rfl

/-- Vertex `3` (`ℓ_c ∩ ℓ_b`) of `arrangementQuad ρ σ x y`. -/
@[simp, grind =] theorem arrangementQuad_three (ρ σ x y : ℝ) :
    arrangementQuad ρ σ x y 3 = !₂[(σ * x - y) / (σ + ρ), -ρ * ((σ * x - y) / (σ + ρ))] := by
  rfl

/-- When `σ ^ 2 ≠ ρ ^ 2`, the four vertices of `arrangementQuad ρ σ x y` satisfy the line
equations of `ℓ_a : Y = ρ X`, `ℓ_b : Y - y = σ (X - x)`, `ℓ_c : Y = -ρ X`, and
`ℓ_d : Y - y = -σ (X - x)`. -/
theorem arrangementQuad_mem_lines {ρ σ : ℝ} (h : σ ^ 2 ≠ ρ ^ 2) (x y : ℝ) :
    let Q := arrangementQuad ρ σ x y
    (Q 0 1 = ρ * Q 0 0 ∧ Q 1 1 = ρ * Q 1 0) ∧
      (Q 0 1 - y = σ * (Q 0 0 - x) ∧ Q 3 1 - y = σ * (Q 3 0 - x)) ∧
      (Q 2 1 = -ρ * Q 2 0 ∧ Q 3 1 = -ρ * Q 3 0) ∧
      (Q 1 1 - y = -σ * (Q 1 0 - x) ∧ Q 2 1 - y = -σ * (Q 2 0 - x)) := by
  have hsub : σ - ρ ≠ 0 := fun h0 ↦ h (by linear_combination (σ + ρ) * h0)
  have hadd : σ + ρ ≠ 0 := fun h0 ↦ h (by linear_combination (σ - ρ) * h0)
  dsimp only
  simp only [Fin.isValue, arrangementQuad_zero, arrangementQuad_one, arrangementQuad_two,
    arrangementQuad_three, Matrix.cons_val_zero, Matrix.cons_val_one]
  refine ⟨⟨trivial, trivial⟩, ⟨?_, ?_⟩, ⟨trivial, trivial⟩, ⟨?_, ?_⟩⟩
  · field_simp [hsub]; ring
  · field_simp [hadd]; ring
  · field_simp [hadd]; ring
  · field_simp [hsub]; ring

/-- **Universal cosphericality in `L(ρ, σ)`**: for any slopes `ρ, σ` with `σ ^ 2 ≠ ρ ^ 2` and any
`(x, y) ∈ ℝ²`, all four vertices of `arrangementQuad ρ σ x y` lie on a common circle. -/
theorem isCospherical_arrangementQuad {ρ σ : ℝ} (h : σ ^ 2 ≠ ρ ^ 2) (x y : ℝ) :
    (arrangementQuad ρ σ x y).IsCospherical := by
  have hsub : σ - ρ ≠ 0 := fun h0 ↦ h (by linear_combination (σ + ρ) * h0)
  have hadd : σ + ρ ≠ 0 := fun h0 ↦ h (by linear_combination (σ - ρ) * h0)
  let cx : ℝ := (1 + ρ ^ 2) * σ ^ 2 * x / (σ ^ 2 - ρ ^ 2)
  let cy : ℝ := -(1 + ρ ^ 2) * y / (σ ^ 2 - ρ ^ 2)
  let rSq : ℝ :=
    (1 + ρ ^ 2) * (1 + σ ^ 2) * (ρ ^ 2 * σ ^ 2 * x ^ 2 + y ^ 2) / (σ ^ 2 - ρ ^ 2) ^ 2
  have hrSq_nonneg : 0 ≤ rSq := by
    dsimp only [rSq]
    positivity
  refine ⟨!₂[cx, cy], Real.sqrt rSq, ?_⟩
  rintro p ⟨i, rfl⟩
  have hdistSq : dist (arrangementQuad ρ σ x y i) !₂[cx, cy] ^ 2 = Real.sqrt rSq ^ 2 := by
    rw [Real.sq_sqrt hrSq_nonneg, dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    fin_cases i <;>
      · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
          arrangementQuad_zero, arrangementQuad_one, arrangementQuad_two, arrangementQuad_three,
          PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        dsimp only [cx, cy, rSq]
        have hfac : σ ^ 2 - ρ ^ 2 = (σ - ρ) * (σ + ρ) := by ring
        rw [hfac]
        field_simp [hsub, hadd]
        ring
  exact (sq_eq_sq₀ dist_nonneg (Real.sqrt_nonneg _)).mp hdistSq

/-! ### Unit Direction Vectors and Linear Signed Side Lengths -/

/-- Unit direction vector `(1 / √(1 + ρ ^ 2), ρ / √(1 + ρ ^ 2))` along line `ℓ_a`. -/
noncomputable def unitDirA (ρ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[1 / Real.sqrt (1 + ρ ^ 2), ρ / Real.sqrt (1 + ρ ^ 2)]

/-- Unit direction vector `(1 / √(1 + σ ^ 2), σ / √(1 + σ ^ 2))` along line `ℓ_b`. -/
noncomputable def unitDirB (σ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[1 / Real.sqrt (1 + σ ^ 2), σ / Real.sqrt (1 + σ ^ 2)]

/-- Unit direction vector `(-1 / √(1 + ρ ^ 2), ρ / √(1 + ρ ^ 2))` along line `ℓ_c`. -/
noncomputable def unitDirC (ρ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[-1 / Real.sqrt (1 + ρ ^ 2), ρ / Real.sqrt (1 + ρ ^ 2)]

/-- Unit direction vector `(1 / √(1 + σ ^ 2), -σ / √(1 + σ ^ 2))` along line `ℓ_d`. -/
noncomputable def unitDirD (σ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[1 / Real.sqrt (1 + σ ^ 2), -σ / Real.sqrt (1 + σ ^ 2)]

private lemma norm_unitDir_of_sq {u : EuclideanSpace ℝ (Fin 2)} (hsq : ‖u‖ ^ 2 = 1) :
    ‖u‖ = 1 :=
  (sq_eq_sq₀ (norm_nonneg u) zero_le_one).mp (by simpa using hsq)

/-- `unitDirA ρ` has Euclidean norm `1`. -/
theorem norm_unitDirA (ρ : ℝ) : ‖unitDirA ρ‖ = 1 := by
  refine norm_unitDir_of_sq ?_
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp only [Fin.isValue, unitDirA, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hp : 0 < 1 + ρ ^ 2 := by positivity
  rw [div_pow, div_pow, Real.sq_sqrt (le_of_lt hp), ← add_div, one_pow, div_self (ne_of_gt hp)]

/-- `unitDirB σ` has Euclidean norm `1`. -/
theorem norm_unitDirB (σ : ℝ) : ‖unitDirB σ‖ = 1 := by
  refine norm_unitDir_of_sq ?_
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp only [Fin.isValue, unitDirB, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hp : 0 < 1 + σ ^ 2 := by positivity
  rw [div_pow, div_pow, Real.sq_sqrt (le_of_lt hp), ← add_div, one_pow, div_self (ne_of_gt hp)]

/-- `unitDirC ρ` has Euclidean norm `1`. -/
theorem norm_unitDirC (ρ : ℝ) : ‖unitDirC ρ‖ = 1 := by
  refine norm_unitDir_of_sq ?_
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp only [Fin.isValue, unitDirC, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hp : 0 < 1 + ρ ^ 2 := by positivity
  rw [div_pow, div_pow, Real.sq_sqrt (le_of_lt hp), ← add_div]
  have hnum : (-1 : ℝ) ^ 2 + ρ ^ 2 = 1 + ρ ^ 2 := by ring
  rw [hnum, div_self (ne_of_gt hp)]

/-- `unitDirD σ` has Euclidean norm `1`. -/
theorem norm_unitDirD (σ : ℝ) : ‖unitDirD σ‖ = 1 := by
  refine norm_unitDir_of_sq ?_
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp only [Fin.isValue, unitDirD, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hp : 0 < 1 + σ ^ 2 := by positivity
  rw [div_pow, div_pow, Real.sq_sqrt (le_of_lt hp), ← add_div]
  have hnum : (1 : ℝ) ^ 2 + (-σ) ^ 2 = 1 + σ ^ 2 := by ring
  rw [hnum, div_self (ne_of_gt hp)]

/-- Signed side length `a(x, y)` along `ℓ_a` from `P₀` to `P₁`. -/
noncomputable def signedSideA (ρ σ x y : ℝ) : ℝ :=
  signedDistance (unitDirA ρ) (arrangementQuad ρ σ x y 1) (arrangementQuad ρ σ x y 0)

/-- Signed side length `d(x, y)` along `ℓ_d` from `P₁` to `P₂`. -/
noncomputable def signedSideD (ρ σ x y : ℝ) : ℝ :=
  signedDistance (unitDirD σ) (arrangementQuad ρ σ x y 2) (arrangementQuad ρ σ x y 1)

/-- Signed side length `c(x, y)` along `ℓ_c` from `P₂` to `P₃`. -/
noncomputable def signedSideC (ρ σ x y : ℝ) : ℝ :=
  signedDistance (unitDirC ρ) (arrangementQuad ρ σ x y 3) (arrangementQuad ρ σ x y 2)

/-- Signed side length `b(x, y)` along `ℓ_b` from `P₃` to `P₀`. -/
noncomputable def signedSideB (ρ σ x y : ℝ) : ℝ :=
  signedDistance (unitDirB σ) (arrangementQuad ρ σ x y 0) (arrangementQuad ρ σ x y 3)

/-- Explicit homogeneous linear formula
`a(x, y) = 2 * σ * √(1 + ρ ^ 2) / (σ ^ 2 - ρ ^ 2) * (y - ρ * x)`. -/
theorem signedSideA_eq {ρ σ : ℝ} (h : σ ^ 2 ≠ ρ ^ 2) (x y : ℝ) :
    signedSideA ρ σ x y = 2 * σ * Real.sqrt (1 + ρ ^ 2) / (σ ^ 2 - ρ ^ 2) * (y - ρ * x) := by
  have hsub : σ - ρ ≠ 0 := fun h0 ↦ h (by linear_combination (σ + ρ) * h0)
  have hadd : σ + ρ ≠ 0 := fun h0 ↦ h (by linear_combination (σ - ρ) * h0)
  have hp : 0 < 1 + ρ ^ 2 := by positivity
  have hsq : Real.sqrt (1 + ρ ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hp)
  rw [signedSideA, signedDistance_def, inner_fin2]
  simp only [Fin.isValue, arrangementQuad_zero, arrangementQuad_one, unitDirA, PiLp.sub_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  have hfac : σ ^ 2 - ρ ^ 2 = (σ - ρ) * (σ + ρ) := by ring
  have hsq2 : Real.sqrt (1 + ρ ^ 2) ^ 2 = 1 + ρ ^ 2 := Real.sq_sqrt (le_of_lt hp)
  rw [hfac]
  field_simp [hsub, hadd, hsq]
  linear_combination -(2 * σ * (y - ρ * x)) * hsq2

/-- Explicit homogeneous linear formula
`d(x, y) = 2 * ρ * √(1 + σ ^ 2) / (σ ^ 2 - ρ ^ 2) * (σ * x + y)`. -/
theorem signedSideD_eq {ρ σ : ℝ} (h : σ ^ 2 ≠ ρ ^ 2) (x y : ℝ) :
    signedSideD ρ σ x y = 2 * ρ * Real.sqrt (1 + σ ^ 2) / (σ ^ 2 - ρ ^ 2) * (σ * x + y) := by
  have hsub : σ - ρ ≠ 0 := fun h0 ↦ h (by linear_combination (σ + ρ) * h0)
  have hadd : σ + ρ ≠ 0 := fun h0 ↦ h (by linear_combination (σ - ρ) * h0)
  have hp : 0 < 1 + σ ^ 2 := by positivity
  have hsq : Real.sqrt (1 + σ ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hp)
  rw [signedSideD, signedDistance_def, inner_fin2]
  simp only [Fin.isValue, arrangementQuad_one, arrangementQuad_two, unitDirD, PiLp.sub_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  have hfac : σ ^ 2 - ρ ^ 2 = (σ - ρ) * (σ + ρ) := by ring
  have hsq2 : Real.sqrt (1 + σ ^ 2) ^ 2 = 1 + σ ^ 2 := Real.sq_sqrt (le_of_lt hp)
  rw [hfac]
  field_simp [hsub, hadd, hsq]
  linear_combination -(2 * ρ * (σ * x + y)) * hsq2

/-- Explicit homogeneous linear formula
`c(x, y) = 2 * σ * √(1 + ρ ^ 2) / (σ ^ 2 - ρ ^ 2) * (y + ρ * x)`. -/
theorem signedSideC_eq {ρ σ : ℝ} (h : σ ^ 2 ≠ ρ ^ 2) (x y : ℝ) :
    signedSideC ρ σ x y = 2 * σ * Real.sqrt (1 + ρ ^ 2) / (σ ^ 2 - ρ ^ 2) * (y + ρ * x) := by
  have hsub : σ - ρ ≠ 0 := fun h0 ↦ h (by linear_combination (σ + ρ) * h0)
  have hadd : σ + ρ ≠ 0 := fun h0 ↦ h (by linear_combination (σ - ρ) * h0)
  have hp : 0 < 1 + ρ ^ 2 := by positivity
  have hsq : Real.sqrt (1 + ρ ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hp)
  rw [signedSideC, signedDistance_def, inner_fin2]
  simp only [Fin.isValue, arrangementQuad_two, arrangementQuad_three, unitDirC, PiLp.sub_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  have hfac : σ ^ 2 - ρ ^ 2 = (σ - ρ) * (σ + ρ) := by ring
  have hsq2 : Real.sqrt (1 + ρ ^ 2) ^ 2 = 1 + ρ ^ 2 := Real.sq_sqrt (le_of_lt hp)
  rw [hfac]
  field_simp [hsub, hadd, hsq]
  linear_combination -(2 * σ * (y + ρ * x)) * hsq2

/-- Explicit homogeneous linear formula
`b(x, y) = 2 * ρ * √(1 + σ ^ 2) / (σ ^ 2 - ρ ^ 2) * (σ * x - y)`. -/
theorem signedSideB_eq {ρ σ : ℝ} (h : σ ^ 2 ≠ ρ ^ 2) (x y : ℝ) :
    signedSideB ρ σ x y = 2 * ρ * Real.sqrt (1 + σ ^ 2) / (σ ^ 2 - ρ ^ 2) * (σ * x - y) := by
  have hsub : σ - ρ ≠ 0 := fun h0 ↦ h (by linear_combination (σ + ρ) * h0)
  have hadd : σ + ρ ≠ 0 := fun h0 ↦ h (by linear_combination (σ - ρ) * h0)
  have hp : 0 < 1 + σ ^ 2 := by positivity
  have hsq : Real.sqrt (1 + σ ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hp)
  rw [signedSideB, signedDistance_def, inner_fin2]
  simp only [Fin.isValue, arrangementQuad_three, arrangementQuad_zero, unitDirB, PiLp.sub_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  have hfac : σ ^ 2 - ρ ^ 2 = (σ - ρ) * (σ + ρ) := by ring
  have hsq2 : Real.sqrt (1 + σ ^ 2) ^ 2 = 1 + σ ^ 2 := Real.sq_sqrt (le_of_lt hp)
  rw [hfac]
  field_simp [hsub, hadd, hsq]
  linear_combination -(2 * ρ * (σ * x - y)) * hsq2

/-- For any `(x, y) ∈ ℝ²`, the absolute values of the signed side lengths equal the metric edge
lengths of `arrangementQuad ρ σ x y`. -/
theorem abs_signedSides_eq_edgeLength {ρ σ : ℝ} (h : σ ^ 2 ≠ ρ ^ 2) (x y : ℝ) :
    |signedSideA ρ σ x y| = (arrangementQuad ρ σ x y).edgeLength 0 ∧
      |signedSideD ρ σ x y| = (arrangementQuad ρ σ x y).edgeLength 1 ∧
      |signedSideC ρ σ x y| = (arrangementQuad ρ σ x y).edgeLength 2 ∧
      |signedSideB ρ σ x y| = (arrangementQuad ρ σ x y).edgeLength 3 := by
  have hsub : σ - ρ ≠ 0 := fun h0 ↦ h (by linear_combination (σ + ρ) * h0)
  have hadd : σ + ρ ≠ 0 := fun h0 ↦ h (by linear_combination (σ - ρ) * h0)
  have hfac : σ ^ 2 - ρ ^ 2 = (σ - ρ) * (σ + ρ) := by ring
  have hpa : 0 < 1 + ρ ^ 2 := by positivity
  have hpb : 0 < 1 + σ ^ 2 := by positivity
  have hsqa : Real.sqrt (1 + ρ ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpa)
  have hsqb : Real.sqrt (1 + σ ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpb)
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine (sq_eq_sq₀ (abs_nonneg _) ((arrangementQuad ρ σ x y).edgeLength_nonneg 0)).mp ?_
    rw [sq_abs, signedSideA_eq h, Polygon.edgeLength_def, dist_eq_norm,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp only [Fin.isValue, finRotate_apply, Fin.reduceAdd, arrangementQuad_zero,
      arrangementQuad_one, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hfac]
    field_simp [hsub, hadd, hsqa]
    rw [Real.sq_sqrt (le_of_lt hpa)]
    ring
  · refine (sq_eq_sq₀ (abs_nonneg _) ((arrangementQuad ρ σ x y).edgeLength_nonneg 1)).mp ?_
    rw [sq_abs, signedSideD_eq h, Polygon.edgeLength_def, dist_eq_norm,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp only [Fin.isValue, finRotate_apply, Fin.reduceAdd, arrangementQuad_one,
      arrangementQuad_two, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hfac]
    field_simp [hsub, hadd, hsqb]
    rw [Real.sq_sqrt (le_of_lt hpb)]
    ring
  · refine (sq_eq_sq₀ (abs_nonneg _) ((arrangementQuad ρ σ x y).edgeLength_nonneg 2)).mp ?_
    rw [sq_abs, signedSideC_eq h, Polygon.edgeLength_def, dist_eq_norm,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp only [Fin.isValue, finRotate_apply, Fin.reduceAdd, arrangementQuad_two,
      arrangementQuad_three, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hfac]
    field_simp [hsub, hadd, hsqa]
    rw [Real.sq_sqrt (le_of_lt hpa)]
    ring
  · refine (sq_eq_sq₀ (abs_nonneg _) ((arrangementQuad ρ σ x y).edgeLength_nonneg 3)).mp ?_
    rw [sq_abs, signedSideB_eq h, Polygon.edgeLength_def, dist_eq_norm,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp only [Fin.isValue, finRotate_apply, Fin.reduceAdd, arrangementQuad_three,
      arrangementQuad_zero, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hfac]
    field_simp [hsub, hadd, hsqb]
    rw [Real.sq_sqrt (le_of_lt hpb)]
    ring

/-- In the convex chamber `0 < ρ < σ`, `0 < ρ * x < y < σ * x`, all four signed side lengths
`a, d, c, b` are strictly positive and equal the metric edge lengths of `arrangementQuad`. -/
theorem signedSides_pos_of_chamber {ρ σ x y : ℝ} (hρ : 0 < ρ) (hρσ : ρ < σ) (hx : 0 < x)
    (hlo : ρ * x < y) (hhi : y < σ * x) :
    (0 < signedSideA ρ σ x y ∧ 0 < signedSideD ρ σ x y ∧
      0 < signedSideC ρ σ x y ∧ 0 < signedSideB ρ σ x y) ∧
      (signedSideA ρ σ x y = (arrangementQuad ρ σ x y).edgeLength 0 ∧
        signedSideD ρ σ x y = (arrangementQuad ρ σ x y).edgeLength 1 ∧
        signedSideC ρ σ x y = (arrangementQuad ρ σ x y).edgeLength 2 ∧
        signedSideB ρ σ x y = (arrangementQuad ρ σ x y).edgeLength 3) := by
  have hσ : 0 < σ := lt_trans hρ hρσ
  have hden : 0 < σ ^ 2 - ρ ^ 2 := by nlinarith
  have hne : σ ^ 2 ≠ ρ ^ 2 := sub_ne_zero.mp (ne_of_gt hden)
  have hy : 0 < y := lt_trans (mul_pos hρ hx) hlo
  have ha : 0 < signedSideA ρ σ x y := by
    rw [signedSideA_eq hne]
    have h1 : 0 < y - ρ * x := sub_pos.mpr hlo
    positivity
  have hd : 0 < signedSideD ρ σ x y := by
    rw [signedSideD_eq hne]
    have h1 : 0 < σ * x + y := by positivity
    positivity
  have hc : 0 < signedSideC ρ σ x y := by
    rw [signedSideC_eq hne]
    have h1 : 0 < y + ρ * x := by positivity
    positivity
  have hb : 0 < signedSideB ρ σ x y := by
    rw [signedSideB_eq hne]
    have h1 : 0 < σ * x - y := sub_pos.mpr hhi
    positivity
  obtain ⟨ea, ed, ec, eb⟩ := abs_signedSides_eq_edgeLength hne x y
  exact ⟨⟨ha, hd, hc, hb⟩,
    ⟨(abs_of_pos ha).symm.trans ea, (abs_of_pos hd).symm.trans ed,
      (abs_of_pos hc).symm.trans ec, (abs_of_pos hb).symm.trans eb⟩⟩

/-! ### Degree-2 Signed Area, Butterfly Degeneration, and Degree-4 `B ^ 2` -/

/-- The signed Brahmagupta polynomial `B ^ 2(x, y) = (s - a)(s - d)(s - c)(s - b)` built from
the linear signed side lengths of `arrangementQuad ρ σ x y`. -/
noncomputable def signedBrahmaguptaPoly (ρ σ x y : ℝ) : ℝ :=
  let a := signedSideA ρ σ x y
  let d := signedSideD ρ σ x y
  let c := signedSideC ρ σ x y
  let b := signedSideB ρ σ x y
  let s := (a + d + c + b) / 2
  (s - a) * (s - d) * (s - c) * (s - b)

/-- Definitional unfolding of `signedBrahmaguptaPoly`. -/
theorem signedBrahmaguptaPoly_def (ρ σ x y : ℝ) :
    signedBrahmaguptaPoly ρ σ x y =
      ((signedSideA ρ σ x y + signedSideD ρ σ x y +
          signedSideC ρ σ x y + signedSideB ρ σ x y) / 2 - signedSideA ρ σ x y) *
        ((signedSideA ρ σ x y + signedSideD ρ σ x y +
          signedSideC ρ σ x y + signedSideB ρ σ x y) / 2 - signedSideD ρ σ x y) *
        ((signedSideA ρ σ x y + signedSideD ρ σ x y +
          signedSideC ρ σ x y + signedSideB ρ σ x y) / 2 - signedSideC ρ σ x y) *
        ((signedSideA ρ σ x y + signedSideD ρ σ x y +
          signedSideC ρ σ x y + signedSideB ρ σ x y) / 2 - signedSideB ρ σ x y) := by
  rfl

/-- **Degree-2 formula for signed area**: on `L(ρ, σ) ≅ ℝ²`, the oriented signed area of
`arrangementQuad ρ σ x y` is `A(x, y) = -(4 * ρ * σ / (σ ^ 2 - ρ ^ 2) * (x * y))` (with negative
sign because `P₀, P₁, P₂, P₃` wind clockwise in the first quadrant), hence proportional to
`x * y`. -/
theorem signedArea_arrangementQuad {ρ σ : ℝ} (h : σ ^ 2 ≠ ρ ^ 2) (x y : ℝ) :
    (arrangementQuad ρ σ x y).signedArea stdPlaneOrientation =
      -(4 * ρ * σ / (σ ^ 2 - ρ ^ 2) * (x * y)) := by
  have hsub : σ - ρ ≠ 0 := fun h0 ↦ h (by linear_combination (σ + ρ) * h0)
  have hadd : σ + ρ ≠ 0 := fun h0 ↦ h (by linear_combination (σ - ρ) * h0)
  rw [Polygon.signedArea_four_eq_diag, stdPlaneOrientation_areaForm_apply]
  simp only [Fin.isValue, arrangementQuad_zero, arrangementQuad_one, arrangementQuad_two,
    arrangementQuad_three, vsub_eq_sub, PiLp.sub_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  have hfac : σ ^ 2 - ρ ^ 2 = (σ - ρ) * (σ + ρ) := by ring
  rw [hfac]
  field_simp [hsub, hadd]
  ring

/-- **Butterfly degeneration along `x * y = 0`** (`brahma.tex` lines 200--202, `pic1.eps` panel 4):
when `x * y = 0` (`x = 0` or `y = 0`), the quadrilateral degenerates into a symmetric butterfly
with vanishing signed area `A = 0`, paired side lengths `|a| = |c|` and `|b| = |d|`,
`a * b = -c * d`, and two vanishing factors of `B ^ 2` (`s - a = s - c = 0` when `x = 0`, or
`s - b = s - d = 0` when `y = 0`). -/
theorem butterfly_degeneration_of_mul_eq_zero {ρ σ : ℝ} (h : σ ^ 2 ≠ ρ ^ 2) {x y : ℝ}
    (hxy : x * y = 0) :
    (arrangementQuad ρ σ x y).signedArea stdPlaneOrientation = 0 ∧
      |signedSideA ρ σ x y| = |signedSideC ρ σ x y| ∧
      |signedSideB ρ σ x y| = |signedSideD ρ σ x y| ∧
      signedSideA ρ σ x y * signedSideB ρ σ x y =
        -(signedSideC ρ σ x y * signedSideD ρ σ x y) ∧
      signedBrahmaguptaPoly ρ σ x y = 0 := by
  have harea : (arrangementQuad ρ σ x y).signedArea stdPlaneOrientation = 0 := by
    rw [signedArea_arrangementQuad h, hxy, mul_zero, neg_zero]
  rcases mul_eq_zero.mp hxy with rfl | rfl
  · refine ⟨harea, ?_, ?_, ?_, ?_⟩
    · simp [signedSideA_eq h, signedSideC_eq h]
    · simp [signedSideB_eq h, signedSideD_eq h, abs_neg]
    · simp [signedSideA_eq h, signedSideB_eq h, signedSideC_eq h, signedSideD_eq h]
    · dsimp only [signedBrahmaguptaPoly]
      simp only [signedSideA_eq h, signedSideB_eq h, signedSideC_eq h, signedSideD_eq h,
        mul_zero, sub_zero, zero_add]
      ring
  · refine ⟨harea, ?_, ?_, ?_, ?_⟩
    · simp [signedSideA_eq h, signedSideC_eq h, abs_neg]
    · simp [signedSideB_eq h, signedSideD_eq h]
    · simp [signedSideA_eq h, signedSideB_eq h, signedSideC_eq h, signedSideD_eq h]
    · dsimp only [signedBrahmaguptaPoly]
      simp only [signedSideA_eq h, signedSideB_eq h, signedSideC_eq h, signedSideD_eq h,
        zero_sub, add_zero]
      ring

/-- **Polynomial proportionality identity on `L(ρ, σ)`** (`brahma.tex` lines 202--205):
`B ^ 2(x, y) = 16 * ρ ^ 2 * σ ^ 2 / (σ ^ 2 - ρ ^ 2) ^ 2 * (x * y) ^ 2 = A(x, y) ^ 2` for all
`(x, y) ∈ ℝ²`. -/
theorem arrangement_brahmagupta_poly_eq {ρ σ : ℝ} (h : σ ^ 2 ≠ ρ ^ 2) (x y : ℝ) :
    signedBrahmaguptaPoly ρ σ x y =
      16 * ρ ^ 2 * σ ^ 2 / (σ ^ 2 - ρ ^ 2) ^ 2 * (x * y) ^ 2 ∧
      signedBrahmaguptaPoly ρ σ x y =
        (arrangementQuad ρ σ x y).signedArea stdPlaneOrientation ^ 2 := by
  have hpa : 0 ≤ 1 + ρ ^ 2 := by positivity
  have hpb : 0 ≤ 1 + σ ^ 2 := by positivity
  have hsqa : Real.sqrt (1 + ρ ^ 2) ^ 2 = 1 + ρ ^ 2 := Real.sq_sqrt hpa
  have hsqb : Real.sqrt (1 + σ ^ 2) ^ 2 = 1 + σ ^ 2 := Real.sq_sqrt hpb
  have hdiff : σ ^ 2 - ρ ^ 2 ≠ 0 := sub_ne_zero.mpr h
  have hB : signedBrahmaguptaPoly ρ σ x y =
      16 * ρ ^ 2 * σ ^ 2 / (σ ^ 2 - ρ ^ 2) ^ 2 * (x * y) ^ 2 := by
    dsimp only [signedBrahmaguptaPoly]
    rw [signedSideA_eq h, signedSideD_eq h, signedSideC_eq h, signedSideB_eq h]
    field_simp [hdiff]
    let k := 16 * ρ ^ 2 * σ ^ 2 * x ^ 2 * y ^ 2
    let dsq := Real.sqrt (1 + σ ^ 2) ^ 2 - Real.sqrt (1 + ρ ^ 2) ^ 2
    linear_combination
      (k * (σ ^ 2 * (1 + ρ ^ 2) - ρ ^ 2 * (1 + σ ^ 2))) * (hsqb - hsqa) +
        (k * dsq * σ ^ 2) * hsqa - (k * dsq * ρ ^ 2) * hsqb
  refine ⟨hB, ?_⟩
  rw [hB, signedArea_arrangementQuad h]
  field_simp [hdiff]
  ring

/-- In the convex chamber `0 < ρ < σ`, `0 < ρ * x < y < σ * x`, the geometric Brahmagupta
product `∏ i, (s - edgeLength i)` of `arrangementQuad ρ σ x y` equals its squared signed area. -/
theorem arrangementQuad_brahmagupta_of_chamber {ρ σ x y : ℝ} (hρ : 0 < ρ) (hρσ : ρ < σ)
    (hx : 0 < x) (hlo : ρ * x < y) (hhi : y < σ * x) :
    (arrangementQuad ρ σ x y).signedArea stdPlaneOrientation ^ 2 =
      ∏ i : Fin 4,
        ((arrangementQuad ρ σ x y).semiperimeter - (arrangementQuad ρ σ x y).edgeLength i) := by
  have hden : 0 < σ ^ 2 - ρ ^ 2 := by nlinarith
  have hne : σ ^ 2 ≠ ρ ^ 2 := sub_ne_zero.mp (ne_of_gt hden)
  obtain ⟨_, ea, ed, ec, eb⟩ := signedSides_pos_of_chamber hρ hρσ hx hlo hhi
  have hperim : (arrangementQuad ρ σ x y).semiperimeter =
      (signedSideA ρ σ x y + signedSideD ρ σ x y +
        signedSideC ρ σ x y + signedSideB ρ σ x y) / 2 := by
    rw [Polygon.semiperimeter_def, Polygon.perimeter_def, Fin.sum_univ_four, ea, ed, ec, eb]
    ring
  rw [(arrangement_brahmagupta_poly_eq hne x y).2.symm, signedBrahmaguptaPoly,
    Fin.prod_univ_four, hperim, ea, ed, ec, eb]

/-! ### Convex Chamber Geometry and Interior Angles -/

/-- Edge vector `P₁ - P₀` equals `signedSideA • unitDirA ρ`. -/
theorem arrangementQuad_one_sub_zero {ρ σ : ℝ} (h : σ ^ 2 ≠ ρ ^ 2) (x y : ℝ) :
    arrangementQuad ρ σ x y 1 - arrangementQuad ρ σ x y 0 =
      signedSideA ρ σ x y • unitDirA ρ := by
  have hsub : σ - ρ ≠ 0 := fun h0 ↦ h (by linear_combination (σ + ρ) * h0)
  have hadd : σ + ρ ≠ 0 := fun h0 ↦ h (by linear_combination (σ - ρ) * h0)
  have hp : 0 < 1 + ρ ^ 2 := by positivity
  have hsq : Real.sqrt (1 + ρ ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hp)
  have hsq2 : Real.sqrt (1 + ρ ^ 2) ^ 2 = 1 + ρ ^ 2 := Real.sq_sqrt (le_of_lt hp)
  have hfac : σ ^ 2 - ρ ^ 2 = (σ - ρ) * (σ + ρ) := by ring
  have h0 : (arrangementQuad ρ σ x y 1 - arrangementQuad ρ σ x y 0) 0 =
      (signedSideA ρ σ x y • unitDirA ρ) 0 := by
    simp only [Fin.isValue, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      arrangementQuad_zero, arrangementQuad_one, unitDirA, Matrix.cons_val_zero,
      signedSideA_eq h]
    rw [hfac]; field_simp [hsub, hadd, hsq]; ring
  have h1 : (arrangementQuad ρ σ x y 1 - arrangementQuad ρ σ x y 0) 1 =
      (signedSideA ρ σ x y • unitDirA ρ) 1 := by
    simp only [Fin.isValue, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      arrangementQuad_zero, arrangementQuad_one, unitDirA, Matrix.cons_val_one,
      Matrix.cons_val_zero, signedSideA_eq h]
    rw [hfac]; field_simp [hsub, hadd, hsq]; ring
  ext i; fin_cases i <;> [exact h0; exact h1]

/-- Edge vector `P₂ - P₁` equals `signedSideD • unitDirD σ`. -/
theorem arrangementQuad_two_sub_one {ρ σ : ℝ} (h : σ ^ 2 ≠ ρ ^ 2) (x y : ℝ) :
    arrangementQuad ρ σ x y 2 - arrangementQuad ρ σ x y 1 =
      signedSideD ρ σ x y • unitDirD σ := by
  have hsub : σ - ρ ≠ 0 := fun h0 ↦ h (by linear_combination (σ + ρ) * h0)
  have hadd : σ + ρ ≠ 0 := fun h0 ↦ h (by linear_combination (σ - ρ) * h0)
  have hp : 0 < 1 + σ ^ 2 := by positivity
  have hsq : Real.sqrt (1 + σ ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hp)
  have hfac : σ ^ 2 - ρ ^ 2 = (σ - ρ) * (σ + ρ) := by ring
  have h0 : (arrangementQuad ρ σ x y 2 - arrangementQuad ρ σ x y 1) 0 =
      (signedSideD ρ σ x y • unitDirD σ) 0 := by
    simp only [Fin.isValue, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      arrangementQuad_one, arrangementQuad_two, unitDirD, Matrix.cons_val_zero,
      signedSideD_eq h]
    rw [hfac]; field_simp [hsub, hadd, hsq]; ring
  have h1 : (arrangementQuad ρ σ x y 2 - arrangementQuad ρ σ x y 1) 1 =
      (signedSideD ρ σ x y • unitDirD σ) 1 := by
    simp only [Fin.isValue, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      arrangementQuad_one, arrangementQuad_two, unitDirD, Matrix.cons_val_one,
      Matrix.cons_val_zero, signedSideD_eq h]
    rw [hfac]; field_simp [hsub, hadd, hsq]; ring
  ext i; fin_cases i <;> [exact h0; exact h1]

/-- Edge vector `P₃ - P₂` equals `signedSideC • unitDirC ρ`. -/
theorem arrangementQuad_three_sub_two {ρ σ : ℝ} (h : σ ^ 2 ≠ ρ ^ 2) (x y : ℝ) :
    arrangementQuad ρ σ x y 3 - arrangementQuad ρ σ x y 2 =
      signedSideC ρ σ x y • unitDirC ρ := by
  have hsub : σ - ρ ≠ 0 := fun h0 ↦ h (by linear_combination (σ + ρ) * h0)
  have hadd : σ + ρ ≠ 0 := fun h0 ↦ h (by linear_combination (σ - ρ) * h0)
  have hp : 0 < 1 + ρ ^ 2 := by positivity
  have hsq : Real.sqrt (1 + ρ ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hp)
  have hfac : σ ^ 2 - ρ ^ 2 = (σ - ρ) * (σ + ρ) := by ring
  have h0 : (arrangementQuad ρ σ x y 3 - arrangementQuad ρ σ x y 2) 0 =
      (signedSideC ρ σ x y • unitDirC ρ) 0 := by
    simp only [Fin.isValue, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      arrangementQuad_two, arrangementQuad_three, unitDirC, Matrix.cons_val_zero,
      signedSideC_eq h]
    rw [hfac]; field_simp [hsub, hadd, hsq]; ring
  have h1 : (arrangementQuad ρ σ x y 3 - arrangementQuad ρ σ x y 2) 1 =
      (signedSideC ρ σ x y • unitDirC ρ) 1 := by
    simp only [Fin.isValue, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      arrangementQuad_two, arrangementQuad_three, unitDirC, Matrix.cons_val_one,
      Matrix.cons_val_zero, signedSideC_eq h]
    rw [hfac]; field_simp [hsub, hadd, hsq]; ring
  ext i; fin_cases i <;> [exact h0; exact h1]

/-- Edge vector `P₀ - P₃` equals `signedSideB • unitDirB σ`. -/
theorem arrangementQuad_zero_sub_three {ρ σ : ℝ} (h : σ ^ 2 ≠ ρ ^ 2) (x y : ℝ) :
    arrangementQuad ρ σ x y 0 - arrangementQuad ρ σ x y 3 =
      signedSideB ρ σ x y • unitDirB σ := by
  have hsub : σ - ρ ≠ 0 := fun h0 ↦ h (by linear_combination (σ + ρ) * h0)
  have hadd : σ + ρ ≠ 0 := fun h0 ↦ h (by linear_combination (σ - ρ) * h0)
  have hp : 0 < 1 + σ ^ 2 := by positivity
  have hsq : Real.sqrt (1 + σ ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hp)
  have hfac : σ ^ 2 - ρ ^ 2 = (σ - ρ) * (σ + ρ) := by ring
  have h0 : (arrangementQuad ρ σ x y 0 - arrangementQuad ρ σ x y 3) 0 =
      (signedSideB ρ σ x y • unitDirB σ) 0 := by
    simp only [Fin.isValue, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      arrangementQuad_three, arrangementQuad_zero, unitDirB, Matrix.cons_val_zero,
      signedSideB_eq h]
    rw [hfac]; field_simp [hsub, hadd, hsq]; ring
  have h1 : (arrangementQuad ρ σ x y 0 - arrangementQuad ρ σ x y 3) 1 =
      (signedSideB ρ σ x y • unitDirB σ) 1 := by
    simp only [Fin.isValue, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      arrangementQuad_three, arrangementQuad_zero, unitDirB, Matrix.cons_val_one,
      Matrix.cons_val_zero, signedSideB_eq h]
    rw [hfac]; field_simp [hsub, hadd, hsq]; ring
  ext i; fin_cases i <;> [exact h0; exact h1]

private lemma areaForm_unitDir_pos {ρ σ : ℝ} (hρ : 0 < ρ) (hρσ : ρ < σ) :
    0 < stdPlaneOrientation.areaForm (unitDirA ρ) (unitDirB σ) ∧
      0 < stdPlaneOrientation.areaForm (unitDirB σ) (unitDirC ρ) ∧
      0 < stdPlaneOrientation.areaForm (unitDirC ρ) (unitDirD σ) ∧
      0 < stdPlaneOrientation.areaForm (unitDirD σ) (unitDirA ρ) := by
  have hσ : 0 < σ := lt_trans hρ hρσ
  have ha : 0 < Real.sqrt (1 + ρ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hb : 0 < Real.sqrt (1 + σ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  simp only [stdPlaneOrientation_areaForm_apply, unitDirA, unitDirB, unitDirC, unitDirD,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 : (1 / Real.sqrt (1 + ρ ^ 2)) * (σ / Real.sqrt (1 + σ ^ 2)) -
        (ρ / Real.sqrt (1 + ρ ^ 2)) * (1 / Real.sqrt (1 + σ ^ 2)) =
        (σ - ρ) / (Real.sqrt (1 + ρ ^ 2) * Real.sqrt (1 + σ ^ 2)) := by ring
    rw [h1]; exact div_pos (sub_pos.mpr hρσ) (mul_pos ha hb)
  · have h1 : (1 / Real.sqrt (1 + σ ^ 2)) * (ρ / Real.sqrt (1 + ρ ^ 2)) -
        (σ / Real.sqrt (1 + σ ^ 2)) * (-1 / Real.sqrt (1 + ρ ^ 2)) =
        (σ + ρ) / (Real.sqrt (1 + σ ^ 2) * Real.sqrt (1 + ρ ^ 2)) := by ring
    rw [h1]; exact div_pos (add_pos hσ hρ) (mul_pos hb ha)
  · have h1 : (-1 / Real.sqrt (1 + ρ ^ 2)) * (-σ / Real.sqrt (1 + σ ^ 2)) -
        (ρ / Real.sqrt (1 + ρ ^ 2)) * (1 / Real.sqrt (1 + σ ^ 2)) =
        (σ - ρ) / (Real.sqrt (1 + ρ ^ 2) * Real.sqrt (1 + σ ^ 2)) := by ring
    rw [h1]; exact div_pos (sub_pos.mpr hρσ) (mul_pos ha hb)
  · have h1 : (1 / Real.sqrt (1 + σ ^ 2)) * (ρ / Real.sqrt (1 + ρ ^ 2)) -
        (-σ / Real.sqrt (1 + σ ^ 2)) * (1 / Real.sqrt (1 + ρ ^ 2)) =
        (σ + ρ) / (Real.sqrt (1 + σ ^ 2) * Real.sqrt (1 + ρ ^ 2)) := by ring
    rw [h1]; exact div_pos (add_pos hσ hρ) (mul_pos hb ha)

/-- In the convex chamber `0 < ρ < σ`, `0 < x`, `ρ * x < y < σ * x`, the counterclockwise
orientation `(arrangementQuad ρ σ x y).reverse` is a convex cyclic quadrilateral. -/
theorem isConvexCyclicQuad_arrangementQuad_reverse {ρ σ x y : ℝ} (hρ : 0 < ρ) (hρσ : ρ < σ)
    (hx : 0 < x) (hlo : ρ * x < y) (hhi : y < σ * x) :
    IsConvexCyclicQuad (arrangementQuad ρ σ x y).reverse := by
  have hden : 0 < σ ^ 2 - ρ ^ 2 := by nlinarith
  have hne : σ ^ 2 ≠ ρ ^ 2 := sub_ne_zero.mp (ne_of_gt hden)
  rw [isConvexCyclicQuad_def]
  refine ⟨?_, (Polygon.isCospherical_reverse_iff _).mpr (isCospherical_arrangementQuad hne x y)⟩
  obtain ⟨⟨ha, hd, hc, hb⟩, _⟩ := signedSides_pos_of_chamber hρ hρσ hx hlo hhi
  obtain ⟨hab, hbc, hcd, hda⟩ := areaForm_unitDir_pos hρ hρσ
  have e01 := arrangementQuad_one_sub_zero hne x y
  have e12 := arrangementQuad_two_sub_one hne x y
  have e23 := arrangementQuad_three_sub_two hne x y
  have e30 := arrangementQuad_zero_sub_three hne x y
  set P := arrangementQuad ρ σ x y
  set Q := P.reverse
  have hq0 : Q 0 = P 0 := by simp [Q, Polygon.reverse_apply]
  have hq1 : Q 1 = P 3 := by simp [Q, Polygon.reverse_apply, show (-1 : Fin 4) = 3 by decide]
  have hq2 : Q 2 = P 2 := by simp [Q, Polygon.reverse_apply, show (-2 : Fin 4) = 2 by decide]
  have hq3 : Q 3 = P 1 := by simp [Q, Polygon.reverse_apply, show (-3 : Fin 4) = 1 by decide]
  have r01 : Q 1 - Q 0 = -(signedSideB ρ σ x y • unitDirB σ) := by
    rw [hq1, hq0, ← e30]; abel
  have r12 : Q 2 - Q 1 = -(signedSideC ρ σ x y • unitDirC ρ) := by
    rw [hq2, hq1, ← e23]; abel
  have r23 : Q 3 - Q 2 = -(signedSideD ρ σ x y • unitDirD σ) := by
    rw [hq3, hq2, ← e12]; abel
  have r30 : Q 0 - Q 3 = -(signedSideA ρ σ x y • unitDirA ρ) := by
    rw [hq0, hq3, ← e01]; abel
  have a01 : 0 < stdPlaneOrientation.areaForm (Q 1 - Q 0) (Q 2 - Q 1) := by
    rw [r01, r12]
    simp only [map_neg, LinearMap.neg_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
      mul_neg, neg_neg]
    exact mul_pos hc (mul_pos hb hbc)
  have a12 : 0 < stdPlaneOrientation.areaForm (Q 2 - Q 1) (Q 3 - Q 2) := by
    rw [r12, r23]
    simp only [map_neg, LinearMap.neg_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
      mul_neg, neg_neg]
    exact mul_pos hd (mul_pos hc hcd)
  have a23 : 0 < stdPlaneOrientation.areaForm (Q 3 - Q 2) (Q 0 - Q 3) := by
    rw [r23, r30]
    simp only [map_neg, LinearMap.neg_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
      mul_neg, neg_neg]
    exact mul_pos ha (mul_pos hd hda)
  have a30 : 0 < stdPlaneOrientation.areaForm (Q 0 - Q 3) (Q 1 - Q 0) := by
    rw [r30, r01]
    simp only [map_neg, LinearMap.neg_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
      mul_neg, neg_neg]
    exact mul_pos hb (mul_pos ha hab)
  rw [Polygon.isStrictlyPosConvex_iff]
  refine ⟨by norm_num, fun i k hki hki1 ↦ ?_⟩
  rw [Polygon.mem_openEdgeHalfPlane_iff, Polygon.edgeVec_def]
  simp only [vsub_eq_sub, finRotate_apply]
  fin_cases i <;> fin_cases k
  all_goals first
    | exact absurd rfl hki
    | exact absurd rfl hki1
    | (dsimp only [Fin.reduceFinMk, Fin.isValue]
       try rw [show (0 + 1 : Fin 4) = 1 by decide]
       try rw [show (1 + 1 : Fin 4) = 2 by decide]
       try rw [show (2 + 1 : Fin 4) = 3 by decide]
       try rw [show (3 + 1 : Fin 4) = 0 by decide]
       first
       | (rw [show Q 2 - Q 0 = (Q 1 - Q 0) + (Q 2 - Q 1) by abel, map_add,
            stdPlaneOrientation.areaForm_apply_self, zero_add]; exact a01)
       | (rw [show Q 3 - Q 0 = -(Q 0 - Q 3) by abel, map_neg,
            stdPlaneOrientation.areaForm_swap, neg_neg]; exact a30)
       | (rw [show Q 3 - Q 1 = (Q 2 - Q 1) + (Q 3 - Q 2) by abel, map_add,
            stdPlaneOrientation.areaForm_apply_self, zero_add]; exact a12)
       | (rw [show Q 0 - Q 1 = -(Q 1 - Q 0) by abel, map_neg,
            stdPlaneOrientation.areaForm_swap, neg_neg]; exact a01)
       | (rw [show Q 0 - Q 2 = (Q 3 - Q 2) + (Q 0 - Q 3) by abel, map_add,
            stdPlaneOrientation.areaForm_apply_self, zero_add]; exact a23)
       | (rw [show Q 1 - Q 2 = -(Q 2 - Q 1) by abel, map_neg,
            stdPlaneOrientation.areaForm_swap, neg_neg]; exact a12)
       | (rw [show Q 1 - Q 3 = (Q 0 - Q 3) + (Q 1 - Q 0) by abel, map_add,
            stdPlaneOrientation.areaForm_apply_self, zero_add]; exact a30)
       | (rw [show Q 2 - Q 3 = -(Q 3 - Q 2) by abel, map_neg,
            stdPlaneOrientation.areaForm_swap, neg_neg]; exact a23))

private lemma rightAngleRotation_stdPlane (v : EuclideanSpace ℝ (Fin 2)) :
    stdPlaneOrientation.rightAngleRotation v = !₂[-v 1, v 0] := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  have hb : b.toBasis.orientation = stdPlaneOrientation := stdPlaneOrientation_def.symm
  have hv : v = v 0 • b 0 + v 1 • b 1 := by
    ext i; fin_cases i <;> simp [b, EuclideanSpace.basisFun_apply]
  have hb0 : stdPlaneOrientation.rightAngleRotation (b 0) = b 1 :=
    Orientation.rightAngleRotation_basis_zero (o := stdPlaneOrientation) hb
  have hb1 : stdPlaneOrientation.rightAngleRotation (b 1) = -b 0 :=
    Orientation.rightAngleRotation_basis_one (o := stdPlaneOrientation) hb
  calc stdPlaneOrientation.rightAngleRotation v
      = v 0 • stdPlaneOrientation.rightAngleRotation (b 0) +
          v 1 • stdPlaneOrientation.rightAngleRotation (b 1) := by
          conv_lhs => rw [hv]
          simp only [map_add, map_smul]
    _ = v 0 • b 1 + v 1 • (-b 0) := by rw [hb0, hb1]
    _ = !₂[-v 1, v 0] := by
          ext i; fin_cases i <;> simp [b, EuclideanSpace.basisFun_apply]

private lemma rotation_unitVec (θ α : ℝ) :
    stdPlaneOrientation.rotation (θ : Real.Angle) !₂[Real.cos α, Real.sin α] =
      !₂[Real.cos (α + θ), Real.sin (α + θ)] := by
  rw [Orientation.rotation_apply, Real.Angle.cos_coe, Real.Angle.sin_coe,
    rightAngleRotation_stdPlane]
  have h0 : (Real.cos θ • !₂[Real.cos α, Real.sin α] +
      Real.sin θ • !₂[-Real.sin α, Real.cos α]) 0 = Real.cos (α + θ) := by
    simp [Real.cos_add]; ring
  have h1 : (Real.cos θ • !₂[Real.cos α, Real.sin α] +
      Real.sin θ • !₂[-Real.sin α, Real.cos α]) 1 = Real.sin (α + θ) := by
    simp [Real.sin_add]; ring
  ext i; fin_cases i <;> [exact h0; exact h1]

private lemma oangle_unitVec_toReal {α β : ℝ} (hlo : -π < β - α) (hhi : β - α ≤ π) :
    (stdPlaneOrientation.oangle (!₂[Real.cos α, Real.sin α])
      (!₂[Real.cos β, Real.sin β])).toReal = β - α := by
  have hna : (!₂[Real.cos α, Real.sin α] : EuclideanSpace ℝ (Fin 2)) ≠ 0 := by
    intro h0
    have hsq := Real.cos_sq_add_sin_sq α
    have hc : Real.cos α = 0 := by simpa using congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h0
    have hs : Real.sin α = 0 := by simpa using congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) h0
    rw [hc, hs] at hsq; norm_num at hsq
  have hnb : (!₂[Real.cos β, Real.sin β] : EuclideanSpace ℝ (Fin 2)) ≠ 0 := by
    intro h0
    have hsq := Real.cos_sq_add_sin_sq β
    have hc : Real.cos β = 0 := by simpa using congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h0
    have hs : Real.sin β = 0 := by simpa using congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) h0
    rw [hc, hs] at hsq; norm_num at hsq
  have ho : stdPlaneOrientation.oangle (!₂[Real.cos α, Real.sin α])
      (!₂[Real.cos β, Real.sin β]) = ((β - α : ℝ) : Real.Angle) := by
    rw [Orientation.oangle_eq_iff_eq_pos_smul_rotation_of_ne_zero
      (o := stdPlaneOrientation) hna hnb]
    refine ⟨1, one_pos, ?_⟩
    rw [one_smul, rotation_unitVec, add_sub_cancel]
  rw [ho, Real.Angle.toReal_coe_eq_self_iff.mpr ⟨hlo, hhi⟩]

private lemma unitDirs_eq_cos_sin (ρ σ : ℝ) :
    unitDirA ρ = !₂[Real.cos (Real.arctan ρ), Real.sin (Real.arctan ρ)] ∧
      unitDirB σ = !₂[Real.cos (Real.arctan σ), Real.sin (Real.arctan σ)] ∧
      unitDirC ρ = !₂[Real.cos (π - Real.arctan ρ), Real.sin (π - Real.arctan ρ)] ∧
      unitDirD σ = !₂[Real.cos (-Real.arctan σ), Real.sin (-Real.arctan σ)] := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i; fin_cases i <;> simp [unitDirA, Real.cos_arctan, Real.sin_arctan]
  · ext i; fin_cases i <;> simp [unitDirB, Real.cos_arctan, Real.sin_arctan]
  · ext i; fin_cases i <;>
      simp [unitDirC, Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_arctan, Real.sin_arctan, neg_div]
  · ext i; fin_cases i <;>
      simp [unitDirD, Real.cos_neg, Real.sin_neg, Real.cos_arctan, Real.sin_arctan, neg_div]

private lemma neg_cos_sin (θ : ℝ) :
    (-!₂[Real.cos θ, Real.sin θ] : EuclideanSpace ℝ (Fin 2)) =
      !₂[Real.cos (θ - π), Real.sin (θ - π)] := by
  ext i; fin_cases i <;> simp [Real.cos_sub_pi, Real.sin_sub_pi]

/-- Exact interior angles of `(arrangementQuad ρ σ x y).reverse` in the convex chamber
`0 < ρ < σ`, `0 < x`, `ρ * x < y < σ * x` in terms of `θ_ρ = arctan ρ` and `θ_σ = arctan σ`. -/
theorem interiorAngle_arrangementQuad_reverse {ρ σ x y : ℝ} (hρ : 0 < ρ) (hρσ : ρ < σ)
    (hx : 0 < x) (hlo : ρ * x < y) (hhi : y < σ * x) :
    let Q := (arrangementQuad ρ σ x y).reverse
    interiorAngle Q 0 = π - (Real.arctan σ - Real.arctan ρ) ∧
      interiorAngle Q 1 = Real.arctan ρ + Real.arctan σ ∧
      interiorAngle Q 2 = Real.arctan σ - Real.arctan ρ ∧
      interiorAngle Q 3 = π - (Real.arctan ρ + Real.arctan σ) := by
  have hσ : 0 < σ := lt_trans hρ hρσ
  have hden : 0 < σ ^ 2 - ρ ^ 2 := by nlinarith
  have hne : σ ^ 2 ≠ ρ ^ 2 := sub_ne_zero.mp (ne_of_gt hden)
  obtain ⟨⟨ha, hd, hc, hb⟩, _⟩ := signedSides_pos_of_chamber hρ hρσ hx hlo hhi
  have hθρ_pos : 0 < Real.arctan ρ := Real.arctan_pos.mpr hρ
  have hθσ_pos : 0 < Real.arctan σ := Real.arctan_pos.mpr hσ
  have hθρ_lt_σ : Real.arctan ρ < Real.arctan σ := Real.arctan_lt_arctan_iff.mpr hρσ
  have hθσ_lt : Real.arctan σ < π / 2 := Real.arctan_lt_pi_div_two σ
  obtain ⟨hA, hB, hC, hD⟩ := unitDirs_eq_cos_sin ρ σ
  have e01 := arrangementQuad_one_sub_zero hne x y
  have e12 := arrangementQuad_two_sub_one hne x y
  have e23 := arrangementQuad_three_sub_two hne x y
  have e30 := arrangementQuad_zero_sub_three hne x y
  set P := arrangementQuad ρ σ x y
  have hneg03 : P 3 - P 0 = signedSideB ρ σ x y •
      !₂[Real.cos (Real.arctan σ - π), Real.sin (Real.arctan σ - π)] := by
    rw [show P 3 - P 0 = -(P 0 - P 3) by abel, e30, ← smul_neg, hB, neg_cos_sin]
  have hneg23 : P 2 - P 3 = signedSideC ρ σ x y •
      !₂[Real.cos (-Real.arctan ρ), Real.sin (-Real.arctan ρ)] := by
    rw [show P 2 - P 3 = -(P 3 - P 2) by abel, e23, ← smul_neg, hC, neg_cos_sin,
      show π - Real.arctan ρ - π = -Real.arctan ρ by ring]
  have hneg12 : P 1 - P 2 = signedSideD ρ σ x y •
      !₂[Real.cos (π - Real.arctan σ), Real.sin (π - Real.arctan σ)] := by
    rw [show P 1 - P 2 = -(P 2 - P 1) by abel, e12, ← smul_neg, hD,
      show (-!₂[Real.cos (-Real.arctan σ), Real.sin (-Real.arctan σ)] :
        EuclideanSpace ℝ (Fin 2)) =
        !₂[Real.cos (π - Real.arctan σ), Real.sin (π - Real.arctan σ)] by
        ext i; fin_cases i <;> simp [Real.cos_pi_sub, Real.sin_pi_sub]]
  have hneg01 : P 0 - P 1 = signedSideA ρ σ x y •
      !₂[Real.cos (Real.arctan ρ - π), Real.sin (Real.arctan ρ - π)] := by
    rw [show P 0 - P 1 = -(P 1 - P 0) by abel, e01, ← smul_neg, hA, neg_cos_sin]
  dsimp only
  obtain ⟨hi0, hi1, hi2, hi3⟩ := interiorAngle_apply_fin4 P.reverse
  simp only [Polygon.reverse_apply, vsub_eq_sub, Fin.isValue, neg_zero] at hi0 hi1 hi2 hi3
  simp only [show (-1 : Fin 4) = 3 by decide, show (-2 : Fin 4) = 2 by decide,
    show (-3 : Fin 4) = 1 by decide] at hi0 hi1 hi2 hi3
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hi0, hneg03, e01, hA, stdPlaneOrientation.oangle_smul_left_of_pos _ _ hb,
      stdPlaneOrientation.oangle_smul_right_of_pos _ _ ha,
      oangle_unitVec_toReal (by linarith) (by linarith)]
    ring
  · rw [hi1, hneg23, e30, hB, stdPlaneOrientation.oangle_smul_left_of_pos _ _ hc,
      stdPlaneOrientation.oangle_smul_right_of_pos _ _ hb,
      oangle_unitVec_toReal (by linarith) (by linarith)]
    ring
  · rw [hi2, hneg12, e23, hC, stdPlaneOrientation.oangle_smul_left_of_pos _ _ hd,
      stdPlaneOrientation.oangle_smul_right_of_pos _ _ hc,
      oangle_unitVec_toReal (by linarith) (by linarith)]
    ring
  · rw [hi3, hneg01, e12, hD, stdPlaneOrientation.oangle_smul_left_of_pos _ _ ha,
      stdPlaneOrientation.oangle_smul_right_of_pos _ _ hd,
      oangle_unitVec_toReal (by linarith) (by linarith)]
    ring

end Papers.arxiv_2201_07743
