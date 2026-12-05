module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nina Smeenk, "Geometry of the discrete time
   Euler top and related 3-dimensional birational maps", arXiv:2206.12003 (v1),
   https://arxiv.org/abs/2206.12003. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_12003.DiscreteEulerTop
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Generating Lines and Involutions on Hyperboloid–Cylinder Intersections

This module formalizes the generating-line direction vectors of axis-aligned one-sheeted
hyperboloids, their cyclic alternative forms, collinearity and uniqueness of the two rulings,
the second-intersection-point map along a ruling with a cylinder, and its involutivity.

All results are proved under standard Lean axioms.

## Source correspondence

Formalizes Section 4.1 of `Masterarbeit.tex` (arXiv:2206.12003v1):
- Generating-line equations (`\ref{Eq:dx}`) and explicit ruling vectors `d_±`, `d_±^(1)`,
  `d_±^(2)` (`\ref{Thm:d(x)}` and following remark).
- Cylinder equation (`\ref{C}`) and second intersection point along a ruling
  (`\ref{Thm:NdIntersectionPoint}`).
- Involutivity of `ι_{H,C}^±` via vanishing of the cross product along a generator
  (`\ref{Inv:iota}`).
- Counterexample showing that `d_±` vanishes on the locus `A x_1^2 + B x_2^2 = 0` of a genuine
  one-sheeted hyperboloid while `d_±^(1)` remains non-vanishing.
-/

public section

noncomputable section

namespace Papers.arxiv_2206_12003

open Matrix

/-! ### Generating-line condition and direction vectors -/

/-- The algebraic equations characterizing a direction vector `d` of a generating line through `x`
on the quadric `A x_0^2 + B x_1^2 + C x_2^2 + D = 0`. -/
def IsGeneratingDir (A B C : ℝ) (x d : Fin 3 → ℝ) : Prop :=
  A * d 0 ^ 2 + B * d 1 ^ 2 + C * d 2 ^ 2 = 0 ∧
  A * d 0 * x 0 + B * d 1 * x 1 + C * d 2 * x 2 = 0

/-- Definitional equality for `IsGeneratingDir`. -/
theorem isGeneratingDir_def :
    IsGeneratingDir = fun A B C x d ↦
      A * d 0 ^ 2 + B * d 1 ^ 2 + C * d 2 ^ 2 = 0 ∧
      A * d 0 * x 0 + B * d 1 * x 1 + C * d 2 * x 2 = 0 := by rfl

/-- Characterization of `IsGeneratingDir`. -/
@[simp]
theorem isGeneratingDir_iff (A B C : ℝ) (x d : Fin 3 → ℝ) :
    IsGeneratingDir A B C x d ↔
      A * d 0 ^ 2 + B * d 1 ^ 2 + C * d 2 ^ 2 = 0 ∧
      A * d 0 * x 0 + B * d 1 * x 1 + C * d 2 * x 2 = 0 := Iff.rfl

/-- Expansion of the homogeneous quadric bilinear form along a line `x + v • d`. -/
theorem quadricBilin_line (A B C D v : ℝ) (x d : Fin 3 → ℝ) :
    quadricBilin A B C D (homogLift x + v • ![d 0, d 1, d 2, 0])
        (homogLift x + v • ![d 0, d 1, d 2, 0]) =
      (A * x 0 ^ 2 + B * x 1 ^ 2 + C * x 2 ^ 2 + D) +
        2 * v * (A * d 0 * x 0 + B * d 1 * x 1 + C * d 2 * x 2) +
        v ^ 2 * (A * d 0 ^ 2 + B * d 1 ^ 2 + C * d 2 ^ 2) := by
  simp only [quadricBilin_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, homogLift_zero,
    homogLift_one, homogLift_two, homogLift_three, cons_val_zero, cons_val_one, cons_val]
  ring

/-- For `x ∈ quadric A B C D`, the line `v ↦ x + v • d` lies in `quadric A B C D` iff `d`
satisfies `IsGeneratingDir A B C x d`. -/
theorem line_subset_quadric_iff {A B C D : ℝ} {x d : Fin 3 → ℝ} (hx : x ∈ quadric A B C D) :
    (∀ v : ℝ, x + v • d ∈ quadric A B C D) ↔ IsGeneratingDir A B C x d := by
  rw [mem_quadric_iff] at hx
  constructor
  · intro hline
    have h1 := (mem_quadric_iff A B C D _).1 (hline 1)
    have hm1 := (mem_quadric_iff A B C D _).1 (hline (-1))
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1 hm1
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩ v
    rw [mem_quadric_iff]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination hx + 2 * v * h2 + v ^ 2 * h1

/-- Scaling a generating direction preserves `IsGeneratingDir`. -/
theorem isGeneratingDir_smul {A B C : ℝ} {x d : Fin 3 → ℝ}
    (hd : IsGeneratingDir A B C x d) (t : ℝ) : IsGeneratingDir A B C x (t • d) := by
  rcases hd with ⟨h1, h2⟩
  refine ⟨?_, ?_⟩ <;> simp only [Pi.smul_apply, smul_eq_mul]
  · linear_combination t ^ 2 * h1
  · linear_combination t * h2

/-- A generating direction at `x` remains a generating direction at every point `x + v • d`. -/
theorem isGeneratingDir_shift {A B C : ℝ} {x d : Fin 3 → ℝ}
    (hd : IsGeneratingDir A B C x d) (v : ℝ) : IsGeneratingDir A B C (x + v • d) d := by
  rcases hd with ⟨h1, h2⟩
  refine ⟨h1, ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination h2 + v * h1

/-- Primary generating-line direction vector parameterized by `S` with `S^2 = A B C D`. -/
def dirVec (A B C S : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![A * B * C * x 0 * x 2 - S * B * x 1,
    A * B * C * x 1 * x 2 + S * A * x 0,
    -A * B * (A * x 0 ^ 2 + B * x 1 ^ 2)]

/-- Definitional equality for `dirVec`. -/
theorem dirVec_def :
    dirVec = fun A B C S x ↦
      ![A * B * C * x 0 * x 2 - S * B * x 1,
        A * B * C * x 1 * x 2 + S * A * x 0,
        -A * B * (A * x 0 ^ 2 + B * x 1 ^ 2)] := by rfl

/-- Vector evaluation formula for `dirVec`. -/
theorem dirVec_apply (A B C S : ℝ) (x : Fin 3 → ℝ) :
    dirVec A B C S x =
      ![A * B * C * x 0 * x 2 - S * B * x 1,
        A * B * C * x 1 * x 2 + S * A * x 0,
        -A * B * (A * x 0 ^ 2 + B * x 1 ^ 2)] := by rfl

/-- Zeroth coordinate of `dirVec`. -/
@[simp]
theorem dirVec_zero (A B C S : ℝ) (x : Fin 3 → ℝ) :
    dirVec A B C S x 0 = A * B * C * x 0 * x 2 - S * B * x 1 := by rfl

/-- First coordinate of `dirVec`. -/
@[simp]
theorem dirVec_one (A B C S : ℝ) (x : Fin 3 → ℝ) :
    dirVec A B C S x 1 = A * B * C * x 1 * x 2 + S * A * x 0 := by rfl

/-- Second coordinate of `dirVec`. -/
@[simp]
theorem dirVec_two (A B C S : ℝ) (x : Fin 3 → ℝ) :
    dirVec A B C S x 2 = -A * B * (A * x 0 ^ 2 + B * x 1 ^ 2) := by rfl

/-- First cyclic alternative generating-line direction vector `d^(1)`. -/
def dirVec1 (A B C S : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![-B * C * (B * x 1 ^ 2 + C * x 2 ^ 2),
    A * B * C * x 0 * x 1 - S * C * x 2,
    A * B * C * x 0 * x 2 + S * B * x 1]

/-- Definitional equality for `dirVec1`. -/
theorem dirVec1_def :
    dirVec1 = fun A B C S x ↦
      ![-B * C * (B * x 1 ^ 2 + C * x 2 ^ 2),
        A * B * C * x 0 * x 1 - S * C * x 2,
        A * B * C * x 0 * x 2 + S * B * x 1] := by rfl

/-- Vector evaluation formula for `dirVec1`. -/
theorem dirVec1_apply (A B C S : ℝ) (x : Fin 3 → ℝ) :
    dirVec1 A B C S x =
      ![-B * C * (B * x 1 ^ 2 + C * x 2 ^ 2),
        A * B * C * x 0 * x 1 - S * C * x 2,
        A * B * C * x 0 * x 2 + S * B * x 1] := by rfl

/-- Zeroth coordinate of `dirVec1`. -/
@[simp]
theorem dirVec1_zero (A B C S : ℝ) (x : Fin 3 → ℝ) :
    dirVec1 A B C S x 0 = -B * C * (B * x 1 ^ 2 + C * x 2 ^ 2) := by rfl

/-- First coordinate of `dirVec1`. -/
@[simp]
theorem dirVec1_one (A B C S : ℝ) (x : Fin 3 → ℝ) :
    dirVec1 A B C S x 1 = A * B * C * x 0 * x 1 - S * C * x 2 := by rfl

/-- Second coordinate of `dirVec1`. -/
@[simp]
theorem dirVec1_two (A B C S : ℝ) (x : Fin 3 → ℝ) :
    dirVec1 A B C S x 2 = A * B * C * x 0 * x 2 + S * B * x 1 := by rfl

/-- Second cyclic alternative generating-line direction vector `d^(2)`. -/
def dirVec2 (A B C S : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![A * B * C * x 0 * x 1 + S * C * x 2,
    -A * C * (A * x 0 ^ 2 + C * x 2 ^ 2),
    A * B * C * x 1 * x 2 - S * A * x 0]

/-- Definitional equality for `dirVec2`. -/
theorem dirVec2_def :
    dirVec2 = fun A B C S x ↦
      ![A * B * C * x 0 * x 1 + S * C * x 2,
        -A * C * (A * x 0 ^ 2 + C * x 2 ^ 2),
        A * B * C * x 1 * x 2 - S * A * x 0] := by rfl

/-- Vector evaluation formula for `dirVec2`. -/
theorem dirVec2_apply (A B C S : ℝ) (x : Fin 3 → ℝ) :
    dirVec2 A B C S x =
      ![A * B * C * x 0 * x 1 + S * C * x 2,
        -A * C * (A * x 0 ^ 2 + C * x 2 ^ 2),
        A * B * C * x 1 * x 2 - S * A * x 0] := by rfl

/-- Zeroth coordinate of `dirVec2`. -/
@[simp]
theorem dirVec2_zero (A B C S : ℝ) (x : Fin 3 → ℝ) :
    dirVec2 A B C S x 0 = A * B * C * x 0 * x 1 + S * C * x 2 := by rfl

/-- First coordinate of `dirVec2`. -/
@[simp]
theorem dirVec2_one (A B C S : ℝ) (x : Fin 3 → ℝ) :
    dirVec2 A B C S x 1 = -A * C * (A * x 0 ^ 2 + C * x 2 ^ 2) := by rfl

/-- Second coordinate of `dirVec2`. -/
@[simp]
theorem dirVec2_two (A B C S : ℝ) (x : Fin 3 → ℝ) :
    dirVec2 A B C S x 2 = A * B * C * x 1 * x 2 - S * A * x 0 := by rfl

/-- Signed square root `±√(A B C D)` selecting the ruling (`true` for `+`, `false` for `-`). -/
def signedRoot (A B C D : ℝ) (sgn : Bool) : ℝ :=
  if sgn then Real.sqrt (A * B * C * D) else -Real.sqrt (A * B * C * D)

/-- Definitional equality for `signedRoot`. -/
theorem signedRoot_def :
    signedRoot = fun A B C D sgn ↦
      if sgn then Real.sqrt (A * B * C * D) else -Real.sqrt (A * B * C * D) := by rfl

/-- Positive branch of `signedRoot`. -/
@[simp]
theorem signedRoot_true (A B C D : ℝ) :
    signedRoot A B C D true = Real.sqrt (A * B * C * D) := by rfl

/-- Negative branch of `signedRoot`. -/
@[simp]
theorem signedRoot_false (A B C D : ℝ) :
    signedRoot A B C D false = -Real.sqrt (A * B * C * D) := by rfl

/-- Squaring `signedRoot A B C D sgn` recovers `A * B * C * D` whenever `0 ≤ A * B * C * D`. -/
theorem signedRoot_sq {A B C D : ℝ} (h : 0 ≤ A * B * C * D) (sgn : Bool) :
    signedRoot A B C D sgn ^ 2 = A * B * C * D := by
  cases sgn <;> simp [Real.sq_sqrt h]

/-- Primary ruling direction vector `d_±` evaluated at `S = ±√(A B C D)`. -/
def hypDir (A B C D : ℝ) (sgn : Bool) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  dirVec A B C (signedRoot A B C D sgn) x

/-- Definitional equality for `hypDir`. -/
theorem hypDir_def :
    hypDir = fun A B C D sgn x ↦ dirVec A B C (signedRoot A B C D sgn) x := by rfl

/-- Evaluation formula for `hypDir`. -/
theorem hypDir_apply (A B C D : ℝ) (sgn : Bool) (x : Fin 3 → ℝ) :
    hypDir A B C D sgn x = dirVec A B C (signedRoot A B C D sgn) x := by rfl

/-- First cyclic ruling direction vector `d_±^(1)` evaluated at `S = ±√(A B C D)`. -/
def hypDir1 (A B C D : ℝ) (sgn : Bool) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  dirVec1 A B C (signedRoot A B C D sgn) x

/-- Definitional equality for `hypDir1`. -/
theorem hypDir1_def :
    hypDir1 = fun A B C D sgn x ↦ dirVec1 A B C (signedRoot A B C D sgn) x := by rfl

/-- Evaluation formula for `hypDir1`. -/
theorem hypDir1_apply (A B C D : ℝ) (sgn : Bool) (x : Fin 3 → ℝ) :
    hypDir1 A B C D sgn x = dirVec1 A B C (signedRoot A B C D sgn) x := by rfl

/-- Second cyclic ruling direction vector `d_±^(2)` evaluated at `S = ±√(A B C D)`. -/
def hypDir2 (A B C D : ℝ) (sgn : Bool) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  dirVec2 A B C (signedRoot A B C D sgn) x

/-- Definitional equality for `hypDir2`. -/
theorem hypDir2_def :
    hypDir2 = fun A B C D sgn x ↦ dirVec2 A B C (signedRoot A B C D sgn) x := by rfl

/-- Evaluation formula for `hypDir2`. -/
theorem hypDir2_apply (A B C D : ℝ) (sgn : Bool) (x : Fin 3 → ℝ) :
    hypDir2 A B C D sgn x = dirVec2 A B C (signedRoot A B C D sgn) x := by rfl

/-! ### Generating-line containment, collinearity, and uniqueness -/

/-- `dirVec A B C S x` satisfies the generating-line equations on `quadric A B C D`. -/
theorem isGeneratingDir_dirVec {A B C D S : ℝ} {x : Fin 3 → ℝ}
    (hx : x ∈ quadric A B C D) (hS : S ^ 2 = A * B * C * D) :
    IsGeneratingDir A B C x (dirVec A B C S x) := by
  rw [mem_quadric_iff] at hx
  refine ⟨?_, ?_⟩ <;> simp only [dirVec_zero, dirVec_one, dirVec_two]
  · linear_combination A * B * (A * x 0 ^ 2 + B * x 1 ^ 2) * (A * B * C * hx + hS)
  · ring

/-- `dirVec1 A B C S x` satisfies the generating-line equations on `quadric A B C D`. -/
theorem isGeneratingDir_dirVec1 {A B C D S : ℝ} {x : Fin 3 → ℝ}
    (hx : x ∈ quadric A B C D) (hS : S ^ 2 = A * B * C * D) :
    IsGeneratingDir A B C x (dirVec1 A B C S x) := by
  rw [mem_quadric_iff] at hx
  refine ⟨?_, ?_⟩ <;> simp only [dirVec1_zero, dirVec1_one, dirVec1_two]
  · linear_combination B * C * (B * x 1 ^ 2 + C * x 2 ^ 2) * (A * B * C * hx + hS)
  · ring

/-- `dirVec2 A B C S x` satisfies the generating-line equations on `quadric A B C D`. -/
theorem isGeneratingDir_dirVec2 {A B C D S : ℝ} {x : Fin 3 → ℝ}
    (hx : x ∈ quadric A B C D) (hS : S ^ 2 = A * B * C * D) :
    IsGeneratingDir A B C x (dirVec2 A B C S x) := by
  rw [mem_quadric_iff] at hx
  refine ⟨?_, ?_⟩ <;> simp only [dirVec2_zero, dirVec2_one, dirVec2_two]
  · linear_combination A * C * (A * x 0 ^ 2 + C * x 2 ^ 2) * (A * B * C * hx + hS)
  · ring

/-- Every line `v ↦ x + v • dirVec A B C S x` lies inside `quadric A B C D`. -/
theorem line_subset_quadric_dirVec {A B C D S : ℝ} {x : Fin 3 → ℝ}
    (hx : x ∈ quadric A B C D) (hS : S ^ 2 = A * B * C * D) (v : ℝ) :
    x + v • dirVec A B C S x ∈ quadric A B C D :=
  (line_subset_quadric_iff hx).2 (isGeneratingDir_dirVec hx hS) v

/-- Every line `v ↦ x + v • dirVec1 A B C S x` lies inside `quadric A B C D`. -/
theorem line_subset_quadric_dirVec1 {A B C D S : ℝ} {x : Fin 3 → ℝ}
    (hx : x ∈ quadric A B C D) (hS : S ^ 2 = A * B * C * D) (v : ℝ) :
    x + v • dirVec1 A B C S x ∈ quadric A B C D :=
  (line_subset_quadric_iff hx).2 (isGeneratingDir_dirVec1 hx hS) v

/-- Every line `v ↦ x + v • dirVec2 A B C S x` lies inside `quadric A B C D`. -/
theorem line_subset_quadric_dirVec2 {A B C D S : ℝ} {x : Fin 3 → ℝ}
    (hx : x ∈ quadric A B C D) (hS : S ^ 2 = A * B * C * D) (v : ℝ) :
    x + v • dirVec2 A B C S x ∈ quadric A B C D :=
  (line_subset_quadric_iff hx).2 (isGeneratingDir_dirVec2 hx hS) v

/-- Every line `v ↦ x + v • hypDir A B C D sgn x` lies inside `quadric A B C D`. -/
theorem line_subset_quadric_hypDir {A B C D : ℝ} {x : Fin 3 → ℝ}
    (hx : x ∈ quadric A B C D) (hpos : 0 ≤ A * B * C * D) (sgn : Bool) (v : ℝ) :
    x + v • hypDir A B C D sgn x ∈ quadric A B C D :=
  line_subset_quadric_dirVec hx (signedRoot_sq hpos sgn) v

/-- `dirVec` and `dirVec1` with the same `S` are collinear on `quadric A B C D`. -/
theorem crossProduct_dirVec_dirVec1_eq_zero {A B C D S : ℝ} {x : Fin 3 → ℝ}
    (hx : x ∈ quadric A B C D) (hS : S ^ 2 = A * B * C * D) :
    crossProduct (dirVec A B C S x) (dirVec1 A B C S x) = 0 := by
  rw [mem_quadric_iff] at hx
  ext i; fin_cases i <;>
    · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, cross_apply,
        cons_val_zero, cons_val_one, cons_val, Pi.zero_apply, dirVec_zero, dirVec_one, dirVec_two,
        dirVec1_zero, dirVec1_one, dirVec1_two]
      first
      | linear_combination A * B * x 0 * x 1 * (A * B * C * hx + hS)
      | linear_combination B ^ 2 * x 1 ^ 2 * (A * B * C * hx + hS)
      | linear_combination B * C * x 1 * x 2 * (A * B * C * hx + hS)

/-- `dirVec` and `dirVec2` with the same `S` are collinear on `quadric A B C D`. -/
theorem crossProduct_dirVec_dirVec2_eq_zero {A B C D S : ℝ} {x : Fin 3 → ℝ}
    (hx : x ∈ quadric A B C D) (hS : S ^ 2 = A * B * C * D) :
    crossProduct (dirVec A B C S x) (dirVec2 A B C S x) = 0 := by
  rw [mem_quadric_iff] at hx
  ext i; fin_cases i <;>
    · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, cross_apply,
        cons_val_zero, cons_val_one, cons_val, Pi.zero_apply, dirVec_zero, dirVec_one, dirVec_two,
        dirVec2_zero, dirVec2_one, dirVec2_two]
      first
      | linear_combination -A ^ 2 * x 0 ^ 2 * (A * B * C * hx + hS)
      | linear_combination -A * B * x 0 * x 1 * (A * B * C * hx + hS)
      | linear_combination -A * C * x 0 * x 2 * (A * B * C * hx + hS)

/-- `dirVec1` and `dirVec2` with the same `S` are collinear on `quadric A B C D`. -/
theorem crossProduct_dirVec1_dirVec2_eq_zero {A B C D S : ℝ} {x : Fin 3 → ℝ}
    (hx : x ∈ quadric A B C D) (hS : S ^ 2 = A * B * C * D) :
    crossProduct (dirVec1 A B C S x) (dirVec2 A B C S x) = 0 := by
  rw [mem_quadric_iff] at hx
  ext i; fin_cases i <;>
    · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, cross_apply,
        cons_val_zero, cons_val_one, cons_val, Pi.zero_apply, dirVec1_zero, dirVec1_one,
        dirVec1_two, dirVec2_zero, dirVec2_one, dirVec2_two]
      first
      | linear_combination A * C * x 0 * x 2 * (A * B * C * hx + hS)
      | linear_combination B * C * x 1 * x 2 * (A * B * C * hx + hS)
      | linear_combination C ^ 2 * x 2 ^ 2 * (A * B * C * hx + hS)

/-- Two vectors in `ℝ^3` with zero cross product and nonzero first vector are scalar multiples. -/
theorem exists_smul_eq_of_crossProduct_eq_zero {u v : Fin 3 → ℝ}
    (h : crossProduct u v = 0) (hu : u ≠ 0) : ∃ t : ℝ, v = t • u := by
  have h0 : u 1 * v 2 - u 2 * v 1 = 0 := by
    simpa [cross_apply] using congrFun h 0
  have h1 : u 2 * v 0 - u 0 * v 2 = 0 := by
    simpa [cross_apply] using congrFun h 1
  have h2 : u 0 * v 1 - u 1 * v 0 = 0 := by
    simpa [cross_apply] using congrFun h 2
  by_cases hu0 : u 0 ≠ 0
  · refine ⟨v 0 / u 0, funext fun i ↦ ?_⟩
    fin_cases i
    · simp [div_mul_cancel₀ _ hu0]
    · simp only [Fin.mk_one, Fin.isValue, Pi.smul_apply, smul_eq_mul]
      rw [div_mul_eq_mul_div, eq_div_iff hu0]; linarith
    · simp only [Fin.reduceFinMk, Fin.isValue, Pi.smul_apply, smul_eq_mul]
      rw [div_mul_eq_mul_div, eq_div_iff hu0]; linarith
  · by_cases hu1 : u 1 ≠ 0
    · refine ⟨v 1 / u 1, funext fun i ↦ ?_⟩
      fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, Pi.smul_apply, smul_eq_mul]
        rw [div_mul_eq_mul_div, eq_div_iff hu1]; linarith
      · simp [div_mul_cancel₀ _ hu1]
      · simp only [Fin.reduceFinMk, Fin.isValue, Pi.smul_apply, smul_eq_mul]
        rw [div_mul_eq_mul_div, eq_div_iff hu1]; linarith
    · have hu2 : u 2 ≠ 0 := fun hz ↦ hu (funext fun i ↦ by fin_cases i <;> simp_all)
      refine ⟨v 2 / u 2, funext fun i ↦ ?_⟩
      fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, Pi.smul_apply, smul_eq_mul]
        rw [div_mul_eq_mul_div, eq_div_iff hu2]; linarith
      · simp only [Fin.mk_one, Fin.isValue, Pi.smul_apply, smul_eq_mul]
        rw [div_mul_eq_mul_div, eq_div_iff hu2]; linarith
      · simp [div_mul_cancel₀ _ hu2]

private theorem crossProduct_dirVec_eq_zero_of_rel {A B C S : ℝ} {x d : Fin 3 → ℝ}
    (h2 : A * d 0 * x 0 + B * d 1 * x 1 + C * d 2 * x 2 = 0)
    (hlin : A * B * (d 0 * x 1 - d 1 * x 0) = S * d 2) :
    crossProduct d (dirVec A B C S x) = 0 := by
  ext i; fin_cases i <;>
    · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, cross_apply,
        cons_val_zero, cons_val_one, cons_val, Pi.zero_apply, dirVec_zero, dirVec_one, dirVec_two]
      first
      | linear_combination -A * B * x 1 * h2 + A * x 0 * hlin
      | linear_combination A * B * x 0 * h2 + B * x 1 * hlin
      | linear_combination C * x 2 * hlin + S * h2

private theorem crossProduct_dirVec1_eq_zero_of_rel {A B C S : ℝ} {x d : Fin 3 → ℝ}
    (h2 : A * d 0 * x 0 + B * d 1 * x 1 + C * d 2 * x 2 = 0)
    (hlin : B * C * (d 1 * x 2 - d 2 * x 1) = S * d 0) :
    crossProduct d (dirVec1 A B C S x) = 0 := by
  ext i; fin_cases i <;>
    · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, cross_apply,
        cons_val_zero, cons_val_one, cons_val, Pi.zero_apply, dirVec1_zero, dirVec1_one,
        dirVec1_two]
      first
      | linear_combination A * x 0 * hlin + S * h2
      | linear_combination -B * C * x 2 * h2 + B * x 1 * hlin
      | linear_combination B * C * x 1 * h2 + C * x 2 * hlin

private theorem crossProduct_dirVec2_eq_zero_of_rel {A B C S : ℝ} {x d : Fin 3 → ℝ}
    (h2 : A * d 0 * x 0 + B * d 1 * x 1 + C * d 2 * x 2 = 0)
    (hlin : A * C * (d 2 * x 0 - d 0 * x 2) = S * d 1) :
    crossProduct d (dirVec2 A B C S x) = 0 := by
  ext i; fin_cases i <;>
    · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, cross_apply,
        cons_val_zero, cons_val_one, cons_val, Pi.zero_apply, dirVec2_zero, dirVec2_one,
        dirVec2_two]
      first
      | linear_combination A * C * x 2 * h2 + A * x 0 * hlin
      | linear_combination B * x 1 * hlin + S * h2
      | linear_combination -A * C * x 0 * h2 + C * x 2 * hlin

/-- Every generating direction at `x ∈ quadric A B C D` is collinear with `dirVec A B C S x`
or `dirVec A B C (-S) x`. -/
theorem generatingDir_collinear_dirVec {A B C D S : ℝ} {x d : Fin 3 → ℝ}
    (hx : x ∈ quadric A B C D) (hS : S ^ 2 = A * B * C * D)
    (hd : IsGeneratingDir A B C x d) :
    crossProduct d (dirVec A B C S x) = 0 ∨ crossProduct d (dirVec A B C (-S) x) = 0 := by
  rw [mem_quadric_iff] at hx
  rcases hd with ⟨h1, h2⟩
  have hsq : (A * B * (d 0 * x 1 - d 1 * x 0)) ^ 2 = (S * d 2) ^ 2 := by
    linear_combination
      A * B * (A * x 0 ^ 2 + B * x 1 ^ 2) * h1 -
      A * B * (A * d 0 * x 0 + B * d 1 * x 1 - C * d 2 * x 2) * h2 -
      A * B * C * d 2 ^ 2 * hx - d 2 ^ 2 * hS
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with hpos | hneg
  · exact Or.inl (crossProduct_dirVec_eq_zero_of_rel h2 hpos)
  · exact Or.inr (crossProduct_dirVec_eq_zero_of_rel h2 (by linarith))

/-- Every generating direction at `x ∈ quadric A B C D` is collinear with `dirVec1 A B C S x`
or `dirVec1 A B C (-S) x`. -/
theorem generatingDir_collinear_dirVec1 {A B C D S : ℝ} {x d : Fin 3 → ℝ}
    (hx : x ∈ quadric A B C D) (hS : S ^ 2 = A * B * C * D)
    (hd : IsGeneratingDir A B C x d) :
    crossProduct d (dirVec1 A B C S x) = 0 ∨ crossProduct d (dirVec1 A B C (-S) x) = 0 := by
  rw [mem_quadric_iff] at hx
  rcases hd with ⟨h1, h2⟩
  have hsq : (B * C * (d 1 * x 2 - d 2 * x 1)) ^ 2 = (S * d 0) ^ 2 := by
    linear_combination
      B * C * (B * x 1 ^ 2 + C * x 2 ^ 2) * h1 -
      B * C * (B * d 1 * x 1 + C * d 2 * x 2 - A * d 0 * x 0) * h2 -
      A * B * C * d 0 ^ 2 * hx - d 0 ^ 2 * hS
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with hpos | hneg
  · exact Or.inl (crossProduct_dirVec1_eq_zero_of_rel h2 hpos)
  · exact Or.inr (crossProduct_dirVec1_eq_zero_of_rel h2 (by linarith))

/-- Every generating direction at `x ∈ quadric A B C D` is collinear with `dirVec2 A B C S x`
or `dirVec2 A B C (-S) x`. -/
theorem generatingDir_collinear_dirVec2 {A B C D S : ℝ} {x d : Fin 3 → ℝ}
    (hx : x ∈ quadric A B C D) (hS : S ^ 2 = A * B * C * D)
    (hd : IsGeneratingDir A B C x d) :
    crossProduct d (dirVec2 A B C S x) = 0 ∨ crossProduct d (dirVec2 A B C (-S) x) = 0 := by
  rw [mem_quadric_iff] at hx
  rcases hd with ⟨h1, h2⟩
  have hsq : (A * C * (d 2 * x 0 - d 0 * x 2)) ^ 2 = (S * d 1) ^ 2 := by
    linear_combination
      A * C * (A * x 0 ^ 2 + C * x 2 ^ 2) * h1 -
      A * C * (A * d 0 * x 0 + C * d 2 * x 2 - B * d 1 * x 1) * h2 -
      A * B * C * d 1 ^ 2 * hx - d 1 ^ 2 * hS
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with hpos | hneg
  · exact Or.inl (crossProduct_dirVec2_eq_zero_of_rel h2 hpos)
  · exact Or.inr (crossProduct_dirVec2_eq_zero_of_rel h2 (by linarith))

/-! ### Non-vanishing criteria for the three cyclic forms -/

/-- `dirVec A B C S x` is nonzero whenever `A ≠ 0`, `B ≠ 0`, and `A x_0^2 + B x_1^2 ≠ 0`. -/
theorem dirVec_ne_zero {A B C S : ℝ} {x : Fin 3 → ℝ}
    (hA : A ≠ 0) (hB : B ≠ 0) (hAB : A * x 0 ^ 2 + B * x 1 ^ 2 ≠ 0) :
    dirVec A B C S x ≠ 0 := by
  intro h
  have h2 : -A * B * (A * x 0 ^ 2 + B * x 1 ^ 2) = 0 := by
    simpa [dirVec_two] using congrFun h 2
  exact mul_ne_zero (mul_ne_zero (neg_ne_zero.2 hA) hB) hAB h2

/-- Global non-vanishing of `dirVec` on `quadric A B C D` when `A B > 0` and `C D > 0`. -/
theorem dirVec_ne_zero_of_pos {A B C D S : ℝ} {x : Fin 3 → ℝ}
    (hx : x ∈ quadric A B C D) (hAB : 0 < A * B) (hCD : 0 < C * D) :
    dirVec A B C S x ≠ 0 := by
  have hA : A ≠ 0 := fun h ↦ by simp [h] at hAB
  have hB : B ≠ 0 := fun h ↦ by simp [h] at hAB
  refine dirVec_ne_zero hA hB fun hsum ↦ ?_
  rw [mem_quadric_iff] at hx
  have hsq : (C * x 2) ^ 2 + C * D = 0 := by linear_combination C * hx - C * hsum
  nlinarith [sq_nonneg (C * x 2)]

/-- `dirVec1 A B C S x` is nonzero whenever `B ≠ 0`, `C ≠ 0`, and `B x_1^2 + C x_2^2 ≠ 0`. -/
theorem dirVec1_ne_zero {A B C S : ℝ} {x : Fin 3 → ℝ}
    (hB : B ≠ 0) (hC : C ≠ 0) (hBC : B * x 1 ^ 2 + C * x 2 ^ 2 ≠ 0) :
    dirVec1 A B C S x ≠ 0 := by
  intro h
  have h0 : -B * C * (B * x 1 ^ 2 + C * x 2 ^ 2) = 0 := by
    simpa [dirVec1_zero] using congrFun h 0
  exact mul_ne_zero (mul_ne_zero (neg_ne_zero.2 hB) hC) hBC h0

/-- Global non-vanishing of `dirVec1` on `quadric A B C D` when `B C > 0` and `A D > 0`. -/
theorem dirVec1_ne_zero_of_pos {A B C D S : ℝ} {x : Fin 3 → ℝ}
    (hx : x ∈ quadric A B C D) (hBC : 0 < B * C) (hAD : 0 < A * D) :
    dirVec1 A B C S x ≠ 0 := by
  have hB : B ≠ 0 := fun h ↦ by simp [h] at hBC
  have hC : C ≠ 0 := fun h ↦ by simp [h] at hBC
  refine dirVec1_ne_zero hB hC fun hsum ↦ ?_
  rw [mem_quadric_iff] at hx
  have hsq : (A * x 0) ^ 2 + A * D = 0 := by linear_combination A * hx - A * hsum
  nlinarith [sq_nonneg (A * x 0)]

/-- `dirVec2 A B C S x` is nonzero whenever `A ≠ 0`, `C ≠ 0`, and `A x_0^2 + C x_2^2 ≠ 0`. -/
theorem dirVec2_ne_zero {A B C S : ℝ} {x : Fin 3 → ℝ}
    (hA : A ≠ 0) (hC : C ≠ 0) (hAC : A * x 0 ^ 2 + C * x 2 ^ 2 ≠ 0) :
    dirVec2 A B C S x ≠ 0 := by
  intro h
  have h1 : -A * C * (A * x 0 ^ 2 + C * x 2 ^ 2) = 0 := by
    simpa [dirVec2_one] using congrFun h 1
  exact mul_ne_zero (mul_ne_zero (neg_ne_zero.2 hA) hC) hAC h1

/-- Global non-vanishing of `dirVec2` on `quadric A B C D` when `A C > 0` and `B D > 0`. -/
theorem dirVec2_ne_zero_of_pos {A B C D S : ℝ} {x : Fin 3 → ℝ}
    (hx : x ∈ quadric A B C D) (hAC : 0 < A * C) (hBD : 0 < B * D) :
    dirVec2 A B C S x ≠ 0 := by
  have hA : A ≠ 0 := fun h ↦ by simp [h] at hAC
  have hC : C ≠ 0 := fun h ↦ by simp [h] at hAC
  refine dirVec2_ne_zero hA hC fun hsum ↦ ?_
  rw [mem_quadric_iff] at hx
  have hsq : (B * x 1) ^ 2 + B * D = 0 := by linear_combination B * hx - B * hsum
  nlinarith [sq_nonneg (B * x 1)]

/-- Every generating direction at `x ∈ quadric A B C D` with `A ≠ 0`, `B ≠ 0`, and
`A x_0^2 + B x_1^2 ≠ 0` is a scalar multiple of `dirVec A B C S x` or `dirVec A B C (-S) x`. -/
theorem generatingDir_exists_smul_dirVec {A B C D S : ℝ} {x d : Fin 3 → ℝ}
    (hx : x ∈ quadric A B C D) (hS : S ^ 2 = A * B * C * D)
    (hd : IsGeneratingDir A B C x d) (hA : A ≠ 0) (hB : B ≠ 0)
    (hAB : A * x 0 ^ 2 + B * x 1 ^ 2 ≠ 0) :
    (∃ t : ℝ, d = t • dirVec A B C S x) ∨ (∃ t : ℝ, d = t • dirVec A B C (-S) x) := by
  rcases generatingDir_collinear_dirVec hx hS hd with h | h
  · left
    have h' : crossProduct (dirVec A B C S x) d = 0 := by rw [← cross_anticomm, h, neg_zero]
    exact exists_smul_eq_of_crossProduct_eq_zero h' (dirVec_ne_zero hA hB hAB)
  · right
    have h' : crossProduct (dirVec A B C (-S) x) d = 0 := by rw [← cross_anticomm, h, neg_zero]
    exact exists_smul_eq_of_crossProduct_eq_zero h' (dirVec_ne_zero hA hB hAB)

/-- Every generating direction at `x ∈ quadric A B C D` with `B ≠ 0`, `C ≠ 0`, and
`B x_1^2 + C x_2^2 ≠ 0` is a scalar multiple of `dirVec1 A B C S x` or `dirVec1 A B C (-S) x`. -/
theorem generatingDir_exists_smul_dirVec1 {A B C D S : ℝ} {x d : Fin 3 → ℝ}
    (hx : x ∈ quadric A B C D) (hS : S ^ 2 = A * B * C * D)
    (hd : IsGeneratingDir A B C x d) (hB : B ≠ 0) (hC : C ≠ 0)
    (hBC : B * x 1 ^ 2 + C * x 2 ^ 2 ≠ 0) :
    (∃ t : ℝ, d = t • dirVec1 A B C S x) ∨ (∃ t : ℝ, d = t • dirVec1 A B C (-S) x) := by
  rcases generatingDir_collinear_dirVec1 hx hS hd with h | h
  · left
    have h' : crossProduct (dirVec1 A B C S x) d = 0 := by rw [← cross_anticomm, h, neg_zero]
    exact exists_smul_eq_of_crossProduct_eq_zero h' (dirVec1_ne_zero hB hC hBC)
  · right
    have h' : crossProduct (dirVec1 A B C (-S) x) d = 0 := by rw [← cross_anticomm, h, neg_zero]
    exact exists_smul_eq_of_crossProduct_eq_zero h' (dirVec1_ne_zero hB hC hBC)

/-! ### Second intersection point with a cylinder and involutivity -/

/-- General cylinder `α x_0^2 + β x_2^2 + γ = 0` parallel to the `x_1`-axis. -/
def genCylinder (α β γ : ℝ) : Set (Fin 3 → ℝ) :=
  {x | α * x 0 ^ 2 + β * x 2 ^ 2 + γ = 0}

/-- Definitional equality for `genCylinder`. -/
theorem genCylinder_def :
    genCylinder = fun α β γ ↦ {x | α * x 0 ^ 2 + β * x 2 ^ 2 + γ = 0} := by rfl

/-- Membership characterization for `genCylinder`. -/
@[simp]
theorem mem_genCylinder_iff (α β γ : ℝ) (x : Fin 3 → ℝ) :
    x ∈ genCylinder α β γ ↔ α * x 0 ^ 2 + β * x 2 ^ 2 + γ = 0 := Iff.rfl

/-- Representation of `cylinder2` as a `genCylinder`. -/
theorem cylinder2_eq_genCylinder (δ : Fin 3 → ℝ) (F2 : ℝ) :
    cylinder2 δ F2 = genCylinder (-F2 * δ 1 * δ 2) (δ 0 * δ 1) (-(1 - F2)) := by
  ext x; simp only [mem_cylinder2_iff, mem_genCylinder_iff]; constructor <;> intro h <;> linarith

/-- Line parameter `v(x)` for the second intersection of `x + v • d` with `genCylinder α β γ`. -/
def stepParam (α β : ℝ) (x d : Fin 3 → ℝ) : ℝ :=
  -2 * (α * d 0 * x 0 + β * d 2 * x 2) / (α * d 0 ^ 2 + β * d 2 ^ 2)

/-- Definitional equality for `stepParam`. -/
theorem stepParam_def :
    stepParam = fun α β x d ↦
      -2 * (α * d 0 * x 0 + β * d 2 * x 2) / (α * d 0 ^ 2 + β * d 2 ^ 2) := by rfl

/-- Evaluation formula for `stepParam`. -/
@[simp]
theorem stepParam_apply (α β : ℝ) (x d : Fin 3 → ℝ) :
    stepParam α β x d = -2 * (α * d 0 * x 0 + β * d 2 * x 2) / (α * d 0 ^ 2 + β * d 2 ^ 2) := by
  rfl

/-- Second-intersection map `x ↦ x + stepParam α β x (d x) • d x` for a direction field `d`. -/
def quadricCylinderMap (α β : ℝ) (d : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  x + stepParam α β x (d x) • d x

/-- Definitional equality for `quadricCylinderMap`. -/
theorem quadricCylinderMap_def :
    quadricCylinderMap = fun α β d x ↦ x + stepParam α β x (d x) • d x := by rfl

/-- Evaluation formula for `quadricCylinderMap`. -/
theorem quadricCylinderMap_apply (α β : ℝ) (d : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 3 → ℝ) :
    quadricCylinderMap α β d x = x + stepParam α β x (d x) • d x := by rfl

/-- Hyperboloid–cylinder involution built from `dirVec`. -/
def hypCylInvolution (A B C S α β : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  quadricCylinderMap α β (dirVec A B C S) x

/-- Definitional equality for `hypCylInvolution`. -/
theorem hypCylInvolution_def :
    hypCylInvolution = fun A B C S α β x ↦ quadricCylinderMap α β (dirVec A B C S) x := by rfl

/-- Evaluation formula for `hypCylInvolution`. -/
theorem hypCylInvolution_apply (A B C S α β : ℝ) (x : Fin 3 → ℝ) :
    hypCylInvolution A B C S α β x =
      x + stepParam α β x (dirVec A B C S x) • dirVec A B C S x := by rfl

/-- Hyperboloid–cylinder involution built from `dirVec1`. -/
def hypCylInvolution1 (A B C S α β : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  quadricCylinderMap α β (dirVec1 A B C S) x

/-- Definitional equality for `hypCylInvolution1`. -/
theorem hypCylInvolution1_def :
    hypCylInvolution1 = fun A B C S α β x ↦ quadricCylinderMap α β (dirVec1 A B C S) x := by rfl

/-- Evaluation formula for `hypCylInvolution1`. -/
theorem hypCylInvolution1_apply (A B C S α β : ℝ) (x : Fin 3 → ℝ) :
    hypCylInvolution1 A B C S α β x =
      x + stepParam α β x (dirVec1 A B C S x) • dirVec1 A B C S x := by rfl

/-- Hyperboloid–cylinder involution built from `dirVec2`. -/
def hypCylInvolution2 (A B C S α β : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  quadricCylinderMap α β (dirVec2 A B C S) x

/-- Definitional equality for `hypCylInvolution2`. -/
theorem hypCylInvolution2_def :
    hypCylInvolution2 = fun A B C S α β x ↦ quadricCylinderMap α β (dirVec2 A B C S) x := by rfl

/-- Evaluation formula for `hypCylInvolution2`. -/
theorem hypCylInvolution2_apply (A B C S α β : ℝ) (x : Fin 3 → ℝ) :
    hypCylInvolution2 A B C S α β x =
      x + stepParam α β x (dirVec2 A B C S x) • dirVec2 A B C S x := by rfl

/-- For `x ∈ genCylinder α β γ` and `α d_0^2 + β d_2^2 ≠ 0`, the line `x + v • d` intersects
`genCylinder α β γ` precisely at `v = 0` and `v = stepParam α β x d`. -/
theorem mem_genCylinder_line_iff {α β γ : ℝ} {x d : Fin 3 → ℝ}
    (hx : x ∈ genCylinder α β γ) (hden : α * d 0 ^ 2 + β * d 2 ^ 2 ≠ 0) (v : ℝ) :
    x + v • d ∈ genCylinder α β γ ↔ v = 0 ∨ v = stepParam α β x d := by
  rw [mem_genCylinder_iff] at hx ⊢
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, stepParam_apply]
  have hpoly :
      α * (x 0 + v * d 0) ^ 2 + β * (x 2 + v * d 2) ^ 2 + γ =
        v * (v * (α * d 0 ^ 2 + β * d 2 ^ 2) + 2 * (α * d 0 * x 0 + β * d 2 * x 2)) := by
    linear_combination hx
  rw [hpoly, mul_eq_zero, eq_div_iff hden]
  exact or_congr_right ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- `hypCylInvolution` maps `quadric A B C D ∩ genCylinder α β γ` into itself whenever the step
denominator is nonzero. -/
theorem hypCylInvolution_mem_inter {A B C D S α β γ : ℝ} {x : Fin 3 → ℝ}
    (hxQ : x ∈ quadric A B C D) (hxC : x ∈ genCylinder α β γ) (hS : S ^ 2 = A * B * C * D)
    (hden : α * dirVec A B C S x 0 ^ 2 + β * dirVec A B C S x 2 ^ 2 ≠ 0) :
    hypCylInvolution A B C S α β x ∈ quadric A B C D ∩ genCylinder α β γ :=
  ⟨line_subset_quadric_dirVec hxQ hS _,
    (mem_genCylinder_line_iff hxC hden _).2 (Or.inr rfl)⟩

/-- `hypCylInvolution1` maps `quadric A B C D ∩ genCylinder α β γ` into itself whenever the step
denominator is nonzero. -/
theorem hypCylInvolution1_mem_inter {A B C D S α β γ : ℝ} {x : Fin 3 → ℝ}
    (hxQ : x ∈ quadric A B C D) (hxC : x ∈ genCylinder α β γ) (hS : S ^ 2 = A * B * C * D)
    (hden : α * dirVec1 A B C S x 0 ^ 2 + β * dirVec1 A B C S x 2 ^ 2 ≠ 0) :
    hypCylInvolution1 A B C S α β x ∈ quadric A B C D ∩ genCylinder α β γ :=
  ⟨line_subset_quadric_dirVec1 hxQ hS _,
    (mem_genCylinder_line_iff hxC hden _).2 (Or.inr rfl)⟩

/-- `hypCylInvolution2` maps `quadric A B C D ∩ genCylinder α β γ` into itself whenever the step
denominator is nonzero. -/
theorem hypCylInvolution2_mem_inter {A B C D S α β γ : ℝ} {x : Fin 3 → ℝ}
    (hxQ : x ∈ quadric A B C D) (hxC : x ∈ genCylinder α β γ) (hS : S ^ 2 = A * B * C * D)
    (hden : α * dirVec2 A B C S x 0 ^ 2 + β * dirVec2 A B C S x 2 ^ 2 ≠ 0) :
    hypCylInvolution2 A B C S α β x ∈ quadric A B C D ∩ genCylinder α β γ :=
  ⟨line_subset_quadric_dirVec2 hxQ hS _,
    (mem_genCylinder_line_iff hxC hden _).2 (Or.inr rfl)⟩

/-- Scaling the direction vector by `t ≠ 0` scales `stepParam` by `t⁻¹`. -/
theorem stepParam_smul (α β : ℝ) (x d : Fin 3 → ℝ) {t : ℝ} (ht : t ≠ 0) :
    stepParam α β x (t • d) = t⁻¹ * stepParam α β x d := by
  simp only [stepParam_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hden : α * d 0 ^ 2 + β * d 2 ^ 2 = 0
  · have hden' : α * (t * d 0) ^ 2 + β * (t * d 2) ^ 2 = 0 := by linear_combination t ^ 2 * hden
    rw [hden, hden', div_zero, div_zero, mul_zero]
  · have hden' : α * (t * d 0) ^ 2 + β * (t * d 2) ^ 2 ≠ 0 := by
      have : α * (t * d 0) ^ 2 + β * (t * d 2) ^ 2 = t ^ 2 * (α * d 0 ^ 2 + β * d 2 ^ 2) := by
        ring
      rw [this]
      exact mul_ne_zero (pow_ne_zero 2 ht) hden
    field_simp [ht, hden, hden']

/-- The second-intersection step `x + stepParam α β x d • d` is invariant under nonzero scaling
of `d`. -/
theorem quadricCylinderMap_smul (α β : ℝ) (x d : Fin 3 → ℝ) {t : ℝ} (ht : t ≠ 0) :
    x + stepParam α β x (t • d) • (t • d) = x + stepParam α β x d • d := by
  rw [stepParam_smul α β x d ht, smul_smul]
  have hmul : t⁻¹ * stepParam α β x d * t = stepParam α β x d := by field_simp [ht]
  rw [hmul]

/-- `hypCylInvolution` and `hypCylInvolution1` coincide wherever both direction vectors are
nonzero. -/
theorem hypCylInvolution_eq_hypCylInvolution1 {A B C D S α β : ℝ} {x : Fin 3 → ℝ}
    (hx : x ∈ quadric A B C D) (hS : S ^ 2 = A * B * C * D)
    (hd : dirVec A B C S x ≠ 0) (hd1 : dirVec1 A B C S x ≠ 0) :
    hypCylInvolution A B C S α β x = hypCylInvolution1 A B C S α β x := by
  obtain ⟨t, ht⟩ :=
    exists_smul_eq_of_crossProduct_eq_zero (crossProduct_dirVec_dirVec1_eq_zero hx hS) hd
  have ht0 : t ≠ 0 := fun hz ↦ hd1 (by simp [ht, hz])
  rw [hypCylInvolution_apply, hypCylInvolution1_apply, ht, quadricCylinderMap_smul α β x _ ht0]

/-- `hypCylInvolution` and `hypCylInvolution2` coincide wherever both direction vectors are
nonzero. -/
theorem hypCylInvolution_eq_hypCylInvolution2 {A B C D S α β : ℝ} {x : Fin 3 → ℝ}
    (hx : x ∈ quadric A B C D) (hS : S ^ 2 = A * B * C * D)
    (hd : dirVec A B C S x ≠ 0) (hd2 : dirVec2 A B C S x ≠ 0) :
    hypCylInvolution A B C S α β x = hypCylInvolution2 A B C S α β x := by
  obtain ⟨t, ht⟩ :=
    exists_smul_eq_of_crossProduct_eq_zero (crossProduct_dirVec_dirVec2_eq_zero hx hS) hd
  have ht0 : t ≠ 0 := fun hz ↦ hd2 (by simp [ht, hz])
  rw [hypCylInvolution_apply, hypCylInvolution2_apply, ht, quadricCylinderMap_smul α β x _ ht0]

/-- Along any generating line `x + v • dirVec A B C S x`, the direction vectors at `x` and at
`x + v • dirVec A B C S x` have vanishing cross product. -/
theorem crossProduct_dirVec_step_eq_zero {A B C D S : ℝ} {x : Fin 3 → ℝ}
    (hx : x ∈ quadric A B C D) (hS : S ^ 2 = A * B * C * D) (v : ℝ) :
    crossProduct (dirVec A B C S x)
      (dirVec A B C S (x + v • dirVec A B C S x)) = 0 := by
  have hd := isGeneratingDir_shift (isGeneratingDir_dirVec hx hS) v
  refine crossProduct_dirVec_eq_zero_of_rel hd.2 ?_
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, dirVec_zero, dirVec_one, dirVec_two]
  ring

/-- Along any generating line `x + v • dirVec1 A B C S x`, the direction vectors at `x` and at
`x + v • dirVec1 A B C S x` have vanishing cross product. -/
theorem crossProduct_dirVec1_step_eq_zero {A B C D S : ℝ} {x : Fin 3 → ℝ}
    (hx : x ∈ quadric A B C D) (hS : S ^ 2 = A * B * C * D) (v : ℝ) :
    crossProduct (dirVec1 A B C S x)
      (dirVec1 A B C S (x + v • dirVec1 A B C S x)) = 0 := by
  have hd := isGeneratingDir_shift (isGeneratingDir_dirVec1 hx hS) v
  refine crossProduct_dirVec1_eq_zero_of_rel hd.2 ?_
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, dirVec1_zero, dirVec1_one, dirVec1_two]
  ring

/-- Along any generating line `x + v • dirVec2 A B C S x`, the direction vectors at `x` and at
`x + v • dirVec2 A B C S x` have vanishing cross product. -/
theorem crossProduct_dirVec2_step_eq_zero {A B C D S : ℝ} {x : Fin 3 → ℝ}
    (hx : x ∈ quadric A B C D) (hS : S ^ 2 = A * B * C * D) (v : ℝ) :
    crossProduct (dirVec2 A B C S x)
      (dirVec2 A B C S (x + v • dirVec2 A B C S x)) = 0 := by
  have hd := isGeneratingDir_shift (isGeneratingDir_dirVec2 hx hS) v
  refine crossProduct_dirVec2_eq_zero_of_rel hd.2 ?_
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, dirVec2_zero, dirVec2_one, dirVec2_two]
  ring

/-- Stepping twice along a fixed direction `d` with `α d_0^2 + β d_2^2 ≠ 0` returns to `x`. -/
theorem step_back_eq_self {α β : ℝ} {x d : Fin 3 → ℝ}
    (hden : α * d 0 ^ 2 + β * d 2 ^ 2 ≠ 0) :
    let y := x + stepParam α β x d • d
    y + stepParam α β y d • d = x := by
  intro y
  have hv : stepParam α β y d = -stepParam α β x d := by
    simp only [y, stepParam_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    field_simp [hden]
    ring
  rw [hv, neg_smul, add_assoc, add_neg_cancel, add_zero]

/-- Involutivity of `hypCylInvolution` on `quadric A B C D`. -/
theorem hypCylInvolution_involutive {A B C D S α β : ℝ} {x : Fin 3 → ℝ}
    (hx : x ∈ quadric A B C D) (hS : S ^ 2 = A * B * C * D)
    (hd : dirVec A B C S x ≠ 0)
    (hd' : dirVec A B C S (hypCylInvolution A B C S α β x) ≠ 0)
    (hden : α * dirVec A B C S x 0 ^ 2 + β * dirVec A B C S x 2 ^ 2 ≠ 0) :
    hypCylInvolution A B C S α β (hypCylInvolution A B C S α β x) = x := by
  have hcr := crossProduct_dirVec_step_eq_zero hx hS (stepParam α β x (dirVec A B C S x))
  obtain ⟨t, ht⟩ := exists_smul_eq_of_crossProduct_eq_zero hcr hd
  have ht0 : t ≠ 0 := fun hz ↦ hd' (by rw [hypCylInvolution_apply, ht, hz, zero_smul])
  rw [hypCylInvolution_apply, hypCylInvolution_apply, ht,
    quadricCylinderMap_smul α β _ _ ht0]
  exact step_back_eq_self hden

/-- Involutivity of `hypCylInvolution1` on `quadric A B C D`. -/
theorem hypCylInvolution1_involutive {A B C D S α β : ℝ} {x : Fin 3 → ℝ}
    (hx : x ∈ quadric A B C D) (hS : S ^ 2 = A * B * C * D)
    (hd : dirVec1 A B C S x ≠ 0)
    (hd' : dirVec1 A B C S (hypCylInvolution1 A B C S α β x) ≠ 0)
    (hden : α * dirVec1 A B C S x 0 ^ 2 + β * dirVec1 A B C S x 2 ^ 2 ≠ 0) :
    hypCylInvolution1 A B C S α β (hypCylInvolution1 A B C S α β x) = x := by
  have hcr := crossProduct_dirVec1_step_eq_zero hx hS (stepParam α β x (dirVec1 A B C S x))
  obtain ⟨t, ht⟩ := exists_smul_eq_of_crossProduct_eq_zero hcr hd
  have ht0 : t ≠ 0 := fun hz ↦ hd' (by rw [hypCylInvolution1_apply, ht, hz, zero_smul])
  rw [hypCylInvolution1_apply, hypCylInvolution1_apply, ht,
    quadricCylinderMap_smul α β _ _ ht0]
  exact step_back_eq_self hden

/-- Involutivity of `hypCylInvolution2` on `quadric A B C D`. -/
theorem hypCylInvolution2_involutive {A B C D S α β : ℝ} {x : Fin 3 → ℝ}
    (hx : x ∈ quadric A B C D) (hS : S ^ 2 = A * B * C * D)
    (hd : dirVec2 A B C S x ≠ 0)
    (hd' : dirVec2 A B C S (hypCylInvolution2 A B C S α β x) ≠ 0)
    (hden : α * dirVec2 A B C S x 0 ^ 2 + β * dirVec2 A B C S x 2 ^ 2 ≠ 0) :
    hypCylInvolution2 A B C S α β (hypCylInvolution2 A B C S α β x) = x := by
  have hcr := crossProduct_dirVec2_step_eq_zero hx hS (stepParam α β x (dirVec2 A B C S x))
  obtain ⟨t, ht⟩ := exists_smul_eq_of_crossProduct_eq_zero hcr hd
  have ht0 : t ≠ 0 := fun hz ↦ hd' (by rw [hypCylInvolution2_apply, ht, hz, zero_smul])
  rw [hypCylInvolution2_apply, hypCylInvolution2_apply, ht,
    quadricCylinderMap_smul α β _ _ ht0]
  exact step_back_eq_self hden

/-- Global involutivity of `hypCylInvolution` when `A B > 0` and `C D > 0`. -/
theorem hypCylInvolution_involutive_of_pos {A B C D S α β : ℝ} {x : Fin 3 → ℝ}
    (hx : x ∈ quadric A B C D) (hS : S ^ 2 = A * B * C * D)
    (hAB : 0 < A * B) (hCD : 0 < C * D)
    (hden : α * dirVec A B C S x 0 ^ 2 + β * dirVec A B C S x 2 ^ 2 ≠ 0) :
    hypCylInvolution A B C S α β (hypCylInvolution A B C S α β x) = x :=
  hypCylInvolution_involutive hx hS (dirVec_ne_zero_of_pos hx hAB hCD)
    (dirVec_ne_zero_of_pos (line_subset_quadric_dirVec hx hS _) hAB hCD) hden

/-- Global involutivity of `hypCylInvolution1` when `B C > 0` and `A D > 0`. -/
theorem hypCylInvolution1_involutive_of_pos {A B C D S α β : ℝ} {x : Fin 3 → ℝ}
    (hx : x ∈ quadric A B C D) (hS : S ^ 2 = A * B * C * D)
    (hBC : 0 < B * C) (hAD : 0 < A * D)
    (hden : α * dirVec1 A B C S x 0 ^ 2 + β * dirVec1 A B C S x 2 ^ 2 ≠ 0) :
    hypCylInvolution1 A B C S α β (hypCylInvolution1 A B C S α β x) = x :=
  hypCylInvolution1_involutive hx hS (dirVec1_ne_zero_of_pos hx hBC hAD)
    (dirVec1_ne_zero_of_pos (line_subset_quadric_dirVec1 hx hS _) hBC hAD) hden

/-! ### Vanishing of the primary direction vector on a genuine one-sheeted hyperboloid -/

/-- On the one-sheeted hyperboloid `-x_0^2 + x_1^2 + x_2^2 - 1 = 0`, at `X = (1, 1, 1)` with
`S = -1`, the primary vector `dirVec` vanishes identically (collapsing `v ↦ X + v • dirVec X` to
the single point `{X}`), whereas the cyclic form `dirVec1` evaluates to `(-2, 0, -2) ≠ 0` and
spans the genuine generating line through `X`. -/
theorem dirVec_vanishes_on_hyperboloid_example :
    let X : Fin 3 → ℝ := ![1, 1, 1]
    X ∈ quadric (-1) 1 1 (-1) ∧
    (-1 : ℝ) ^ 2 = (-1) * 1 * 1 * (-1) ∧
    dirVec (-1) 1 1 (-1) X = 0 ∧
    hypDir (-1) 1 1 (-1) false X = 0 ∧
    dirVec1 (-1) 1 1 (-1) X = ![-2, 0, -2] ∧
    dirVec1 (-1) 1 1 (-1) X ≠ 0 ∧
    ∀ v : ℝ, X + v • dirVec1 (-1) 1 1 (-1) X ∈ quadric (-1) 1 1 (-1) := by
  intro X
  have hX : X ∈ quadric (-1) 1 1 (-1) := by
    simp [X, mem_quadric_iff]
  have hS : (-1 : ℝ) ^ 2 = (-1) * 1 * 1 * (-1) := by norm_num
  have hdir0 : dirVec (-1) 1 1 (-1) X = 0 := by
    ext i; fin_cases i <;> simp [X, dirVec_zero, dirVec_one, dirVec_two]
  have hhyp0 : hypDir (-1) 1 1 (-1) false X = 0 := by
    rw [hypDir_apply, signedRoot_false]
    have hsqrt : -Real.sqrt ((-1 : ℝ) * 1 * 1 * (-1)) = -1 := by norm_num
    rw [hsqrt]
    exact hdir0
  have hdir1 : dirVec1 (-1) 1 1 (-1) X = ![-2, 0, -2] := by
    ext i; fin_cases i <;> simp [X, dirVec1_zero, dirVec1_one, dirVec1_two] <;> norm_num
  have hdir1_ne : dirVec1 (-1) 1 1 (-1) X ≠ 0 := by
    intro h
    rw [hdir1] at h
    have h0 := congrFun h 0
    norm_num at h0
  exact ⟨hX, hS, hdir0, hhyp0, hdir1, hdir1_ne, line_subset_quadric_dirVec1 hX hS⟩

end Papers.arxiv_2206_12003
