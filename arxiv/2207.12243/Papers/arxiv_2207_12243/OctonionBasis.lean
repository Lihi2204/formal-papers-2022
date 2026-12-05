module

/- Source paper attribution (adapted work):
   Adapted from: Munesh Kumari, Kalika Prasad, Hrishikesh Mahato,
   "On k-Mersenne and k-Mersenne-Lucas Octonions", arXiv:2207.12243 (2022-07-25),
   https://arxiv.org/abs/2207.12243. Copyright (c) 2022 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties.
   Modifications: AI-generated Lean 4 formalization; no endorsement by the original authors
   is implied.
-/

public import TauCeti.Analysis.CayleyDickson.Quaternion

/-!
# Real Octonion Basis, Coordinates, Conjugation, Norm, and Multiplication Table

This module formalizes the foundational real octonion infrastructure from Section 1 of Kumari,
Prasad, and Mahato, *On $k$-Mersenne and $k$-Mersenne-Lucas Octonions* (`arXiv:2207.12243`,
staged 2022-07-25), modeling the real octonions directly on `TauCeti.DivisionOctonionReal`.

## Main declarations

* `Papers.«arxiv-2207.12243».octBasis`, `Papers.«arxiv-2207.12243».octCoord`: standard real octonion
  basis `e₀ = 1, e₁ = i, e₂ = j, e₃ = k, e₄ = e, e₅ = ie, e₆ = je, e₇ = ke` and coordinate
  extraction via `TauCeti.DivisionOctonionReal.linearIsometryEquivTuple`.
* `Papers.«arxiv-2207.12243».octonion_eq_sum_octBasis`,
  `Papers.«arxiv-2207.12243».star_octonion_eq_sub_sum`,
  `Papers.«arxiv-2207.12243».norm_octonion_eq_sqrt_sum_sq`,
  `Papers.«arxiv-2207.12243».norm_eq_sqrt_re_mul_star`,
  `Papers.«arxiv-2207.12243».norm_eq_sqrt_star_mul`,
  `Papers.«arxiv-2207.12243».norm_eq_sqrt_octCoord_mul_star`,
  `Papers.«arxiv-2207.12243».norm_eq_sqrt_octCoord_star_mul`,
  `Papers.«arxiv-2207.12243».norm_sq_sum_octBasis`,
  `Papers.«arxiv-2207.12243».norm_sum_octBasis`: basis expansion, conjugation, and norm formulas.
* `Papers.«arxiv-2207.12243».octMulTable`, `Papers.«arxiv-2207.12243».octBasis_mul`: full `8 × 8`
  octonion basis multiplication table.
* `Papers.«arxiv-2207.12243».smul_mul_smul`, `Papers.«arxiv-2207.12243».inv_smul_mul_inv_smul`,
  `Papers.«arxiv-2207.12243».smul_add_smul_mul_smul_add_smul`,
  `Papers.«arxiv-2207.12243».smul_sub_smul_mul_smul_sub_smul`,
  `Papers.«arxiv-2207.12243».smul_add_smul_mul_sub_smul_add_smul_mul`,
  `Papers.«arxiv-2207.12243».smul_sub_smul_mul_sub_smul_sub_smul_mul`: bilinear combination
  helpers on `TauCeti.DivisionOctonionReal`.

## Source correspondence

* `main.tex` (`arXiv:2207.12243`, staged 2022-07-25):
  * Section 1, `\eqref{octonion}`: `Papers.«arxiv-2207.12243».octonion_eq_sum_octBasis`.
  * Section 1, `\eqref{conjugate}`: `Papers.«arxiv-2207.12243».star_octonion_eq_sub_sum`.
  * Section 1, `\eqref{octnorm}`: `Papers.«arxiv-2207.12243».norm_eq_sqrt_re_mul_star`,
    `Papers.«arxiv-2207.12243».norm_eq_sqrt_star_mul`,
    `Papers.«arxiv-2207.12243».norm_eq_sqrt_octCoord_mul_star`,
    `Papers.«arxiv-2207.12243».norm_eq_sqrt_octCoord_star_mul`,
    `Papers.«arxiv-2207.12243».norm_octonion_eq_sqrt_sum_sq`.
  * Section 1, Table `\ref{t1}`: `Papers.«arxiv-2207.12243».octMulTable`,
    `Papers.«arxiv-2207.12243».octBasis_mul`.
-/

@[expose] public section

namespace Papers.arxiv_2207_12243

open scoped Quaternion

/-! ### Real octonion basis, coordinates, conjugation, and norm -/

/-- The standard real basis `{e₀ = 1, e₁ = i, e₂ = j, e₃ = k, e₄ = e, e₅ = ie, e₆ = je, e₇ = ke}`
of `TauCeti.DivisionOctonionReal`. -/
def octBasis : Fin 8 → TauCeti.DivisionOctonionReal
  | 0 => ⟨⟨1, 0, 0, 0⟩, 0⟩
  | 1 => ⟨⟨0, 1, 0, 0⟩, 0⟩
  | 2 => ⟨⟨0, 0, 1, 0⟩, 0⟩
  | 3 => ⟨⟨0, 0, 0, 1⟩, 0⟩
  | 4 => ⟨0, ⟨1, 0, 0, 0⟩⟩
  | 5 => ⟨0, ⟨0, 1, 0, 0⟩⟩
  | 6 => ⟨0, ⟨0, 0, 1, 0⟩⟩
  | 7 => ⟨0, ⟨0, 0, 0, 1⟩⟩

/-- Explicit case-by-case unfolding of `octBasis`. -/
theorem octBasis_def (r : Fin 8) :
    octBasis r = match r with
      | 0 => ⟨⟨1, 0, 0, 0⟩, 0⟩
      | 1 => ⟨⟨0, 1, 0, 0⟩, 0⟩
      | 2 => ⟨⟨0, 0, 1, 0⟩, 0⟩
      | 3 => ⟨⟨0, 0, 0, 1⟩, 0⟩
      | 4 => ⟨0, ⟨1, 0, 0, 0⟩⟩
      | 5 => ⟨0, ⟨0, 1, 0, 0⟩⟩
      | 6 => ⟨0, ⟨0, 0, 1, 0⟩⟩
      | 7 => ⟨0, ⟨0, 0, 0, 1⟩⟩ := by
  fin_cases r <;> rfl

/-- `octBasis r` is the image of the `r`-th standard Euclidean unit vector under
`TauCeti.DivisionOctonionReal.linearIsometryEquivTuple.symm`. -/
theorem octBasis_eq_linearIsometryEquivTuple_symm (r : Fin 8) :
    octBasis r =
      TauCeti.DivisionOctonionReal.linearIsometryEquivTuple.symm (EuclideanSpace.single r 1) := by
  fin_cases r <;> ext <;> simp [octBasis, EuclideanSpace.single]

/-- The zero-th basis element `octBasis 0` is the multiplicative unit `1`. -/
theorem octBasis_zero : octBasis 0 = 1 :=
  rfl

/-- The fifth basis element equals `e₁ * e₄` (`i * e`). -/
theorem octBasis_five_eq : octBasis 5 = octBasis 1 * octBasis 4 := by
  ext <;> simp [octBasis]

/-- The sixth basis element equals `e₂ * e₄` (`j * e`). -/
theorem octBasis_six_eq : octBasis 6 = octBasis 2 * octBasis 4 := by
  ext <;> simp [octBasis]

/-- The seventh basis element equals `e₃ * e₄` (`k * e`). -/
theorem octBasis_seven_eq : octBasis 7 = octBasis 3 * octBasis 4 := by
  ext <;> simp [octBasis]

/-- The `r`-th real coordinate of an octonion `x : TauCeti.DivisionOctonionReal`. -/
noncomputable def octCoord (x : TauCeti.DivisionOctonionReal) (r : Fin 8) : ℝ :=
  TauCeti.DivisionOctonionReal.linearIsometryEquivTuple x r

/-- Definitional formula for `octCoord`. -/
theorem octCoord_def (x : TauCeti.DivisionOctonionReal) (r : Fin 8) :
    octCoord x r = TauCeti.DivisionOctonionReal.linearIsometryEquivTuple x r :=
  rfl

/-- Coordinate `r` of `0` is `0`. -/
@[simp, grind =]
theorem octCoord_zero (r : Fin 8) : octCoord 0 r = 0 := by
  rw [octCoord_def, map_zero]
  rfl

/-- Coordinates are additive on `TauCeti.DivisionOctonionReal`. -/
@[simp, grind =]
theorem octCoord_add (x y : TauCeti.DivisionOctonionReal) (r : Fin 8) :
    octCoord (x + y) r = octCoord x r + octCoord y r := by
  rw [octCoord_def, map_add]
  rfl

/-- Coordinates preserve subtraction on `TauCeti.DivisionOctonionReal`. -/
@[simp, grind =]
theorem octCoord_sub (x y : TauCeti.DivisionOctonionReal) (r : Fin 8) :
    octCoord (x - y) r = octCoord x r - octCoord y r := by
  rw [octCoord_def, map_sub]
  rfl

/-- Coordinates preserve negation on `TauCeti.DivisionOctonionReal`. -/
@[simp, grind =]
theorem octCoord_neg (x : TauCeti.DivisionOctonionReal) (r : Fin 8) :
    octCoord (-x) r = -octCoord x r := by
  rw [octCoord_def, map_neg]
  rfl

/-- Coordinates are real-homogeneous on `TauCeti.DivisionOctonionReal`. -/
@[simp, grind =]
theorem octCoord_smul (c : ℝ) (x : TauCeti.DivisionOctonionReal) (r : Fin 8) :
    octCoord (c • x) r = c * octCoord x r := by
  rw [octCoord_def, map_smul]
  rfl

/-- Coordinates commute with finite sums in `TauCeti.DivisionOctonionReal`. -/
theorem octCoord_sum {ι : Type*} (s : Finset ι) (g : ι → TauCeti.DivisionOctonionReal)
    (r : Fin 8) :
    octCoord (∑ i ∈ s, g i) r = ∑ i ∈ s, octCoord (g i) r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Orthonormality of `octBasis` with respect to `octCoord`. -/
@[simp, grind =]
theorem octCoord_octBasis (s r : Fin 8) :
    octCoord (octBasis s) r = if r = s then 1 else 0 := by
  rw [octCoord_def, octBasis_eq_linearIsometryEquivTuple_symm,
    TauCeti.DivisionOctonionReal.linearIsometryEquivTuple.apply_symm_apply]
  simp [EuclideanSpace.single]

/-- Extracting the `r`-th coordinate from an explicit basis expansion. -/
@[simp]
theorem octCoord_sum_smul_octBasis (f : Fin 8 → ℝ) (r : Fin 8) :
    octCoord (∑ s : Fin 8, f s • octBasis s) r = f r := by
  rw [octCoord_sum]
  simp

/-- Coordinate `r` of `1` is `1` at `r = 0` and `0` otherwise. -/
@[simp, grind =]
theorem octCoord_one (r : Fin 8) :
    octCoord 1 r = if r = 0 then 1 else 0 := by
  rw [← octBasis_zero, octCoord_octBasis]

/-- Coordinates of `star x` negate the imaginary coordinates `r ≠ 0` while fixing `r = 0`. -/
@[simp, grind =]
theorem octCoord_star (x : TauCeti.DivisionOctonionReal) (r : Fin 8) :
    octCoord (star x) r = if r = 0 then octCoord x 0 else -octCoord x r := by
  fin_cases r <;> simp [octCoord_def]

/-- Two real octonions are equal if and only if all eight of their coordinates agree. -/
theorem octonion_ext_iff {x y : TauCeti.DivisionOctonionReal} :
    x = y ↔ ∀ r : Fin 8, octCoord x r = octCoord y r := by
  constructor
  · intro h r
    rw [h]
  · intro h
    apply TauCeti.DivisionOctonionReal.linearIsometryEquivTuple.injective
    ext r
    exact h r

/-- Every real octonion expands uniquely in the standard basis `octBasis`. -/
theorem octonion_eq_sum_octBasis (x : TauCeti.DivisionOctonionReal) :
    x = ∑ r : Fin 8, octCoord x r • octBasis r :=
  octonion_ext_iff.mpr fun r ↦ by simp

/-- Conjugation fixes `octBasis 0`. -/
@[simp]
theorem star_octBasis_zero : star (octBasis 0) = octBasis 0 := by
  ext <;> simp [octBasis]

/-- Conjugation negates each imaginary basis element `octBasis r.succ`. -/
@[simp]
theorem star_octBasis_succ (r : Fin 7) : star (octBasis r.succ) = -octBasis r.succ := by
  fin_cases r <;> ext <;> simp [octBasis]

/-- Conjugation of an arbitrary real octonion in basis coordinates:
`star x = octCoord x 0 • 1 - ∑ r : Fin 7, octCoord x r.succ • octBasis r.succ`. -/
theorem star_octonion_eq_sub_sum (x : TauCeti.DivisionOctonionReal) :
    star x = octCoord x 0 • (1 : TauCeti.DivisionOctonionReal) -
      ∑ r : Fin 7, octCoord x r.succ • octBasis r.succ := by
  conv_lhs => rw [octonion_eq_sum_octBasis x, Fin.sum_univ_succ]
  rw [star_add, TauCeti.CayleyDickson.star_smul, star_octBasis_zero, octBasis_zero, star_sum]
  have hsum : ∑ r : Fin 7, star (octCoord x r.succ • octBasis r.succ) =
      -∑ r : Fin 7, octCoord x r.succ • octBasis r.succ := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [TauCeti.CayleyDickson.star_smul, star_octBasis_succ, smul_neg]
  rw [hsum, sub_eq_add_neg]

/-- The squared norm of a real octonion is the sum of the squares of its eight coordinates. -/
theorem norm_sq_octonion_eq_sum_sq (x : TauCeti.DivisionOctonionReal) :
    ‖x‖ ^ 2 = ∑ r : Fin 8, octCoord x r ^ 2 := by
  have hnorm := TauCeti.DivisionOctonionReal.linearIsometryEquivTuple.norm_map x
  rw [← hnorm, EuclideanSpace.real_norm_sq_eq]
  rfl

/-- The norm of a real octonion equals the square root of the sum of the squares of its eight
coordinates. -/
theorem norm_octonion_eq_sqrt_sum_sq (x : TauCeti.DivisionOctonionReal) :
    ‖x‖ = Real.sqrt (∑ r : Fin 8, octCoord x r ^ 2) := by
  rw [← norm_sq_octonion_eq_sum_sq, Real.sqrt_sq (norm_nonneg x)]

/-- The norm of a real octonion equals `√((x * star x).fst.re)`. -/
theorem norm_eq_sqrt_re_mul_star (x : TauCeti.DivisionOctonionReal) :
    ‖x‖ = Real.sqrt (x * star x).fst.re := by
  rw [TauCeti.CayleyDickson.norm_eq_sqrt_normSq, TauCeti.CayleyDickson.self_mul_star]
  simp

/-- The norm of a real octonion equals `√((star x * x).fst.re)`. -/
theorem norm_eq_sqrt_star_mul (x : TauCeti.DivisionOctonionReal) :
    ‖x‖ = Real.sqrt (star x * x).fst.re := by
  rw [TauCeti.CayleyDickson.norm_eq_sqrt_normSq, TauCeti.CayleyDickson.star_mul_self]
  simp

/-- The norm of a real octonion equals `√(octCoord (x * star x) 0)`. -/
theorem norm_eq_sqrt_octCoord_mul_star (x : TauCeti.DivisionOctonionReal) :
    ‖x‖ = Real.sqrt (octCoord (x * star x) 0) := by
  rw [norm_eq_sqrt_re_mul_star]
  simp [octCoord_def]

/-- The norm of a real octonion equals `√(octCoord (star x * x) 0)`. -/
theorem norm_eq_sqrt_octCoord_star_mul (x : TauCeti.DivisionOctonionReal) :
    ‖x‖ = Real.sqrt (octCoord (star x * x) 0) := by
  rw [norm_eq_sqrt_star_mul]
  simp [octCoord_def]

/-- The product `x * star x` equals the sum of squared coordinates times `1`. -/
theorem self_mul_star_eq_sum_sq_smul_one (x : TauCeti.DivisionOctonionReal) :
    x * star x = (∑ r : Fin 8, octCoord x r ^ 2) • (1 : TauCeti.DivisionOctonionReal) := by
  rw [TauCeti.CayleyDickson.self_mul_star, ← TauCeti.CayleyDickson.norm_sq_eq_normSq,
    norm_sq_octonion_eq_sum_sq]

/-- The product `star x * x` equals the sum of squared coordinates times `1`. -/
theorem star_mul_self_eq_sum_sq_smul_one (x : TauCeti.DivisionOctonionReal) :
    star x * x = (∑ r : Fin 8, octCoord x r ^ 2) • (1 : TauCeti.DivisionOctonionReal) := by
  rw [TauCeti.CayleyDickson.star_mul_self, ← TauCeti.CayleyDickson.norm_sq_eq_normSq,
    norm_sq_octonion_eq_sum_sq]

/-- The squared norm of an octonion given as a linear combination of `octBasis` is the sum of the
squares of its coefficients. -/
theorem norm_sq_sum_octBasis (f : Fin 8 → ℝ) :
    ‖∑ r : Fin 8, f r • octBasis r‖ ^ 2 = ∑ r : Fin 8, f r ^ 2 := by
  rw [norm_sq_octonion_eq_sum_sq]
  simp

/-- The norm of an octonion given as a linear combination of `octBasis` is the square root of the
sum of the squares of its coefficients. -/
theorem norm_sum_octBasis (f : Fin 8 → ℝ) :
    ‖∑ r : Fin 8, f r • octBasis r‖ = Real.sqrt (∑ r : Fin 8, f r ^ 2) := by
  rw [← norm_sq_sum_octBasis, Real.sqrt_sq (norm_nonneg _)]

/-! ### Octonion multiplication table -/

/-- Explicit `8 × 8` multiplication table for the octonion basis `octBasis`. -/
def octMulTable : Fin 8 → Fin 8 → TauCeti.DivisionOctonionReal
  | 0, 0 => octBasis 0
  | 0, 1 => octBasis 1
  | 0, 2 => octBasis 2
  | 0, 3 => octBasis 3
  | 0, 4 => octBasis 4
  | 0, 5 => octBasis 5
  | 0, 6 => octBasis 6
  | 0, 7 => octBasis 7
  | 1, 0 => octBasis 1
  | 1, 1 => -octBasis 0
  | 1, 2 => octBasis 3
  | 1, 3 => -octBasis 2
  | 1, 4 => octBasis 5
  | 1, 5 => -octBasis 4
  | 1, 6 => -octBasis 7
  | 1, 7 => octBasis 6
  | 2, 0 => octBasis 2
  | 2, 1 => -octBasis 3
  | 2, 2 => -octBasis 0
  | 2, 3 => octBasis 1
  | 2, 4 => octBasis 6
  | 2, 5 => octBasis 7
  | 2, 6 => -octBasis 4
  | 2, 7 => -octBasis 5
  | 3, 0 => octBasis 3
  | 3, 1 => octBasis 2
  | 3, 2 => -octBasis 1
  | 3, 3 => -octBasis 0
  | 3, 4 => octBasis 7
  | 3, 5 => -octBasis 6
  | 3, 6 => octBasis 5
  | 3, 7 => -octBasis 4
  | 4, 0 => octBasis 4
  | 4, 1 => -octBasis 5
  | 4, 2 => -octBasis 6
  | 4, 3 => -octBasis 7
  | 4, 4 => -octBasis 0
  | 4, 5 => octBasis 1
  | 4, 6 => octBasis 2
  | 4, 7 => octBasis 3
  | 5, 0 => octBasis 5
  | 5, 1 => octBasis 4
  | 5, 2 => -octBasis 7
  | 5, 3 => octBasis 6
  | 5, 4 => -octBasis 1
  | 5, 5 => -octBasis 0
  | 5, 6 => -octBasis 3
  | 5, 7 => octBasis 2
  | 6, 0 => octBasis 6
  | 6, 1 => octBasis 7
  | 6, 2 => octBasis 4
  | 6, 3 => -octBasis 5
  | 6, 4 => -octBasis 2
  | 6, 5 => octBasis 3
  | 6, 6 => -octBasis 0
  | 6, 7 => -octBasis 1
  | 7, 0 => octBasis 7
  | 7, 1 => -octBasis 6
  | 7, 2 => octBasis 5
  | 7, 3 => octBasis 4
  | 7, 4 => -octBasis 3
  | 7, 5 => -octBasis 2
  | 7, 6 => octBasis 1
  | 7, 7 => -octBasis 0

/-- Products of standard basis elements in `TauCeti.DivisionOctonionReal` agree with
`octMulTable`. -/
theorem octBasis_mul (i j : Fin 8) : octBasis i * octBasis j = octMulTable i j := by
  fin_cases i <;> fin_cases j <;> ext <;> simp [octBasis, octMulTable]

/-- Multiplying by `e₀` on the left fixes each basis element in `octMulTable`. -/
@[simp]
theorem octMulTable_zero_left (j : Fin 8) : octMulTable 0 j = octBasis j := by
  fin_cases j <;> rfl

/-- Multiplying by `e₀` on the right fixes each basis element in `octMulTable`. -/
@[simp]
theorem octMulTable_zero_right (i : Fin 8) : octMulTable i 0 = octBasis i := by
  fin_cases i <;> rfl

/-- Every imaginary basis element squares to `-1` in `octMulTable`. -/
@[simp]
theorem octMulTable_self_succ (i : Fin 7) :
    octMulTable i.succ i.succ = -(1 : TauCeti.DivisionOctonionReal) := by
  fin_cases i <;> rfl

/-- Explicit case-by-case unfolding of `octMulTable`. -/
theorem octMulTable_def (i j : Fin 8) :
    octMulTable i j = match i, j with
      | 0, 0 => octBasis 0
      | 0, 1 => octBasis 1
      | 0, 2 => octBasis 2
      | 0, 3 => octBasis 3
      | 0, 4 => octBasis 4
      | 0, 5 => octBasis 5
      | 0, 6 => octBasis 6
      | 0, 7 => octBasis 7
      | 1, 0 => octBasis 1
      | 1, 1 => -octBasis 0
      | 1, 2 => octBasis 3
      | 1, 3 => -octBasis 2
      | 1, 4 => octBasis 5
      | 1, 5 => -octBasis 4
      | 1, 6 => -octBasis 7
      | 1, 7 => octBasis 6
      | 2, 0 => octBasis 2
      | 2, 1 => -octBasis 3
      | 2, 2 => -octBasis 0
      | 2, 3 => octBasis 1
      | 2, 4 => octBasis 6
      | 2, 5 => octBasis 7
      | 2, 6 => -octBasis 4
      | 2, 7 => -octBasis 5
      | 3, 0 => octBasis 3
      | 3, 1 => octBasis 2
      | 3, 2 => -octBasis 1
      | 3, 3 => -octBasis 0
      | 3, 4 => octBasis 7
      | 3, 5 => -octBasis 6
      | 3, 6 => octBasis 5
      | 3, 7 => -octBasis 4
      | 4, 0 => octBasis 4
      | 4, 1 => -octBasis 5
      | 4, 2 => -octBasis 6
      | 4, 3 => -octBasis 7
      | 4, 4 => -octBasis 0
      | 4, 5 => octBasis 1
      | 4, 6 => octBasis 2
      | 4, 7 => octBasis 3
      | 5, 0 => octBasis 5
      | 5, 1 => octBasis 4
      | 5, 2 => -octBasis 7
      | 5, 3 => octBasis 6
      | 5, 4 => -octBasis 1
      | 5, 5 => -octBasis 0
      | 5, 6 => -octBasis 3
      | 5, 7 => octBasis 2
      | 6, 0 => octBasis 6
      | 6, 1 => octBasis 7
      | 6, 2 => octBasis 4
      | 6, 3 => -octBasis 5
      | 6, 4 => -octBasis 2
      | 6, 5 => octBasis 3
      | 6, 6 => -octBasis 0
      | 6, 7 => -octBasis 1
      | 7, 0 => octBasis 7
      | 7, 1 => -octBasis 6
      | 7, 2 => octBasis 5
      | 7, 3 => octBasis 4
      | 7, 4 => -octBasis 3
      | 7, 5 => -octBasis 2
      | 7, 6 => octBasis 1
      | 7, 7 => -octBasis 0 := by
  fin_cases i <;> fin_cases j <;> rfl

/-! ### Bilinear combination helpers on `TauCeti.DivisionOctonionReal` -/

/-- Product of two scalar-scaled octonions. -/
theorem smul_mul_smul (a b : ℝ) (x y : TauCeti.DivisionOctonionReal) :
    (a • x) * (b • y) = (a * b) • (x * y) := by
  rw [smul_mul_assoc, mul_smul_comm, smul_smul]

/-- Product of two inverse-scaled octonions `(d⁻¹ • x) * (d⁻¹ • y) = (d ^ 2)⁻¹ • (x * y)`. -/
theorem inv_smul_mul_inv_smul (d : ℝ) (x y : TauCeti.DivisionOctonionReal) :
    (d⁻¹ • x) * (d⁻¹ • y) = (d ^ 2)⁻¹ • (x * y) := by
  rw [smul_mul_smul, ← mul_inv, ← sq]

/-- Bilinear expansion of `(a • x + b • y) * (c • x + d • y)` in `TauCeti.DivisionOctonionReal`. -/
theorem smul_add_smul_mul_smul_add_smul (a b c d : ℝ) (x y : TauCeti.DivisionOctonionReal) :
    (a • x + b • y) * (c • x + d • y) =
      (a * c) • (x * x) + (a * d) • (x * y) + (b * c) • (y * x) + (b * d) • (y * y) := by
  rw [add_mul, mul_add, mul_add, smul_mul_smul, smul_mul_smul, smul_mul_smul, smul_mul_smul]
  abel

/-- Bilinear expansion of `(a • x - b • y) * (c • x - d • y)` in `TauCeti.DivisionOctonionReal`. -/
theorem smul_sub_smul_mul_smul_sub_smul (a b c d : ℝ) (x y : TauCeti.DivisionOctonionReal) :
    (a • x - b • y) * (c • x - d • y) =
      (a * c) • (x * x) - (a * d) • (x * y) - (b * c) • (y * x) + (b * d) • (y * y) := by
  rw [sub_mul, mul_sub, mul_sub, smul_mul_smul, smul_mul_smul, smul_mul_smul, smul_mul_smul]
  abel

/-- Difference of two bilinear sum products in `TauCeti.DivisionOctonionReal`. -/
theorem smul_add_smul_mul_sub_smul_add_smul_mul
    (a b c d e f g h : ℝ) (x y : TauCeti.DivisionOctonionReal) :
    (a • x + b • y) * (c • x + d • y) - (e • x + f • y) * (g • x + h • y) =
      (a * c - e * g) • (x * x) + (a * d - e * h) • (x * y) +
        (b * c - f * g) • (y * x) + (b * d - f * h) • (y * y) := by
  rw [smul_add_smul_mul_smul_add_smul, smul_add_smul_mul_smul_add_smul]
  simp only [sub_smul]
  abel

/-- Difference of two bilinear difference products in `TauCeti.DivisionOctonionReal`. -/
theorem smul_sub_smul_mul_sub_smul_sub_smul_mul
    (a b c d e f g h : ℝ) (x y : TauCeti.DivisionOctonionReal) :
    (a • x - b • y) * (c • x - d • y) - (e • x - f • y) * (g • x - h • y) =
      (a * c - e * g) • (x * x) + (e * h - a * d) • (x * y) +
        (f * g - b * c) • (y * x) + (b * d - f * h) • (y * y) := by
  rw [smul_sub_smul_mul_smul_sub_smul, smul_sub_smul_mul_smul_sub_smul]
  simp only [sub_smul]
  abel

end Papers.arxiv_2207_12243
