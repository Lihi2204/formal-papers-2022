module

/- Source paper attribution (adapted work):
   Adapted from: Moawwad El-Mikkawy and AbdelRahman Karawia, "A Hybrid Numerical Algorithm for
   Evaluating n-th Order Tridiagonal Determinants", arXiv:2207.11157 (2022-07-22),
   https://arxiv.org/abs/2207.11157. Copyright (c) 2022 Moawwad El-Mikkawy and AbdelRahman
   Karawia, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5
   of CC BY 4.0). Modifications: AI-generated Lean 4 formalization adapted from the source
   preprint; no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2207_11157.Algorithms
public import Papers.arxiv_2207_11157.HybridAlgorithm

/-!
# Illustrative Examples and Numerical Verifications (Section 3)

Formalization of Examples 3.1--3.5 from Section 3 of `arXiv:2207.11157`, illustrating the
three-term recurrence (`Papers.arxiv_2207_11157.threeTermDet`), symbolic `DETGTRI`
(`Papers.arxiv_2207_11157.detgtriDet`), and hybrid numerical algorithm
(`Papers.arxiv_2207_11157.hybridDet`) across concrete and parameterized tridiagonal families:

1. **Example 3.1 (`4 × 4` zero-pivot fallback)**: explicit `4 × 4` matrix
   `Papers.arxiv_2207_11157.example31Matrix` with `c₂ = 0` (`tridiagPivot ... 1 = 0`), Step 2
   termination at `m = 2` (`idx = 1`), Step 3 evaluations `f₃ = 1` and `f₄ = -1`, and determinant
   `-1`.
2. **Example 3.2 (discrete Laplacian tridiagonal matrix)**: general order `n` determinant
   `n + 1` over arbitrary commutative rings, exact pivot formula `(k + 2) / (k + 1) ≠ 0` in
   characteristic zero showing Step 3 is skipped for `1 ≤ n`, and explicit `n = 9` rational table
   with determinant `10`.
3. **Example 3.3 (unit tridiagonal Toeplitz matrix)**: closed-form period-6 determinant
   `Papers.arxiv_2207_11157.example33ClosedForm` (`1, 0, -1`), verification of `c₂ = 0`
   triggering symbolic `RatFunc.X` in `DETGTRI` for `3 ≤ n` and Step 2 termination at `idx = 1`
   for `2 ≤ n`.
4. **Example 3.4 (linearly graded tridiagonal matrix)**: exact alternating-sign pivot formula
   for `k < n` in characteristic zero, showing all leading pivots `k + 1 < n` are nonzero even
   when `n` is even (`c_n = 0`), Step 3 is skipped for `1 ≤ n`, and closed-form determinant in
   terms of factorials and central binomial coefficients.
5. **Example 3.5 (boundary-1 / interior-2 tridiagonal matrix)**: verification for `3 ≤ n` that
   `c₂ = 0` triggers symbolic `RatFunc.X` in `DETGTRI`, Step 2 stops at `idx = 1`, and closed-form
   period-4 determinant formula for `2 ≤ n` matching all three algorithms.

## Main declarations

* `Papers.arxiv_2207_11157.example31A`, `Papers.arxiv_2207_11157.example31B`,
  `Papers.arxiv_2207_11157.example31D`, `Papers.arxiv_2207_11157.example31Matrix`,
  `Papers.arxiv_2207_11157.example31Matrix_eq_of`,
  `Papers.arxiv_2207_11157.example3_1_hybridPivotState`,
  `Papers.arxiv_2207_11157.example3_1_det`, `Papers.arxiv_2207_11157.example3_1_hybridDet`,
  `Papers.arxiv_2207_11157.example3_1_threeTermDet`,
  `Papers.arxiv_2207_11157.example3_1_detgtriDet`.
* `Papers.arxiv_2207_11157.example3_2_det`, `Papers.arxiv_2207_11157.example3_2_tridiagPivot`,
  `Papers.arxiv_2207_11157.example3_2_skips_step3`,
  `Papers.arxiv_2207_11157.example3_2_rat_table_pivots`,
  `Papers.arxiv_2207_11157.example3_2_rat_table_minors`,
  `Papers.arxiv_2207_11157.example3_2_rat_table_threeTermMinor`,
  `Papers.arxiv_2207_11157.example3_2_rat_nine_hybridPivotState`,
  `Papers.arxiv_2207_11157.example3_2_rat_nine_det`.
* `Papers.arxiv_2207_11157.example33ClosedForm`, `Papers.arxiv_2207_11157.example3_3_det`,
  `Papers.arxiv_2207_11157.example3_3_detgtriFactor_one`,
  `Papers.arxiv_2207_11157.example3_3_hybridPivotState_idx`,
  `Papers.arxiv_2207_11157.example3_3_hybridPivotState`,
  `Papers.arxiv_2207_11157.example3_3_hybridDet`,
  `Papers.arxiv_2207_11157.example3_3_threeTermDet`,
  `Papers.arxiv_2207_11157.example3_3_detgtriDet`.
* `Papers.arxiv_2207_11157.example34A`, `Papers.arxiv_2207_11157.example34B`,
  `Papers.arxiv_2207_11157.example3_4_tridiagPivot`,
  `Papers.arxiv_2207_11157.example3_4_tridiagPivot_ne_zero`,
  `Papers.arxiv_2207_11157.example3_4_detgtriRaw`,
  `Papers.arxiv_2207_11157.example3_4_skips_step3`, `Papers.arxiv_2207_11157.example3_4_det`,
  `Papers.arxiv_2207_11157.example3_4_hybridDet`,
  `Papers.arxiv_2207_11157.example3_4_threeTermDet`,
  `Papers.arxiv_2207_11157.example3_4_detgtriDet`.
* `Papers.arxiv_2207_11157.example35Diag`,
  `Papers.arxiv_2207_11157.example3_5_tridiagPivot_one`,
  `Papers.arxiv_2207_11157.example3_5_detgtriRaw_one`,
  `Papers.arxiv_2207_11157.example3_5_hybridPivotState_idx`,
  `Papers.arxiv_2207_11157.example3_5_hybridPivotState`,
  `Papers.arxiv_2207_11157.example3_5_det`,
  `Papers.arxiv_2207_11157.example3_5_hybridDet`,
  `Papers.arxiv_2207_11157.example3_5_threeTermDet`,
  `Papers.arxiv_2207_11157.example3_5_detgtriDet`,
  `Papers.arxiv_2207_11157.example3_5_hybridDet_eq_det`.

## Source correspondence

* `Paper.tex` (`arXiv:2207.11157`, 2022-07-22):
  - Section 3, Example 3.1 (lines 200--218): `example31A`, `example31B`, `example31D`,
    `example31Matrix`, `example3_1_hybridPivotState`, `example3_1_threeTermMinor_three`,
    `example3_1_threeTermMinor_four`, `example3_1_det`.
  - Section 3, Example 3.2 (lines 220--233): `example3_2_det`, `example3_2_tridiagPivot`,
    `example3_2_skips_step3`, `example3_2_rat_table_pivots`, `example3_2_rat_table_minors`,
    `example3_2_rat_table_threeTermMinor`, `example3_2_rat_nine_det`.
  - Section 3, Example 3.3 (lines 235--256): `example33ClosedForm`, `example3_3_det`,
    `example3_3_detgtriRaw_one`, `example3_3_detgtriFactor_one`, `example3_3_hybridPivotState_idx`,
    `example3_3_hybridPivotState`.
  - Section 3, Example 3.4 (lines 287--314): `example34A`, `example34B`,
    `example3_4_tridiagPivot`, `example3_4_tridiagPivot_ne_zero`, `example3_4_detgtriRaw`,
    `example3_4_skips_step3`, `example3_4_tridiagPivot_last_of_even`, `example3_4_det`.
  - Section 3, Example 3.5 (lines 339--351): `example35Diag`, `example3_5_tridiagPivot_zero`,
    `example3_5_tridiagPivot_one`, `example3_5_detgtriRaw_one`, `example3_5_hybridPivotState_idx`,
    `example3_5_hybridPivotState`, `example3_5_det`, `example3_5_hybridDet_eq_det`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2207_11157

open Matrix

/-! ### 1. Example 3.1: `4 × 4` zero-pivot fallback (`c₂ = 0`) -/

section Example3_1

/-- Superdiagonal entries `[1, -1, 1]` of the `4 × 4` matrix in Example 3.1. -/
def example31A {R : Type*} [Ring R] (k : ℕ) : R :=
  if k = 0 then 1 else if k = 1 then -1 else if k = 2 then 1 else 0

/-- Definitional equation for `example31A`. -/
theorem example31A_def (R : Type*) [Ring R] :
    (example31A : ℕ → R) = fun k ↦
      if k = 0 then 1 else if k = 1 then -1 else if k = 2 then 1 else 0 := by rfl

@[simp, grind =]
theorem example31A_apply {R : Type*} [Ring R] (k : ℕ) :
    (example31A k : R) =
      if k = 0 then 1 else if k = 1 then -1 else if k = 2 then 1 else 0 := by rfl

/-- Subdiagonal entries `[1, 1, -3]` of the `4 × 4` matrix in Example 3.1. -/
def example31B {R : Type*} [Ring R] (k : ℕ) : R :=
  if k = 0 then 1 else if k = 1 then 1 else if k = 2 then -3 else 0

/-- Definitional equation for `example31B`. -/
theorem example31B_def (R : Type*) [Ring R] :
    (example31B : ℕ → R) = fun k ↦
      if k = 0 then 1 else if k = 1 then 1 else if k = 2 then -3 else 0 := by rfl

@[simp, grind =]
theorem example31B_apply {R : Type*} [Ring R] (k : ℕ) :
    (example31B k : R) =
      if k = 0 then 1 else if k = 1 then 1 else if k = 2 then -3 else 0 := by rfl

/-- Main diagonal entries `[1, 1, 2, -1]` of the `4 × 4` matrix in Example 3.1. -/
def example31D {R : Type*} [Ring R] (k : ℕ) : R :=
  if k = 0 then 1 else if k = 1 then 1 else if k = 2 then 2 else if k = 3 then -1 else 0

/-- Definitional equation for `example31D`. -/
theorem example31D_def (R : Type*) [Ring R] :
    (example31D : ℕ → R) = fun k ↦
      if k = 0 then 1 else if k = 1 then 1 else if k = 2 then 2 else if k = 3 then -1 else 0 := by
  rfl

@[simp, grind =]
theorem example31D_apply {R : Type*} [Ring R] (k : ℕ) :
    (example31D k : R) =
      if k = 0 then 1 else if k = 1 then 1 else if k = 2 then 2 else if k = 3 then -1 else 0 := by
  rfl

/-- Explicit `4 × 4` tridiagonal matrix `T₄` from Example 3.1. -/
def example31Matrix (R : Type*) [Ring R] : Matrix (Fin 4) (Fin 4) R :=
  tridiagMatrix example31A example31B example31D 4

/-- Definitional equation for `example31Matrix`. -/
theorem example31Matrix_def (R : Type*) [Ring R] :
    example31Matrix R = tridiagMatrix example31A example31B example31D 4 := by rfl

@[simp, grind =]
theorem example31Matrix_apply (R : Type*) [Ring R] (i j : Fin 4) :
    example31Matrix R i j =
      if (i : ℕ) = j then example31D i
      else if (i : ℕ) + 1 = j then example31A i
      else if (i : ℕ) = (j : ℕ) + 1 then example31B j
      else 0 := by
  rw [example31Matrix_def, tridiagMatrix_apply]

/-- Explicit matrix-entry presentation of `example31Matrix` matching Example 3.1. -/
theorem example31Matrix_eq_of (R : Type*) [Ring R] :
    example31Matrix R =
      of fun i j : Fin 4 ↦
        ![![1, 1, 0, 0],
          ![1, 1, -1, 0],
          ![0, 1, 2, 1],
          ![0, 0, -3, -1]] i j := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- In Example 3.1, the initial pivot `c₁` equals `1`. -/
theorem example3_1_tridiagPivot_zero (K : Type*) [Field K] :
    tridiagPivot example31A example31B example31D 0 = (1 : K) := by
  simp

/-- In Example 3.1, the second pivot `c₂` vanishes (`c₂ = 0`). -/
theorem example3_1_tridiagPivot_one (K : Type*) [Field K] :
    tridiagPivot example31A example31B example31D 1 = (0 : K) := by
  simp

/-- Step 2 of Algorithm 3 on Example 3.1 halts at `m = 2` (`idx = 1`) with `c₂ = 0`, `f₁ = 1`,
and `f₂ = 0`. -/
theorem example3_1_hybridPivotState (K : Type*) [Field K] :
    hybridPivotState example31A example31B example31D 4 =
      (⟨1, 0, 1, 0⟩ : HybridPivotStep K) := by
  rw [hybridPivotState_def]
  change hybridPivotLoop example31A example31B example31D 4 3
      ⟨0, example31D 0, 1, example31D 0⟩ = ⟨1, 0, 1, 0⟩
  rw [hybridPivotLoop_succ, ite_eq_left (by simp)]
  simp only [example31D_apply, example31A_apply, example31B_apply]
  norm_num

/-- Intermediate Step 3 principal minor `f₃ = 1` in Example 3.1. -/
theorem example3_1_threeTermMinor_three (R : Type*) [Ring R] :
    threeTermMinor example31A example31B example31D 3 = (1 : R) := by
  rw [threeTermMinor_add_two, threeTermMinor_add_two, threeTermMinor_one, threeTermMinor_zero]
  simp

/-- Terminal Step 3 principal minor `f₄ = -1` in Example 3.1. -/
theorem example3_1_threeTermMinor_four (R : Type*) [Ring R] :
    threeTermMinor example31A example31B example31D 4 = (-1 : R) := by
  rw [threeTermMinor_add_two, example3_1_threeTermMinor_three, threeTermMinor_add_two,
    threeTermMinor_one, threeTermMinor_zero]
  simp

/-- `threeTermDet` evaluates the Example 3.1 determinant to `-1` over any ring. -/
theorem example3_1_threeTermDet (R : Type*) [Ring R] :
    threeTermDet example31A example31B example31D 4 = (-1 : R) := by
  rw [threeTermDet_eq_threeTermMinor, example3_1_threeTermMinor_four]

/-- Over any commutative ring `R`, `(example31Matrix R).det = -1`. -/
theorem example3_1_det (R : Type*) [CommRing R] :
    (example31Matrix R).det = -1 := by
  rw [example31Matrix_def, ← threeTermDet_eq_det, example3_1_threeTermDet]

/-- Over any field `K`, `hybridDet` evaluates the Example 3.1 determinant to `-1`. -/
theorem example3_1_hybridDet (K : Type*) [Field K] :
    hybridDet example31A example31B example31D 4 = (-1 : K) := by
  rw [hybridDet_eq_det, ← example31Matrix_def, example3_1_det]

/-- Over any field `K`, `detgtriDet` evaluates the Example 3.1 determinant to `-1`. -/
theorem example3_1_detgtriDet (K : Type*) [Field K] :
    detgtriDet example31A example31B example31D 4 = (-1 : K) := by
  rw [detgtriDet_eq_det, ← example31Matrix_def, example3_1_det]

end Example3_1

/-! ### 2. Example 3.2: Discrete 1D Laplacian matrix (`2` on diagonal, `-1` off-diagonal) -/

section Example3_2

/-- Over any ring `R`, the three-term minor of the Example 3.2 tridiagonal matrix at order `n`
equals `(n + 1 : R)`. -/
theorem example3_2_threeTermMinor {R : Type*} [Ring R] (n : ℕ) :
    threeTermMinor (fun _ ↦ (-1 : R)) (fun _ ↦ -1) (fun _ ↦ 2) n = (n + 1 : R) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => norm_num
  | more k ih0 ih1 =>
    rw [threeTermMinor_add_two, ih0, ih1]
    push_cast
    noncomm_ring
    norm_num

/-- Over any commutative ring `R`, the determinant of the `n × n` tridiagonal matrix in Example 3.2
equals `(n + 1 : R)`. -/
theorem example3_2_det {R : Type*} [CommRing R] (n : ℕ) :
    (tridiagMatrix (fun _ ↦ (-1 : R)) (fun _ ↦ -1) (fun _ ↦ 2) n).det = (n + 1 : R) := by
  rw [← threeTermMinor_eq_det, example3_2_threeTermMinor]

/-- Over any characteristic-zero field `K`, the `k`-th auxiliary pivot of Example 3.2 equals
`(k + 2) / (k + 1)`. -/
theorem example3_2_tridiagPivot {K : Type*} [Field K] [CharZero K] (k : ℕ) :
    tridiagPivot (fun _ ↦ (-1 : K)) (fun _ ↦ -1) (fun _ ↦ 2) k =
      ((k + 2 : ℕ) : K) / ((k + 1 : ℕ) : K) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [tridiagPivot_succ, ih]
    have hk1 : ((k + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    have hk2 : ((k + 2 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero (k + 1))
    field_simp [hk1, hk2]
    push_cast
    ring

/-- Over any characteristic-zero field `K`, every pivot of Example 3.2 is nonzero. -/
theorem example3_2_tridiagPivot_ne_zero {K : Type*} [Field K] [CharZero K] (k : ℕ) :
    tridiagPivot (fun _ ↦ (-1 : K)) (fun _ ↦ -1) (fun _ ↦ 2) k ≠ 0 := by
  rw [example3_2_tridiagPivot]
  exact div_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero (k + 1)))
    (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k))

/-- For `1 ≤ n` over any characteristic-zero field `K`, Algorithm 3 skips Step 3 on Example 3.2. -/
theorem example3_2_skips_step3 {K : Type*} [Field K] [CharZero K] {n : ℕ} (hn : 1 ≤ n) :
    (hybridPivotState (fun _ ↦ (-1 : K)) (fun _ ↦ -1) (fun _ ↦ 2) n).idx = n - 1 ∧
      n - 1 - (hybridPivotState (fun _ ↦ (-1 : K)) (fun _ ↦ -1) (fun _ ↦ 2) n).idx = 0 ∧
      hybridDet (fun _ ↦ (-1 : K)) (fun _ ↦ -1) (fun _ ↦ 2) n =
        (hybridPivotState (fun _ ↦ (-1 : K)) (fun _ ↦ -1) (fun _ ↦ 2) n).currMinor :=
  hybridRecurrenceSteps_eq_zero_of_forall_pivot_ne_zero _ _ _ hn
    fun i _ ↦ example3_2_tridiagPivot_ne_zero i

/-- Over any field `K`, `hybridDet` evaluates Example 3.2 to `(n + 1 : K)`. -/
theorem example3_2_hybridDet {K : Type*} [Field K] (n : ℕ) :
    hybridDet (fun _ ↦ (-1 : K)) (fun _ ↦ -1) (fun _ ↦ 2) n = (n + 1 : K) := by
  rw [hybridDet_eq_det, example3_2_det]

/-- Over any ring `R`, `threeTermDet` evaluates Example 3.2 to `(n + 1 : R)`. -/
theorem example3_2_threeTermDet {R : Type*} [Ring R] (n : ℕ) :
    threeTermDet (fun _ ↦ (-1 : R)) (fun _ ↦ -1) (fun _ ↦ 2) n = (n + 1 : R) := by
  rw [threeTermDet_eq_threeTermMinor, example3_2_threeTermMinor]

/-- Over any field `K`, `detgtriDet` evaluates Example 3.2 to `(n + 1 : K)`. -/
theorem example3_2_detgtriDet {K : Type*} [Field K] (n : ℕ) :
    detgtriDet (fun _ ↦ (-1 : K)) (fun _ ↦ -1) (fun _ ↦ 2) n = (n + 1 : K) := by
  rw [detgtriDet_eq_det, example3_2_det]

/-- Concrete `n = 9` pivot table over `ℚ` for Example 3.2 (`c₁ = 2` through `c₉ = 10 / 9`). -/
theorem example3_2_rat_table_pivots :
    (fun i : Fin 9 ↦ tridiagPivot (fun _ ↦ (-1 : ℚ)) (fun _ ↦ -1) (fun _ ↦ 2) i) =
      ![2, 3 / 2, 4 / 3, 5 / 4, 6 / 5, 7 / 6, 8 / 7, 9 / 8, 10 / 9] := by
  ext i
  rw [example3_2_tridiagPivot]
  fin_cases i <;> norm_num

/-- Concrete `n = 9` principal-minor table over `ℚ` for Example 3.2 (`f₁ = 2` through `f₉ = 10`). -/
theorem example3_2_rat_table_minors :
    (fun i : Fin 9 ↦
        (tridiagMatrix (fun _ ↦ (-1 : ℚ)) (fun _ ↦ -1) (fun _ ↦ 2) (i + 1)).det) =
      ![2, 3, 4, 5, 6, 7, 8, 9, 10] := by
  ext i
  rw [example3_2_det]
  fin_cases i <;> norm_num

/-- Concrete `n = 9` `threeTermMinor` table over `ℚ` for Example 3.2 (`f₁ = 2` through
`f₉ = 10`). -/
theorem example3_2_rat_table_threeTermMinor :
    (fun i : Fin 9 ↦ threeTermMinor (fun _ ↦ (-1 : ℚ)) (fun _ ↦ -1) (fun _ ↦ 2) (i + 1)) =
      ![2, 3, 4, 5, 6, 7, 8, 9, 10] := by
  ext i
  rw [example3_2_threeTermMinor]
  fin_cases i <;> norm_num

/-- Terminal Step 2 state of Algorithm 3 on the concrete `n = 9` instance of Example 3.2 over `ℚ`.
-/
theorem example3_2_rat_nine_hybridPivotState :
    hybridPivotState (fun _ ↦ (-1 : ℚ)) (fun _ ↦ -1) (fun _ ↦ 2) 9 =
      ⟨8, 10 / 9, 9, 10⟩ := by
  have hidx : (hybridPivotState (fun _ ↦ (-1 : ℚ)) (fun _ ↦ -1) (fun _ ↦ 2) 9).idx = 8 :=
    (example3_2_skips_step3 (K := ℚ) (n := 9) (by omega)).1
  ext
  · exact hidx
  · rw [hybridPivotState_pivot_eq _ _ _ (by omega), hidx, example3_2_tridiagPivot]; norm_num
  · rw [hybridPivotState_prevMinor_eq_det _ _ _ (by omega), hidx, example3_2_det]; norm_num
  · rw [hybridPivotState_currMinor_eq_det _ _ _ (by omega), hidx, example3_2_det]; norm_num

/-- Determinant and all three algorithmic outputs equal `10` for `n = 9` over `ℚ` in Example 3.2.
-/
theorem example3_2_rat_nine_det :
    hybridDet (fun _ ↦ (-1 : ℚ)) (fun _ ↦ -1) (fun _ ↦ 2) 9 = 10 ∧
      threeTermDet (fun _ ↦ (-1 : ℚ)) (fun _ ↦ -1) (fun _ ↦ 2) 9 = 10 ∧
      detgtriDet (fun _ ↦ (-1 : ℚ)) (fun _ ↦ -1) (fun _ ↦ 2) 9 = 10 ∧
      (tridiagMatrix (fun _ ↦ (-1 : ℚ)) (fun _ ↦ -1) (fun _ ↦ 2) 9).det = 10 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [example3_2_hybridDet]; norm_num
  · rw [example3_2_threeTermDet]; norm_num
  · rw [example3_2_detgtriDet]; norm_num
  · rw [example3_2_det]; norm_num

end Example3_2

/-! ### 3. Example 3.3: All-ones tridiagonal Toeplitz matrix (`mod 6` periodicity) -/

section Example3_3

/-- Closed-form period-6 determinant formula for the `n × n` all-ones tridiagonal Toeplitz matrix
in Example 3.3. -/
def example33ClosedForm {R : Type*} [CommRing R] (n : ℕ) : R :=
  if n % 6 = 0 ∨ n % 6 = 1 then 1 else if n % 6 = 2 ∨ n % 6 = 5 then 0 else -1

/-- Definitional equation for `example33ClosedForm`. -/
theorem example33ClosedForm_def (R : Type*) [CommRing R] :
    (example33ClosedForm : ℕ → R) = fun n ↦
      if n % 6 = 0 ∨ n % 6 = 1 then 1 else if n % 6 = 2 ∨ n % 6 = 5 then 0 else -1 := by rfl

@[simp, grind =]
theorem example33ClosedForm_apply {R : Type*} [CommRing R] (n : ℕ) :
    (example33ClosedForm n : R) =
      if n % 6 = 0 ∨ n % 6 = 1 then 1 else if n % 6 = 2 ∨ n % 6 = 5 then 0 else -1 := by rfl

/-- Over any commutative ring `R`, the `n × n` all-ones tridiagonal determinant in Example 3.3
equals `example33ClosedForm n`. -/
theorem example3_3_det {R : Type*} [CommRing R] (n : ℕ) :
    (tridiagMatrix (fun _ ↦ (1 : R)) (fun _ ↦ 1) (fun _ ↦ 1) n).det =
      example33ClosedForm n := by
  refine det_tridiagMatrix_eq_of_threeTerm (u := example33ClosedForm)
    (by simp) (fun _ ↦ by simp) fun k _ ↦ ?_
  have h1 : (k + 1) % 6 = (k % 6 + 1) % 6 := by omega
  have h2 : (k + 2) % 6 = (k % 6 + 2) % 6 := by omega
  have hlt : k % 6 < 6 := Nat.mod_lt k (by omega)
  simp only [example33ClosedForm_apply, h1, h2]
  interval_cases hmod : k % 6 <;> simp

/-- In Example 3.3 over any field `K`, the first pivot `c₁` equals `1`. -/
theorem example3_3_tridiagPivot_zero (K : Type*) [Field K] :
    tridiagPivot (fun _ ↦ (1 : K)) (fun _ ↦ 1) (fun _ ↦ 1) 0 = 1 := by
  simp

/-- In Example 3.3 over any field `K`, the second pivot `c₂` equals `0`. -/
theorem example3_3_tridiagPivot_one (K : Type*) [Field K] :
    tridiagPivot (fun _ ↦ (1 : K)) (fun _ ↦ 1) (fun _ ↦ 1) 1 = 0 := by
  simp

/-- In Example 3.3 over any field `K`, the second `DETGTRI` raw pivot vanishes
(`detgtriRaw ... 1 = 0`). -/
theorem example3_3_detgtriRaw_one (K : Type*) [Field K] :
    detgtriRaw (fun _ ↦ (1 : K)) (fun _ ↦ 1) (fun _ ↦ 1) 1 = 0 := by
  rw [detgtriRaw_succ, detgtriRaw_zero, ite_eq_right (by simp)]
  simp

/-- For `3 ≤ n` over any field `K`, `DETGTRI` substitutes the symbolic indeterminate `RatFunc.X`
at index `1` (`c₂ = 0`) in Example 3.3. -/
theorem example3_3_detgtriFactor_one {K : Type*} [Field K] {n : ℕ} (hn : 3 ≤ n) :
    detgtriFactor (fun _ ↦ (1 : K)) (fun _ ↦ 1) (fun _ ↦ 1) n 1 = RatFunc.X := by
  rw [detgtriFactor_def, ite_eq_left ⟨by omega, example3_3_detgtriRaw_one K⟩]

/-- For `2 ≤ n` over any field `K`, Step 2 of Algorithm 3 on Example 3.3 stops at `idx = 1`
(`m = 2`). -/
theorem example3_3_hybridPivotState_idx {K : Type*} [Field K] {n : ℕ} (hn : 2 ≤ n) :
    (hybridPivotState (fun _ ↦ (1 : K)) (fun _ ↦ 1) (fun _ ↦ 1) n).idx = 1 := by
  refine hybridPivotState_idx_eq_of_first_zero _ _ _ (by omega) (fun r hr ↦ ?_) ?_
  · obtain rfl : r = 0 := by omega
    simp
  · exact Or.inr (example3_3_tridiagPivot_one K)

/-- For `2 ≤ n` over any field `K`, Step 2 of Algorithm 3 on Example 3.3 terminates in state
`⟨1, 0, 1, 0⟩`. -/
theorem example3_3_hybridPivotState {K : Type*} [Field K] {n : ℕ} (hn : 2 ≤ n) :
    hybridPivotState (fun _ ↦ (1 : K)) (fun _ ↦ 1) (fun _ ↦ 1) n = ⟨1, 0, 1, 0⟩ := by
  have hidx := example3_3_hybridPivotState_idx (K := K) hn
  ext
  · exact hidx
  · rw [hybridPivotState_pivot_eq _ _ _ (by omega), hidx, example3_3_tridiagPivot_one]
  · rw [hybridPivotState_prevMinor_eq_det _ _ _ (by omega), hidx, example3_3_det]; simp
  · rw [hybridPivotState_currMinor_eq_det _ _ _ (by omega), hidx, example3_3_det]; simp

/-- Over any field `K`, `hybridDet` evaluates Example 3.3 to `example33ClosedForm n`. -/
theorem example3_3_hybridDet {K : Type*} [Field K] (n : ℕ) :
    hybridDet (fun _ ↦ (1 : K)) (fun _ ↦ 1) (fun _ ↦ 1) n = example33ClosedForm n := by
  rw [hybridDet_eq_det, example3_3_det]

/-- Over any commutative ring `R`, `threeTermDet` evaluates Example 3.3 to
`example33ClosedForm n`. -/
theorem example3_3_threeTermDet {R : Type*} [CommRing R] (n : ℕ) :
    threeTermDet (fun _ ↦ (1 : R)) (fun _ ↦ 1) (fun _ ↦ 1) n = example33ClosedForm n := by
  rw [threeTermDet_eq_det, example3_3_det]

/-- Over any field `K`, `detgtriDet` evaluates Example 3.3 to `example33ClosedForm n`. -/
theorem example3_3_detgtriDet {K : Type*} [Field K] (n : ℕ) :
    detgtriDet (fun _ ↦ (1 : K)) (fun _ ↦ 1) (fun _ ↦ 1) n = example33ClosedForm n := by
  rw [detgtriDet_eq_det, example3_3_det]

end Example3_3

/-! ### 4. Example 3.4: Linearly graded tridiagonal matrix -/

section Example3_4

/-- Superdiagonal entries `a_j = j + 1` of the `n × n` matrix in Example 3.4. -/
def example34A {R : Type*} [Ring R] (j : ℕ) : R :=
  (j + 1 : R)

/-- Definitional equation for `example34A`. -/
theorem example34A_def (R : Type*) [Ring R] :
    (example34A : ℕ → R) = fun j : ℕ ↦ (j + 1 : R) := by rfl

@[simp, grind =]
theorem example34A_apply {R : Type*} [Ring R] (j : ℕ) :
    (example34A j : R) = (j + 1 : R) := by rfl

/-- Subdiagonal entries `b_j = n - 1 - j` of the `n × n` matrix in Example 3.4. -/
def example34B {R : Type*} [Ring R] (n j : ℕ) : R :=
  ((n - 1 - j : ℕ) : R)

/-- Definitional equation for `example34B`. -/
theorem example34B_def (R : Type*) [Ring R] (n : ℕ) :
    (example34B n : ℕ → R) = fun j ↦ ((n - 1 - j : ℕ) : R) := by rfl

@[simp, grind =]
theorem example34B_apply {R : Type*} [Ring R] (n j : ℕ) :
    (example34B n j : R) = ((n - 1 - j : ℕ) : R) := by rfl

/-- Exact alternating-sign formula for the first `n` auxiliary pivots `c_k` (`k < n`) of
Example 3.4 over any characteristic-zero field `K`. -/
theorem example3_4_tridiagPivot {K : Type*} [Field K] [CharZero K] {n k : ℕ} (hk : k < n) :
    tridiagPivot example34A (example34B n) (fun _ ↦ 1) k =
      if Even k then (k + 1 : K) else -((n - (k + 1) : ℕ) : K) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hprev := ih (Nat.lt_of_succ_lt hk)
    rw [tridiagPivot_succ, hprev]
    by_cases he : Even k
    · have hne : ¬Even (k + 1) := by rwa [Nat.even_add_one, not_not]
      rw [ite_eq_left he, ite_eq_right hne]
      have hk1 : (k + 1 : K) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
      have hsub : n - 1 - k = n - (k + 1 + 1) + 1 := by omega
      simp only [example34A_apply, example34B_apply, hsub]
      field_simp [hk1]
      push_cast
      ring
    · have he1 : Even (k + 1) := Nat.even_add_one.mpr he
      rw [ite_eq_right he, ite_eq_left he1]
      have hksub : ((n - (k + 1) : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hsub : n - 1 - k = n - (k + 1) := by omega
      simp only [example34A_apply, example34B_apply, hsub]
      field_simp [hksub]
      push_cast
      ring

/-- Over any characteristic-zero field `K`, every leading pivot `tridiagPivot ... k` (`k + 1 < n`)
of Example 3.4 is nonzero, regardless of the parity of `n`. -/
theorem example3_4_tridiagPivot_ne_zero {K : Type*} [Field K] [CharZero K] {n k : ℕ}
    (hk : k + 1 < n) :
    tridiagPivot example34A (example34B n) (fun _ ↦ (1 : K)) k ≠ 0 := by
  rw [example3_4_tridiagPivot (Nat.lt_of_succ_lt hk)]
  split_ifs
  · exact_mod_cast Nat.succ_ne_zero k
  · exact neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (by omega))

/-- Over any characteristic-zero field `K`, the first `n` raw `DETGTRI` pivots (`k < n`) of
the linearly graded tridiagonal matrix evaluate to constant rational functions matching the
alternating-sign pivot formula. -/
theorem example3_4_detgtriRaw {K : Type*} [Field K] [CharZero K] {n k : ℕ} (hk : k < n) :
    detgtriRaw example34A (example34B n) (fun _ ↦ (1 : K)) k =
      RatFunc.C (if Even k then (k + 1 : K) else -((n - (k + 1) : ℕ) : K)) := by
  rw [detgtriRaw_eq_C_tridiagPivot _ _ _ (r := k) (fun j hj ↦
      example3_4_tridiagPivot_ne_zero (Nat.lt_of_le_of_lt hj hk)),
    example3_4_tridiagPivot hk]

/-- For `1 ≤ n` over any characteristic-zero field `K`, Algorithm 3 skips Step 3 on Example 3.4. -/
theorem example3_4_skips_step3 {K : Type*} [Field K] [CharZero K] {n : ℕ} (hn : 1 ≤ n) :
    (hybridPivotState example34A (example34B n) (fun _ ↦ (1 : K)) n).idx = n - 1 ∧
      n - 1 - (hybridPivotState example34A (example34B n) (fun _ ↦ (1 : K)) n).idx = 0 ∧
      hybridDet example34A (example34B n) (fun _ ↦ (1 : K)) n =
        (hybridPivotState example34A (example34B n) (fun _ ↦ (1 : K)) n).currMinor :=
  hybridRecurrenceSteps_eq_zero_of_forall_pivot_ne_zero _ _ _ hn
    fun _ hi ↦ example3_4_tridiagPivot_ne_zero hi

/-- When `1 ≤ n` and `n` is even, the final pivot `c_n` (`tridiagPivot ... (n - 1)`) in
Example 3.4 vanishes. -/
theorem example3_4_tridiagPivot_last_of_even {K : Type*} [Field K] [CharZero K] {n : ℕ}
    (hn : 1 ≤ n) (he : Even n) :
    tridiagPivot example34A (example34B n) (fun _ ↦ (1 : K)) (n - 1) = 0 := by
  rw [example3_4_tridiagPivot (by omega)]
  have hodd : ¬Even (n - 1) := by
    obtain ⟨m, hm⟩ := he
    rcases m with _ | m
    · omega
    · rw [show n - 1 = 2 * m + 1 by omega]; simp
  rw [ite_eq_right hodd, show n - (n - 1 + 1) = 0 by omega]
  simp

private lemma oddProd_mul_two_pow_mul_factorial (m : ℕ) :
    (∏ r ∈ Finset.range m, (2 * r + 1)) * 2 ^ m * m.factorial = (2 * m).factorial := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, pow_succ, Nat.factorial_succ]
    have hfac : (2 * (m + 1)).factorial = (2 * m + 2) * (2 * m + 1) * (2 * m).factorial := by
      rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
      ring
    rw [hfac, ← ih]
    ring

private lemma oddProd_succ_mul_oddProd_mul_two_pow (m : ℕ) :
    (∏ r ∈ Finset.range (m + 1), (2 * r + 1)) * (∏ r ∈ Finset.range m, (2 * r + 1)) *
        2 ^ (2 * m) =
      (2 * m + 1).factorial * Nat.choose (2 * m) m := by
  apply Nat.mul_right_cancel (Nat.mul_pos (Nat.factorial_pos m) (Nat.factorial_pos m))
  have h1 := oddProd_mul_two_pow_mul_factorial m
  have hchoose : Nat.choose (2 * m) m * (m.factorial * m.factorial) = (2 * m).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (show m ≤ 2 * m by omega)
    simpa [show 2 * m - m = m by omega, mul_assoc] using h
  calc
    (∏ r ∈ Finset.range (m + 1), (2 * r + 1)) * (∏ r ∈ Finset.range m, (2 * r + 1)) *
        2 ^ (2 * m) * (m.factorial * m.factorial)
      = (2 * m + 1) *
          ((∏ r ∈ Finset.range m, (2 * r + 1)) * 2 ^ m * m.factorial) *
          ((∏ r ∈ Finset.range m, (2 * r + 1)) * 2 ^ m * m.factorial) := by
          rw [Finset.prod_range_succ, show 2 * m = m + m by omega, pow_add]; ring
    _ = (2 * m + 1) * (2 * m).factorial * (2 * m).factorial := by rw [h1]
    _ = (2 * m + 1).factorial * (Nat.choose (2 * m) m * (m.factorial * m.factorial)) := by
          rw [Nat.factorial_succ, hchoose]
    _ = (2 * m + 1).factorial * Nat.choose (2 * m) m * (m.factorial * m.factorial) := by ring

private lemma prod_range_two_mul {M : Type*} [CommMonoid M] (g : ℕ → M) (k : ℕ) :
    ∏ i ∈ Finset.range (2 * k), g i =
      (∏ r ∈ Finset.range k, g (2 * r)) * (∏ r ∈ Finset.range k, g (2 * r + 1)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, Finset.prod_range_succ, Finset.prod_range_succ, ih,
      Finset.prod_range_succ, Finset.prod_range_succ]
    ac_rfl

/-- Closed-form determinant of the `n × n` matrix in Example 3.4 for `1 ≤ n` over any
characteristic-zero field `K`. -/
theorem example3_4_det {K : Type*} [Field K] [CharZero K] {n : ℕ} (hn : 1 ≤ n) :
    (tridiagMatrix example34A (example34B n) (fun _ ↦ 1) n).det =
      if Even n then 0
      else (-1 : K) ^ ((n - 1) / 2) * (n.factorial : K) / (2 : K) ^ (n - 1) *
        ((Nat.choose (n - 1) ((n - 1) / 2) : ℕ) : K) := by
  rw [det_tridiagMatrix_eq_prod_tridiagPivot _ _ _ _ fun _ hi ↦
    example3_4_tridiagPivot_ne_zero hi]
  by_cases he : Even n
  · rw [ite_eq_left he]
    exact Finset.prod_eq_zero (Finset.mem_univ ⟨n - 1, by omega⟩)
      (example3_4_tridiagPivot_last_of_even hn he)
  · rw [ite_eq_right he]
    obtain ⟨m, rfl⟩ := Nat.not_even_iff_odd.mp he
    have hprod :
        (∏ i : Fin (2 * m + 1), tridiagPivot example34A (example34B (2 * m + 1)) (fun _ ↦ 1) i) =
          ∏ i ∈ Finset.range (2 * m + 1),
            (if Even i then (i + 1 : K) else -((2 * m + 1 - (i + 1) : ℕ) : K)) := by
      rw [← Fin.prod_univ_eq_prod_range (fun i ↦
        if Even i then (i + 1 : K) else -((2 * m + 1 - (i + 1) : ℕ) : K))]
      exact Finset.prod_congr rfl fun i _ ↦ example3_4_tridiagPivot i.isLt
    rw [hprod, Finset.prod_range_succ, prod_range_two_mul]
    have h1 :
        (∏ r ∈ Finset.range m,
            if Even (2 * r) then ((2 * r : ℕ) + 1 : K)
            else -((2 * m + 1 - (2 * r + 1) : ℕ) : K)) *
          (if Even (2 * m) then ((2 * m : ℕ) + 1 : K)
          else -((2 * m + 1 - (2 * m + 1) : ℕ) : K)) =
          ∏ r ∈ Finset.range (m + 1), ((2 * r + 1 : ℕ) : K) := by
      rw [ite_eq_left ⟨m, by omega⟩, Finset.prod_range_succ]
      congr 1
      · exact Finset.prod_congr rfl fun r _ ↦ by
          rw [ite_eq_left ⟨r, by omega⟩]; push_cast; rfl
      · push_cast; rfl
    have h2 :
        (∏ r ∈ Finset.range m,
            if Even (2 * r + 1) then ((2 * r + 1 : ℕ) + 1 : K)
            else -((2 * m + 1 - (2 * r + 1 + 1) : ℕ) : K)) =
          (-1 : K) ^ m * ∏ r ∈ Finset.range m, ((2 * r + 1 : ℕ) : K) := by
      have hcongr :
          (∏ r ∈ Finset.range m,
              if Even (2 * r + 1) then ((2 * r + 1 : ℕ) + 1 : K)
              else -((2 * m + 1 - (2 * r + 1 + 1) : ℕ) : K)) =
            ∏ r ∈ Finset.range m, (-1 : K) * ((2 * (m - 1 - r) + 1 : ℕ) : K) := by
        refine Finset.prod_congr rfl fun r hr ↦ ?_
        have hr' := Finset.mem_range.mp hr
        rw [ite_eq_right (by simp),
          show 2 * m + 1 - (2 * r + 1 + 1) = 2 * (m - 1 - r) + 1 by omega]
        ring
      rw [hcongr, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
        Finset.prod_range_reflect (fun r ↦ ((2 * r + 1 : ℕ) : K)) m]
    have hswap :
        (∏ r ∈ Finset.range m,
            if Even (2 * r) then ((2 * r : ℕ) + 1 : K)
            else -((2 * m + 1 - (2 * r + 1) : ℕ) : K)) *
          (∏ r ∈ Finset.range m,
            if Even (2 * r + 1) then ((2 * r + 1 : ℕ) + 1 : K)
            else -((2 * m + 1 - (2 * r + 1 + 1) : ℕ) : K)) *
          (if Even (2 * m) then ((2 * m : ℕ) + 1 : K)
          else -((2 * m + 1 - (2 * m + 1) : ℕ) : K)) =
          (∏ r ∈ Finset.range (m + 1), ((2 * r + 1 : ℕ) : K)) *
            ((-1 : K) ^ m * ∏ r ∈ Finset.range m, ((2 * r + 1 : ℕ) : K)) := by
      calc
        _ = ((∏ r ∈ Finset.range m,
                if Even (2 * r) then ((2 * r : ℕ) + 1 : K)
                else -((2 * m + 1 - (2 * r + 1) : ℕ) : K)) *
              (if Even (2 * m) then ((2 * m : ℕ) + 1 : K)
              else -((2 * m + 1 - (2 * m + 1) : ℕ) : K))) *
            (∏ r ∈ Finset.range m,
              if Even (2 * r + 1) then ((2 * r + 1 : ℕ) + 1 : K)
              else -((2 * m + 1 - (2 * r + 1 + 1) : ℕ) : K)) := by ring
        _ = _ := by rw [h1, h2]
    rw [hswap]
    have hnat :
        ((∏ r ∈ Finset.range (m + 1), (2 * r + 1) : ℕ) : K) *
            ((∏ r ∈ Finset.range m, (2 * r + 1) : ℕ) : K) * (2 : K) ^ (2 * m) =
          ((2 * m + 1).factorial : K) * ((Nat.choose (2 * m) m : ℕ) : K) := by
      exact_mod_cast oddProd_succ_mul_oddProd_mul_two_pow m
    rw [show 2 * m + 1 - 1 = 2 * m by omega, show (2 * m) / 2 = m by omega,
      div_mul_eq_mul_div, eq_div_iff (pow_ne_zero _ (by norm_num))]
    push_cast at hnat ⊢
    calc
      (∏ r ∈ Finset.range (m + 1), ((2 * r : K) + 1)) *
            ((-1 : K) ^ m * ∏ r ∈ Finset.range m, ((2 * r : K) + 1)) * (2 : K) ^ (2 * m)
        = (-1 : K) ^ m *
            ((∏ r ∈ Finset.range (m + 1), ((2 * r : K) + 1)) *
              (∏ r ∈ Finset.range m, ((2 * r : K) + 1)) * (2 : K) ^ (2 * m)) := by ring
      _ = (-1 : K) ^ m * (((2 * m + 1).factorial : K) * ((Nat.choose (2 * m) m : ℕ) : K)) := by
            rw [hnat]
      _ = (-1 : K) ^ m * ((2 * m + 1).factorial : K) * ((Nat.choose (2 * m) m : ℕ) : K) := by ring

/-- Over any characteristic-zero field `K` and for `1 ≤ n`, `hybridDet` agrees with the
closed-form determinant formula of Example 3.4. -/
theorem example3_4_hybridDet {K : Type*} [Field K] [CharZero K] {n : ℕ} (hn : 1 ≤ n) :
    hybridDet example34A (example34B n) (fun _ ↦ 1) n =
      if Even n then 0
      else (-1 : K) ^ ((n - 1) / 2) * (n.factorial : K) / (2 : K) ^ (n - 1) *
        ((Nat.choose (n - 1) ((n - 1) / 2) : ℕ) : K) := by
  rw [hybridDet_eq_det, example3_4_det hn]

/-- Over any characteristic-zero field `K` and for `1 ≤ n`, `threeTermDet` agrees with the
closed-form determinant formula of Example 3.4. -/
theorem example3_4_threeTermDet {K : Type*} [Field K] [CharZero K] {n : ℕ} (hn : 1 ≤ n) :
    threeTermDet example34A (example34B n) (fun _ ↦ 1) n =
      if Even n then 0
      else (-1 : K) ^ ((n - 1) / 2) * (n.factorial : K) / (2 : K) ^ (n - 1) *
        ((Nat.choose (n - 1) ((n - 1) / 2) : ℕ) : K) := by
  rw [threeTermDet_eq_det, example3_4_det hn]

/-- Over any characteristic-zero field `K` and for `1 ≤ n`, `detgtriDet` agrees with the
closed-form determinant formula of Example 3.4. -/
theorem example3_4_detgtriDet {K : Type*} [Field K] [CharZero K] {n : ℕ} (hn : 1 ≤ n) :
    detgtriDet example34A (example34B n) (fun _ ↦ 1) n =
      if Even n then 0
      else (-1 : K) ^ ((n - 1) / 2) * (n.factorial : K) / (2 : K) ^ (n - 1) *
        ((Nat.choose (n - 1) ((n - 1) / 2) : ℕ) : K) := by
  rw [detgtriDet_eq_det, example3_4_det hn]

end Example3_4

/-! ### 5. Example 3.5: Boundary-`1` / interior-`2` tridiagonal matrix (`c₂ = 0`) -/

section Example3_5

/-- Main diagonal entries `d₀ = d_{n-1} = 1` and `d_k = 2` (`0 < k < n - 1`) of Example 3.5. -/
def example35Diag {R : Type*} [Ring R] (n k : ℕ) : R :=
  if k = 0 ∨ k + 1 = n then 1 else 2

/-- Definitional equation for `example35Diag`. -/
theorem example35Diag_def (R : Type*) [Ring R] (n : ℕ) :
    (example35Diag n : ℕ → R) = fun k ↦ if k = 0 ∨ k + 1 = n then 1 else 2 := by rfl

@[simp, grind =]
theorem example35Diag_apply {R : Type*} [Ring R] (n k : ℕ) :
    (example35Diag n k : R) = if k = 0 ∨ k + 1 = n then 1 else 2 := by rfl

/-- In Example 3.5 over any field `K`, the first pivot `c₁` equals `1`. -/
theorem example3_5_tridiagPivot_zero {K : Type*} [Field K] (n : ℕ) :
    tridiagPivot (fun _ ↦ (1 : K)) (fun _ ↦ 2) (example35Diag n) 0 = 1 := by
  simp

/-- For `3 ≤ n` over any field `K`, the second pivot `c₂` in Example 3.5 vanishes. -/
theorem example3_5_tridiagPivot_one {K : Type*} [Field K] {n : ℕ} (hn : 3 ≤ n) :
    tridiagPivot (fun _ ↦ (1 : K)) (fun _ ↦ 2) (example35Diag n) 1 = 0 := by
  have h0 : example35Diag n 0 = (1 : K) := by simp
  have h1 : example35Diag n 1 = (2 : K) := by rw [example35Diag_apply, ite_eq_right (by omega)]
  rw [tridiagPivot_succ, tridiagPivot_zero, h0, h1]
  norm_num

/-- For `3 ≤ n` over any field `K`, the second `DETGTRI` raw pivot in Example 3.5 vanishes. -/
theorem example3_5_detgtriRaw_one {K : Type*} [Field K] {n : ℕ} (hn : 3 ≤ n) :
    detgtriRaw (fun _ ↦ (1 : K)) (fun _ ↦ 2) (example35Diag n) 1 = 0 := by
  have h0 : example35Diag n 0 = (1 : K) := by simp
  have h1 : example35Diag n 1 = (2 : K) := by rw [example35Diag_apply, ite_eq_right (by omega)]
  rw [detgtriRaw_succ, detgtriRaw_zero, h0, h1, map_one, ite_eq_right one_ne_zero]
  norm_num

/-- For `3 ≤ n` over any field `K`, `DETGTRI` inserts the symbolic indeterminate `RatFunc.X` at
index `1` (`c₂ = 0`) in Example 3.5. -/
theorem example3_5_detgtriFactor_one {K : Type*} [Field K] {n : ℕ} (hn : 3 ≤ n) :
    detgtriFactor (fun _ ↦ (1 : K)) (fun _ ↦ 2) (example35Diag n) n 1 = RatFunc.X := by
  rw [detgtriFactor_def, ite_eq_left ⟨by omega, example3_5_detgtriRaw_one hn⟩]

/-- For `3 ≤ n` over any field `K`, Step 2 of Algorithm 3 on Example 3.5 halts at `idx = 1`
(`m = 2`). -/
theorem example3_5_hybridPivotState_idx {K : Type*} [Field K] {n : ℕ} (hn : 3 ≤ n) :
    (hybridPivotState (fun _ ↦ (1 : K)) (fun _ ↦ 2) (example35Diag n) n).idx = 1 := by
  refine hybridPivotState_idx_eq_of_first_zero _ _ _ (by omega) (fun r hr ↦ ?_) ?_
  · obtain rfl : r = 0 := by omega
    rw [example3_5_tridiagPivot_zero]
    exact one_ne_zero
  · exact Or.inr (example3_5_tridiagPivot_one hn)

/-- For `3 ≤ n` over any field `K`, Step 2 of Algorithm 3 on Example 3.5 terminates in state
`⟨1, 0, 1, 0⟩`. -/
theorem example3_5_hybridPivotState {K : Type*} [Field K] {n : ℕ} (hn : 3 ≤ n) :
    hybridPivotState (fun _ ↦ (1 : K)) (fun _ ↦ 2) (example35Diag n) n = ⟨1, 0, 1, 0⟩ := by
  have hidx := example3_5_hybridPivotState_idx (K := K) hn
  ext
  · exact hidx
  · rw [hybridPivotState_pivot_eq _ _ _ (by omega), hidx, example3_5_tridiagPivot_one hn]
  · rw [hybridPivotState_prevMinor_eq_det _ _ _ (by omega), hidx, det_tridiagMatrix_one]; simp
  · rw [hybridPivotState_currMinor_eq_det _ _ _ (by omega), hidx, det_tridiagMatrix_add_two,
      det_tridiagMatrix_one, det_tridiagMatrix_zero]
    have h0 : example35Diag n 0 = (1 : K) := by simp
    have h1 : example35Diag n 1 = (2 : K) := by rw [example35Diag_apply, ite_eq_right (by omega)]
    rw [h0, h1]
    norm_num

private def example35InnerMinor (R : Type*) [Ring R] (k : ℕ) : R :=
  threeTermMinor (fun _ ↦ (1 : R)) (fun _ ↦ 2) (fun i ↦ if i = 0 then 1 else 2) k

private lemma example35InnerMinor_add_two {R : Type*} [Ring R] (k : ℕ) :
    example35InnerMinor R (k + 2) =
      2 * example35InnerMinor R (k + 1) - 2 * example35InnerMinor R k := by
  simp [example35InnerMinor]

private lemma example35InnerMinor_add_four {R : Type*} [Ring R] (k : ℕ) :
    example35InnerMinor R (k + 4) = -4 * example35InnerMinor R k := by
  have h2 := example35InnerMinor_add_two (R := R) k
  have h3 := example35InnerMinor_add_two (R := R) (k + 1)
  have h4 := example35InnerMinor_add_two (R := R) (k + 2)
  rw [show k + 4 = k + 2 + 2 by omega, h4, h3, h2]
  noncomm_ring

private lemma det_tridiagMatrix_example35Diag_le {R : Type*} [CommRing R] (m k : ℕ)
    (hk : k ≤ m + 1) :
    (tridiagMatrix (fun _ ↦ (1 : R)) (fun _ ↦ 2) (example35Diag (m + 2)) k).det =
      example35InnerMinor R k := by
  refine det_tridiagMatrix_eq_of_threeTerm (u := example35InnerMinor R)
    (by simp [example35InnerMinor]) (fun _ ↦ by simp [example35InnerMinor]) fun j hj ↦ ?_
  have hdiag : example35Diag (m + 2) (j + 1) = (2 : R) := by
    rw [example35Diag_apply, ite_eq_right (by omega)]
  rw [example35InnerMinor_add_two, hdiag]
  ring

private lemma example35InnerMinor_step_formula {R : Type*} [CommRing R] (m : ℕ) :
    example35InnerMinor R (m + 1) - 2 * example35InnerMinor R m =
      (-4 : R) ^ (m / 4) * (if m % 4 = 0 then -1 else if m % 4 = 3 then 0 else -2) := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    match m with
    | 0 =>
      simp only [example35InnerMinor, zero_add, threeTermMinor_one, threeTermMinor_zero,
        ↓reduceIte, mul_one, Nat.zero_div, pow_zero, Nat.zero_mod, one_mul]
      norm_num
    | 1 =>
      rw [show (1 : ℕ) + 1 = 0 + 2 by omega, example35InnerMinor_add_two]
      norm_num [example35InnerMinor]
    | 2 =>
      have h2 : example35InnerMinor R 2 = 0 := by
        rw [show (2 : ℕ) = 0 + 2 by omega, example35InnerMinor_add_two]
        norm_num [example35InnerMinor]
      have h3 : example35InnerMinor R 3 = -2 := by
        rw [show (3 : ℕ) = 1 + 2 by omega, example35InnerMinor_add_two, h2]
        norm_num [example35InnerMinor]
      rw [h2, h3]
      norm_num
    | 3 =>
      have h2 : example35InnerMinor R 2 = 0 := by
        rw [show (2 : ℕ) = 0 + 2 by omega, example35InnerMinor_add_two]
        norm_num [example35InnerMinor]
      have h3 : example35InnerMinor R 3 = -2 := by
        rw [show (3 : ℕ) = 1 + 2 by omega, example35InnerMinor_add_two, h2]
        norm_num [example35InnerMinor]
      have h4 : example35InnerMinor R 4 = -4 := by
        rw [example35InnerMinor_add_four]
        norm_num [example35InnerMinor]
      rw [h3, h4]
      norm_num
    | k + 4 =>
      have hrec := ih k (by omega)
      have hdiv : (k + 4) / 4 = k / 4 + 1 := by omega
      have hmod : (k + 4) % 4 = k % 4 := by omega
      rw [show k + 4 + 1 = (k + 1) + 4 by omega, example35InnerMinor_add_four,
        example35InnerMinor_add_four, hdiv, hmod, pow_succ', mul_assoc, ← hrec]
      ring

/-- Closed-form determinant of the `n × n` matrix in Example 3.5 for `2 ≤ n` over any
commutative ring `R`. -/
theorem example3_5_det {R : Type*} [CommRing R] {n : ℕ} (hn : 2 ≤ n) :
    (tridiagMatrix (fun _ ↦ (1 : R)) (fun _ ↦ 2) (example35Diag n) n).det =
      (-4 : R) ^ ((n - 2) / 4) *
        (if (n - 2) % 4 = 0 then -1 else if (n - 2) % 4 = 3 then 0 else -2) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hdiag : example35Diag (m + 2) (m + 1) = (1 : R) := by simp
  rw [det_tridiagMatrix_add_two, det_tridiagMatrix_example35Diag_le m (m + 1) le_rfl,
    det_tridiagMatrix_example35Diag_le m m (by omega), hdiag,
    show m + 2 - 2 = m by omega, ← example35InnerMinor_step_formula]
  ring

/-- Over any field `K` and for `2 ≤ n`, `hybridDet` agrees with the closed-form determinant
formula of Example 3.5. -/
theorem example3_5_hybridDet {K : Type*} [Field K] {n : ℕ} (hn : 2 ≤ n) :
    hybridDet (fun _ ↦ (1 : K)) (fun _ ↦ 2) (example35Diag n) n =
      (-4 : K) ^ ((n - 2) / 4) *
        (if (n - 2) % 4 = 0 then -1 else if (n - 2) % 4 = 3 then 0 else -2) := by
  rw [hybridDet_eq_det, example3_5_det hn]

/-- Over any commutative ring `R` and for `2 ≤ n`, `threeTermDet` agrees with the closed-form
determinant formula of Example 3.5. -/
theorem example3_5_threeTermDet {R : Type*} [CommRing R] {n : ℕ} (hn : 2 ≤ n) :
    threeTermDet (fun _ ↦ (1 : R)) (fun _ ↦ 2) (example35Diag n) n =
      (-4 : R) ^ ((n - 2) / 4) *
        (if (n - 2) % 4 = 0 then -1 else if (n - 2) % 4 = 3 then 0 else -2) := by
  rw [threeTermDet_eq_det, example3_5_det hn]

/-- Over any field `K` and for `2 ≤ n`, `detgtriDet` agrees with the closed-form determinant
formula of Example 3.5. -/
theorem example3_5_detgtriDet {K : Type*} [Field K] {n : ℕ} (hn : 2 ≤ n) :
    detgtriDet (fun _ ↦ (1 : K)) (fun _ ↦ 2) (example35Diag n) n =
      (-4 : K) ^ ((n - 2) / 4) *
        (if (n - 2) % 4 = 0 then -1 else if (n - 2) % 4 = 3 then 0 else -2) := by
  rw [detgtriDet_eq_det, example3_5_det hn]

/-- Over any field `K`, all three determinant algorithms agree with the matrix determinant for
Example 3.5. -/
theorem example3_5_hybridDet_eq_det {K : Type*} [Field K] (n : ℕ) :
    hybridDet (fun _ ↦ (1 : K)) (fun _ ↦ 2) (example35Diag n) n =
        (tridiagMatrix (fun _ ↦ (1 : K)) (fun _ ↦ 2) (example35Diag n) n).det ∧
      threeTermDet (fun _ ↦ (1 : K)) (fun _ ↦ 2) (example35Diag n) n =
        (tridiagMatrix (fun _ ↦ (1 : K)) (fun _ ↦ 2) (example35Diag n) n).det ∧
      detgtriDet (fun _ ↦ (1 : K)) (fun _ ↦ 2) (example35Diag n) n =
        (tridiagMatrix (fun _ ↦ (1 : K)) (fun _ ↦ 2) (example35Diag n) n).det :=
  ⟨hybridDet_eq_det _ _ _ _, threeTermDet_eq_det _ _ _ _, detgtriDet_eq_det _ _ _ _⟩

end Example3_5

end Papers.arxiv_2207_11157
