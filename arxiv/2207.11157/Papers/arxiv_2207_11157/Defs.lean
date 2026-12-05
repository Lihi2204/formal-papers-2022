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

public import PaperLib.LinearAlgebra.Determinant.TridiagonalFactorization

/-!
# Tridiagonal Matrices, Auxiliary Pivot Vector, LU Factorizations, and Positive Definiteness

Foundational definitions and structural theorems for Section 1 and Section 2 equations of
`arXiv:2207.11157` (`Paper.tex`, 2022-07-22), adapting the paper's `(a, b, d)` indexing
(superdiagonal `a`, subdiagonal `b`, main diagonal `d`) to the canonical carriers
`Matrix.tridiagonalMatrix`, `Matrix.tridiagonalPivot`, `Matrix.tridiagonalDoolittleL/U`, and
`Matrix.tridiagonalCroutL/U` from `PaperLib.LinearAlgebra.Determinant.TridiagonalFactorization`:

1. **General tridiagonal representation and symmetry (Eq. (1))**: `tridiagMatrix`,
   `tridiagMatrix_eq_of_isTridiagonal`, `tridiagMatrix_isSymm_iff`,
   `tridiagMatrix_isHermitian_real_iff`, `det_submatrix_castLE_tridiagMatrix`, and
   `tridiagMatrix_storage_entries_fin_three`.
2. **Auxiliary pivot vector `c` and two-term recurrence (Eq. (2), Item (i), Eqs. (3)–(4))**:
   `tridiagPivot`, `tridiagPivot_swap`, `tridiagPivot_congr`,
   `det_tridiagMatrix_succ_eq_tridiagPivot_mul`, `det_tridiagMatrix_eq_prod_tridiagPivot`, and the
   zero-pivot sharpness counterexample `det_tridiagMatrix_ne_prod_tridiagPivot_fin_two`.
3. **Doolittle and Crout bidiagonal LU factorizations (Item (ii))**: `doolittleL`, `doolittleU`,
   `croutL`, `croutU`, triangularity, determinants, diagonal scaling, transpose duality,
   factorizations `doolittleL * doolittleU = tridiagMatrix a b d n` and
   `croutL * croutU = tridiagMatrix a b d n`, symmetric `L * D * Lᵀ` factorization, LU
   uniqueness under nonzero pivots, and the non-symmetric `3 × 3` witness
   `doolittle_crout_nonSymm_witness_fin_three`.
4. **Real symmetric positive-definiteness criterion and Section 1 example (Item (iii))**:
   `posDef_tridiagMatrix_iff_forall_tridiagPivot_pos`, `posDef_symm_tridiagMatrix_iff`, the `5 × 5`
   matrix `section1MatrixA`, `tridiagPivot_section1MatrixA`, `posDef_section1MatrixA`, and the
   joint LU and positive-definiteness witness `section1MatrixA_lu_and_posDef_witness`.
5. **Algorithm 3 step record**: `HybridPivotStep`.

All results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2207_11157.tridiagMatrix`, `Papers.arxiv_2207_11157.tridiagPivot`,
  `Papers.arxiv_2207_11157.doolittleL`, `Papers.arxiv_2207_11157.doolittleU`,
  `Papers.arxiv_2207_11157.croutL`, `Papers.arxiv_2207_11157.croutU`,
  `Papers.arxiv_2207_11157.HybridPivotStep`.
* `Papers.arxiv_2207_11157.det_tridiagMatrix_eq_prod_tridiagPivot`,
  `Papers.arxiv_2207_11157.det_tridiagMatrix_succ_eq_tridiagPivot_mul`,
  `Papers.arxiv_2207_11157.doolittleL_mul_doolittleU`,
  `Papers.arxiv_2207_11157.croutL_mul_croutU`,
  `Papers.arxiv_2207_11157.eq_doolittle_of_mul_eq`,
  `Papers.arxiv_2207_11157.eq_crout_of_mul_eq`,
  `Papers.arxiv_2207_11157.doolittle_crout_nonSymm_witness_fin_three`,
  `Papers.arxiv_2207_11157.posDef_tridiagMatrix_iff_forall_tridiagPivot_pos`,
  `Papers.arxiv_2207_11157.section1MatrixA`, `Papers.arxiv_2207_11157.posDef_section1MatrixA`,
  `Papers.arxiv_2207_11157.section1MatrixA_lu_and_posDef_witness`.

## Source correspondence

* `Paper.tex` (`arXiv:2207.11157`, 2022-07-22):
  - Section 1, Eq. (1): `tridiagMatrix`, `tridiagMatrix_eq_of_isTridiagonal`.
  - Section 1, Eq. (2): `tridiagPivot`.
  - Section 1, Item (i) & Section 2, Eqs. (3)–(5): `det_submatrix_castLE_tridiagMatrix`,
    `det_tridiagMatrix_succ_eq_tridiagPivot_mul`, `det_tridiagMatrix_eq_prod_tridiagPivot`,
    `det_tridiagMatrix_add_two`.
  - Section 1, Item (ii): `doolittleL_mul_doolittleU`, `croutL_mul_croutU`,
    `eq_doolittle_of_mul_eq`, `eq_crout_of_mul_eq`, `doolittle_crout_nonSymm_witness_fin_three`.
  - Section 1, Item (iii) & `5 × 5` example:
    `posDef_tridiagMatrix_iff_forall_tridiagPivot_pos`, `section1MatrixA`,
    `tridiagPivot_section1MatrixA`, `posDef_section1MatrixA`,
    `section1MatrixA_lu_and_posDef_witness`.
  - Section 2, Algorithm 3: `HybridPivotStep`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2207_11157

open Matrix

/-! ### 1. General tridiagonal representation and symmetry (Eq. (1)) -/

section Representation

variable {R : Type*}

/-- General `n × n` tridiagonal matrix `T_n` in the notation of Eq. (1) of `arXiv:2207.11157`,
with superdiagonal `a` at `(i, i + 1)`, subdiagonal `b` at `(j + 1, j)`, and main diagonal `d`
at `(i, i)`, backed by canonical `Matrix.tridiagonalMatrix b d a n`. -/
abbrev tridiagMatrix [Zero R] (a b d : ℕ → R) (n : ℕ) : Matrix (Fin n) (Fin n) R :=
  Matrix.tridiagonalMatrix b d a n

/-- Definitional bridge from `tridiagMatrix` to `Matrix.tridiagonalMatrix`. -/
theorem tridiagMatrix_eq_tridiagonalMatrix [Zero R] (a b d : ℕ → R) (n : ℕ) :
    tridiagMatrix a b d n = Matrix.tridiagonalMatrix b d a n := by rfl

/-- Definitional equation for `tridiagMatrix`. -/
theorem tridiagMatrix_def [Zero R] (a b d : ℕ → R) (n : ℕ) :
    tridiagMatrix a b d n =
      of fun i j : Fin n ↦
        if (i : ℕ) = j then d i
        else if (i : ℕ) + 1 = j then a i
        else if (i : ℕ) = (j : ℕ) + 1 then b j
        else 0 := by rfl

/-- Entrywise evaluation of `tridiagMatrix` in `(a, b, d)` notation. -/
theorem tridiagMatrix_apply [Zero R] (a b d : ℕ → R) {n : ℕ} (i j : Fin n) :
    tridiagMatrix a b d n i j =
      if (i : ℕ) = j then d i
      else if (i : ℕ) + 1 = j then a i
      else if (i : ℕ) = (j : ℕ) + 1 then b j
      else 0 := by rfl

/-- Off-band vanishing (`t_{ij} = 0` whenever `|i - j| > 1`, Eq. (1)). -/
theorem tridiagMatrix_apply_eq_zero_of_abs_sub_gt_one [Zero R] (a b d : ℕ → R) {n : ℕ}
    {i j : Fin n} (hij : 1 < |(i : ℤ) - (j : ℤ)|) :
    tridiagMatrix a b d n i j = 0 := by
  rw [tridiagMatrix_apply]
  rcases lt_abs.mp hij with h | h <;> split_ifs <;> first | rfl | omega

/-- Every `tridiagMatrix a b d n` is tridiagonal (`Matrix.IsTridiagonal`). -/
theorem isTridiagonal_tridiagMatrix [Zero R] (a b d : ℕ → R) (n : ℕ) :
    (tridiagMatrix a b d n).IsTridiagonal :=
  Matrix.isTridiagonal_tridiagonalMatrix b d a n

/-- Transposing `tridiagMatrix a b d n` swaps superdiagonal `a` and subdiagonal `b`. -/
theorem tridiagMatrix_transpose [Zero R] (a b d : ℕ → R) (n : ℕ) :
    (tridiagMatrix a b d n)ᵀ = tridiagMatrix b a d n :=
  Matrix.tridiagonalMatrix_transpose b d a n

/-- Determinant of the `0 × 0` tridiagonal matrix. -/
theorem det_tridiagMatrix_zero [CommRing R] (a b d : ℕ → R) :
    (tridiagMatrix a b d 0).det = 1 :=
  Matrix.det_tridiagonalMatrix_zero b d a

/-- Determinant of the `1 × 1` tridiagonal matrix. -/
theorem det_tridiagMatrix_one [CommRing R] (a b d : ℕ → R) :
    (tridiagMatrix a b d 1).det = d 0 :=
  Matrix.det_tridiagonalMatrix_one b d a

/-- Three-term determinant recurrence for `tridiagMatrix` (Eq. (5)). -/
theorem det_tridiagMatrix_add_two [CommRing R] (a b d : ℕ → R) (n : ℕ) :
    (tridiagMatrix a b d (n + 2)).det =
      d (n + 1) * (tridiagMatrix a b d (n + 1)).det -
        a n * b n * (tridiagMatrix a b d n).det := by
  rw [tridiagMatrix, Matrix.det_tridiagonalMatrix_add_two, mul_comm (b n) (a n)]

/-- Determinant sequence equivalence for `tridiagMatrix` via the three-term recurrence. -/
theorem det_tridiagMatrix_eq_of_threeTerm [CommRing R] {a b d u : ℕ → R} {n : ℕ}
    (h0 : u 0 = 1) (h1 : 1 ≤ n → u 1 = d 0)
    (hrec : ∀ k, k + 2 ≤ n → u (k + 2) = d (k + 1) * u (k + 1) - a k * b k * u k) :
    (tridiagMatrix a b d n).det = u n :=
  Matrix.det_tridiagonalMatrix_eq_of_threeTerm h0 h1 fun k hk ↦ by
    rw [hrec k hk, mul_comm (a k) (b k)]

/-- Universality of `tridiagMatrix` for arbitrary `Matrix.IsTridiagonal` matrices. -/
theorem tridiagMatrix_eq_of_isTridiagonal [Zero R] {n : ℕ} {T : Matrix (Fin n) (Fin n) R}
    (hT : T.IsTridiagonal) :
    T = tridiagMatrix
      (fun i ↦ if h : i + 1 < n then T ⟨i, Nat.lt_of_succ_lt h⟩ ⟨i + 1, h⟩ else 0)
      (fun j ↦ if h : j + 1 < n then T ⟨j + 1, h⟩ ⟨j, Nat.lt_of_succ_lt h⟩ else 0)
      (fun i ↦ if h : i < n then T ⟨i, h⟩ ⟨i, h⟩ else 0) n :=
  hT.eq_tridiagonalMatrix

/-- Symmetry characterization of `tridiagMatrix`: `T_n` is symmetric iff `a i = b i` for all
`i + 1 < n`. -/
theorem tridiagMatrix_isSymm_iff [Zero R] (a b d : ℕ → R) (n : ℕ) :
    (tridiagMatrix a b d n).IsSymm ↔ ∀ i, i + 1 < n → a i = b i := by
  rw [tridiagMatrix, Matrix.tridiagonalMatrix_isSymm_iff]
  exact ⟨fun h i hi ↦ (h i hi).symm, fun h i hi ↦ (h i hi).symm⟩

/-- Real-Hermitian characterization of `tridiagMatrix`. -/
theorem tridiagMatrix_isHermitian_real_iff (a b d : ℕ → ℝ) (n : ℕ) :
    (tridiagMatrix a b d n).IsHermitian ↔ ∀ i, i + 1 < n → a i = b i := by
  rw [isHermitian_iff_isSymm, tridiagMatrix_isSymm_iff]

/-- Leading `k × k` principal minor of `tridiagMatrix a b d n` (`k ≤ n`) equals
`(tridiagMatrix a b d k).det`. -/
theorem det_submatrix_castLE_tridiagMatrix [CommRing R] (a b d : ℕ → R) {k n : ℕ}
    (hk : k ≤ n) :
    ((tridiagMatrix a b d n).submatrix (Fin.castLE hk) (Fin.castLE hk)).det =
      (tridiagMatrix a b d k).det :=
  Matrix.det_submatrix_castLE_tridiagonalMatrix b d a hk

/-- Explicit `3 × 3` entry display of `tridiagMatrix a b d 3` (`n ≥ 3` base order in Eq. (1)). -/
theorem tridiagMatrix_storage_entries_fin_three [Zero R] (a b d : ℕ → R) :
    tridiagMatrix a b d 3 =
      of fun i j : Fin 3 ↦
        ![![d 0, a 0, 0],
          ![b 0, d 1, a 1],
          ![0, b 1, d 2]] i j := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

end Representation

/-! ### 2. Auxiliary pivot vector `c` and two-term recurrence (Eq. (2), Item (i), Eqs. (3)–(4)) -/

section PivotVector

variable {K : Type*} [Field K]

/-- Auxiliary pivot sequence `(c_0, c_1, ...)` from Eq. (2) of `arXiv:2207.11157`
(`c 0 = d 0`, `c (i + 1) = d (i + 1) - a i * b i / c i`), backed by canonical
`Matrix.tridiagonalPivot b d a`. -/
abbrev tridiagPivot (a b d : ℕ → K) : ℕ → K :=
  Matrix.tridiagonalPivot b d a

/-- Definitional equation for `tridiagPivot`. -/
theorem tridiagPivot_def (a b d : ℕ → K) :
    tridiagPivot a b d = fun k ↦ match k with
      | 0 => d 0
      | i + 1 => d (i + 1) - a i * b i / tridiagPivot a b d i := by
  ext k
  cases k with
  | zero => exact Matrix.tridiagonalPivot_zero b d a
  | succ i =>
    rw [tridiagPivot, Matrix.tridiagonalPivot_succ]
    ring

/-- Base evaluation `tridiagPivot a b d 0 = d 0`. -/
theorem tridiagPivot_zero (a b d : ℕ → K) : tridiagPivot a b d 0 = d 0 :=
  Matrix.tridiagonalPivot_zero b d a

/-- Step evaluation `tridiagPivot a b d (i + 1) = d (i + 1) - a i * b i / tridiagPivot a b d i`. -/
theorem tridiagPivot_succ (a b d : ℕ → K) (i : ℕ) :
    tridiagPivot a b d (i + 1) = d (i + 1) - a i * b i / tridiagPivot a b d i := by
  rw [tridiagPivot, Matrix.tridiagonalPivot_succ]
  ring

/-- Exchanging superdiagonal `a` and subdiagonal `b` leaves `tridiagPivot` invariant. -/
theorem tridiagPivot_swap (a b d : ℕ → K) (k : ℕ) :
    tridiagPivot b a d k = tridiagPivot a b d k :=
  Matrix.tridiagonalPivot_swap b d a k

/-- `tridiagPivot a b d k` depends only on `a j, b j` for `j < k` and `d j` for `j ≤ k`. -/
theorem tridiagPivot_congr {a a' b b' d d' : ℕ → K} {k : ℕ}
    (ha : ∀ j < k, a j = a' j) (hb : ∀ j < k, b j = b' j) (hd : ∀ j ≤ k, d j = d' j) :
    tridiagPivot a b d k = tridiagPivot a' b' d' k :=
  Matrix.tridiagonalPivot_congr hb hd ha

/-- **Two-term determinantal product formula** (Item (i) and Eq. (4)): whenever all leading pivots
`tridiagPivot a b d i` (`i + 1 < n`) are nonzero,
`(tridiagMatrix a b d n).det = ∏ i : Fin n, tridiagPivot a b d i`. -/
theorem det_tridiagMatrix_eq_prod_tridiagPivot (a b d : ℕ → K) (n : ℕ)
    (hc : ∀ i, i + 1 < n → tridiagPivot a b d i ≠ 0) :
    (tridiagMatrix a b d n).det = ∏ i : Fin n, tridiagPivot a b d i :=
  Matrix.det_tridiagonalMatrix_eq_prod_tridiagonalPivot b d a hc

/-- **Two-term principal-minor recurrence** (`f_{i+1} = c_i f_i`, Eq. (4)): if the first `i`
pivots `tridiagPivot a b d r` (`r < i`) are nonzero, then
`(tridiagMatrix a b d (i + 1)).det = tridiagPivot a b d i * (tridiagMatrix a b d i).det`. -/
theorem det_tridiagMatrix_succ_eq_tridiagPivot_mul (a b d : ℕ → K) {i : ℕ}
    (hc : ∀ r < i, tridiagPivot a b d r ≠ 0) :
    (tridiagMatrix a b d (i + 1)).det =
      tridiagPivot a b d i * (tridiagMatrix a b d i).det :=
  Matrix.det_tridiagonalMatrix_succ_eq_tridiagonalPivot_mul b d a hc

/-- **Sharpness witness for the two-term pivot product formula**: on `Fin 2` over `ℚ` with zero
first pivot (`d 0 = 0`), `(tridiagMatrix a b d 2).det = -1 ≠ 0 = ∏ i : Fin 2, tridiagPivot a b d i`.
-/
theorem det_tridiagMatrix_ne_prod_tridiagPivot_fin_two :
    let a : ℕ → ℚ := fun _ ↦ 1
    let b : ℕ → ℚ := fun _ ↦ 1
    let d : ℕ → ℚ := fun i ↦ if i = 0 then 0 else 1
    (tridiagMatrix a b d 2).det ≠ ∏ i : Fin 2, tridiagPivot a b d i := by
  intro a b d
  rw [det_tridiagMatrix_add_two, det_tridiagMatrix_one, det_tridiagMatrix_zero,
    Fin.prod_univ_two]
  norm_num [a, b, d]

end PivotVector

/-! ### 3. Doolittle and Crout bidiagonal LU factorizations (Item (ii)) -/

section DoolittleCrout

variable {K : Type*} [Field K]

/-- Unit lower bidiagonal factor `L_D` in Doolittle's LU factorization of `tridiagMatrix a b d n`,
backed by canonical `Matrix.tridiagonalDoolittleL b d a n`. -/
abbrev doolittleL (a b d : ℕ → K) (n : ℕ) : Matrix (Fin n) (Fin n) K :=
  Matrix.tridiagonalDoolittleL b d a n

/-- Definitional equation for `doolittleL`. -/
theorem doolittleL_def (a b d : ℕ → K) (n : ℕ) :
    doolittleL a b d n = of fun i j : Fin n ↦
      if (i : ℕ) = j then 1
      else if (i : ℕ) = (j : ℕ) + 1 then b j / tridiagPivot a b d j
      else 0 := by rfl

/-- Entrywise evaluation of `doolittleL`. -/
theorem doolittleL_apply (a b d : ℕ → K) {n : ℕ} (i j : Fin n) :
    doolittleL a b d n i j =
      if (i : ℕ) = j then 1
      else if (i : ℕ) = (j : ℕ) + 1 then b j / tridiagPivot a b d j
      else 0 := by rfl

/-- Upper bidiagonal factor `U_D` in Doolittle's LU factorization of `tridiagMatrix a b d n`,
backed by canonical `Matrix.tridiagonalDoolittleU b d a n`. -/
abbrev doolittleU (a b d : ℕ → K) (n : ℕ) : Matrix (Fin n) (Fin n) K :=
  Matrix.tridiagonalDoolittleU b d a n

/-- Definitional equation for `doolittleU`. -/
theorem doolittleU_def (a b d : ℕ → K) (n : ℕ) :
    doolittleU a b d n = of fun i j : Fin n ↦
      if (i : ℕ) = j then tridiagPivot a b d i
      else if (i : ℕ) + 1 = j then a i
      else 0 := by rfl

/-- Entrywise evaluation of `doolittleU`. -/
theorem doolittleU_apply (a b d : ℕ → K) {n : ℕ} (i j : Fin n) :
    doolittleU a b d n i j =
      if (i : ℕ) = j then tridiagPivot a b d i
      else if (i : ℕ) + 1 = j then a i
      else 0 := by rfl

/-- Lower bidiagonal factor `L_C` in Crout's LU factorization of `tridiagMatrix a b d n`,
backed by canonical `Matrix.tridiagonalCroutL b d a n`. -/
abbrev croutL (a b d : ℕ → K) (n : ℕ) : Matrix (Fin n) (Fin n) K :=
  Matrix.tridiagonalCroutL b d a n

/-- Definitional equation for `croutL`. -/
theorem croutL_def (a b d : ℕ → K) (n : ℕ) :
    croutL a b d n = of fun i j : Fin n ↦
      if (i : ℕ) = j then tridiagPivot a b d i
      else if (i : ℕ) = (j : ℕ) + 1 then b j
      else 0 := by rfl

/-- Entrywise evaluation of `croutL`. -/
theorem croutL_apply (a b d : ℕ → K) {n : ℕ} (i j : Fin n) :
    croutL a b d n i j =
      if (i : ℕ) = j then tridiagPivot a b d i
      else if (i : ℕ) = (j : ℕ) + 1 then b j
      else 0 := by rfl

/-- Unit upper bidiagonal factor `U_C` in Crout's LU factorization of `tridiagMatrix a b d n`,
backed by canonical `Matrix.tridiagonalCroutU b d a n`. -/
abbrev croutU (a b d : ℕ → K) (n : ℕ) : Matrix (Fin n) (Fin n) K :=
  Matrix.tridiagonalCroutU b d a n

/-- Definitional equation for `croutU`. -/
theorem croutU_def (a b d : ℕ → K) (n : ℕ) :
    croutU a b d n = of fun i j : Fin n ↦
      if (i : ℕ) = j then 1
      else if (i : ℕ) + 1 = j then a i / tridiagPivot a b d i
      else 0 := by rfl

/-- Entrywise evaluation of `croutU`. -/
theorem croutU_apply (a b d : ℕ → K) {n : ℕ} (i j : Fin n) :
    croutU a b d n i j =
      if (i : ℕ) = j then 1
      else if (i : ℕ) + 1 = j then a i / tridiagPivot a b d i
      else 0 := by rfl

/-- `doolittleL a b d n` is unit lower triangular. -/
theorem isUnitLowerTriangular_doolittleL (a b d : ℕ → K) (n : ℕ) :
    (doolittleL a b d n).IsUnitLowerTriangular :=
  Matrix.isUnitLowerTriangular_tridiagonalDoolittleL b d a n

/-- `doolittleU a b d n` is upper triangular. -/
theorem isUpperTriangular_doolittleU (a b d : ℕ → K) (n : ℕ) :
    (doolittleU a b d n).IsUpperTriangular :=
  Matrix.isUpperTriangular_tridiagonalDoolittleU b d a n

/-- `croutL a b d n` is lower triangular. -/
theorem isLowerTriangular_croutL (a b d : ℕ → K) (n : ℕ) :
    (croutL a b d n).IsLowerTriangular :=
  Matrix.isLowerTriangular_tridiagonalCroutL b d a n

/-- `croutU a b d n` is upper unitriangular. -/
theorem isUpperUnitriangular_croutU (a b d : ℕ → K) (n : ℕ) :
    (croutU a b d n).IsUpperUnitriangular :=
  Matrix.isUpperUnitriangular_tridiagonalCroutU b d a n

/-- Determinant of `doolittleU` equals the product of pivots. -/
theorem det_doolittleU (a b d : ℕ → K) (n : ℕ) :
    (doolittleU a b d n).det = ∏ i : Fin n, tridiagPivot a b d i :=
  Matrix.det_tridiagonalDoolittleU b d a n

/-- Determinant of `croutL` equals the product of pivots. -/
theorem det_croutL (a b d : ℕ → K) (n : ℕ) :
    (croutL a b d n).det = ∏ i : Fin n, tridiagPivot a b d i :=
  Matrix.det_tridiagonalCroutL b d a n

/-- Doolittle upper factor `U_D` equals `diagonal c * U_C` under nonzero leading pivots. -/
theorem doolittleU_eq_diagonal_mul_croutU {a b d : ℕ → K} {n : ℕ}
    (hc : ∀ i, i + 1 < n → tridiagPivot a b d i ≠ 0) :
    doolittleU a b d n =
      diagonal (fun i : Fin n ↦ tridiagPivot a b d i) * croutU a b d n :=
  Matrix.tridiagonalDoolittleU_eq_diagonal_mul_tridiagonalCroutU hc

/-- Crout lower factor `L_C` equals `L_D * diagonal c` under nonzero leading pivots. -/
theorem croutL_eq_doolittleL_mul_diagonal {a b d : ℕ → K} {n : ℕ}
    (hc : ∀ i, i + 1 < n → tridiagPivot a b d i ≠ 0) :
    croutL a b d n =
      doolittleL a b d n * diagonal (fun i : Fin n ↦ tridiagPivot a b d i) :=
  Matrix.tridiagonalCroutL_eq_tridiagonalDoolittleL_mul_diagonal hc

/-- When `tridiagMatrix a b d n` is symmetric (`a i = b i` for `i + 1 < n`),
`(doolittleL a b d n)ᵀ = croutU a b d n`. -/
theorem doolittleL_transpose_eq_croutU {a b d : ℕ → K} {n : ℕ}
    (hsym : ∀ i, i + 1 < n → a i = b i) :
    (doolittleL a b d n)ᵀ = croutU a b d n :=
  Matrix.tridiagonalDoolittleL_transpose_eq_tridiagonalCroutU fun i hi ↦ (hsym i hi).symm

/-- **Doolittle LU factorization** (Item (ii)): whenever all leading pivots
`tridiagPivot a b d i` (`i + 1 < n`) are nonzero,
`doolittleL a b d n * doolittleU a b d n = tridiagMatrix a b d n`. -/
theorem doolittleL_mul_doolittleU {a b d : ℕ → K} {n : ℕ}
    (hc : ∀ i, i + 1 < n → tridiagPivot a b d i ≠ 0) :
    doolittleL a b d n * doolittleU a b d n = tridiagMatrix a b d n :=
  Matrix.tridiagonalDoolittleL_mul_tridiagonalDoolittleU hc

/-- **LDU factorization**: `doolittleL * diagonal c * croutU = tridiagMatrix a b d n` under nonzero
leading pivots. -/
theorem doolittleL_mul_diagonal_mul_croutU {a b d : ℕ → K} {n : ℕ}
    (hc : ∀ i, i + 1 < n → tridiagPivot a b d i ≠ 0) :
    doolittleL a b d n * diagonal (fun i : Fin n ↦ tridiagPivot a b d i) * croutU a b d n =
      tridiagMatrix a b d n :=
  Matrix.tridiagonalDoolittleL_mul_diagonal_mul_tridiagonalCroutU hc

/-- **Crout LU factorization** (Item (ii)): whenever all leading pivots `tridiagPivot a b d i`
(`i + 1 < n`) are nonzero, `croutL a b d n * croutU a b d n = tridiagMatrix a b d n`. -/
theorem croutL_mul_croutU {a b d : ℕ → K} {n : ℕ}
    (hc : ∀ i, i + 1 < n → tridiagPivot a b d i ≠ 0) :
    croutL a b d n * croutU a b d n = tridiagMatrix a b d n :=
  Matrix.tridiagonalCroutL_mul_tridiagonalCroutU hc

/-- Symmetric `L * D * Lᵀ` factorization of a symmetric tridiagonal matrix with nonzero leading
pivots. -/
theorem doolittleL_mul_diagonal_mul_transpose {a b d : ℕ → K} {n : ℕ}
    (hsym : ∀ i, i + 1 < n → a i = b i) (hc : ∀ i, i + 1 < n → tridiagPivot a b d i ≠ 0) :
    doolittleL a b d n * diagonal (fun i : Fin n ↦ tridiagPivot a b d i) *
        (doolittleL a b d n)ᵀ = tridiagMatrix a b d n :=
  Matrix.tridiagonalDoolittleL_mul_diagonal_mul_transpose (fun i hi ↦ (hsym i hi).symm) hc

/-- Uniqueness of Doolittle LU factorization when all pivots `tridiagPivot a b d i` (`i : Fin n`)
are nonzero. -/
theorem eq_doolittle_of_mul_eq {a b d : ℕ → K} {n : ℕ}
    (hc : ∀ i : Fin n, tridiagPivot a b d i ≠ 0) {L U : Matrix (Fin n) (Fin n) K}
    (hL : L.IsUnitLowerTriangular) (hU : U.IsUpperTriangular)
    (hLU : L * U = tridiagMatrix a b d n) :
    L = doolittleL a b d n ∧ U = doolittleU a b d n :=
  Matrix.eq_tridiagonalDoolittle_of_mul_eq hc hL hU hLU

/-- Uniqueness of Crout LU factorization when all pivots `tridiagPivot a b d i` (`i : Fin n`)
are nonzero. -/
theorem eq_crout_of_mul_eq {a b d : ℕ → K} {n : ℕ}
    (hc : ∀ i : Fin n, tridiagPivot a b d i ≠ 0) {L U : Matrix (Fin n) (Fin n) K}
    (hL : L.IsLowerTriangular) (hU : U.IsUpperUnitriangular)
    (hLU : L * U = tridiagMatrix a b d n) :
    L = croutL a b d n ∧ U = croutU a b d n :=
  Matrix.eq_tridiagonalCrout_of_mul_eq hc hL hU hLU

/-- **Non-symmetric LU factorization and uniqueness witness**: on `Fin 3` over `ℚ` with
superdiagonal `1`, subdiagonal `2`, and main diagonal `3`, the tridiagonal matrix is non-symmetric,
has nonzero pivots `(3, 7/3, 15/7)`, admits exact and unique Doolittle and Crout LU
factorizations, and has determinant `15`. -/
theorem doolittle_crout_nonSymm_witness_fin_three :
    let a : ℕ → ℚ := fun _ ↦ 1
    let b : ℕ → ℚ := fun _ ↦ 2
    let d : ℕ → ℚ := fun _ ↦ 3
    ¬ (tridiagMatrix a b d 3).IsSymm ∧
      (∀ i : Fin 3, tridiagPivot a b d i ≠ 0) ∧
      doolittleL a b d 3 * doolittleU a b d 3 = tridiagMatrix a b d 3 ∧
      croutL a b d 3 * croutU a b d 3 = tridiagMatrix a b d 3 ∧
      (∀ L U : Matrix (Fin 3) (Fin 3) ℚ,
        L.IsUnitLowerTriangular → U.IsUpperTriangular →
        L * U = tridiagMatrix a b d 3 →
        L = doolittleL a b d 3 ∧ U = doolittleU a b d 3) ∧
      (∀ L U : Matrix (Fin 3) (Fin 3) ℚ,
        L.IsLowerTriangular → U.IsUpperUnitriangular →
        L * U = tridiagMatrix a b d 3 →
        L = croutL a b d 3 ∧ U = croutU a b d 3) ∧
      (tridiagMatrix a b d 3).det = 15 := by
  intro a b d
  have hnsym : ¬ (tridiagMatrix a b d 3).IsSymm := by
    rw [tridiagMatrix_isSymm_iff]
    intro hsym
    have h01 := hsym 0 (by omega)
    norm_num [a, b] at h01
  have hp0 : tridiagPivot a b d 0 = 3 := tridiagPivot_zero a b d
  have hp1 : tridiagPivot a b d 1 = 7 / 3 := by
    rw [tridiagPivot_succ, hp0]
    norm_num [a, b, d]
  have hp2 : tridiagPivot a b d 2 = 15 / 7 := by
    rw [tridiagPivot_succ, hp1]
    norm_num [a, b, d]
  have hp : ∀ i : Fin 3, tridiagPivot a b d i ≠ 0 := by
    intro i
    fin_cases i
    · rw [hp0]; norm_num
    · rw [hp1]; norm_num
    · rw [hp2]; norm_num
  have hp' : ∀ i, i + 1 < 3 → tridiagPivot a b d i ≠ 0 :=
    fun i hi ↦ hp ⟨i, Nat.lt_of_succ_lt hi⟩
  refine ⟨hnsym, hp, doolittleL_mul_doolittleU hp', croutL_mul_croutU hp',
    fun L U hL hU hLU ↦ eq_doolittle_of_mul_eq hp hL hU hLU,
    fun L U hL hU hLU ↦ eq_crout_of_mul_eq hp hL hU hLU, ?_⟩
  rw [det_tridiagMatrix_eq_prod_tridiagPivot a b d 3 hp', Fin.prod_univ_three]
  simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, hp0, hp1, hp2]
  norm_num

end DoolittleCrout

/-! ### 4. Symmetric positive-definiteness criterion and Section 1 example (Item (iii)) -/

section PosDefCriterion

/-- Forward direction of Item (iii): if `tridiagMatrix a b d n` over `ℝ` is positive definite,
then every pivot `tridiagPivot a b d i` (`i : Fin n`) is strictly positive. -/
theorem tridiagPivot_pos_of_posDef {n : ℕ} {a b d : ℕ → ℝ}
    (hpd : (tridiagMatrix a b d n).PosDef) :
    ∀ i : Fin n, 0 < tridiagPivot a b d i :=
  Matrix.tridiagonalPivot_pos_of_posDef hpd

/-- Backward direction of Item (iii): if `tridiagMatrix a b d n` over `ℝ` is symmetric and
`0 < tridiagPivot a b d i` for all `i : Fin n`, then `tridiagMatrix a b d n` is positive definite.
-/
theorem posDef_tridiagMatrix_of_tridiagPivot_pos {n : ℕ} {a b d : ℕ → ℝ}
    (hsym : (tridiagMatrix a b d n).IsSymm)
    (hc : ∀ i : Fin n, 0 < tridiagPivot a b d i) :
    (tridiagMatrix a b d n).PosDef :=
  Matrix.posDef_tridiagonalMatrix_of_tridiagonalPivot_pos hsym hc

/-- **Symmetric tridiagonal positive-definiteness criterion** (Item (iii)): a real symmetric
tridiagonal matrix `tridiagMatrix a b d n` is positive definite if and only if
`0 < tridiagPivot a b d i` for all `i : Fin n`. -/
theorem posDef_tridiagMatrix_iff_forall_tridiagPivot_pos {n : ℕ} {a b d : ℕ → ℝ}
    (hsym : (tridiagMatrix a b d n).IsSymm) :
    (tridiagMatrix a b d n).PosDef ↔ ∀ i : Fin n, 0 < tridiagPivot a b d i :=
  Matrix.posDef_tridiagonalMatrix_iff_forall_tridiagonalPivot_pos hsym

/-- Explicit symmetric-parameter form `tridiagMatrix a a d n` of Item (iii). -/
theorem posDef_symm_tridiagMatrix_iff (a d : ℕ → ℝ) (n : ℕ) :
    (tridiagMatrix a a d n).PosDef ↔ ∀ i : Fin n, 0 < tridiagPivot a a d i :=
  Matrix.posDef_symm_tridiagonalMatrix_iff a d n

/-- The `5 × 5` real symmetric tridiagonal matrix `A` from Section 1 (`Paper.tex:108-116`) with
main diagonal `(4, 5, 5, 5, 5)` and constant superdiagonal and subdiagonal `2`. -/
def section1MatrixA : Matrix (Fin 5) (Fin 5) ℝ :=
  tridiagMatrix (fun _ ↦ 2) (fun _ ↦ 2) (fun i ↦ if i = 0 then 4 else 5) 5

/-- Definitional equation for `section1MatrixA`. -/
theorem section1MatrixA_def :
    section1MatrixA =
      tridiagMatrix (fun _ ↦ 2) (fun _ ↦ 2) (fun i ↦ if i = 0 then 4 else 5) 5 := by rfl

/-- Entrywise evaluation of `section1MatrixA`. -/
@[simp, grind =]
theorem section1MatrixA_apply (i j : Fin 5) :
    section1MatrixA i j =
      if (i : ℕ) = j then (if (i : ℕ) = 0 then 4 else 5)
      else if (i : ℕ) + 1 = j ∨ (i : ℕ) = (j : ℕ) + 1 then 2 else 0 := by
  rw [section1MatrixA_def, tridiagMatrix_apply]
  split_ifs <;> first | rfl | omega

/-- Explicit `5 × 5` matrix display of `section1MatrixA` matching `Paper.tex:108-116`. -/
theorem section1MatrixA_eq_of :
    section1MatrixA =
      of fun i j : Fin 5 ↦
        ![![4, 2, 0, 0, 0],
          ![2, 5, 2, 0, 0],
          ![0, 2, 5, 2, 0],
          ![0, 0, 2, 5, 2],
          ![0, 0, 0, 2, 5]] i j := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Every auxiliary pivot `c_i` (`i = 1, ..., 5`) of `section1MatrixA` equals `4`. -/
theorem tridiagPivot_section1MatrixA (i : Fin 5) :
    tridiagPivot (fun _ ↦ (2 : ℝ)) (fun _ ↦ 2) (fun k ↦ if k = 0 then 4 else 5) i = 4 := by
  fin_cases i <;> simp <;> norm_num

/-- `section1MatrixA` is positive definite, proved via `posDef_symm_tridiagMatrix_iff` since
every pivot equals `4 > 0`. -/
theorem posDef_section1MatrixA : section1MatrixA.PosDef := by
  rw [section1MatrixA_def, posDef_symm_tridiagMatrix_iff]
  intro i
  rw [tridiagPivot_section1MatrixA i]
  norm_num

/-- **Section 1 matrix `A` joint witness**: the `5 × 5` matrix `section1MatrixA` over `ℝ`
(superdiagonal `2`, subdiagonal `2`, main diagonal `(4, 5, 5, 5, 5)`) is tridiagonal, symmetric,
and positive definite, with all five pivots `tridiagPivot a b d i = 4 > 0`, exact Doolittle LU,
Crout LU, and symmetric `L * D * Lᵀ` factorizations, and determinant `1024`. -/
theorem section1MatrixA_lu_and_posDef_witness :
    let a : ℕ → ℝ := fun _ ↦ 2
    let b : ℕ → ℝ := fun _ ↦ 2
    let d : ℕ → ℝ := fun i ↦ if i = 0 then 4 else 5
    section1MatrixA.IsTridiagonal ∧
      section1MatrixA.IsSymm ∧
      section1MatrixA.PosDef ∧
      (∀ i : Fin 5, 0 < tridiagPivot a b d i) ∧
      doolittleL a b d 5 * doolittleU a b d 5 = section1MatrixA ∧
      croutL a b d 5 * croutU a b d 5 = section1MatrixA ∧
      doolittleL a b d 5 * diagonal (fun i : Fin 5 ↦ tridiagPivot a b d i) *
        (doolittleL a b d 5)ᵀ = section1MatrixA ∧
      section1MatrixA.det = 1024 := by
  intro a b d
  have hA : tridiagMatrix a b d 5 = section1MatrixA := section1MatrixA_def.symm
  have htrid : section1MatrixA.IsTridiagonal := by
    rw [← hA]
    exact isTridiagonal_tridiagMatrix a b d 5
  have hsym_fn : ∀ i, i + 1 < 5 → a i = b i := fun _ _ ↦ rfl
  have hsym : section1MatrixA.IsSymm := by
    rw [← hA, tridiagMatrix_isSymm_iff]
    exact hsym_fn
  have hp_eq : ∀ i : Fin 5, tridiagPivot a b d i = 4 :=
    tridiagPivot_section1MatrixA
  have hp : ∀ i : Fin 5, 0 < tridiagPivot a b d i := fun i ↦ by
    rw [hp_eq i]
    norm_num
  have hp' : ∀ i, i + 1 < 5 → tridiagPivot a b d i ≠ 0 :=
    fun i hi ↦ (hp ⟨i, Nat.lt_of_succ_lt hi⟩).ne'
  refine ⟨htrid, hsym, posDef_section1MatrixA, hp, ?_, ?_, ?_, ?_⟩
  · rw [← hA]
    exact doolittleL_mul_doolittleU hp'
  · rw [← hA]
    exact croutL_mul_croutU hp'
  · rw [← hA]
    exact doolittleL_mul_diagonal_mul_transpose hsym_fn hp'
  · rw [← hA, det_tridiagMatrix_eq_prod_tridiagPivot a b d 5 hp']
    have hprod : (∏ i : Fin 5, tridiagPivot a b d i) = ∏ _ : Fin 5, (4 : ℝ) :=
      Finset.prod_congr rfl fun i _ ↦ hp_eq i
    rw [hprod, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    norm_num

end PosDefCriterion

/-! ### 5. Algorithm 3 step record -/

/-- Step registers carried by the two-term pivot-and-minor loop of Algorithm 3,
representing 1-based index `m = idx + 1`, pivot `c_m = pivot`, and leading principal minors
`f_{m - 1} = prevMinor` and `f_m = currMinor`. -/
@[ext]
structure HybridPivotStep (K : Type*) where
  /-- Zero-based step index `idx` (`m - 1` in 1-based indexing). -/
  idx : ℕ
  /-- Current auxiliary pivot `c_{idx + 1}`. -/
  pivot : K
  /-- Leading principal minor `f_{idx} = det(T_{idx})`. -/
  prevMinor : K
  /-- Leading principal minor `f_{idx + 1} = det(T_{idx + 1})`. -/
  currMinor : K

end Papers.arxiv_2207_11157
