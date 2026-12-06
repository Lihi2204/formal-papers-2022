module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cian O'Brien, "Weighted Projections of
   Alternating Sign Matrices: Latin-Like Squares and the ASM Polytope", arXiv:2212.11676v2,
   https://arxiv.org/abs/2212.11676, DOI: https://doi.org/10.37236/11741. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_11676.Defs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Characterisation and Entry-Multiplicity Bounds for ASHLs

This module formalizes the `3 × 3 × 3` motivating example from Section 1 (`main.tex`,
lines 124–219) and all results, constructions, counterexamples, and multiplicity bounds from
Section 4 (`main.tex`, lines 718–870) of Cian O'Brien, *Weighted projections of alternating sign
matrices: Latin-like squares and the ASM polytope* (`arXiv:2212.11676v2`):

* **Section 1 Example**: the `3 × 3 × 3` alternating sign hypermatrix `exampleASHM3` and its
  Latin-like square `ashlOfASHM exampleASHM3 = [[3, 2, 1], [2, 2, 2], [1, 2, 3]]`.
* **Majorization of ASHL Lines**: every row and every column of an `n × n` ASHL is majorized by
  `z_n = (n, n - 1, ..., 2, 1)` (`ashl_row_majorizedBy`, `ashl_col_majorizedBy`,
  `ashl_row_natMajorizedBy`, `ashl_col_natMajorizedBy`), together with the resulting line-sum and
  single-line entry-multiplicity bounds (`ashlRowCount_bounds_of_pos`,
  `ashlColCount_bounds_of_pos`).
* **Outer Rows and Columns & Non-Sufficiency Counterexample**: the outer rows and columns of any
  `(n + 1) × (n + 1)` ASM contain a unique `+1` and `0`s elsewhere, so the outer rows and columns
  of any ASHL contain each integer in `{1, ..., n + 1}` exactly once; consequently the `3 × 3`
  matrix `nonASHLMajorized3 = [[2, 2, 2], [3, 2, 1], [1, 2, 3]]` has every row and column
  majorized by `(3, 2, 1)` yet is not an ASHL (`not_isASHL_nonASHLMajorized3`).
* **ASM Line Non-Zero Support Bounds**: row/column `i` of any `n × n` ASM contains at most
  `2 * min (i + 1) (n - i) - 1` non-zero entries (`1, 3, 5, ..., 5, 3, 1`;
  `asmRowNonzeroCount_le`, `asmColNonzeroCount_le`).
* **Explicit `7 × 7 × 7` ASHM Constructions**: the three `7 × 7 × 7` ASHMs from Section 4
  (`exampleASHM7Central`, `exampleASHM7OffCentre`, `exampleASHM7SecondCol`) realizing five `4`s in
  rows/columns `2` and `6` (and `29 = (7 - 2)^2 + 4` total `4`s), seven `4`s in off-centre column
  `3`, and five `4`s in column `2` with three non-trivial vertical lines.
* **Impossibility in Row/Column `2` and `n - 1` & General Multiplicity Analysis**: for `n ≥ 5`,
  no entry can occur `n` times in row/column `2` or `n - 1` of an `n × n` ASHL
  (`not_forall_ashl_col_second_eq`, `not_forall_ashl_col_secondLast_eq`), whereas for `n = 3` the
  central column is column `2` (`exampleASHM3`), and for even `n ≥ 2` no entry can occur `n` times
  in any row or column (`even_ashl_rowCount_le_sub_one`, `even_ashl_colCount_le_sub_one`, with
  sharpness at `n - 1 = 3` witnessed by `exampleASHM4EvenSharp`).

All results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2212_11676.exampleASHM3`, `Papers.arxiv_2212_11676.ashlOfASHM_exampleASHM3`
* `Papers.arxiv_2212_11676.ashl_row_majorizedBy`,
  `Papers.arxiv_2212_11676.ashl_col_majorizedBy`
* `Papers.arxiv_2212_11676.ashl_first_row_existsUnique`,
  `Papers.arxiv_2212_11676.ashl_last_row_existsUnique`,
  `Papers.arxiv_2212_11676.ashl_first_col_existsUnique`,
  `Papers.arxiv_2212_11676.ashl_last_col_existsUnique`
* `Papers.arxiv_2212_11676.nonASHLMajorized3`,
  `Papers.arxiv_2212_11676.not_isASHL_nonASHLMajorized3`
* `Papers.arxiv_2212_11676.asmRowNonzeroCount_le`,
  `Papers.arxiv_2212_11676.asmColNonzeroCount_le`
* `Papers.arxiv_2212_11676.exampleASHM7Central`,
  `Papers.arxiv_2212_11676.exampleASHM7OffCentre`,
  `Papers.arxiv_2212_11676.exampleASHM7SecondCol`
* `Papers.arxiv_2212_11676.not_forall_ashl_col_second_eq`,
  `Papers.arxiv_2212_11676.not_forall_ashl_col_secondLast_eq`,
  `Papers.arxiv_2212_11676.even_ashl_colCount_le_sub_one`,
  `Papers.arxiv_2212_11676.exampleASHM4EvenSharp`

## Source correspondence

* Section 1 (`main.tex`, lines 124–219): `exampleASHM3`,
  `exampleASHM3_planes`, `ashlOfASHM_exampleASHM3`.
* Section 4, Corollary 4.1 (`main.tex`, lines 720–722) and line 724:
  `ashl_row_majorizedBy`, `ashl_col_majorizedBy`, `ashl_row_natMajorizedBy`,
  `ashl_col_natMajorizedBy`, `ashlRowCount_bounds_of_pos`, `ashlColCount_bounds_of_pos`.
* Section 4 (`main.tex`, lines 725–737): `ashl_first_row_existsUnique`,
  `ashl_last_row_existsUnique`, `ashl_first_col_existsUnique`, `ashl_last_col_existsUnique`,
  `nonASHLMajorized3`, `not_isASHL_nonASHLMajorized3`.
* Section 4 (`main.tex`, lines 738–865): `asmRowNonzeroCount_le`, `asmColNonzeroCount_le`,
  `exampleASHM7Central`, `exampleASHM7OffCentre`, `exampleASHM7SecondCol`,
  `not_forall_ashl_col_second_eq`, `not_forall_ashl_col_secondLast_eq`,
  `ashlColCount_second_le_sub_one`, `even_ashl_colCount_le_sub_one`, `exampleASHM4EvenSharp`.

## Formalization Notes

In the informal summary display at lines 862–865 of `arXiv:2212.11676v2` ("Returning to the general
case of `n` odd or even, let `k = (n+1)/2` and let `m_i` be the maximum possible number of
occurrences of `⌊k⌋` in row `i` or column `i` of any `n × n` ASHL ... `m_2 ≤ n - 1`, ...,
`m_{⌊k⌋} = n`, `m_{⌈k⌉} = n`"):
1. When `n ≥ 2` is even, every row and column of an `n × n` ASHL sums to `n(n + 1)/2`, whereas `n`
   copies of `⌊(n + 1)/2⌋ = n / 2` sum to `n^2 / 2 < n(n + 1)/2`; hence `m_i ≤ n - 1` for **all**
   `i` when `n` is even (`even_ashl_rowCount_le_sub_one`, `even_ashl_colCount_le_sub_one`, with
   sharpness `m_2 = 3 = n - 1` for `n = 4` witnessed by `exampleASHM4EvenSharp`).
2. When `n = 3`, column `2` coincides with the central column `(n + 1)/2 = 2`, so `m_2 = 3 = n`
   (`exampleASHM3_col_one_count`); the bound `m_2 ≤ n - 1` holds for all `n ≥ 2` with `n ≠ 3`
   (`ashlColCount_second_le_sub_one`).
See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2212_11676

open Finset Matrix

/-! ### 1. Symmetries, Inhabitation, and `3 × 3 × 3` Example -/

/-- Transposing every horizontal plane `(i, j, k) ↦ A j i k` of an `ASHM n` yields an `ASHM n`. -/
def ASHM.transposePlanes {n : ℕ} (A : ASHM n) : ASHM n where
  val i j k := A j i k
  isASHM' := by
    rw [isASHM_iff_planes_and_vertLines]
    refine ⟨fun k ↦ ?_, fun i j ↦ ?_⟩
    · have hp : hyperPlane (fun i' j' k' ↦ A j' i' k') k = (A.planeASM k).toMatrixᵀ := by
        ext i' j'; simp
      rw [hp]
      exact (A.planeASM k).isAlternatingSign.transpose
    · have hv : hyperVertLine (fun i' j' k' ↦ A j' i' k') i j = hyperVertLine A.val j i := by
        ext k'; simp
      rw [hv]
      exact ((isASHM_def A.val).mp A.isASHM).2.2.2 j i

@[simp]
lemma ASHM.transposePlanes_apply {n : ℕ} (A : ASHM n) (i j k : Fin n) :
    A.transposePlanes i j k = A j i k := by rfl

/-- Transposing every plane of an ASHM transposes its Latin-like square `L(A)`. -/
@[simp]
theorem ashlOfASHM_transposePlanes {n : ℕ} (A : ASHM n) :
    ashlOfASHM A.transposePlanes = (ashlOfASHM A)ᵀ := by
  ext i j
  rw [Matrix.transpose_apply, ashlOfASHM_apply A, ashlOfASHM_apply A.transposePlanes]
  simp

/-- The transpose of an ASHL is an ASHL. -/
theorem IsASHL.transpose {n : ℕ} {L : Matrix (Fin n) (Fin n) ℤ} (hL : IsASHL L) :
    IsASHL Lᵀ := by
  rcases (isASHL_iff L).mp hL with ⟨A, rfl⟩
  exact (isASHL_iff _).mpr ⟨A.transposePlanes, ashlOfASHM_transposePlanes A⟩

/-- Canonical `ASHM n` inhabitant for every `n : ℕ` (empty for `n = 0`, and induced by the cyclic
Latin square `LatinSquare.add (Fin (n + 1))` for `n + 1`). -/
noncomputable instance ASHM.instInhabited (n : ℕ) : Inhabited (ASHM n) :=
  ⟨match n with
    | 0 => ⟨fun i _ _ ↦ i.elim0, (isASHM_def _).mpr ⟨fun i ↦ i.elim0, fun j ↦ j.elim0,
        fun i ↦ i.elim0, fun i ↦ i.elim0⟩⟩
    | m + 1 => ASHM.ofLatinSquare (LatinSquare.add (Fin (m + 1)))⟩

/-- Every order `n : ℕ` admits at least one `n × n` ASHL. -/
theorem exists_isASHL (n : ℕ) : ∃ L : Matrix (Fin n) (Fin n) ℤ, IsASHL L :=
  ⟨ashlOfASHM default, (isASHL_iff _).mpr ⟨default, rfl⟩⟩

private def signedListToVert {n : ℕ} (l : List ℤ) (k : Fin n) : ℤ :=
  if ((k.1 : ℤ) + 1) ∈ l then 1
  else if -((k.1 : ℤ) + 1) ∈ l then -1
  else 0

private def hyperOfSignedGrid {n : ℕ} (G : Fin n → Fin n → List ℤ) (i j k : Fin n) : ℤ :=
  signedListToVert (G i j) k

private lemma isASHM_of_planes_and_rowSlices {n : ℕ} (A : Fin n → Fin n → Fin n → ℤ)
    (hplane : ∀ k : Fin n, (Matrix.of fun i j ↦ A i j k).IsAlternatingSign)
    (hslice : ∀ i : Fin n, (Matrix.of fun k j ↦ A i j k).IsAlternatingSign) :
    IsASHM A := by
  rw [isASHM_iff_planes_and_vertLines]
  refine ⟨fun k ↦ ?_, fun i j ↦ ?_⟩
  · have hp : hyperPlane A k = Matrix.of fun i j ↦ A i j k := by ext i j; simp
    rw [hp]
    exact hplane k
  · have hv : hyperVertLine A i j = fun k ↦ Matrix.of (fun k' j' ↦ A i j' k') k j := by
      ext k; simp
    rw [hv]
    exact ((Matrix.isAlternatingSign_iff_nonzero_lists _).mp (hslice i)).2.2 j

private def exampleGrid3 : Fin 3 → Fin 3 → List ℤ :=
  ![![[3], [2], [1]],
    ![[2], [1, -2, 3], [2]],
    ![[1], [2], [3]]]

/-- Explicit `3 × 3 × 3` alternating sign hypermatrix whose central vertical line is `+1 - 2 + 3`
and whose middle horizontal plane is the unique `3 × 3` ASM containing `-1`. -/
def exampleASHM3 : ASHM 3 where
  val := hyperOfSignedGrid exampleGrid3
  isASHM' := isASHM_of_planes_and_rowSlices _
    (fun k ↦ by fin_cases k <;> decide)
    (fun i ↦ by fin_cases i <;> decide)

/-- Explicit formulas for the three horizontal planes `P_1, P_2, P_3` of `exampleASHM3`. -/
theorem exampleASHM3_planes :
    (exampleASHM3.planeASM 0).toMatrix = Matrix.of ![![0, 0, 1], ![0, 1, 0], ![1, 0, 0]] ∧
    (exampleASHM3.planeASM 1).toMatrix = Matrix.of ![![0, 1, 0], ![1, -1, 1], ![0, 1, 0]] ∧
    (exampleASHM3.planeASM 2).toMatrix = Matrix.of ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]] := by
  refine ⟨?_, ?_, ?_⟩ <;>
    (ext i j; rw [ASHM.planeASM_toMatrix_apply, Matrix.of_apply];
      fin_cases i <;> fin_cases j <;> decide)

/-- The ASHL `L(exampleASHM3)` equals `[[3, 2, 1], [2, 2, 2], [1, 2, 3]]`. -/
theorem ashlOfASHM_exampleASHM3 :
    ashlOfASHM exampleASHM3 = Matrix.of ![![3, 2, 1], ![2, 2, 2], ![1, 2, 3]] := by
  ext i j; rw [ashlOfASHM_apply, Matrix.of_apply]; fin_cases i <;> fin_cases j <;> decide

/-- The `3 × 3` matrix `[[3, 2, 1], [2, 2, 2], [1, 2, 3]]` is an ASHL. -/
theorem isASHL_exampleASHL3 :
    IsASHL (Matrix.of ![![3, 2, 1], ![2, 2, 2], ![1, 2, 3]]) :=
  (isASHL_iff _).mpr ⟨exampleASHM3, ashlOfASHM_exampleASHM3⟩

/-! ### 2. Majorization and Multiplicity Bounds for ASHL Lines -/

/-- Every entry of `L(A)` for `A : ASHM n` belongs to `{1, ..., n}`. -/
theorem one_le_and_le_ashlOfASHM {n : ℕ} (A : ASHM n) (i j : Fin n) :
    1 ≤ ashlOfASHM A i j ∧ ashlOfASHM A i j ≤ n := by
  have h := congrFun (ashl_row_eq_weightedProjection A i) j
  rw [h]
  exact one_le_and_le_asmWeightedProjection (A.rowSliceASM i).reflectRows j

/-- Every entry of an `n × n` ASHL `L` satisfies `1 ≤ L i j ≤ n`. -/
theorem IsASHL.entry_bounds {n : ℕ} {L : Matrix (Fin n) (Fin n) ℤ} (hL : IsASHL L)
    (i j : Fin n) : 1 ≤ L i j ∧ L i j ≤ n := by
  rcases (isASHL_iff L).mp hL with ⟨A, rfl⟩
  exact one_le_and_le_ashlOfASHM A i j

/-- Every row of an `n × n` ASHL `L` (viewed in `ℕ^n` via `Int.toNat`) is majorized by the
staircase vector `z_n = (n, n - 1, ..., 2, 1)`. -/
theorem ashl_row_natMajorizedBy {n : ℕ} {L : Matrix (Fin n) (Fin n) ℤ} (hL : IsASHL L)
    (i : Fin n) :
    Matrix.NatMajorizedBy (fun j ↦ (L i j).toNat) (staircaseNat n) := by
  rcases (isASHL_iff L).mp hL with ⟨A, rfl⟩
  let B := (A.rowSliceASM i).reflectRows
  have hcol : (fun j ↦ (ashlOfASHM A i j).toNat) = (asmNatPartialSumMatrix B).colSum := by
    ext j
    have heq : ashlOfASHM A i j = (((asmNatPartialSumMatrix B).colSum j : ℕ) : ℤ) := by
      rw [colSum_asmNatPartialSumMatrix]
      exact congrFun (ashl_row_eq_weightedProjection A i) j
    omega
  rw [hcol]
  exact asmWeightedProjection_natMajorizedBy B

/-- Every column of an `n × n` ASHL `L` (viewed in `ℕ^n` via `Int.toNat`) is majorized by the
staircase vector `z_n = (n, n - 1, ..., 2, 1)`. -/
theorem ashl_col_natMajorizedBy {n : ℕ} {L : Matrix (Fin n) (Fin n) ℤ} (hL : IsASHL L)
    (j : Fin n) :
    Matrix.NatMajorizedBy (fun i ↦ (L i j).toNat) (staircaseNat n) :=
  ashl_row_natMajorizedBy hL.transpose j

/-- Every row `v` of an `n × n` ASHL `L` is majorized over `ℝ` by `(n, n - 1, ..., 2, 1)`. -/
theorem ashl_row_majorizedBy {n : ℕ} {L : Matrix (Fin n) (Fin n) ℤ} (hL : IsASHL L)
    (i : Fin n) :
    TauCeti.MajorizedBy (fun j ↦ (L i j : ℝ)) (staircaseVec ℝ n) := by
  have hnat := (Matrix.natMajorizedBy_iff_real_majorizedBy _ _).mp (ashl_row_natMajorizedBy hL i)
  have hcast : (fun j : Fin n ↦ (((L i j).toNat : ℕ) : ℝ)) = fun j : Fin n ↦ (L i j : ℝ) := by
    ext j
    have hb := (hL.entry_bounds i j).1
    have h1 : ((L i j).toNat : ℤ) = L i j := Int.toNat_of_nonneg (by omega)
    exact_mod_cast h1
  simpa only [hcast, staircaseVec_def, staircaseNat_def] using hnat

/-- Every column `v` of an `n × n` ASHL `L` is majorized over `ℝ` by `(n, n - 1, ..., 2, 1)`. -/
theorem ashl_col_majorizedBy {n : ℕ} {L : Matrix (Fin n) (Fin n) ℤ} (hL : IsASHL L)
    (j : Fin n) :
    TauCeti.MajorizedBy (fun i ↦ (L i j : ℝ)) (staircaseVec ℝ n) :=
  ashl_row_majorizedBy hL.transpose j

/-- Every row of an `n × n` ASHL sums to `n(n + 1)/2`. -/
theorem ashl_row_sum_eq {n : ℕ} {L : Matrix (Fin n) (Fin n) ℤ} (hL : IsASHL L) (i : Fin n) :
    ∑ j : Fin n, L i j = ((n * (n + 1) / 2 : ℕ) : ℤ) := by
  have hsum := (ashl_row_natMajorizedBy hL i).sum_eq
  rw [sum_staircaseNat] at hsum
  calc ∑ j : Fin n, L i j
      = ∑ j : Fin n, (((L i j).toNat : ℕ) : ℤ) :=
        Finset.sum_congr rfl fun j _ ↦ (Int.toNat_of_nonneg (by
          have := (hL.entry_bounds i j).1; omega)).symm
    _ = ((∑ j : Fin n, (L i j).toNat : ℕ) : ℤ) := (Nat.cast_sum _ _).symm
    _ = ((n * (n + 1) / 2 : ℕ) : ℤ) := by rw [hsum]

/-- Every column of an `n × n` ASHL sums to `n(n + 1)/2`. -/
theorem ashl_col_sum_eq {n : ℕ} {L : Matrix (Fin n) (Fin n) ℤ} (hL : IsASHL L) (j : Fin n) :
    ∑ i : Fin n, L i j = ((n * (n + 1) / 2 : ℕ) : ℤ) :=
  ashl_row_sum_eq hL.transpose j

/-- Number of occurrences of integer `x` in row `i` of an `n × n` matrix `L`. -/
def ashlRowCount {n : ℕ} (L : Matrix (Fin n) (Fin n) ℤ) (i : Fin n) (x : ℤ) : ℕ :=
  (Finset.univ.filter fun j : Fin n ↦ L i j = x).card

lemma ashlRowCount_def {n : ℕ} (L : Matrix (Fin n) (Fin n) ℤ) (i : Fin n) (x : ℤ) :
    ashlRowCount L i x = (Finset.univ.filter fun j : Fin n ↦ L i j = x).card := by rfl

/-- Number of occurrences of integer `x` in column `j` of an `n × n` matrix `L`. -/
def ashlColCount {n : ℕ} (L : Matrix (Fin n) (Fin n) ℤ) (j : Fin n) (x : ℤ) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ L i j = x).card

lemma ashlColCount_def {n : ℕ} (L : Matrix (Fin n) (Fin n) ℤ) (j : Fin n) (x : ℤ) :
    ashlColCount L j x = (Finset.univ.filter fun i : Fin n ↦ L i j = x).card := by rfl

@[simp]
lemma ashlRowCount_transpose {n : ℕ} (L : Matrix (Fin n) (Fin n) ℤ) (j : Fin n) (x : ℤ) :
    ashlRowCount Lᵀ j x = ashlColCount L j x := by rfl

private lemma mul_two_prefixSum_staircaseNat {n : ℕ} :
    ∀ k : ℕ, k ≤ n → 2 * TauCeti.prefixSum k (staircaseNat n) = k * (2 * n + 1 - k)
  | 0, _ => by simp
  | k + 1, hk => by
    have hsplit : (Finset.univ.filter fun i : Fin n ↦ i.1 < k + 1) =
        insert ⟨k, hk⟩ (Finset.univ.filter fun i : Fin n ↦ i.1 < k) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    have hnotin : (⟨k, hk⟩ : Fin n) ∉ Finset.univ.filter (fun i : Fin n ↦ i.1 < k) := by simp
    rw [TauCeti.prefixSum_def, hsplit, Finset.sum_insert hnotin, ← TauCeti.prefixSum_def,
      mul_add, mul_two_prefixSum_staircaseNat k (Nat.le_of_succ_le hk), staircaseNat_apply]
    zify [show k ≤ 2 * n + 1 by omega, show k ≤ n by omega, show k + 1 ≤ 2 * n + 1 by omega]
    ring

private lemma subset_sum_ashl_row_bounds {n : ℕ} {L : Matrix (Fin n) (Fin n) ℤ} (hL : IsASHL L)
    (i : Fin n) (S : Finset (Fin n)) :
    (S.card : ℤ) * ((S.card : ℤ) + 1) ≤ 2 * ∑ j ∈ S, L i j ∧
      2 * ∑ j ∈ S, L i j ≤ (S.card : ℤ) * (2 * (n : ℤ) + 1 - (S.card : ℤ)) := by
  rcases (isASHL_iff L).mp hL with ⟨A, rfl⟩
  let P := asmNatPartialSumMatrix (A.rowSliceASM i).reflectRows
  let B : Matrix (Fin n) (Fin n) ℕ := (P.submatrix Fin.revPerm id)ᵀ
  have hB01 : B.IsZeroOneValued := by
    rw [Matrix.isZeroOneValued_nat_iff_le_one]
    intro j r
    exact (Matrix.isZeroOneValued_nat_iff_le_one _).mp
      (isZeroOneValued_asmNatPartialSumMatrix _) (Fin.revPerm r) j
  have hBrow : ∀ j : Fin n, (B.rowSum j : ℤ) = ashlOfASHM A i j := by
    intro j
    have hr : B.rowSum j = P.colSum j := by
      rw [Matrix.rowSum_transpose]
      exact Matrix.colSum_submatrix_equiv P Fin.revPerm id j
    rw [hr, colSum_asmNatPartialSumMatrix]
    exact (congrFun (ashl_row_eq_weightedProjection A i) j).symm
  have hBcol : B.colSum = staircaseNat n := by
    ext r
    rw [Matrix.colSum_transpose]
    change P.rowSum (Fin.revPerm r) = staircaseNat n r
    rw [rowSum_asmNatPartialSumMatrix, Fin.revPerm_apply, Fin.val_rev, staircaseNat_apply]
    have := r.2; omega
  have hupper_set : ∀ T : Finset (Fin n),
      2 * ∑ j ∈ T, ashlOfASHM A i j ≤ (T.card : ℤ) * (2 * (n : ℤ) + 1 - (T.card : ℤ)) := by
    intro T
    have hle := Matrix.sum_rowSum_le_prefixSum_conjugateTuple hB01 T
    rw [hBcol, conjugateTuple_staircaseNat] at hle
    have hcard : T.card ≤ n := by simpa using T.card_le_univ
    have hmul : 2 * ∑ j ∈ T, B.rowSum j ≤ T.card * (2 * n + 1 - T.card) := by
      have := mul_two_prefixSum_staircaseNat T.card hcard
      omega
    have hcast : (2 * ∑ j ∈ T, ashlOfASHM A i j) = ((2 * ∑ j ∈ T, B.rowSum j : ℕ) : ℤ) := by
      simp_rw [← hBrow]; push_cast; rfl
    rw [hcast]
    have hsub : ((T.card * (2 * n + 1 - T.card) : ℕ) : ℤ) =
        (T.card : ℤ) * (2 * (n : ℤ) + 1 - (T.card : ℤ)) := by
      zify [show T.card ≤ 2 * n + 1 by omega]
    linarith [(Nat.cast_le (α := ℤ)).mpr hmul, hsub.symm.le]
  refine ⟨?_, hupper_set S⟩
  have hcomp := hupper_set Sᶜ
  have hcard_compl : Sᶜ.card = n - S.card := by
    rw [Finset.card_compl, Fintype.card_fin]
  have hcardS : S.card ≤ n := by simpa using S.card_le_univ
  have htot : ∑ j ∈ S, ashlOfASHM A i j + ∑ j ∈ Sᶜ, ashlOfASHM A i j =
      ∑ j : Fin n, ashlOfASHM A i j := Finset.sum_add_sum_compl S _
  have hrow_sum : 2 * ∑ j : Fin n, ashlOfASHM A i j = (n : ℤ) * ((n : ℤ) + 1) := by
    rw [ashl_row_sum_eq ((isASHL_iff _).mpr ⟨A, rfl⟩) i]
    have h2 : 2 ∣ n * (n + 1) := Nat.even_mul_succ_self n |>.two_dvd
    have hn : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.mul_div_cancel' h2
    exact_mod_cast hn
  have hcompl_cast : (Sᶜ.card : ℤ) = (n : ℤ) - (S.card : ℤ) := by
    rw [hcard_compl]; omega
  rw [hcompl_cast] at hcomp
  nlinarith

/-- If integer `x` occurs `c ≥ 1` times in row `i` of an `n × n` ASHL `L`, then
`c ≤ 2x - 1` and `c ≤ 2(n + 1 - x) - 1`. -/
theorem ashlRowCount_bounds_of_pos {n : ℕ} {L : Matrix (Fin n) (Fin n) ℤ} (hL : IsASHL L)
    (i : Fin n) {x : ℤ} (hpos : 0 < ashlRowCount L i x) :
    (ashlRowCount L i x : ℤ) ≤ 2 * x - 1 ∧
      (ashlRowCount L i x : ℤ) ≤ 2 * ((n : ℤ) + 1 - x) - 1 := by
  let S := Finset.univ.filter fun j : Fin n ↦ L i j = x
  obtain ⟨hlo, hhi⟩ := subset_sum_ashl_row_bounds hL i S
  have hsum : ∑ j ∈ S, L i j = (S.card : ℤ) * x := by
    rw [Finset.sum_congr rfl fun j hj ↦ (Finset.mem_filter.mp hj).2, Finset.sum_const,
      nsmul_eq_mul]
  change 0 < S.card at hpos
  have hc : (0 : ℤ) < (S.card : ℤ) := by exact_mod_cast hpos
  rw [hsum] at hlo hhi
  have h1 : (S.card : ℤ) + 1 ≤ 2 * x :=
    le_of_mul_le_mul_left (by linarith) hc
  have h2 : 2 * x ≤ 2 * (n : ℤ) + 1 - (S.card : ℤ) :=
    le_of_mul_le_mul_left (by linarith) hc
  change (S.card : ℤ) ≤ 2 * x - 1 ∧ (S.card : ℤ) ≤ 2 * ((n : ℤ) + 1 - x) - 1
  omega

/-- If integer `x` occurs `c ≥ 1` times in column `j` of an `n × n` ASHL `L`, then
`c ≤ 2x - 1` and `c ≤ 2(n + 1 - x) - 1`. -/
theorem ashlColCount_bounds_of_pos {n : ℕ} {L : Matrix (Fin n) (Fin n) ℤ} (hL : IsASHL L)
    (j : Fin n) {x : ℤ} (hpos : 0 < ashlColCount L j x) :
    (ashlColCount L j x : ℤ) ≤ 2 * x - 1 ∧
      (ashlColCount L j x : ℤ) ≤ 2 * ((n : ℤ) + 1 - x) - 1 :=
  ashlRowCount_bounds_of_pos hL.transpose j hpos

/-- For odd `n`, `(n + 1)/2` is the unique integer that can occur more than `n - 2` times in any
row of an `n × n` ASHL. -/
theorem odd_ashlRowCount_le_sub_two_of_ne {n : ℕ} {L : Matrix (Fin n) (Fin n) ℤ} (hL : IsASHL L)
    (hodd : Odd n) (i : Fin n) {x : ℤ} (hne : 2 * x ≠ (n : ℤ) + 1) :
    ashlRowCount L i x ≤ n - 2 := by
  rcases Nat.eq_zero_or_pos (ashlRowCount L i x) with h0 | hpos
  · omega
  · obtain ⟨k, rfl⟩ := hodd
    obtain ⟨h1, h2⟩ := ashlRowCount_bounds_of_pos hL i hpos
    omega

/-- For odd `n`, `(n + 1)/2` is the unique integer that can occur more than `n - 2` times in any
column of an `n × n` ASHL. -/
theorem odd_ashlColCount_le_sub_two_of_ne {n : ℕ} {L : Matrix (Fin n) (Fin n) ℤ} (hL : IsASHL L)
    (hodd : Odd n) (j : Fin n) {x : ℤ} (hne : 2 * x ≠ (n : ℤ) + 1) :
    ashlColCount L j x ≤ n - 2 :=
  odd_ashlRowCount_le_sub_two_of_ne hL.transpose hodd j hne

/-- For even `n`, no integer can occur `n` times in any row of an `n × n` ASHL: every single-row
entry multiplicity is at most `n - 1`. -/
theorem even_ashl_rowCount_le_sub_one {n : ℕ} {L : Matrix (Fin n) (Fin n) ℤ} (hL : IsASHL L)
    (heven : Even n) (i : Fin n) (x : ℤ) :
    ashlRowCount L i x ≤ n - 1 := by
  rcases Nat.eq_zero_or_pos (ashlRowCount L i x) with h0 | hpos
  · omega
  · obtain ⟨k, rfl⟩ := heven
    obtain ⟨h1, h2⟩ := ashlRowCount_bounds_of_pos hL i hpos
    omega

/-- For even `n`, no integer can occur `n` times in any column of an `n × n` ASHL: every
single-column entry multiplicity is at most `n - 1`. -/
theorem even_ashl_colCount_le_sub_one {n : ℕ} {L : Matrix (Fin n) (Fin n) ℤ} (hL : IsASHL L)
    (heven : Even n) (j : Fin n) (x : ℤ) :
    ashlColCount L j x ≤ n - 1 :=
  even_ashl_rowCount_le_sub_one hL.transpose heven j x

/-- For even `n`, `n / 2` and `(n + 2) / 2` are the only integers that can occur `n - 1` times in
a row of an `n × n` ASHL; every other integer occurs at most `n - 3` times. -/
theorem even_ashlRowCount_le_sub_three_of_ne {n : ℕ} {L : Matrix (Fin n) (Fin n) ℤ}
    (hL : IsASHL L) (heven : Even n) (i : Fin n) {x : ℤ}
    (hne1 : 2 * x ≠ (n : ℤ)) (hne2 : 2 * x ≠ (n : ℤ) + 2) :
    ashlRowCount L i x ≤ n - 3 := by
  rcases Nat.eq_zero_or_pos (ashlRowCount L i x) with h0 | hpos
  · omega
  · obtain ⟨k, rfl⟩ := heven
    obtain ⟨h1, h2⟩ := ashlRowCount_bounds_of_pos hL i hpos
    omega

/-! ### 3. Outer Rows and Columns of ASMs and ASHLs & `3 × 3` Counterexample -/

private lemma existsUnique_one_of_zero_or_one_sum_eq_one {m : ℕ} {v : Fin m → ℤ}
    (hv : ∀ k : Fin m, v k = 0 ∨ v k = 1) (hsum : ∑ k : Fin m, v k = 1) :
    ∃! k : Fin m, v k = 1 := by
  have hnn : ∀ k : Fin m, 0 ≤ v k := fun k ↦ by rcases hv k with h | h <;> omega
  have hex : ∃ k : Fin m, v k = 1 := by
    by_contra! hall
    have h0 : ∀ k : Fin m, v k = 0 := fun k ↦ (hv k).resolve_right (hall k)
    simp [h0] at hsum
  rcases hex with ⟨k₀, hk₀⟩
  refine ⟨k₀, hk₀, fun k₁ hk₁ ↦ ?_⟩
  by_contra hne
  have hle : ∑ k ∈ ({k₀, k₁} : Finset (Fin m)), v k ≤ ∑ k : Fin m, v k :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun k _ _ ↦ hnn k)
  rw [Finset.sum_pair (Ne.symm hne), hk₀, hk₁, hsum] at hle
  omega

private lemma eq_one_iff_weighted_sum_of_zero_or_one {m : ℕ} {v : Fin m → ℤ}
    (hv : ∀ k : Fin m, v k = 0 ∨ v k = 1) (hsum : ∑ k : Fin m, v k = 1) (k : Fin m) :
    v k = 1 ↔ ∑ k' : Fin m, ((k' : ℤ) + 1) * v k' = (k : ℤ) + 1 := by
  obtain ⟨k₀, hk₀, hunique⟩ := existsUnique_one_of_zero_or_one_sum_eq_one hv hsum
  have hv_ite : ∀ k' : Fin m, v k' = if k' = k₀ then 1 else 0 := fun k' ↦ by
    by_cases h : k' = k₀
    · subst h; simp [hk₀]
    · have hv0 : v k' = 0 := (hv k').resolve_right (fun h1 ↦ h (hunique k' h1))
      simp [hv0, h]
  have hw : ∑ k' : Fin m, ((k' : ℤ) + 1) * v k' = (k₀ : ℤ) + 1 := by
    simp [hv_ite]
  rw [hw, hv_ite k]
  by_cases h : k = k₀
  · subst h; simp
  · have hne : (k₀ : ℤ) + 1 ≠ (k : ℤ) + 1 := by
      intro heq; exact h (Fin.ext (by omega))
    simp [h, hne]

/-- The first row (`0`) of any `(n + 1) × (n + 1)` ASM contains a unique `+1`. -/
theorem asm_first_row_existsUnique_one {n : ℕ} (A : AlternatingSignMatrix (n + 1)) :
    ∃! j : Fin (n + 1), A 0 j = 1 :=
  existsUnique_one_of_zero_or_one_sum_eq_one A.first_row_eq_zero_or_one (A.rowSum_eq_one 0)

/-- The last row (`Fin.last n`) of any `(n + 1) × (n + 1)` ASM contains a unique `+1`. -/
theorem asm_last_row_existsUnique_one {n : ℕ} (A : AlternatingSignMatrix (n + 1)) :
    ∃! j : Fin (n + 1), A (Fin.last n) j = 1 :=
  existsUnique_one_of_zero_or_one_sum_eq_one A.last_row_eq_zero_or_one
    (A.rowSum_eq_one (Fin.last n))

/-- The first column (`0`) of any `(n + 1) × (n + 1)` ASM contains a unique `+1`. -/
theorem asm_first_col_existsUnique_one {n : ℕ} (A : AlternatingSignMatrix (n + 1)) :
    ∃! i : Fin (n + 1), A i 0 = 1 :=
  asm_first_row_existsUnique_one A.transpose

/-- The last column (`Fin.last n`) of any `(n + 1) × (n + 1)` ASM contains a unique `+1`. -/
theorem asm_last_col_existsUnique_one {n : ℕ} (A : AlternatingSignMatrix (n + 1)) :
    ∃! i : Fin (n + 1), A i (Fin.last n) = 1 :=
  asm_last_row_existsUnique_one A.transpose

/-- The top row (`L 0`) of any `(n + 1) × (n + 1)` ASHL `L` contains each integer `(k : ℤ) + 1`
in `{1, ..., n + 1}` exactly once. -/
theorem ashl_first_row_existsUnique {n : ℕ} {L : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ}
    (hL : IsASHL L) (k : Fin (n + 1)) :
    ∃! j : Fin (n + 1), L 0 j = (k : ℤ) + 1 := by
  rcases (isASHL_iff L).mp hL with ⟨A, rfl⟩
  have hiff : ∀ j : Fin (n + 1), ashlOfASHM A 0 j = (k : ℤ) + 1 ↔ (A.planeASM k) 0 j = 1 := by
    intro j
    rw [ashlOfASHM_apply, ASHM.planeASM_apply]
    exact (eq_one_iff_weighted_sum_of_zero_or_one
      (fun k' ↦ by
        simpa only [ASHM.planeASM_apply] using (A.planeASM k').first_row_eq_zero_or_one j)
      (A.vertLine_sum_eq_one 0 j) k).symm
  simp_rw [hiff]
  exact asm_first_row_existsUnique_one (A.planeASM k)

/-- The bottom row (`L (Fin.last n)`) of any `(n + 1) × (n + 1)` ASHL `L` contains each integer
`(k : ℤ) + 1` in `{1, ..., n + 1}` exactly once. -/
theorem ashl_last_row_existsUnique {n : ℕ} {L : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ}
    (hL : IsASHL L) (k : Fin (n + 1)) :
    ∃! j : Fin (n + 1), L (Fin.last n) j = (k : ℤ) + 1 := by
  rcases (isASHL_iff L).mp hL with ⟨A, rfl⟩
  have hiff : ∀ j : Fin (n + 1),
      ashlOfASHM A (Fin.last n) j = (k : ℤ) + 1 ↔ (A.planeASM k) (Fin.last n) j = 1 := by
    intro j
    rw [ashlOfASHM_apply, ASHM.planeASM_apply]
    exact (eq_one_iff_weighted_sum_of_zero_or_one
      (fun k' ↦ by
        simpa only [ASHM.planeASM_apply] using (A.planeASM k').last_row_eq_zero_or_one j)
      (A.vertLine_sum_eq_one (Fin.last n) j) k).symm
  simp_rw [hiff]
  exact asm_last_row_existsUnique_one (A.planeASM k)

/-- The first column (`i ↦ L i 0`) of any `(n + 1) × (n + 1)` ASHL `L` contains each integer
`(k : ℤ) + 1` in `{1, ..., n + 1}` exactly once. -/
theorem ashl_first_col_existsUnique {n : ℕ} {L : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ}
    (hL : IsASHL L) (k : Fin (n + 1)) :
    ∃! i : Fin (n + 1), L i 0 = (k : ℤ) + 1 :=
  ashl_first_row_existsUnique hL.transpose k

/-- The last column (`i ↦ L i (Fin.last n)`) of any `(n + 1) × (n + 1)` ASHL `L` contains each
integer `(k : ℤ) + 1` in `{1, ..., n + 1}` exactly once. -/
theorem ashl_last_col_existsUnique {n : ℕ} {L : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ}
    (hL : IsASHL L) (k : Fin (n + 1)) :
    ∃! i : Fin (n + 1), L i (Fin.last n) = (k : ℤ) + 1 :=
  ashl_last_row_existsUnique hL.transpose k

/-- The first row of any `(n + 1) × (n + 1)` ASHL is injective. -/
theorem ashl_first_row_injective {n : ℕ} {L : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ}
    (hL : IsASHL L) : Function.Injective (L 0) := by
  intro j₁ j₂ heq
  obtain ⟨h1, h2⟩ := hL.entry_bounds 0 j₁
  let k : Fin (n + 1) := ⟨(L 0 j₁ - 1).toNat, by omega⟩
  have hk1 : L 0 j₁ = (k : ℤ) + 1 := by simp [k]; omega
  obtain ⟨_, _, hunique⟩ := ashl_first_row_existsUnique hL k
  exact (hunique j₁ hk1).trans (hunique j₂ (heq.symm.trans hk1)).symm

/-- Every symbol `(k : ℤ) + 1 ∈ {1, ..., n + 1}` occurs with multiplicity `1` in both outer rows
and both outer columns of any `(n + 1) × (n + 1)` ASHL. -/
theorem ashl_outer_counts_eq_one {n : ℕ} {L : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ}
    (hL : IsASHL L) (k : Fin (n + 1)) :
    ashlRowCount L 0 ((k : ℤ) + 1) = 1 ∧
    ashlRowCount L (Fin.last n) ((k : ℤ) + 1) = 1 ∧
    ashlColCount L 0 ((k : ℤ) + 1) = 1 ∧
    ashlColCount L (Fin.last n) ((k : ℤ) + 1) = 1 := by
  have card_eq_one : ∀ {f : Fin (n + 1) → ℤ}, (∃! x : Fin (n + 1), f x = (k : ℤ) + 1) →
      (Finset.univ.filter fun x : Fin (n + 1) ↦ f x = (k : ℤ) + 1).card = 1 := by
    rintro f ⟨x₀, hx₀, hunique⟩
    have hset : (Finset.univ.filter fun x : Fin (n + 1) ↦ f x = (k : ℤ) + 1) = {x₀} := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨hunique x, fun h ↦ h ▸ hx₀⟩
    rw [hset, Finset.card_singleton]
  exact ⟨card_eq_one (ashl_first_row_existsUnique hL k),
    card_eq_one (ashl_last_row_existsUnique hL k),
    card_eq_one (ashl_first_col_existsUnique hL k),
    card_eq_one (ashl_last_col_existsUnique hL k)⟩

/-- Explicit `3 × 3` matrix `[[2, 2, 2], [3, 2, 1], [1, 2, 3]]` showing that majorization of all
rows and columns by `(n, n - 1, ..., 1)` is not sufficient for `IsASHL`. -/
def nonASHLMajorized3 : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of ![![2, 2, 2], ![3, 2, 1], ![1, 2, 3]]

/-- Every entry of `nonASHLMajorized3` lies in `{1, 2, 3}`. -/
theorem nonASHLMajorized3_entry_bounds (i j : Fin 3) :
    1 ≤ nonASHLMajorized3 i j ∧ nonASHLMajorized3 i j ≤ 3 := by
  fin_cases i <;> fin_cases j <;> decide

private lemma natMajorizedBy_two_two_two :
    Matrix.NatMajorizedBy ![2, 2, 2] (staircaseNat 3) := by
  rw [Matrix.natMajorizedBy_iff_of_antitone
    (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij ⊢) (antitone_staircaseNat 3)]
  refine ⟨fun k hk ↦ ?_, ?_⟩
  · interval_cases k <;>
      simp [TauCeti.prefixSum_def, Finset.sum_filter, staircaseNat_apply, Fin.sum_univ_three]
  · simp [staircaseNat_apply, Fin.sum_univ_three]

/-- Every row of `nonASHLMajorized3` is majorized by `(3, 2, 1)`. -/
theorem nonASHLMajorized3_row_majorizedBy (i : Fin 3) :
    TauCeti.MajorizedBy (fun j ↦ (nonASHLMajorized3 i j : ℝ)) (staircaseVec ℝ 3) := by
  have hnat : Matrix.NatMajorizedBy (fun j ↦ (nonASHLMajorized3 i j).toNat) (staircaseNat 3) := by
    rcases i with ⟨_ | _ | _ | i, hi⟩
    · have h : (fun j : Fin 3 ↦ (nonASHLMajorized3 ⟨0, hi⟩ j).toNat) = ![2, 2, 2] := by
        ext j; fin_cases j <;> simp [nonASHLMajorized3]
      rw [h]; exact natMajorizedBy_two_two_two
    · have h : (fun j : Fin 3 ↦ (nonASHLMajorized3 ⟨1, hi⟩ j).toNat) = staircaseNat 3 := by
        ext j; fin_cases j <;> simp [nonASHLMajorized3, staircaseNat_apply]
      rw [h]; exact Matrix.NatMajorizedBy.refl _
    · have h : (fun j : Fin 3 ↦ (nonASHLMajorized3 ⟨2, hi⟩ j).toNat) =
          staircaseNat 3 ∘ Fin.revPerm := by
        ext j; fin_cases j <;> simp [nonASHLMajorized3, staircaseNat_apply]
      rw [h, Matrix.natMajorizedBy_comp_perm_left_iff]
      exact Matrix.NatMajorizedBy.refl _
    · omega
  have hreal := (Matrix.natMajorizedBy_iff_real_majorizedBy _ _).mp hnat
  have hcast : (fun j : Fin 3 ↦ (((nonASHLMajorized3 i j).toNat : ℕ) : ℝ)) =
      fun j : Fin 3 ↦ (nonASHLMajorized3 i j : ℝ) := by
    ext j; fin_cases i <;> fin_cases j <;> norm_num [nonASHLMajorized3]
  simpa only [hcast, staircaseVec_def, staircaseNat_def] using hreal

/-- Every column of `nonASHLMajorized3` is majorized by `(3, 2, 1)`. -/
theorem nonASHLMajorized3_col_majorizedBy (j : Fin 3) :
    TauCeti.MajorizedBy (fun i ↦ (nonASHLMajorized3 i j : ℝ)) (staircaseVec ℝ 3) := by
  have hnat : Matrix.NatMajorizedBy (fun i ↦ (nonASHLMajorized3 i j).toNat) (staircaseNat 3) := by
    rcases j with ⟨_ | _ | _ | j, hj⟩
    · have h : (fun i : Fin 3 ↦ (nonASHLMajorized3 i ⟨0, hj⟩).toNat) =
          staircaseNat 3 ∘ Equiv.swap (0 : Fin 3) 1 := by
        ext i
        rw [Function.comp_apply, staircaseNat_apply]
        fin_cases i <;> decide +revert
      rw [h, Matrix.natMajorizedBy_comp_perm_left_iff]
      exact Matrix.NatMajorizedBy.refl _
    · have h : (fun i : Fin 3 ↦ (nonASHLMajorized3 i ⟨1, hj⟩).toNat) = ![2, 2, 2] := by
        ext i; fin_cases i <;> simp [nonASHLMajorized3]
      rw [h]; exact natMajorizedBy_two_two_two
    · let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 2 * Equiv.swap 0 1
      have h : (fun i : Fin 3 ↦ (nonASHLMajorized3 i ⟨2, hj⟩).toNat) = staircaseNat 3 ∘ σ := by
        ext i
        rw [Function.comp_apply, staircaseNat_apply]
        fin_cases i <;> decide +revert
      rw [h, Matrix.natMajorizedBy_comp_perm_left_iff]
      exact Matrix.NatMajorizedBy.refl _
    · omega
  have hreal := (Matrix.natMajorizedBy_iff_real_majorizedBy _ _).mp hnat
  have hcast : (fun i : Fin 3 ↦ (((nonASHLMajorized3 i j).toNat : ℕ) : ℝ)) =
      fun i : Fin 3 ↦ (nonASHLMajorized3 i j : ℝ) := by
    ext i; fin_cases i <;> fin_cases j <;> norm_num [nonASHLMajorized3]
  simpa only [hcast, staircaseVec_def, staircaseNat_def] using hreal

/-- Although every row and column of `nonASHLMajorized3` has entries in `{1, 2, 3}` and is
majorized by `(3, 2, 1)`, `nonASHLMajorized3` is not an ASHL. -/
theorem not_isASHL_nonASHLMajorized3 : ¬ IsASHL nonASHLMajorized3 := by
  intro hL
  have hinj := ashl_first_row_injective hL
  have heq : nonASHLMajorized3 0 0 = nonASHLMajorized3 0 1 := rfl
  have h01 : (0 : Fin 3) = (1 : Fin 3) := hinj heq
  exact absurd h01 (by decide)

/-! ### 4. Non-Zero Entry Bounds in ASM Rows and Columns (`1, 3, 5, ..., 5, 3, 1`) -/

/-- Number of non-zero entries in row `i` of an `n × n` alternating sign matrix `A`. -/
def asmRowNonzeroCount {n : ℕ} (A : AlternatingSignMatrix n) (i : Fin n) : ℕ :=
  (Finset.univ.filter fun j : Fin n ↦ A i j ≠ 0).card

lemma asmRowNonzeroCount_def {n : ℕ} (A : AlternatingSignMatrix n) (i : Fin n) :
    asmRowNonzeroCount A i = (Finset.univ.filter fun j : Fin n ↦ A i j ≠ 0).card := by rfl

/-- Number of non-zero entries in column `j` of an `n × n` alternating sign matrix `A`. -/
def asmColNonzeroCount {n : ℕ} (A : AlternatingSignMatrix n) (j : Fin n) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ A i j ≠ 0).card

lemma asmColNonzeroCount_def {n : ℕ} (A : AlternatingSignMatrix n) (j : Fin n) :
    asmColNonzeroCount A j = (Finset.univ.filter fun i : Fin n ↦ A i j ≠ 0).card := by rfl

@[simp]
lemma asmRowNonzeroCount_transpose {n : ℕ} (A : AlternatingSignMatrix n) (j : Fin n) :
    asmRowNonzeroCount A.transpose j = asmColNonzeroCount A j := by rfl

private lemma asm_row_negOne_card_le {n : ℕ} (A : AlternatingSignMatrix n) (i : Fin n) :
    (Finset.univ.filter fun j : Fin n ↦ A i j = -1).card ≤ i.1 := by
  rcases i with ⟨m, hm⟩
  cases m with
  | zero =>
    have hempty : (Finset.univ.filter fun j : Fin n ↦ A ⟨0, hm⟩ j = -1) = ∅ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      have hp := A.partialColSum_eq_zero_or_one ⟨0, hm⟩ j
      have hset : Finset.univ.filter (fun i' : Fin n ↦ i' ≤ ⟨0, hm⟩) = {⟨0, hm⟩} := by
        ext i'; simp [Fin.le_def, Fin.ext_iff]
      rw [hset, Finset.sum_singleton] at hp
      omega
    simp [hempty]
  | succ k =>
    rw [← A.specialCountRow_toMonotoneTriangle hm]
    have hsum := A.toMonotoneTriangle.row_counts_sum hm
    simp only
    omega

/-- **ASM row non-zero support bound**: the number of non-zero entries in `0`-indexed row `i`
(`1`-indexed row `i + 1`) of any `n × n` ASM is at most `2 * min (i + 1) (n - i) - 1`
(`1, 3, 5, ..., 5, 3, 1`). -/
theorem asmRowNonzeroCount_le {n : ℕ} (A : AlternatingSignMatrix n) (i : Fin n) :
    asmRowNonzeroCount A i ≤ 2 * min (i.1 + 1) (n - i.1) - 1 := by
  let posS := Finset.univ.filter fun j : Fin n ↦ A i j = 1
  let negS := Finset.univ.filter fun j : Fin n ↦ A i j = -1
  have hunion : (Finset.univ.filter fun j : Fin n ↦ A i j ≠ 0) = posS ∪ negS := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, posS, negS]
    rcases A.entry_mem i j with h | h | h <;> omega
  have hdisj : Disjoint posS negS := by
    rw [Finset.disjoint_filter]
    intro j _ h1 h2; omega
  have hpt : ∀ j : Fin n,
      A i j = (if A i j = 1 then (1 : ℤ) else 0) - (if A i j = -1 then (1 : ℤ) else 0) :=
    fun j ↦ by rcases A.entry_mem i j with h | h | h <;> simp [h]
  have hrow : (1 : ℤ) = (posS.card : ℤ) - (negS.card : ℤ) := by
    rw [← A.rowSum_eq_one i, Finset.sum_congr rfl fun j _ ↦ hpt j, Finset.sum_sub_distrib]
    simp [posS, negS]
  have hcard : asmRowNonzeroCount A i = 2 * negS.card + 1 := by
    rw [asmRowNonzeroCount_def, hunion, Finset.card_union_of_disjoint hdisj]
    omega
  have hle1 : negS.card ≤ i.1 := asm_row_negOne_card_le A i
  have hle2 : negS.card ≤ n - 1 - i.1 := by
    have href : negS = Finset.univ.filter (fun j : Fin n ↦ A.reflectRows i.rev j = -1) := by
      ext j; simp [negS]
    have hr := asm_row_negOne_card_le A.reflectRows i.rev
    rw [← href, Fin.val_rev] at hr
    omega
  have hi := i.2
  omega

/-- **ASM column non-zero support bound**: the number of non-zero entries in `0`-indexed
column `j` (`1`-indexed column `j + 1`) of any `n × n` ASM is at most
`2 * min (j + 1) (n - j) - 1` (`1, 3, 5, ..., 5, 3, 1`). -/
theorem asmColNonzeroCount_le {n : ℕ} (A : AlternatingSignMatrix n) (j : Fin n) :
    asmColNonzeroCount A j ≤ 2 * min (j.1 + 1) (n - j.1) - 1 := by
  rw [← asmRowNonzeroCount_transpose]
  exact asmRowNonzeroCount_le A.transpose j

/-- The second column (`j = 1`) of any ASM of order `n ≥ 2` has at most `3` non-zero entries. -/
theorem asmColNonzeroCount_second_le_three {n : ℕ} (A : AlternatingSignMatrix n) (h : 1 < n) :
    asmColNonzeroCount A ⟨1, h⟩ ≤ 3 := by
  have hle := asmColNonzeroCount_le A ⟨1, h⟩
  simp only at hle
  omega

/-- The second-last column (`j = n - 2`) of any ASM of order `n ≥ 2` has at most `3` non-zero
entries. -/
theorem asmColNonzeroCount_secondLast_le_three {n : ℕ} (A : AlternatingSignMatrix n) (h : 2 ≤ n) :
    asmColNonzeroCount A ⟨n - 2, by omega⟩ ≤ 3 := by
  have hle := asmColNonzeroCount_le A ⟨n - 2, by omega⟩
  simp only at hle
  omega

/-! ### 5. Explicit `7 × 7 × 7` ASHM and ASHL Constructions -/

private def exampleGrid7Central : Fin 7 → Fin 7 → List ℤ :=
  ![![[6], [3], [1], [4], [7], [5], [2]],
    ![[3], [1, -3, 6], [4], [3, -4, 5], [4], [2, -5, 7], [5]],
    ![[1], [4], [3, -4, 5], [2, -3, 4, -5, 6], [3, -4, 5], [4], [7]],
    ![[4], [3, -4, 5], [2, -3, 4, -5, 6], [1, -2, 3, -4, 5, -6, 7],
      [2, -3, 4, -5, 6], [3, -4, 5], [4]],
    ![[7], [4], [3, -4, 5], [2, -3, 4, -5, 6], [3, -4, 5], [4], [1]],
    ![[5], [2, -5, 7], [4], [3, -4, 5], [4], [1, -3, 6], [3]],
    ![[2], [5], [7], [4], [1], [3], [6]]]

/-- Explicit `7 × 7 × 7` ASHM wherein `4` occurs `5` times in rows and columns `2` and `6`
(exceeding the ASM non-zero support bound `3` by `2`), `7` times in central row and column `4`,
and `29 = (7 - 2)^2 + 4` times across the entire `7 × 7` ASHL. -/
def exampleASHM7Central : ASHM 7 where
  val := hyperOfSignedGrid exampleGrid7Central
  isASHM' := isASHM_of_planes_and_rowSlices _
    (fun k ↦ by fin_cases k <;> decide)
    (fun i ↦ by fin_cases i <;> decide)

/-- Explicit matrix of `ashlOfASHM exampleASHM7Central`. -/
theorem ashlOfASHM_exampleASHM7Central :
    ashlOfASHM exampleASHM7Central = Matrix.of
      ![![6, 3, 1, 4, 7, 5, 2],
        ![3, 4, 4, 4, 4, 4, 5],
        ![1, 4, 4, 4, 4, 4, 7],
        ![4, 4, 4, 4, 4, 4, 4],
        ![7, 4, 4, 4, 4, 4, 1],
        ![5, 4, 4, 4, 4, 4, 3],
        ![2, 5, 7, 4, 1, 3, 6]] := by
  ext i j; rw [ashlOfASHM_apply, Matrix.of_apply]; fin_cases i <;> fin_cases j <;> decide

/-- Multiplicity verification for `exampleASHM7Central`: `4` occurs `5` times in rows/columns `1`
and `5`, `7` times in central column `3`, and `(7 - 2)^2 + 4 = 29` times overall. -/
theorem exampleASHM7Central_counts :
    ashlRowCount (ashlOfASHM exampleASHM7Central) 1 4 = 5 ∧
    ashlRowCount (ashlOfASHM exampleASHM7Central) 5 4 = 5 ∧
    ashlColCount (ashlOfASHM exampleASHM7Central) 1 4 = 5 ∧
    ashlColCount (ashlOfASHM exampleASHM7Central) 5 4 = 5 ∧
    ashlColCount (ashlOfASHM exampleASHM7Central) 3 4 = 7 ∧
    (∑ i : Fin 7, ashlRowCount (ashlOfASHM exampleASHM7Central) i 4) = (7 - 2) ^ 2 + 4 := by
  rw [ashlOfASHM_exampleASHM7Central]
  decide

private def exampleGrid7OffCentre : Fin 7 → Fin 7 → List ℤ :=
  ![![[3], [5], [4], [7], [1], [2], [6]],
    ![[1], [4], [3, -4, 5], [4], [6], [7], [2]],
    ![[7], [3], [1, -3, 6], [3], [2], [4], [5]],
    ![[5], [7], [4], [2], [3], [6], [1]],
    ![[2], [6], [3, -6, 7], [6], [5], [1], [4]],
    ![[4], [1], [2, -4, 6], [5], [4], [3], [7]],
    ![[6], [2], [4], [1], [7], [5], [3]]]

/-- Explicit `7 × 7 × 7` ASHM demonstrating that `(7 + 1)/2 = 4` can occur `7 = n` times in the
off-centre third column (`j = 2`). -/
def exampleASHM7OffCentre : ASHM 7 where
  val := hyperOfSignedGrid exampleGrid7OffCentre
  isASHM' := isASHM_of_planes_and_rowSlices _
    (fun k ↦ by fin_cases k <;> decide)
    (fun i ↦ by fin_cases i <;> decide)

/-- Explicit matrix of `ashlOfASHM exampleASHM7OffCentre`. -/
theorem ashlOfASHM_exampleASHM7OffCentre :
    ashlOfASHM exampleASHM7OffCentre = Matrix.of
      ![![3, 5, 4, 7, 1, 2, 6],
        ![1, 4, 4, 4, 6, 7, 2],
        ![7, 3, 4, 3, 2, 4, 5],
        ![5, 7, 4, 2, 3, 6, 1],
        ![2, 6, 4, 6, 5, 1, 4],
        ![4, 1, 4, 5, 4, 3, 7],
        ![6, 2, 4, 1, 7, 5, 3]] := by
  ext i j; rw [ashlOfASHM_apply, Matrix.of_apply]; fin_cases i <;> fin_cases j <;> decide

/-- Every entry in the off-centre third column (`j = 2`) of `ashlOfASHM exampleASHM7OffCentre`
equals `4`. -/
theorem exampleASHM7OffCentre_third_col_all_four (i : Fin 7) :
    ashlOfASHM exampleASHM7OffCentre i 2 = 4 := by
  rw [ashlOfASHM_exampleASHM7OffCentre]
  fin_cases i <;> decide

private def exampleGrid7SecondCol : Fin 7 → Fin 7 → List ℤ :=
  ![![[1], [3], [2], [4], [7], [5], [6]],
    ![[2], [4], [1], [3], [5], [6], [7]],
    ![[3], [1, -3, 6], [3], [2], [4], [7], [5]],
    ![[4], [3, -4, 5], [4], [7], [6], [1], [2]],
    ![[5], [2, -5, 7], [5], [6], [3], [4], [1]],
    ![[6], [4], [7], [5], [1], [2], [3]],
    ![[7], [5], [6], [1], [2], [3], [4]]]

/-- Explicit `7 × 7 × 7` ASHM realizing `4` with multiplicity `5 = 7 - 2` in the second column
(`j = 1`) using only three non-singleton vertical lines. -/
def exampleASHM7SecondCol : ASHM 7 where
  val := hyperOfSignedGrid exampleGrid7SecondCol
  isASHM' := isASHM_of_planes_and_rowSlices _
    (fun k ↦ by fin_cases k <;> decide)
    (fun i ↦ by fin_cases i <;> decide)

/-- Explicit matrix of `ashlOfASHM exampleASHM7SecondCol`. -/
theorem ashlOfASHM_exampleASHM7SecondCol :
    ashlOfASHM exampleASHM7SecondCol = Matrix.of
      ![![1, 3, 2, 4, 7, 5, 6],
        ![2, 4, 1, 3, 5, 6, 7],
        ![3, 4, 3, 2, 4, 7, 5],
        ![4, 4, 4, 7, 6, 1, 2],
        ![5, 4, 5, 6, 3, 4, 1],
        ![6, 4, 7, 5, 1, 2, 3],
        ![7, 5, 6, 1, 2, 3, 4]] := by
  ext i j; rw [ashlOfASHM_apply, Matrix.of_apply]; fin_cases i <;> fin_cases j <;> decide

/-- In `ashlOfASHM exampleASHM7SecondCol`, `4` occurs `5` times in the second column (`j = 1`). -/
theorem exampleASHM7SecondCol_count :
    ashlColCount (ashlOfASHM exampleASHM7SecondCol) 1 4 = 5 := by
  rw [ashlOfASHM_exampleASHM7SecondCol]
  decide

/-! ### 6. Impossibility in Row/Column `2` and `n - 1` & General `m_i` Bounds -/

private lemma asm_top_entry_zero_or_one {n : ℕ} (M : AlternatingSignMatrix n) {i₀ : Fin n}
    (hi₀ : i₀.1 = 0) (j : Fin n) : M i₀ j = 0 ∨ M i₀ j = 1 := by
  have hp := M.partialColSum_eq_zero_or_one i₀ j
  have hset : Finset.univ.filter (fun i' : Fin n ↦ i' ≤ i₀) = {i₀} := by
    ext i'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      Fin.le_def, Fin.ext_iff]; omega
  simpa only [hset, Finset.sum_singleton] using hp

private lemma asm_top_two_sum_zero_or_one {n : ℕ} (M : AlternatingSignMatrix n) {i₀ i₁ : Fin n}
    (hi₀ : i₀.1 = 0) (hi₁ : i₁.1 = 1) (j : Fin n) :
    M i₀ j + M i₁ j = 0 ∨ M i₀ j + M i₁ j = 1 := by
  have hp := M.partialColSum_eq_zero_or_one i₁ j
  have hset : Finset.univ.filter (fun i' : Fin n ↦ i' ≤ i₁) = {i₀, i₁} := by
    ext i'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Fin.le_def, Fin.ext_iff]
    omega
  have hne : i₀ ≠ i₁ := by intro heq; rw [heq] at hi₀; omega
  simpa only [hset, Finset.sum_pair hne] using hp

private lemma ashm_top_and_second_forced {n : ℕ} (A : ASHM n) {i₀ i₁ : Fin n}
    (hi₀ : i₀.1 = 0) (hi₁ : i₁.1 = 1) (j k₀ : Fin n)
    (htop : ashlOfASHM A i₀ j = (k₀ : ℤ) + 1)
    (hsec : ashlOfASHM A i₁ j = (k₀ : ℤ) + 1) :
    A i₀ j k₀ = 1 ∧ A i₁ j k₀ = -1 := by
  have hent := ((isASHM_def A.val).mp A.isASHM).1
  have htop_01 : ∀ p : Fin n, A i₀ j p = 0 ∨ A i₀ j p = 1 := fun p ↦ by
    simpa only [ASHM.planeASM_apply] using asm_top_entry_zero_or_one (A.planeASM p) hi₀ j
  have htop_k0 : A i₀ j k₀ = 1 :=
    (eq_one_iff_weighted_sum_of_zero_or_one htop_01 (A.vertLine_sum_eq_one i₀ j) k₀).mpr
      ((ashlOfASHM_apply A i₀ j).symm.trans htop)
  have htop_other : ∀ p : Fin n, p ≠ k₀ → A i₀ j p = 0 := by
    intro p hp
    rcases htop_01 p with h0 | h1p
    · exact h0
    · have heq := (eq_one_iff_weighted_sum_of_zero_or_one htop_01
        (A.vertLine_sum_eq_one i₀ j) p).mp h1p
      rw [← ashlOfASHM_apply, htop] at heq
      exact absurd (Fin.ext (by omega)) hp
  have hsec_k0_le : A i₁ j k₀ = -1 ∨ A i₁ j k₀ = 0 := by
    have h2 := asm_top_two_sum_zero_or_one (A.planeASM k₀) hi₀ hi₁ j
    simp only [ASHM.planeASM_apply] at h2
    rcases hent i₁ j k₀ with hm | hz | hp <;> omega
  rcases hsec_k0_le with hm | hz
  · exact ⟨htop_k0, hm⟩
  · exfalso
    have hsec_01 : ∀ p : Fin n, A i₁ j p = 0 ∨ A i₁ j p = 1 := by
      intro p
      by_cases hp : p = k₀
      · subst hp; exact Or.inl hz
      · have h0 := htop_other p hp
        have h2 := asm_top_two_sum_zero_or_one (A.planeASM p) hi₀ hi₁ j
        simp only [ASHM.planeASM_apply] at h2
        rcases hent i₁ j p with hm' | hz' | hp' <;> omega
    have hk1 : A i₁ j k₀ = 1 :=
      (eq_one_iff_weighted_sum_of_zero_or_one hsec_01 (A.vertLine_sum_eq_one i₁ j) k₀).mpr
        ((ashlOfASHM_apply A i₁ j).symm.trans hsec)
    omega

private def ASHM.reflectRowIdx {n : ℕ} (A : ASHM n) : ASHM n where
  val i j k := A i.rev j k
  isASHM' := by
    rw [isASHM_iff_planes_and_vertLines]
    refine ⟨fun k ↦ ?_, fun i j ↦ ?_⟩
    · have hp : hyperPlane (fun i j k ↦ A i.rev j k) k =
          (A.planeASM k).reflectRows.toMatrix := by
        ext i j; simp [AlternatingSignMatrix.reflectRows_def]
      rw [hp]
      exact (A.planeASM k).reflectRows.isAlternatingSign
    · have hv : hyperVertLine (fun i' j' k' ↦ A i'.rev j' k') i j = hyperVertLine A i.rev j := by
        ext k; simp
      rw [hv]
      exact ((isASHM_def A.val).mp A.isASHM).2.2.2 i.rev j

/-- If `n ≥ 5` and column `j` of `L(A)` has all `n` entries equal to `(k₀ : ℤ) + 1`, then
column `j` of plane `P_{k₀}(A)` contains `+1` at rows `0` and `n - 1`, `-1` at rows `1` and
`n - 2`, and therefore at least `5` non-zero entries. -/
theorem ashm_five_le_colNonzero_of_const_col {n : ℕ} (hn : 5 ≤ n) (A : ASHM n) (j k₀ : Fin n)
    (hcol : ∀ i : Fin n, ashlOfASHM A i j = (k₀ : ℤ) + 1) :
    5 ≤ asmColNonzeroCount (A.planeASM k₀) j := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  let i₂ : Fin n := ⟨n - 2, by omega⟩
  let i₃ : Fin n := ⟨n - 1, by omega⟩
  obtain ⟨h0, h1⟩ := ashm_top_and_second_forced A (i₀ := i₀) (i₁ := i₁) rfl rfl j k₀
    (hcol i₀) (hcol i₁)
  have href_col : ∀ i : Fin n, ashlOfASHM A.reflectRowIdx i j = (k₀ : ℤ) + 1 := by
    intro i
    have : ashlOfASHM A.reflectRowIdx i j = ashlOfASHM A i.rev j := by
      simp [ashlOfASHM_apply, ASHM.reflectRowIdx]
    rw [this]; exact hcol i.rev
  obtain ⟨h3', h2'⟩ := ashm_top_and_second_forced A.reflectRowIdx (i₀ := i₀) (i₁ := i₁) rfl rfl
    j k₀ (href_col i₀) (href_col i₁)
  have hrev0 : i₀.rev = i₃ := Fin.ext (by simp [i₀, i₃, Fin.val_rev])
  have hrev1 : i₁.rev = i₂ := Fin.ext (by simp [i₁, i₂, Fin.val_rev])
  have h3 : A i₃ j k₀ = 1 := by
    change A i₀.rev j k₀ = 1 at h3'
    rwa [hrev0] at h3'
  have h2 : A i₂ j k₀ = -1 := by
    change A i₁.rev j k₀ = -1 at h2'
    rwa [hrev1] at h2'
  let B := A.planeASM k₀
  let F : Finset (Fin n) := {i₀, i₁, i₂, i₃}
  have h01_ne : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  have h02_ne : i₀ ≠ i₂ := by simp [i₀, i₂, Fin.ext_iff]; omega
  have h03_ne : i₀ ≠ i₃ := by simp [i₀, i₃, Fin.ext_iff]; omega
  have h12_ne : i₁ ≠ i₂ := by simp [i₁, i₂, Fin.ext_iff]; omega
  have h13_ne : i₁ ≠ i₃ := by simp [i₁, i₃, Fin.ext_iff]; omega
  have h23_ne : i₂ ≠ i₃ := by simp [i₂, i₃, Fin.ext_iff]; omega
  have hni0 : i₀ ∉ ({i₁, i₂, i₃} : Finset (Fin n)) := by simp [h01_ne, h02_ne, h03_ne]
  have hni1 : i₁ ∉ ({i₂, i₃} : Finset (Fin n)) := by simp [h12_ne, h13_ne]
  have hni2 : i₂ ∉ ({i₃} : Finset (Fin n)) := by simp [h23_ne]
  have hcardF : F.card = 4 := by
    rw [Finset.card_insert_of_notMem hni0, Finset.card_insert_of_notMem hni1,
      Finset.card_insert_of_notMem hni2, Finset.card_singleton]
  have hsumF : ∑ i ∈ F, B i j = 0 := by
    rw [Finset.sum_insert hni0, Finset.sum_insert hni1, Finset.sum_insert hni2,
      Finset.sum_singleton]
    simp only [B, ASHM.planeASM_apply, h0, h1, h2, h3]
    omega
  have hex_mid : ∃ m : Fin n, m ∉ F ∧ B m j ≠ 0 := by
    by_contra! hall
    have htot := Finset.sum_add_sum_compl F (fun i : Fin n ↦ B i j)
    have hcompl0 : ∑ i ∈ Fᶜ, B i j = 0 :=
      Finset.sum_eq_zero fun m hm ↦ hall m (Finset.mem_compl.mp hm)
    have hcol1 := B.colSum_eq_one j
    omega
  rcases hex_mid with ⟨m, hmF, hm0⟩
  have hsub : insert m F ⊆ Finset.univ.filter (fun i : Fin n ↦ B i j ≠ 0) := by
    intro x hx
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ x, ?_⟩
    rcases Finset.mem_insert.mp hx with rfl | hxF
    · exact hm0
    · simp only [F, Finset.mem_insert, Finset.mem_singleton] at hxF
      rcases hxF with rfl | rfl | rfl | rfl
      · simp [B, h0]
      · simp [B, h1]
      · simp [B, h2]
      · simp [B, h3]
  have hcard5 : (insert m F).card = 5 := by
    rw [Finset.card_insert_of_notMem hmF, hcardF]
  rw [asmColNonzeroCount_def, ← hcard5]
  exact Finset.card_le_card hsub

/-- In any `n × n` ASHL of order `n ≥ 5`, no integer `x` (in particular `(n + 1)/2` for odd
`n ≥ 5`) can occur `n` times in the second column (`j = 1`). -/
theorem not_forall_ashl_col_second_eq {n : ℕ} (hn : 5 ≤ n) {L : Matrix (Fin n) (Fin n) ℤ}
    (hL : IsASHL L) (x : ℤ) :
    ¬ ∀ i : Fin n, L i ⟨1, by omega⟩ = x := by
  intro hall
  rcases (isASHL_iff L).mp hL with ⟨A, rfl⟩
  obtain ⟨h1, h2⟩ := one_le_and_le_ashlOfASHM A ⟨0, by omega⟩ ⟨1, by omega⟩
  rw [hall ⟨0, by omega⟩] at h1 h2
  let k₀ : Fin n := ⟨(x - 1).toNat, by omega⟩
  have hx : x = (k₀ : ℤ) + 1 := by simp [k₀]; omega
  have h5 := ashm_five_le_colNonzero_of_const_col hn A ⟨1, by omega⟩ k₀
    (fun i ↦ (hall i).trans hx)
  have h3 := asmColNonzeroCount_second_le_three (A.planeASM k₀) (by omega)
  omega

/-- In any `n × n` ASHL of order `n ≥ 5`, no integer `x` can occur `n` times in the second-last
column (`j = n - 2`). -/
theorem not_forall_ashl_col_secondLast_eq {n : ℕ} (hn : 5 ≤ n) {L : Matrix (Fin n) (Fin n) ℤ}
    (hL : IsASHL L) (x : ℤ) :
    ¬ ∀ i : Fin n, L i ⟨n - 2, by omega⟩ = x := by
  intro hall
  rcases (isASHL_iff L).mp hL with ⟨A, rfl⟩
  obtain ⟨h1, h2⟩ := one_le_and_le_ashlOfASHM A ⟨0, by omega⟩ ⟨n - 2, by omega⟩
  rw [hall ⟨0, by omega⟩] at h1 h2
  let k₀ : Fin n := ⟨(x - 1).toNat, by omega⟩
  have hx : x = (k₀ : ℤ) + 1 := by simp [k₀]; omega
  have h5 := ashm_five_le_colNonzero_of_const_col hn A ⟨n - 2, by omega⟩ k₀
    (fun i ↦ (hall i).trans hx)
  have h3 := asmColNonzeroCount_secondLast_le_three (A.planeASM k₀) (by omega)
  omega

/-- In any `n × n` ASHL of order `n ≥ 5`, no integer `x` can occur `n` times in the second row
(`i = 1`). -/
theorem not_forall_ashl_row_second_eq {n : ℕ} (hn : 5 ≤ n) {L : Matrix (Fin n) (Fin n) ℤ}
    (hL : IsASHL L) (x : ℤ) :
    ¬ ∀ j : Fin n, L ⟨1, by omega⟩ j = x :=
  not_forall_ashl_col_second_eq hn hL.transpose x

/-- In any `n × n` ASHL of order `n ≥ 5`, no integer `x` can occur `n` times in the second-last
row (`i = n - 2`). -/
theorem not_forall_ashl_row_secondLast_eq {n : ℕ} (hn : 5 ≤ n) {L : Matrix (Fin n) (Fin n) ℤ}
    (hL : IsASHL L) (x : ℤ) :
    ¬ ∀ j : Fin n, L ⟨n - 2, by omega⟩ j = x :=
  not_forall_ashl_col_secondLast_eq hn hL.transpose x

/-- For every `n ≥ 2` with `n ≠ 3`, every integer `x` occurs at most `n - 1` times in the second
column (`j = 1`) and second-last column (`j = n - 2`) of any `n × n` ASHL. -/
theorem ashlColCount_second_le_sub_one {n : ℕ} (hn : 2 ≤ n) (hne3 : n ≠ 3)
    {L : Matrix (Fin n) (Fin n) ℤ} (hL : IsASHL L) (x : ℤ) :
    ashlColCount L ⟨1, by omega⟩ x ≤ n - 1 ∧
      ashlColCount L ⟨n - 2, by omega⟩ x ≤ n - 1 := by
  by_cases hn5 : 5 ≤ n
  · constructor
    · by_contra hgt
      have hcard : (Finset.univ.filter fun i : Fin n ↦ L i ⟨1, by omega⟩ = x).card = n := by
        have hle : (Finset.univ.filter fun i : Fin n ↦ L i ⟨1, by omega⟩ = x).card ≤ n := by
          simpa using Finset.card_le_univ
            (Finset.univ.filter fun i : Fin n ↦ L i ⟨1, by omega⟩ = x)
        rw [ashlColCount_def] at hgt; omega
      have hall : ∀ i : Fin n, L i ⟨1, by omega⟩ = x := by
        have heq := Finset.eq_univ_of_card _ (hcard.trans (Fintype.card_fin n).symm)
        intro i
        have hi : i ∈ Finset.univ.filter (fun i' : Fin n ↦ L i' ⟨1, by omega⟩ = x) := by
          rw [heq]; exact Finset.mem_univ i
        exact (Finset.mem_filter.mp hi).2
      exact not_forall_ashl_col_second_eq hn5 hL x hall
    · by_contra hgt
      have hcard : (Finset.univ.filter fun i : Fin n ↦ L i ⟨n - 2, by omega⟩ = x).card = n := by
        have hle : (Finset.univ.filter fun i : Fin n ↦ L i ⟨n - 2, by omega⟩ = x).card ≤ n := by
          simpa using Finset.card_le_univ
            (Finset.univ.filter fun i : Fin n ↦ L i ⟨n - 2, by omega⟩ = x)
        rw [ashlColCount_def] at hgt; omega
      have hall : ∀ i : Fin n, L i ⟨n - 2, by omega⟩ = x := by
        have heq := Finset.eq_univ_of_card _ (hcard.trans (Fintype.card_fin n).symm)
        intro i
        have hi : i ∈ Finset.univ.filter (fun i' : Fin n ↦ L i' ⟨n - 2, by omega⟩ = x) := by
          rw [heq]; exact Finset.mem_univ i
        exact (Finset.mem_filter.mp hi).2
      exact not_forall_ashl_col_secondLast_eq hn5 hL x hall
  · have hn24 : n = 2 ∨ n = 4 := by omega
    rcases hn24 with rfl | rfl
    · exact ⟨even_ashl_colCount_le_sub_one hL ⟨1, rfl⟩ _ x,
        even_ashl_colCount_le_sub_one hL ⟨1, rfl⟩ _ x⟩
    · exact ⟨even_ashl_colCount_le_sub_one hL ⟨2, by decide⟩ _ x,
        even_ashl_colCount_le_sub_one hL ⟨2, by decide⟩ _ x⟩

/-- For every `n ≥ 2` with `n ≠ 3`, every integer `x` occurs at most `n - 1` times in the second
row (`i = 1`) and second-last row (`i = n - 2`) of any `n × n` ASHL. -/
theorem ashlRowCount_second_le_sub_one {n : ℕ} (hn : 2 ≤ n) (hne3 : n ≠ 3)
    {L : Matrix (Fin n) (Fin n) ℤ} (hL : IsASHL L) (x : ℤ) :
    ashlRowCount L ⟨1, by omega⟩ x ≤ n - 1 ∧
      ashlRowCount L ⟨n - 2, by omega⟩ x ≤ n - 1 :=
  ashlColCount_second_le_sub_one hn hne3 hL.transpose x

/-- Boundary witness at `n = 3`: in `ashlOfASHM exampleASHM3`, the second column (`j = 1`)
coincides with the central column, so `(3 + 1)/2 = 2` occurs `3 = n > n - 1` times. -/
theorem exampleASHM3_col_one_count :
    ashlColCount (ashlOfASHM exampleASHM3) 1 2 = 3 := by
  rw [ashlOfASHM_exampleASHM3]; decide

private def exampleGrid4EvenSharp : Fin 4 → Fin 4 → List ℤ :=
  ![![[4], [2], [1], [3]],
    ![[2], [1, -2, 3], [2], [4]],
    ![[3], [2], [4], [1]],
    ![[1], [4], [3], [2]]]

/-- Explicit `4 × 4 × 4` ASHM witnessing that for even `n = 4`, `⌊(4 + 1)/2⌋ = 2` achieves the
sharp upper bound `n - 1 = 3` (and never `n = 4`) in a row and column of a `4 × 4` ASHL. -/
def exampleASHM4EvenSharp : ASHM 4 where
  val := hyperOfSignedGrid exampleGrid4EvenSharp
  isASHM' := isASHM_of_planes_and_rowSlices _
    (fun k ↦ by fin_cases k <;> decide)
    (fun i ↦ by fin_cases i <;> decide)

/-- Explicit matrix of `ashlOfASHM exampleASHM4EvenSharp`. -/
theorem ashlOfASHM_exampleASHM4EvenSharp :
    ashlOfASHM exampleASHM4EvenSharp = Matrix.of
      ![![4, 2, 1, 3],
        ![2, 2, 2, 4],
        ![3, 2, 4, 1],
        ![1, 4, 3, 2]] := by
  ext i j; rw [ashlOfASHM_apply, Matrix.of_apply]; fin_cases i <;> fin_cases j <;> decide

/-- For `n = 4`, `2` occurs `3` times in row `1` and column `1` of
`ashlOfASHM exampleASHM4EvenSharp`, and at most `3` times in every row and column of every
`4 × 4` ASHL. -/
theorem exampleASHM4EvenSharp_counts :
    ashlRowCount (ashlOfASHM exampleASHM4EvenSharp) 1 2 = 3 ∧
    ashlColCount (ashlOfASHM exampleASHM4EvenSharp) 1 2 = 3 ∧
    ∀ L : Matrix (Fin 4) (Fin 4) ℤ, IsASHL L →
      (∀ i : Fin 4, ashlRowCount L i 2 ≤ 3) ∧ (∀ j : Fin 4, ashlColCount L j 2 ≤ 3) := by
  refine ⟨by rw [ashlOfASHM_exampleASHM4EvenSharp]; decide,
    by rw [ashlOfASHM_exampleASHM4EvenSharp]; decide, fun L hL ↦ ?_⟩
  exact ⟨fun i ↦ even_ashl_rowCount_le_sub_one hL ⟨2, by decide⟩ i 2,
    fun j ↦ even_ashl_colCount_le_sub_one hL ⟨2, by decide⟩ j 2⟩

end Papers.arxiv_2212_11676
