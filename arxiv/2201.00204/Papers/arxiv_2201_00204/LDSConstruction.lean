module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Goldwyn Millar, Michel Kulhandjian,
   Ayse Alaca, Saban Alaca, Claude D'Amours, Halim Yanikomeroglu, "Low-Density Spreading
   Design Based on an Algebraic Scheme for NOMA Systems", arXiv:2201.00204 (v1),
   https://arxiv.org/abs/2201.00204. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md. -/

public import Papers.arxiv_2201_00204.Quadrics
public import Papers.arxiv_2201_00204.SystemModel

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Algebraic Low-Density Spreading Code Construction ($7 \times 8$, $7 \times 9$, and $13 \times 15$)

This module formalizes Section V.A ("Proposed LDS code design: LDS Construction", Table I and lines
767–843) and the non-unique decodability property noted in Section VI (line 890) of Millar,
Kulhandjian, A. Alaca, S. Alaca, D'Amours, and Yanikomeroglu, *Low-Density Spreading Design Based
on an Algebraic Scheme for NOMA Systems* (`arXiv:2201.00204v1`):

1. **Downward Cyclic Shift $\mathbf{g}_Q^{\prime}$ and Circulant Line-Intersection Invariance**
   (Section V.A, Table I and lines 780–802, 810–818):
   - `downwardCyclicShift` and `shiftedQuadricSet`: the downward cyclic shift by `d : ZMod n` on
     vectors `ZMod n → R` and point subsets `Finset (ZMod n)`, connected via
     `quadricIncidenceVec_shiftedQuadricSet`.
   - `sum_mul_downwardCyclicShift_quadricIncidenceVec_of_isCirculantMatrix`,
     `sum_mul_downwardCyclicShift_quadricIncidenceVec_mem_zero_one_two`, and
     `isProjectiveOval_shiftedQuadricSet`: formal proof of the circulant invariance property on
     line 802 ("It follows from the circulant structure of the incidence matrix $\mathbf{I}_L$ that
     the dot product of $\mathbf{g}_Q^{\prime}$ with the columns of the $\mathbf{I}_L$ also equal
     either $0$, $1$, or $2$").

2. **Concrete $q = 2$ Stage-1 ($7 \times 8$) and Stage-2 ($7 \times 9$) LDS Code Matrices**
   (Section V.A, lines 803–825):
   - `lds7x8SignedRows` and `lds7x8SignedMatrix`: the Stage-1 $7 \times 8$ signed integer matrix
     obtained by adjoining $\mathbf{g}_Q$ to $\mathbf{I}_7$ and negating one entry per 2-secant
     column (lines 803–809).
   - `fanoShiftedQuadricVec`: the downward cyclic shift $\mathbf{g}_Q^{\prime} =
     [1, 0, 0, 0, 1, 0, 1]^T$ (line 810) satisfying $\mathbf{g}_Q \cdot \mathbf{g}_Q^{\prime} = 1$
     (`fanoQuadricVec_dot_fanoShiftedQuadricVec`, line 818).
   - `lds7x9SignedRows`, `lds7x9SignedMatrix`, and `lds7x9Matrix`: the Stage-2 $7 \times 9$ signed
     integer matrix and $(1/\sqrt{3})$-normalized real LDS spreading matrix (lines 819–825), with
     full verification of column norms, column supports, sparsity $3/7$, and optimal maximum
     cross-correlation $c_{\max} = 1/3$.

3. **Concrete $q = 3$ Stage-2 ($13 \times 15$) LDS Code Matrix** (Section V.A, lines 827–842):
   - `i13ShiftedQuadricVec`: the downward cyclic shift $\mathbf{g}_Q^{\prime} =
     [0, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1]^T$ satisfying
     $\mathbf{g}_Q \cdot \mathbf{g}_Q^{\prime} = 1$.
   - `lds13x15SignedRows`, `lds13x15SignedMatrix`, and `lds13x15Matrix`: the Stage-2 $13 \times 15$
     signed integer matrix and $(1/2)$-normalized real LDS spreading matrix (lines 829–842), with
     full verification of column norms, column supports, sparsity $4/13$, and optimal maximum
     cross-correlation $c_{\max} = 1/4$.

4. **Non-Unique Decodability under BPSK and 4QAM Signaling** (Section VI, line 890):
   - `lds7x9CollisionVecA`, `lds7x9CollisionVecB`, `not_isUniquelyDecodable_lds7x9Matrix_bpsk`, and
     `not_isUniquelyDecodable_lds7x9Matrix_fourQAM`: explicit symbol collision witnesses proving
     that the proposed $7 \times 9$ LDS code matrix is not uniquely decodable over BPSK or 4QAM.

## Main declarations

- `Papers.arxiv_2201_00204.downwardCyclicShift`
- `Papers.arxiv_2201_00204.shiftedQuadricSet`
- `Papers.arxiv_2201_00204.sum_mul_downwardCyclicShift_quadricIncidenceVec_of_isCirculantMatrix`
- `Papers.arxiv_2201_00204.sum_mul_downwardCyclicShift_quadricIncidenceVec_mem_zero_one_two`
- `Papers.arxiv_2201_00204.isProjectiveOval_shiftedQuadricSet`
- `Papers.arxiv_2201_00204.lds7x8SignedMatrix`
- `Papers.arxiv_2201_00204.fanoShiftedQuadricVec`
- `Papers.arxiv_2201_00204.lds7x9SignedMatrix`, `Papers.arxiv_2201_00204.lds7x9Matrix`
- `Papers.arxiv_2201_00204.maxCrossCorr_lds7x9Matrix`
- `Papers.arxiv_2201_00204.i13ShiftedQuadricVec`
- `Papers.arxiv_2201_00204.lds13x15SignedMatrix`, `Papers.arxiv_2201_00204.lds13x15Matrix`
- `Papers.arxiv_2201_00204.maxCrossCorr_lds13x15Matrix`
- `Papers.arxiv_2201_00204.not_isUniquelyDecodable_lds7x9Matrix_bpsk`
- `Papers.arxiv_2201_00204.not_isUniquelyDecodable_lds7x9Matrix_fourQAM`

## Source correspondence

- `LDS_Algebraic_Letters.tex`:
  - Section V.A, Table I and lines 771–802: `downwardCyclicShift`, `shiftedQuadricSet`,
    `quadricIncidenceVec_shiftedQuadricSet`,
    `sum_mul_downwardCyclicShift_quadricIncidenceVec_of_isCirculantMatrix`,
    `sum_mul_downwardCyclicShift_quadricIncidenceVec_mem_zero_one_two`,
    `isProjectiveOval_shiftedQuadricSet`.
  - Section V.A, lines 803–825 ($7 \times 8$ and $7 \times 9$ constructions):
    `lds7x8SignedRows`, `lds7x8SignedMatrix`, `lds7x8SignedMatrix_eq_table`,
    `lds7x8SignedMatrix_dot_le_one`, `fanoShiftedQuadricVec`, `fanoShiftedQuadricVec_table`,
    `fanoQuadricVec_dot_fanoShiftedQuadricVec`, `lds7x9SignedRows`, `lds7x9SignedMatrix`,
    `lds7x9SignedMatrix_eq_table`, `lds7x9SignedMatrix_dot_le_one`, `lds7x9Matrix`,
    `isScaledTernaryMatrix_lds7x9Matrix`, `isColumnNormalized_lds7x9Matrix`,
    `maxCrossCorr_lds7x9Matrix`, `colSparsity_lds7x9Matrix`.
  - Section V.A, lines 827–842 ($13 \times 15$ construction):
    `i13ShiftedQuadricVec`, `i13ShiftedQuadricVec_table`,
    `i13QuadricVec_dot_i13ShiftedQuadricVec`, `lds13x15SignedRows`, `lds13x15SignedMatrix`,
    `lds13x15SignedMatrix_eq_table`, `lds13x15SignedMatrix_dot_le_one`, `lds13x15Matrix`,
    `lds13x15Matrix_eq_half_smul`, `isScaledTernaryMatrix_lds13x15Matrix`,
    `isColumnNormalized_lds13x15Matrix`, `maxCrossCorr_lds13x15Matrix`,
    `colSparsity_lds13x15Matrix`.
  - Section VI, line 890 (non-unique decodability under QAM signaling):
    `lds7x9CollisionVecA`, `lds7x9CollisionVecB`, `lds7x9SignedMatrix_mulVec_collision`,
    `not_isUniquelyDecodable_lds7x9Matrix_bpsk`, `not_isUniquelyDecodable_lds7x9Matrix_fourQAM`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2201_00204

open scoped BigOperators Matrix Finset
open Finset

/-! ### Section V.A: Downward Cyclic Shift $\mathbf{g}_Q^{\prime}$ and Circulant Invariance -/

/-- The downward cyclic shift by `d : ZMod n` on a vector `v : ZMod n → R`, mapping index `i` to
`v (i - d)` (Section V.A, Table I and lines 802, 810). -/
def downwardCyclicShift {n : ℕ} (d : ZMod n) {R : Type*} (v : ZMod n → R) (i : ZMod n) : R :=
  v (i - d)

/-- Definitional unfolding of `downwardCyclicShift`. -/
theorem downwardCyclicShift_def {n : ℕ} (d : ZMod n) {R : Type*} (v : ZMod n → R) (i : ZMod n) :
    downwardCyclicShift d v i = v (i - d) := rfl

/-- Evaluation of `downwardCyclicShift d v i`. -/
@[simp, grind =]
theorem downwardCyclicShift_apply {n : ℕ} (d : ZMod n) {R : Type*} (v : ZMod n → R) (i : ZMod n) :
    downwardCyclicShift d v i = v (i - d) := rfl

/-- Downward cyclic shift by `0` is the identity. -/
@[simp, grind =]
theorem downwardCyclicShift_zero {n : ℕ} {R : Type*} (v : ZMod n → R) :
    downwardCyclicShift (0 : ZMod n) v = v := by
  ext i; simp

/-- Composition of downward cyclic shifts adds the shift offsets. -/
theorem downwardCyclicShift_add {n : ℕ} (d₁ d₂ : ZMod n) {R : Type*} (v : ZMod n → R) :
    downwardCyclicShift d₁ (downwardCyclicShift d₂ v) = downwardCyclicShift (d₁ + d₂) v := by
  ext i; simp [sub_sub]

/-- Summing a downward cyclic shift over `ZMod n` preserves the total sum. -/
theorem sum_downwardCyclicShift {n : ℕ} [NeZero n] (d : ZMod n) {R : Type*} [AddCommMonoid R]
    (v : ZMod n → R) :
    (∑ i : ZMod n, downwardCyclicShift d v i) = ∑ i : ZMod n, v i :=
  Fintype.sum_equiv (Equiv.subRight d) _ _ (fun _ ↦ rfl)

/-- The cyclically shifted point subset $Q + d = \{i + d \mid i \in Q\} \subseteq \mathrm{ZMod}\ n$
whose incidence vector is the downward cyclic shift of $\mathbf{g}_Q$ by `d`
(Section V.A, line 802). -/
def shiftedQuadricSet {n : ℕ} (d : ZMod n) (Q : Finset (ZMod n)) : Finset (ZMod n) :=
  Q.image (fun i ↦ i + d)

/-- Definitional unfolding of `shiftedQuadricSet`. -/
theorem shiftedQuadricSet_def {n : ℕ} (d : ZMod n) (Q : Finset (ZMod n)) :
    shiftedQuadricSet d Q = Q.image (fun i ↦ i + d) := rfl

/-- Membership characterization for `shiftedQuadricSet d Q`: `i ∈ shiftedQuadricSet d Q` if and
only if `i - d ∈ Q`. -/
@[simp, grind =]
theorem mem_shiftedQuadricSet_iff {n : ℕ} (d : ZMod n) (Q : Finset (ZMod n)) (i : ZMod n) :
    i ∈ shiftedQuadricSet d Q ↔ i - d ∈ Q := by
  rw [shiftedQuadricSet, mem_image]
  exact ⟨by rintro ⟨a, ha, rfl⟩; simpa using ha, fun h ↦ ⟨i - d, h, sub_add_cancel i d⟩⟩

/-- Shifting a point subset `Q` by `d : ZMod n` preserves its cardinality. -/
@[simp, grind =]
theorem card_shiftedQuadricSet {n : ℕ} (d : ZMod n) (Q : Finset (ZMod n)) :
    #(shiftedQuadricSet d Q) = #Q :=
  card_image_of_injective Q (add_left_injective d)

/-- The `{0, 1}`-incidence vector of `shiftedQuadricSet d Q` equals the downward cyclic shift by `d`
of `quadricIncidenceVec Q`. -/
theorem quadricIncidenceVec_shiftedQuadricSet {n : ℕ} (d : ZMod n) (Q : Finset (ZMod n)) :
    quadricIncidenceVec (shiftedQuadricSet d Q) =
      downwardCyclicShift d (quadricIncidenceVec Q) := by
  ext i
  simp [quadricIncidenceVec_apply, downwardCyclicShift_apply]

/-- Componentwise form of `quadricIncidenceVec_shiftedQuadricSet`. -/
@[grind =]
theorem quadricIncidenceVec_shiftedQuadricSet_apply {n : ℕ} (d : ZMod n) (Q : Finset (ZMod n))
    (i : ZMod n) :
    quadricIncidenceVec (shiftedQuadricSet d Q) i =
      downwardCyclicShift d (quadricIncidenceVec Q) i :=
  congrFun (quadricIncidenceVec_shiftedQuadricSet d Q) i

/-- For a circulant incidence matrix `B`, the intersection size of line `j` with
`shiftedQuadricSet d Q` equals the intersection size of line `j - d` with `Q`. -/
theorem lineQuadricInterSize_shiftedQuadricSet_of_isCirculantMatrix {n : ℕ}
    {B : Matrix (ZMod n) (ZMod n) ℕ} (hB : IsCirculantMatrix B)
    (Q : Finset (ZMod n)) (d j : ZMod n) :
    lineQuadricInterSize B (shiftedQuadricSet d Q) j = lineQuadricInterSize B Q (j - d) := by
  rw [lineQuadricInterSize_def, shiftedQuadricSet_def,
    sum_image (fun x _ y _ hxy ↦ add_left_injective d hxy)]
  refine sum_congr rfl (fun i _ ↦ ?_)
  have hj : j = (j - d) + d := (sub_add_cancel j d).symm
  conv_lhs => rw [hj]
  exact hB.apply_add i (j - d) d

/-- **Circulant Dot-Product Identity for $\mathbf{g}_Q^{\prime}$** (Section V.A, line 802): for any
circulant matrix `B`, the dot product of column `j` of `B` with the downward cyclic shift
`downwardCyclicShift d (quadricIncidenceVec Q)` equals `lineQuadricInterSize B Q (j - d)`. -/
theorem sum_mul_downwardCyclicShift_quadricIncidenceVec_of_isCirculantMatrix {n : ℕ} [NeZero n]
    {B : Matrix (ZMod n) (ZMod n) ℕ} (hB : IsCirculantMatrix B)
    (Q : Finset (ZMod n)) (d j : ZMod n) :
    (∑ i : ZMod n, B i j * downwardCyclicShift d (quadricIncidenceVec Q) i) =
      lineQuadricInterSize B Q (j - d) := by
  rw [← quadricIncidenceVec_shiftedQuadricSet,
    ← lineQuadricInterSize_eq_sum_mul_quadricIncidenceVec,
    lineQuadricInterSize_shiftedQuadricSet_of_isCirculantMatrix hB]

/-- **Circulant Line-Intersection Property of $\mathbf{g}_Q^{\prime}$** (Section V.A, line 802):
"It follows from the circulant structure of the incidence matrix $\mathbf{I}_L$ that the dot product
of $\mathbf{g}_Q^{\prime}$ with the columns of the $\mathbf{I}_L$ also equal either $0$, $1$, or
$2$." -/
theorem sum_mul_downwardCyclicShift_quadricIncidenceVec_mem_zero_one_two {n q : ℕ} [NeZero n]
    {B : Matrix (ZMod n) (ZMod n) ℕ} {Q : Finset (ZMod n)}
    (hB : IsCirculantMatrix B) (hQ : IsProjectiveOval q B Q) (d j : ZMod n) :
    (∑ i : ZMod n, B i j * downwardCyclicShift d (quadricIncidenceVec Q) i) ∈
      ({0, 1, 2} : Finset ℕ) := by
  rw [sum_mul_downwardCyclicShift_quadricIncidenceVec_of_isCirculantMatrix hB]
  exact lineQuadricInterSize_mem_zero_one_two hQ (j - d)

/-- Shifting a projective oval `Q` by any `d : ZMod n` under a circulant projective plane incidence
matrix `B` yields another projective oval of the same order `q`. -/
theorem isProjectiveOval_shiftedQuadricSet {n q : ℕ} [NeZero n]
    {B : Matrix (ZMod n) (ZMod n) ℕ} {Q : Finset (ZMod n)}
    (hB : IsCirculantMatrix B) (hQ : IsProjectiveOval q B Q) (d : ZMod n) :
    IsProjectiveOval q B (shiftedQuadricSet d Q) := by
  refine ⟨hQ.1, ?_, ?_⟩
  · rw [card_shiftedQuadricSet, hQ.2.1]
  · intro j
    rw [← lineQuadricInterSize_def,
      lineQuadricInterSize_shiftedQuadricSet_of_isCirculantMatrix hB]
    exact hQ.2.2 (j - d)

/-- Shifting `Q` by `d : ZMod n` under a circulant incidence matrix `B` preserves all line
intersection multiplicities `lineQuadricMultiplicity`. -/
theorem lineQuadricMultiplicity_shiftedQuadricSet_of_isCirculantMatrix {n : ℕ} [NeZero n]
    {B : Matrix (ZMod n) (ZMod n) ℕ} (hB : IsCirculantMatrix B)
    (Q : Finset (ZMod n)) (d : ZMod n) (m : ℕ) :
    lineQuadricMultiplicity B (shiftedQuadricSet d Q) m = lineQuadricMultiplicity B Q m := by
  simp only [lineQuadricMultiplicity_def,
    lineQuadricInterSize_shiftedQuadricSet_of_isCirculantMatrix hB]
  refine Finset.card_bij (fun j _ ↦ j - d) ?_ ?_ ?_
  · intro j hj
    rw [mem_filter] at hj ⊢
    exact ⟨mem_univ _, hj.2⟩
  · intro j₁ _ j₂ _ h
    exact sub_left_inj.mp h
  · intro j hj
    rw [mem_filter] at hj
    refine ⟨j + d, mem_filter.mpr ⟨mem_univ _, by simpa using hj.2⟩, add_sub_cancel_right j d⟩

/-! ### Section V.A: Concrete $q = 2$ Stage-1 ($7 \times 8$) and Stage-2 ($7 \times 9$) Matrices -/

/-- Row lookup table for the Stage-1 $7 \times 8$ signed integer spreading matrix obtained by
adjoining $\mathbf{g}_Q$ to the Fano plane incidence matrix $\mathbf{I}_7$ and negating one entry
in each 2-secant column (Section V.A, lines 803–809). -/
def lds7x8SignedRows : Fin 7 → Fin 8 → ℤ
  | 0 => ![0, 0, 0, 1, 0, 1, 1, 0]
  | 1 => ![1, 0, 0, 0, 1, 0, 1, 0]
  | 2 => ![1, 1, 0, 0, 0, 1, 0, 0]
  | 3 => ![0, -1, -1, 0, 0, 0, 1, 1]
  | 4 => ![1, 0, 1, 1, 0, 0, 0, 0]
  | 5 => ![0, 1, 0, 1, -1, 0, 0, 1]
  | 6 => ![0, 0, 1, 0, 1, 1, 0, 1]

/-- Definitional unfolding of `lds7x8SignedRows`. -/
theorem lds7x8SignedRows_def (i : Fin 7) (k : Fin 8) :
    lds7x8SignedRows i k =
      (match i with
      | 0 => ![0, 0, 0, 1, 0, 1, 1, 0]
      | 1 => ![1, 0, 0, 0, 1, 0, 1, 0]
      | 2 => ![1, 1, 0, 0, 0, 1, 0, 0]
      | 3 => ![0, -1, -1, 0, 0, 0, 1, 1]
      | 4 => ![1, 0, 1, 1, 0, 0, 0, 0]
      | 5 => ![0, 1, 0, 1, -1, 0, 0, 1]
      | 6 => ![0, 0, 1, 0, 1, 1, 0, 1]) k := rfl

/-- The Stage-1 $7 \times 8$ signed integer matrix $[\tilde{\mathbf{I}}_7 \: \mathbf{g}_Q]$ on lines
803–809. -/
def lds7x8SignedMatrix : Matrix (ZMod 7) (Fin 8) ℤ :=
  Matrix.of (fun (i : ZMod 7) (k : Fin 8) ↦ lds7x8SignedRows ⟨i.val, i.val_lt⟩ k)

/-- Definitional unfolding of `lds7x8SignedMatrix`. -/
theorem lds7x8SignedMatrix_def :
    lds7x8SignedMatrix =
      Matrix.of (fun (i : ZMod 7) (k : Fin 8) ↦ lds7x8SignedRows ⟨i.val, i.val_lt⟩ k) := rfl

/-- Entry evaluation of `lds7x8SignedMatrix`. -/
@[simp, grind =]
theorem lds7x8SignedMatrix_apply (i : ZMod 7) (k : Fin 8) :
    lds7x8SignedMatrix i k = lds7x8SignedRows ⟨i.val, i.val_lt⟩ k := rfl

/-- Entry-by-entry verification of `lds7x8SignedMatrix` against the displayed $7 \times 8$ matrix on
lines 803–809. -/
theorem lds7x8SignedMatrix_eq_table :
    List.ofFn (fun i : Fin 7 ↦
      List.ofFn (fun k : Fin 8 ↦ lds7x8SignedMatrix (i.val : ZMod 7) k)) =
      [[0, 0, 0, 1, 0, 1, 1, 0],
       [1, 0, 0, 0, 1, 0, 1, 0],
       [1, 1, 0, 0, 0, 1, 0, 0],
       [0, -1, -1, 0, 0, 0, 1, 1],
       [1, 0, 1, 1, 0, 0, 0, 0],
       [0, 1, 0, 1, -1, 0, 0, 1],
       [0, 0, 1, 0, 1, 1, 0, 1]] := by decide

/-- Column `7` (the 8th column) of `lds7x8SignedMatrix` is the quadric incidence vector
$\mathbf{g}_Q$ of `fanoQuadricSet`. -/
theorem lds7x8SignedMatrix_col_seven (i : ZMod 7) :
    lds7x8SignedMatrix i 7 = (quadricIncidenceVec fanoQuadricSet i : ℤ) := by
  revert i; decide

/-- Taking entrywise absolute values of the first $7$ columns of `lds7x8SignedMatrix` recovers the
Fano plane incidence matrix `fanoIncidenceMatrix`. -/
theorem lds7x8SignedMatrix_abs_eq_fanoIncidenceMatrix (i : ZMod 7) (j : Fin 7) :
    |lds7x8SignedMatrix i j.castSucc| = (fanoIncidenceMatrix i (j.val : ZMod 7) : ℤ) := by
  revert i j; decide

/-- Every entry of `lds7x8SignedMatrix` lies in `{-1, 0, 1}`. -/
theorem lds7x8SignedMatrix_entries_mem (i : ZMod 7) (k : Fin 8) :
    lds7x8SignedMatrix i k ∈ ({-1, 0, 1} : Finset ℤ) := by
  fin_cases k <;> (revert i; decide)

/-- Every column of `lds7x8SignedMatrix` has squared Euclidean norm $3$. -/
theorem lds7x8SignedMatrix_col_sq_sum (k : Fin 8) :
    (∑ i : ZMod 7, (lds7x8SignedMatrix i k) ^ 2) = 3 := by
  revert k; decide

/-- Any two distinct columns of `lds7x8SignedMatrix` have inner product in `{-1, 0, 1}`. -/
theorem lds7x8SignedMatrix_dot_mem (v l : Fin 8) (h : v ≠ l) :
    (∑ i : ZMod 7, lds7x8SignedMatrix i v * lds7x8SignedMatrix i l) ∈ ({-1, 0, 1} : Finset ℤ) := by
  revert v l h; decide

/-- Any two distinct columns of `lds7x8SignedMatrix` have inner product at most $1$
(Section V.A, line 802). -/
theorem lds7x8SignedMatrix_dot_le_one (v l : Fin 8) (h : v ≠ l) :
    (∑ i : ZMod 7, lds7x8SignedMatrix i v * lds7x8SignedMatrix i l) ≤ 1 := by
  revert v l h; decide

/-- The downward cyclic shift $\mathbf{g}_Q^{\prime}$ (by one position) of the Fano quadric
incidence vector $\mathbf{g}_Q$ (Section V.A, line 810). -/
def fanoShiftedQuadricVec : ZMod 7 → ℕ :=
  downwardCyclicShift 1 (quadricIncidenceVec fanoQuadricSet)

/-- Definitional unfolding of `fanoShiftedQuadricVec`. -/
theorem fanoShiftedQuadricVec_def :
    fanoShiftedQuadricVec = downwardCyclicShift 1 (quadricIncidenceVec fanoQuadricSet) := rfl

/-- Evaluation of `fanoShiftedQuadricVec i`. -/
@[simp, grind =]
theorem fanoShiftedQuadricVec_apply (i : ZMod 7) :
    fanoShiftedQuadricVec i = quadricIncidenceVec fanoQuadricSet (i - 1) := rfl

/-- Verification of $\mathbf{g}_Q^{\prime} = [1, 0, 0, 0, 1, 0, 1]^T$ on line 810. -/
theorem fanoShiftedQuadricVec_table :
    List.ofFn (fun i : Fin 7 ↦ fanoShiftedQuadricVec (i.val : ZMod 7)) =
      [1, 0, 0, 0, 1, 0, 1] := by decide

/-- Verification of $\mathbf{g}_Q \cdot \mathbf{g}_Q^{\prime} = 1$ on line 818. -/
theorem fanoQuadricVec_dot_fanoShiftedQuadricVec :
    (∑ i : ZMod 7, quadricIncidenceVec fanoQuadricSet i * fanoShiftedQuadricVec i) = 1 := by
  decide

/-- The dot product of $\mathbf{g}_Q^{\prime}$ with every column of the Fano incidence matrix
$\mathbf{I}_7$ lies in $\{0, 1, 2\}$ (line 802 specialized to $q = 2$). -/
theorem sum_fanoIncidenceMatrix_mul_fanoShiftedQuadricVec_mem (j : ZMod 7) :
    (∑ i : ZMod 7, fanoIncidenceMatrix i j * fanoShiftedQuadricVec i) ∈
      ({0, 1, 2} : Finset ℕ) :=
  sum_mul_downwardCyclicShift_quadricIncidenceVec_mem_zero_one_two
    isCirculantMatrix_fanoIncidenceMatrix isProjectiveOval_fanoQuadricSet 1 j

/-- Row lookup table for the Stage-2 $7 \times 9$ signed integer spreading matrix on lines
819–825. -/
def lds7x9SignedRows : Fin 7 → Fin 9 → ℤ
  | 0 => ![0, 0, 0, 1, 0, 1, 1, 0, 1]
  | 1 => ![1, 0, 0, 0, 1, 0, 1, 0, 0]
  | 2 => ![1, 1, 0, 0, 0, 1, 0, 0, 0]
  | 3 => ![0, -1, -1, 0, 0, 0, 1, 1, 0]
  | 4 => ![1, 0, -1, -1, 0, 0, 0, 0, 1]
  | 5 => ![0, 1, 0, 1, -1, 0, 0, 1, 0]
  | 6 => ![0, 0, 1, 0, 1, -1, 0, 1, 1]

/-- Definitional unfolding of `lds7x9SignedRows`. -/
theorem lds7x9SignedRows_def (i : Fin 7) (k : Fin 9) :
    lds7x9SignedRows i k =
      (match i with
      | 0 => ![0, 0, 0, 1, 0, 1, 1, 0, 1]
      | 1 => ![1, 0, 0, 0, 1, 0, 1, 0, 0]
      | 2 => ![1, 1, 0, 0, 0, 1, 0, 0, 0]
      | 3 => ![0, -1, -1, 0, 0, 0, 1, 1, 0]
      | 4 => ![1, 0, -1, -1, 0, 0, 0, 0, 1]
      | 5 => ![0, 1, 0, 1, -1, 0, 0, 1, 0]
      | 6 => ![0, 0, 1, 0, 1, -1, 0, 1, 1]) k := rfl

/-- The Stage-2 $7 \times 9$ signed integer matrix
$[\tilde{\mathbf{I}}_7 \: \mathbf{g}_Q \: \mathbf{g}_Q^{\prime}]$ before $(1/\sqrt{3})$ column
normalization (Section V.A, lines 819–825). -/
def lds7x9SignedMatrix : Matrix (ZMod 7) (Fin 9) ℤ :=
  Matrix.of (fun (i : ZMod 7) (k : Fin 9) ↦ lds7x9SignedRows ⟨i.val, i.val_lt⟩ k)

/-- Definitional unfolding of `lds7x9SignedMatrix`. -/
theorem lds7x9SignedMatrix_def :
    lds7x9SignedMatrix =
      Matrix.of (fun (i : ZMod 7) (k : Fin 9) ↦ lds7x9SignedRows ⟨i.val, i.val_lt⟩ k) := rfl

/-- Entry evaluation of `lds7x9SignedMatrix`. -/
@[simp, grind =]
theorem lds7x9SignedMatrix_apply (i : ZMod 7) (k : Fin 9) :
    lds7x9SignedMatrix i k = lds7x9SignedRows ⟨i.val, i.val_lt⟩ k := rfl

/-- Entry-by-entry verification of `lds7x9SignedMatrix` against the displayed $7 \times 9$ matrix on
lines 819–825. -/
theorem lds7x9SignedMatrix_eq_table :
    List.ofFn (fun i : Fin 7 ↦
      List.ofFn (fun k : Fin 9 ↦ lds7x9SignedMatrix (i.val : ZMod 7) k)) =
      [[0, 0, 0, 1, 0, 1, 1, 0, 1],
       [1, 0, 0, 0, 1, 0, 1, 0, 0],
       [1, 1, 0, 0, 0, 1, 0, 0, 0],
       [0, -1, -1, 0, 0, 0, 1, 1, 0],
       [1, 0, -1, -1, 0, 0, 0, 0, 1],
       [0, 1, 0, 1, -1, 0, 0, 1, 0],
       [0, 0, 1, 0, 1, -1, 0, 1, 1]] := by decide

/-- Column `7` (the 8th column) of `lds7x9SignedMatrix` is the quadric incidence vector
$\mathbf{g}_Q$ of `fanoQuadricSet`. -/
theorem lds7x9SignedMatrix_col_seven (i : ZMod 7) :
    lds7x9SignedMatrix i 7 = (quadricIncidenceVec fanoQuadricSet i : ℤ) := by
  revert i; decide

/-- Column `8` (the 9th column) of `lds7x9SignedMatrix` is the shifted quadric incidence vector
$\mathbf{g}_Q^{\prime}$ (`fanoShiftedQuadricVec`). -/
theorem lds7x9SignedMatrix_col_eight (i : ZMod 7) :
    lds7x9SignedMatrix i 8 = (fanoShiftedQuadricVec i : ℤ) := by
  revert i; decide

/-- Taking entrywise absolute values of the first $7$ columns of `lds7x9SignedMatrix` recovers the
Fano plane incidence matrix `fanoIncidenceMatrix`. -/
theorem lds7x9SignedMatrix_abs_eq_fanoIncidenceMatrix (i : ZMod 7) (j : Fin 7) :
    |lds7x9SignedMatrix i ⟨j.val, by omega⟩| = (fanoIncidenceMatrix i (j.val : ZMod 7) : ℤ) := by
  revert i j; decide

/-- Every entry of `lds7x9SignedMatrix` lies in `{-1, 0, 1}`. -/
theorem lds7x9SignedMatrix_entries_mem (i : ZMod 7) (k : Fin 9) :
    lds7x9SignedMatrix i k ∈ ({-1, 0, 1} : Finset ℤ) := by
  fin_cases k <;> (revert i; decide)

/-- Every column of `lds7x9SignedMatrix` has squared Euclidean norm $3$. -/
theorem lds7x9SignedMatrix_col_sq_sum (k : Fin 9) :
    (∑ i : ZMod 7, (lds7x9SignedMatrix i k) ^ 2) = 3 := by
  revert k; decide

/-- Any two distinct columns of `lds7x9SignedMatrix` have inner product in `{-1, 0, 1}`. -/
theorem lds7x9SignedMatrix_dot_mem (v l : Fin 9) (h : v ≠ l) :
    (∑ i : ZMod 7, lds7x9SignedMatrix i v * lds7x9SignedMatrix i l) ∈ ({-1, 0, 1} : Finset ℤ) := by
  revert v l h; decide

/-- Any two distinct columns of `lds7x9SignedMatrix` have inner product at most $1$
(Section V.A, line 818). -/
theorem lds7x9SignedMatrix_dot_le_one (v l : Fin 9) (h : v ≠ l) :
    (∑ i : ZMod 7, lds7x9SignedMatrix i v * lds7x9SignedMatrix i l) ≤ 1 := by
  revert v l h; decide

/-- The normalized $7 \times 9$ real LDS code matrix
$\mathbf{C}_{7 \times 9} = (1 / \sqrt{3}) \mathbf{M}_{7 \times 9}$ (Section V.A, lines 819–825). -/
noncomputable def lds7x9Matrix : Matrix (ZMod 7) (Fin 9) ℝ :=
  (1 / Real.sqrt 3) • lds7x9SignedMatrix.map (Int.cast : ℤ → ℝ)

/-- Definitional unfolding of `lds7x9Matrix`. -/
theorem lds7x9Matrix_def :
    lds7x9Matrix = (1 / Real.sqrt 3) • lds7x9SignedMatrix.map (Int.cast : ℤ → ℝ) := rfl

/-- Entry evaluation of `lds7x9Matrix`. -/
@[simp, grind =]
theorem lds7x9Matrix_apply (i : ZMod 7) (k : Fin 9) :
    lds7x9Matrix i k = (lds7x9SignedMatrix i k : ℝ) / Real.sqrt 3 := by
  simp [lds7x9Matrix, div_eq_inv_mul]

/-- The $7 \times 9$ LDS dimension pair `(ZMod 7, Fin 9)` is overloaded ($9 > 7$). -/
theorem isOverloaded_lds7x9 : IsOverloaded (ZMod 7) (Fin 9) := by
  rw [isOverloaded_iff, ZMod.card, Fintype.card_fin]
  decide

/-- `lds7x9Matrix` is a $3$-sparse scaled ternary spreading matrix. -/
theorem isScaledTernaryMatrix_lds7x9Matrix : IsScaledTernaryMatrix 3 lds7x9Matrix := by
  refine ⟨by decide, lds7x9SignedMatrix, lds7x9SignedMatrix_entries_mem,
    fun k ↦ by exact_mod_cast lds7x9SignedMatrix_col_sq_sum k, fun i k ↦ ?_⟩
  simp [lds7x9Matrix_apply]

/-- `lds7x9Matrix` has unit-norm columns (`IsColumnNormalized`). -/
theorem isColumnNormalized_lds7x9Matrix : IsColumnNormalized lds7x9Matrix :=
  isScaledTernaryMatrix_lds7x9Matrix.isColumnNormalized

/-- Cross-correlation between columns `v` and `l` of `lds7x9Matrix` equals one-third of their
integer inner product in `lds7x9SignedMatrix`. -/
theorem colCrossCorr_lds7x9Matrix (v l : Fin 9) :
    colCrossCorr lds7x9Matrix v l =
      ((∑ i : ZMod 7, lds7x9SignedMatrix i v * lds7x9SignedMatrix i l : ℤ) : ℝ) / 3 := by
  have hsqrt : Real.sqrt 3 * Real.sqrt 3 = (3 : ℝ) := Real.mul_self_sqrt (by norm_num)
  have hterm : ∀ i : ZMod 7,
      lds7x9Matrix i v * lds7x9Matrix i l =
        ((lds7x9SignedMatrix i v * lds7x9SignedMatrix i l : ℤ) : ℝ) * (3 : ℝ)⁻¹ := fun i ↦ by
    rw [lds7x9Matrix_apply, lds7x9Matrix_apply, div_mul_div_comm, hsqrt, div_eq_mul_inv,
      Int.cast_mul]
  rw [colCrossCorr_def]
  simp only [hterm]
  rw [← Finset.sum_mul, ← div_eq_mul_inv, Int.cast_sum]

/-- Every off-diagonal cross-correlation of `lds7x9Matrix` is at most $1/3$ in absolute value. -/
theorem abs_colCrossCorr_lds7x9Matrix_le (v l : Fin 9) (h : v ≠ l) :
    |colCrossCorr lds7x9Matrix v l| ≤ 1 / 3 := by
  rw [colCrossCorr_lds7x9Matrix, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
  have hmem := lds7x9SignedMatrix_dot_mem v l h
  simp only [mem_insert, mem_singleton] at hmem
  rcases hmem with h1 | h0 | h1
  · rw [h1]; norm_num
  · rw [h0]; norm_num
  · rw [h1]; norm_num

/-- `lds7x9Matrix` achieves the optimal ternary-alphabet maximum cross-correlation
$c_{\max}(\mathbf{C}_{7 \times 9}) = 1 / 3$. -/
theorem maxCrossCorr_lds7x9Matrix : maxCrossCorr lds7x9Matrix = 1 / 3 := by
  simpa using maxCrossCorr_eq_one_div_of_isScaledTernaryMatrix_of_le
    isScaledTernaryMatrix_lds7x9Matrix isOverloaded_lds7x9
    (fun v l h ↦ by simpa using abs_colCrossCorr_lds7x9Matrix_le v l h)

/-- Support characterization for `lds7x9Matrix`: `i ∈ colSupport lds7x9Matrix k` if and only if
`lds7x9SignedMatrix i k ≠ 0`. -/
theorem colSupport_lds7x9Matrix_eq (k : Fin 9) :
    colSupport lds7x9Matrix k = univ.filter (fun i : ZMod 7 ↦ lds7x9SignedMatrix i k ≠ 0) := by
  have hsqrt : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  ext i
  rw [mem_colSupport, Finset.mem_filter]
  simp [lds7x9Matrix_apply, hsqrt]

/-- Every column of `lds7x9Matrix` has support size (number of nonzero entries) equal to $3$. -/
theorem card_colSupport_lds7x9Matrix (k : Fin 9) :
    #(colSupport lds7x9Matrix k) = 3 := by
  rw [colSupport_lds7x9Matrix_eq]
  revert k; decide

/-- Every column of `lds7x9Matrix` has sparsity ratio $3 / 7$. -/
theorem colSparsity_lds7x9Matrix (k : Fin 9) :
    colSparsity lds7x9Matrix k = 3 / 7 := by
  rw [colSparsity_def, card_colSupport_lds7x9Matrix, ZMod.card]
  norm_num

/-! ### Section V.A: Concrete $q = 3$ Stage-2 ($13 \times 15$) LDS Code Matrix -/

/-- The downward cyclic shift $\mathbf{g}_Q^{\prime}$ (by one position) of the $q = 3$ quadric
incidence vector `quadricIncidenceVec i13QuadricSet` (Section V.A, lines 782, 827–842). -/
def i13ShiftedQuadricVec : ZMod 13 → ℕ :=
  downwardCyclicShift 1 (quadricIncidenceVec i13QuadricSet)

/-- Definitional unfolding of `i13ShiftedQuadricVec`. -/
theorem i13ShiftedQuadricVec_def :
    i13ShiftedQuadricVec = downwardCyclicShift 1 (quadricIncidenceVec i13QuadricSet) := rfl

/-- Evaluation of `i13ShiftedQuadricVec i`. -/
@[simp, grind =]
theorem i13ShiftedQuadricVec_apply (i : ZMod 13) :
    i13ShiftedQuadricVec i = quadricIncidenceVec i13QuadricSet (i - 1) := rfl

/-- Verification of $\mathbf{g}_Q^{\prime} = [0, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1]^T$ (the 15th
column of the $13 \times 15$ matrix on lines 829–842). -/
theorem i13ShiftedQuadricVec_table :
    List.ofFn (fun i : Fin 13 ↦ i13ShiftedQuadricVec (i.val : ZMod 13)) =
      [0, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1] := by decide

/-- Verification of $\mathbf{g}_Q \cdot \mathbf{g}_Q^{\prime} = 1$ for $q = 3$. -/
theorem i13QuadricVec_dot_i13ShiftedQuadricVec :
    (∑ i : ZMod 13, quadricIncidenceVec i13QuadricSet i * i13ShiftedQuadricVec i) = 1 := by
  decide

/-- The dot product of $\mathbf{g}_Q^{\prime}$ with every column of $\mathbf{I}_{13}$ lies in
$\{0, 1, 2\}$ (line 802 specialized to $q = 3$). -/
theorem sum_i13IncidenceMatrix_mul_i13ShiftedQuadricVec_mem (j : ZMod 13) :
    (∑ i : ZMod 13, i13IncidenceMatrix i j * i13ShiftedQuadricVec i) ∈
      ({0, 1, 2} : Finset ℕ) :=
  sum_mul_downwardCyclicShift_quadricIncidenceVec_mem_zero_one_two
    (isCirculantMatrix_circulantIncidenceMatrix i13FirstColSet)
    isProjectiveOval_i13QuadricSet 1 j

/-- Row lookup table for the Stage-2 $13 \times 15$ signed integer spreading matrix on lines
829–842. -/
def lds13x15SignedRows : Fin 13 → Fin 15 → ℤ
  | 0 => ![1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 1, 0]
  | 1 => ![1, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1]
  | 2 => ![0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0]
  | 3 => ![1, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0]
  | 4 => ![0, 1, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0]
  | 5 => ![0, 0, 1, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0]
  | 6 => ![0, 0, 0, 1, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 0]
  | 7 => ![0, 0, 0, 0, -1, 0, 1, -1, 0, 0, 0, 1, 0, 1, 0]
  | 8 => ![0, 0, 0, 0, 0, -1, 0, 1, -1, 0, 0, 0, -1, 1, 1]
  | 9 => ![-1, 0, 0, 0, 0, 0, 1, 0, 1, -1, 0, 0, 0, 0, 1]
  | 10 => ![0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0]
  | 11 => ![0, 0, 1, 0, 0, 0, 0, 0, 1, 0, -1, -1, 0, 1, 0]
  | 12 => ![0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, -1, 1, 0, 1]

/-- Definitional unfolding of `lds13x15SignedRows`. -/
theorem lds13x15SignedRows_def (i : Fin 13) (k : Fin 15) :
    lds13x15SignedRows i k =
      (match i with
      | 0 => ![1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 1, 0]
      | 1 => ![1, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1]
      | 2 => ![0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0]
      | 3 => ![1, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0]
      | 4 => ![0, 1, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0]
      | 5 => ![0, 0, 1, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0]
      | 6 => ![0, 0, 0, 1, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 0]
      | 7 => ![0, 0, 0, 0, -1, 0, 1, -1, 0, 0, 0, 1, 0, 1, 0]
      | 8 => ![0, 0, 0, 0, 0, -1, 0, 1, -1, 0, 0, 0, -1, 1, 1]
      | 9 => ![-1, 0, 0, 0, 0, 0, 1, 0, 1, -1, 0, 0, 0, 0, 1]
      | 10 => ![0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0]
      | 11 => ![0, 0, 1, 0, 0, 0, 0, 0, 1, 0, -1, -1, 0, 1, 0]
      | 12 => ![0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, -1, 1, 0, 1]) k := rfl

/-- The Stage-2 $13 \times 15$ signed integer matrix
$[\tilde{\mathbf{I}}_{13} \: \mathbf{g}_Q \: \mathbf{g}_Q^{\prime}]$ before $(1/2)$ column
normalization (Section V.A, lines 829–842). -/
def lds13x15SignedMatrix : Matrix (ZMod 13) (Fin 15) ℤ :=
  Matrix.of (fun (i : ZMod 13) (k : Fin 15) ↦ lds13x15SignedRows ⟨i.val, i.val_lt⟩ k)

/-- Definitional unfolding of `lds13x15SignedMatrix`. -/
theorem lds13x15SignedMatrix_def :
    lds13x15SignedMatrix =
      Matrix.of (fun (i : ZMod 13) (k : Fin 15) ↦ lds13x15SignedRows ⟨i.val, i.val_lt⟩ k) := rfl

/-- Entry evaluation of `lds13x15SignedMatrix`. -/
@[simp, grind =]
theorem lds13x15SignedMatrix_apply (i : ZMod 13) (k : Fin 15) :
    lds13x15SignedMatrix i k = lds13x15SignedRows ⟨i.val, i.val_lt⟩ k := rfl

/-- Entry-by-entry verification of `lds13x15SignedMatrix` against the displayed $13 \times 15$
matrix on lines 829–842. -/
theorem lds13x15SignedMatrix_eq_table :
    List.ofFn (fun i : Fin 13 ↦
      List.ofFn (fun k : Fin 15 ↦ lds13x15SignedMatrix (i.val : ZMod 13) k)) =
      [[1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 1, 0],
       [1, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1],
       [0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0],
       [1, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
       [0, 1, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
       [0, 0, 1, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0],
       [0, 0, 0, 1, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 0],
       [0, 0, 0, 0, -1, 0, 1, -1, 0, 0, 0, 1, 0, 1, 0],
       [0, 0, 0, 0, 0, -1, 0, 1, -1, 0, 0, 0, -1, 1, 1],
       [-1, 0, 0, 0, 0, 0, 1, 0, 1, -1, 0, 0, 0, 0, 1],
       [0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0],
       [0, 0, 1, 0, 0, 0, 0, 0, 1, 0, -1, -1, 0, 1, 0],
       [0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, -1, 1, 0, 1]] := by decide

/-- Column `13` (the 14th column) of `lds13x15SignedMatrix` is the quadric incidence vector
$\mathbf{g}_Q$ of `i13QuadricSet`. -/
theorem lds13x15SignedMatrix_col_thirteen (i : ZMod 13) :
    lds13x15SignedMatrix i 13 = (quadricIncidenceVec i13QuadricSet i : ℤ) := by
  revert i; decide

/-- Column `14` (the 15th column) of `lds13x15SignedMatrix` is the shifted quadric incidence vector
$\mathbf{g}_Q^{\prime}$ (`i13ShiftedQuadricVec`). -/
theorem lds13x15SignedMatrix_col_fourteen (i : ZMod 13) :
    lds13x15SignedMatrix i 14 = (i13ShiftedQuadricVec i : ℤ) := by
  revert i; decide

/-- Taking entrywise absolute values of the first $13$ columns of `lds13x15SignedMatrix` recovers
the $P(\mathbb{F}_3^3)$ incidence matrix `i13IncidenceMatrix`. -/
theorem lds13x15SignedMatrix_abs_eq_i13IncidenceMatrix (i : ZMod 13) (j : Fin 13) :
    |lds13x15SignedMatrix i ⟨j.val, by omega⟩| =
      (i13IncidenceMatrix i (j.val : ZMod 13) : ℤ) := by
  revert i j; decide

/-- Every entry of `lds13x15SignedMatrix` lies in `{-1, 0, 1}`. -/
theorem lds13x15SignedMatrix_entries_mem (i : ZMod 13) (k : Fin 15) :
    lds13x15SignedMatrix i k ∈ ({-1, 0, 1} : Finset ℤ) := by
  fin_cases k <;> (revert i; decide)

/-- Every column of `lds13x15SignedMatrix` has squared Euclidean norm $4$. -/
theorem lds13x15SignedMatrix_col_sq_sum (k : Fin 15) :
    (∑ i : ZMod 13, (lds13x15SignedMatrix i k) ^ 2) = 4 := by
  revert k; decide

/-- Any two distinct columns of `lds13x15SignedMatrix` have inner product in `{-1, 0, 1}`. -/
theorem lds13x15SignedMatrix_dot_mem (v l : Fin 15) (h : v ≠ l) :
    (∑ i : ZMod 13, lds13x15SignedMatrix i v * lds13x15SignedMatrix i l) ∈
      ({-1, 0, 1} : Finset ℤ) := by
  revert v l h; decide

/-- Any two distinct columns of `lds13x15SignedMatrix` have inner product at most $1$. -/
theorem lds13x15SignedMatrix_dot_le_one (v l : Fin 15) (h : v ≠ l) :
    (∑ i : ZMod 13, lds13x15SignedMatrix i v * lds13x15SignedMatrix i l) ≤ 1 := by
  revert v l h; decide

/-- The normalized $13 \times 15$ real LDS code matrix
$\mathbf{C}_{13 \times 15} = (1 / \sqrt{4}) \mathbf{M}_{13 \times 15}
= (1 / 2) \mathbf{M}_{13 \times 15}$ (Section V.A, lines 829–842). -/
noncomputable def lds13x15Matrix : Matrix (ZMod 13) (Fin 15) ℝ :=
  (1 / Real.sqrt 4) • lds13x15SignedMatrix.map (Int.cast : ℤ → ℝ)

/-- Definitional unfolding of `lds13x15Matrix`. -/
theorem lds13x15Matrix_def :
    lds13x15Matrix = (1 / Real.sqrt 4) • lds13x15SignedMatrix.map (Int.cast : ℤ → ℝ) := rfl

/-- Entry evaluation of `lds13x15Matrix`. -/
@[simp, grind =]
theorem lds13x15Matrix_apply (i : ZMod 13) (k : Fin 15) :
    lds13x15Matrix i k = (lds13x15SignedMatrix i k : ℝ) / Real.sqrt 4 := by
  simp [lds13x15Matrix, div_eq_inv_mul]

/-- Because $\sqrt{4} = 2$, `lds13x15Matrix` equals $(1 / 2) \cdot \mathbf{M}_{13 \times 15}$,
matching the prefactor $(1 / 2)$ printed on line 829. -/
theorem lds13x15Matrix_eq_half_smul :
    lds13x15Matrix = (1 / 2 : ℝ) • lds13x15SignedMatrix.map (Int.cast : ℤ → ℝ) := by
  have hsqrt4 : Real.sqrt 4 = (2 : ℝ) := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [lds13x15Matrix_def, hsqrt4]

/-- The $13 \times 15$ LDS dimension pair `(ZMod 13, Fin 15)` is overloaded ($15 > 13$). -/
theorem isOverloaded_lds13x15 : IsOverloaded (ZMod 13) (Fin 15) := by
  rw [isOverloaded_iff, ZMod.card, Fintype.card_fin]
  decide

/-- `lds13x15Matrix` is a $4$-sparse scaled ternary spreading matrix. -/
theorem isScaledTernaryMatrix_lds13x15Matrix : IsScaledTernaryMatrix 4 lds13x15Matrix := by
  refine ⟨by decide, lds13x15SignedMatrix, lds13x15SignedMatrix_entries_mem,
    fun k ↦ by exact_mod_cast lds13x15SignedMatrix_col_sq_sum k, fun i k ↦ ?_⟩
  simp [lds13x15Matrix_apply]

/-- `lds13x15Matrix` has unit-norm columns (`IsColumnNormalized`). -/
theorem isColumnNormalized_lds13x15Matrix : IsColumnNormalized lds13x15Matrix :=
  isScaledTernaryMatrix_lds13x15Matrix.isColumnNormalized

/-- Cross-correlation between columns `v` and `l` of `lds13x15Matrix` equals one-fourth of their
integer inner product in `lds13x15SignedMatrix`. -/
theorem colCrossCorr_lds13x15Matrix (v l : Fin 15) :
    colCrossCorr lds13x15Matrix v l =
      ((∑ i : ZMod 13, lds13x15SignedMatrix i v * lds13x15SignedMatrix i l : ℤ) : ℝ) / 4 := by
  have hsqrt : Real.sqrt 4 * Real.sqrt 4 = (4 : ℝ) := Real.mul_self_sqrt (by norm_num)
  have hterm : ∀ i : ZMod 13,
      lds13x15Matrix i v * lds13x15Matrix i l =
        ((lds13x15SignedMatrix i v * lds13x15SignedMatrix i l : ℤ) : ℝ) * (4 : ℝ)⁻¹ := fun i ↦ by
    rw [lds13x15Matrix_apply, lds13x15Matrix_apply, div_mul_div_comm, hsqrt, div_eq_mul_inv,
      Int.cast_mul]
  rw [colCrossCorr_def]
  simp only [hterm]
  rw [← Finset.sum_mul, ← div_eq_mul_inv, Int.cast_sum]

/-- Every off-diagonal cross-correlation of `lds13x15Matrix` is at most $1/4$ in absolute value. -/
theorem abs_colCrossCorr_lds13x15Matrix_le (v l : Fin 15) (h : v ≠ l) :
    |colCrossCorr lds13x15Matrix v l| ≤ 1 / 4 := by
  rw [colCrossCorr_lds13x15Matrix, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  have hmem := lds13x15SignedMatrix_dot_mem v l h
  simp only [mem_insert, mem_singleton] at hmem
  rcases hmem with h1 | h0 | h1
  · rw [h1]; norm_num
  · rw [h0]; norm_num
  · rw [h1]; norm_num

/-- `lds13x15Matrix` achieves the optimal ternary-alphabet maximum cross-correlation
$c_{\max}(\mathbf{C}_{13 \times 15}) = 1 / 4$. -/
theorem maxCrossCorr_lds13x15Matrix : maxCrossCorr lds13x15Matrix = 1 / 4 := by
  simpa using maxCrossCorr_eq_one_div_of_isScaledTernaryMatrix_of_le
    isScaledTernaryMatrix_lds13x15Matrix isOverloaded_lds13x15
    (fun v l h ↦ by simpa using abs_colCrossCorr_lds13x15Matrix_le v l h)

/-- Support characterization for `lds13x15Matrix`: `i ∈ colSupport lds13x15Matrix k` if and only if
`lds13x15SignedMatrix i k ≠ 0`. -/
theorem colSupport_lds13x15Matrix_eq (k : Fin 15) :
    colSupport lds13x15Matrix k = univ.filter (fun i : ZMod 13 ↦ lds13x15SignedMatrix i k ≠ 0) := by
  have hsqrt : Real.sqrt 4 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  ext i
  rw [mem_colSupport, Finset.mem_filter]
  simp [lds13x15Matrix_apply, hsqrt]

/-- Every column of `lds13x15Matrix` has support size (number of nonzero entries) equal to $4$. -/
theorem card_colSupport_lds13x15Matrix (k : Fin 15) :
    #(colSupport lds13x15Matrix k) = 4 := by
  rw [colSupport_lds13x15Matrix_eq]
  revert k; decide

/-- Every column of `lds13x15Matrix` has sparsity ratio $4 / 13$. -/
theorem colSparsity_lds13x15Matrix (k : Fin 15) :
    colSparsity lds13x15Matrix k = 4 / 13 := by
  rw [colSparsity_def, card_colSupport_lds13x15Matrix, ZMod.card]
  norm_num

/-! ### Section VI (line 890): Non-Unique Decodability under BPSK and 4QAM Signaling -/

/-- First integer BPSK symbol vector $\mathbf{x}_A \in \{\pm 1\}^9$ witnessing a noiseless
superposition collision for `lds7x9SignedMatrix` (Section VI, line 890). -/
def lds7x9CollisionVecA : Fin 9 → ℤ :=
  ![-1, -1, -1, 1, 1, -1, -1, -1, -1]

/-- Definitional unfolding of `lds7x9CollisionVecA`. -/
theorem lds7x9CollisionVecA_def :
    lds7x9CollisionVecA = ![-1, -1, -1, 1, 1, -1, -1, -1, -1] := rfl

/-- Second integer BPSK symbol vector $\mathbf{x}_B \in \{\pm 1\}^9$ witnessing a noiseless
superposition collision for `lds7x9SignedMatrix` (Section VI, line 890). -/
def lds7x9CollisionVecB : Fin 9 → ℤ :=
  ![-1, -1, 1, -1, -1, -1, 1, -1, -1]

/-- Definitional unfolding of `lds7x9CollisionVecB`. -/
theorem lds7x9CollisionVecB_def :
    lds7x9CollisionVecB = ![-1, -1, 1, -1, -1, -1, 1, -1, -1] := rfl

/-- Every coordinate of `lds7x9CollisionVecA` belongs to `bpskIntAlphabet = {-1, 1}`. -/
theorem lds7x9CollisionVecA_mem_bpskIntAlphabet (k : Fin 9) :
    lds7x9CollisionVecA k ∈ bpskIntAlphabet := by
  fin_cases k <;> simp [lds7x9CollisionVecA, mem_bpskIntAlphabet_iff]

/-- Every coordinate of `lds7x9CollisionVecB` belongs to `bpskIntAlphabet = {-1, 1}`. -/
theorem lds7x9CollisionVecB_mem_bpskIntAlphabet (k : Fin 9) :
    lds7x9CollisionVecB k ∈ bpskIntAlphabet := by
  fin_cases k <;> simp [lds7x9CollisionVecB, mem_bpskIntAlphabet_iff]

/-- The two BPSK symbol vectors `lds7x9CollisionVecA` and `lds7x9CollisionVecB` are distinct. -/
theorem lds7x9CollisionVecA_ne_lds7x9CollisionVecB :
    lds7x9CollisionVecA ≠ lds7x9CollisionVecB := by
  intro h
  have h2 : lds7x9CollisionVecA 2 = lds7x9CollisionVecB 2 := congrFun h 2
  revert h2; decide

/-- The distinct BPSK symbol vectors `lds7x9CollisionVecA` and `lds7x9CollisionVecB` produce
the exact same noiseless received vector under `lds7x9SignedMatrix`. -/
theorem lds7x9SignedMatrix_mulVec_collision :
    lds7x9SignedMatrix.mulVec lds7x9CollisionVecA =
      lds7x9SignedMatrix.mulVec lds7x9CollisionVecB := by
  ext i
  revert i; decide

/-- The proposed $7 \times 9$ LDS spreading matrix `lds7x9Matrix` is not uniquely decodable over
the real BPSK alphabet `bpskAlphabet = {-1, 1}`. -/
theorem not_isUniquelyDecodable_lds7x9Matrix_bpsk :
    ¬ IsUniquelyDecodable lds7x9Matrix bpskAlphabet :=
  not_isUniquelyDecodable_bpskAlphabet_of_int_collision lds7x9SignedMatrix (1 / Real.sqrt 3)
    lds7x9CollisionVecA_mem_bpskIntAlphabet lds7x9CollisionVecB_mem_bpskIntAlphabet
    lds7x9SignedMatrix_mulVec_collision lds7x9CollisionVecA_ne_lds7x9CollisionVecB

/-- **Non-Unique Decodability of Proposed LDS Code Sets under 4QAM Signaling** (Section VI,
line 890): "the proposed LDS code sets are not necessary uniquely decodable (UD) under QAM
signaling". -/
theorem not_isUniquelyDecodable_lds7x9Matrix_fourQAM :
    ¬ IsUniquelyDecodable (lds7x9Matrix.map Complex.ofReal) fourQAMComplex :=
  not_isUniquelyDecodable_fourQAMComplex_of_int_collision lds7x9SignedMatrix (1 / Real.sqrt 3)
    lds7x9CollisionVecA_mem_bpskIntAlphabet lds7x9CollisionVecB_mem_bpskIntAlphabet
    lds7x9SignedMatrix_mulVec_collision lds7x9CollisionVecA_ne_lds7x9CollisionVecB

end Papers.arxiv_2201_00204
