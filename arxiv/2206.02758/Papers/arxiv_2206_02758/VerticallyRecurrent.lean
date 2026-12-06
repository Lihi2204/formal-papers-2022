module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hossein Teimoori Faal, "On
   Vertically-Recurrent Matrices and Their Algebraic Properties", arXiv:2206.02758,
   https://arxiv.org/abs/2206.02758. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Riordan.Basic

import Mathlib.Data.Nat.Choose.Sum

/-!
# Vertically-Recurrent Matrices and Multiplicative Toeplitz Decompositions

This module formalizes Section 2 of Hossein Teimoori Faal, *On Vertically-Recurrent Matrices and
Their Algebraic Properties* (`arXiv:2206.02758`), establishing the generalized hockey-stick
recurrence, vertically-recurrent matrices, their bridge to Bell Riordan arrays, Pascal functional
and eliminated matrices, lower-triangular Toeplitz and Toeplitz-block matrices, the recursive
direct-sum factorization, the sharp Toeplitz-block product decompositions for a vertically-recurrent
matrix and its inverse, concrete counterexamples to the misindexed product notation in the source,
and the special Pascal factorizations of constant and geometric Toeplitz matrices.

## Main declarations

- **Telescoping sums, hockey-stick, and binomial convolutions**:
  `Papers.arxiv_2206_02758.telescoping_vertical_sum`,
  `Papers.arxiv_2206_02758.hockey_stick_choose`,
  `Papers.arxiv_2206_02758.sum_choose_add_mul_choose`.
- **Vertically-recurrent entries and matrices**:
  `Papers.arxiv_2206_02758.vertRecurrentEntry`, `vertRecurrentEntry_eq_sum_Icc`,
  `vertRecurrentEntry_const_one`, `Papers.arxiv_2206_02758.vertRecurrentMatrix`,
  `det_vertRecurrentMatrix_of_zero_eq_one`, `isUnit_det_vertRecurrentMatrix_of_zero_eq_one`,
  `entry_eq_vertRecurrentEntry_of_bell`, `leadPrincipal_eq_vertRecurrentMatrix_of_bell`.
- **Pascal, Pascal functional, Pascal eliminated, and geometric Toeplitz matrices**:
  `Papers.arxiv_2206_02758.pascalFunctionalMatrix`, `Papers.arxiv_2206_02758.pascalMatrix`,
  `Papers.arxiv_2206_02758.pascalEliminatedMatrix`,
  `Papers.arxiv_2206_02758.geomToeplitzMatrix`, `vertRecurrentEntry_geom`,
  `vertRecurrentMatrix_geom`, `vertRecurrentMatrix_const_one`,
  `vertRecurrentMatrix_three_const_one_int`, `vertRecurrentMatrix_three_pow_two_int`,
  `pascalFunctionalMatrix_zero`, `pascalFunctionalMatrix_mul`, `pascalFunctionalMatrix_pow`,
  `pascalFunctionalMatrix_mul_neg`, `pascalFunctionalMatrix_inv`.
- **Toeplitz-block decompositions and Pascal Toeplitz factorizations**:
  `Papers.arxiv_2206_02758.lowerToeplitzMatrix`, `Papers.arxiv_2206_02758.oneDirectSum`,
  `Papers.arxiv_2206_02758.toeplitzBlockMatrix`, `det_toeplitzBlockMatrix_of_zero_eq_one`,
  `isUnit_det_toeplitzBlockMatrix_of_zero_eq_one`, `vertRecurrentMatrix_succ_eq_mul_oneDirectSum`,
  `corollary_2_5_i_literal_counterexample`, `corollary_2_5_ii_literal_counterexample`,
  `vertRecurrentMatrix_eq_prod_toeplitzBlockMatrix`,
  `vertRecurrentMatrix_eq_prod_toeplitzBlockMatrix_succ`,
  `vertRecurrentMatrix_inv_eq_prod_toeplitzBlockMatrix_inv`,
  `vertRecurrentMatrix_inv_eq_prod_toeplitzBlockMatrix_inv_succ`,
  `lowerToeplitzMatrix_const`, `eq_2_5_literal_counterexample`,
  `geomToeplitzMatrix_mul_pascalFunctionalMatrix`, `geomToeplitzMatrix_eq_mul_pascal`,
  `lowerToeplitzMatrix_const_eq_mul_pascal`, `lowerToeplitzMatrix_geom_eq_geomToeplitz`,
  `lowerToeplitzMatrix_geom_eq_mul_pascal`.

## Source correspondence

Section 2 of `VertRecuMatricesJune2022.tex` (`arXiv:2206.02758v1`):
- Equation `\label{2}`: `telescoping_vertical_sum`.
- Equation `\label{Vert-Rec1}` and Equation (2.3): `vertRecurrentEntry_const_one`,
  `hockey_stick_choose`, `sum_choose_add_mul_choose`.
- Equation `\label{GenVertRec1}` and Definition 2.1: `vertRecurrentEntry`,
  `vertRecurrentEntry_eq_sum_Icc`, `vertRecurrentMatrix`, `entry_eq_vertRecurrentEntry_of_bell`,
  `leadPrincipal_eq_vertRecurrentMatrix_of_bell`.
- Examples 2.2 and 2.3: `pascalFunctionalMatrix`, `pascalMatrix`, `vertRecurrentMatrix_const_one`,
  `vertRecurrentMatrix_geom`, `vertRecurrentMatrix_three_const_one_int`,
  `vertRecurrentMatrix_three_pow_two_int`.
- Theorem `\label{MultDecomp1}` (Theorem 2.4): `vertRecurrentMatrix_succ_eq_mul_oneDirectSum`.
- Corollary 2.5(i)–(ii): `corollary_2_5_i_literal_counterexample`,
  `corollary_2_5_ii_literal_counterexample`, `vertRecurrentMatrix_eq_prod_toeplitzBlockMatrix`,
  `vertRecurrentMatrix_eq_prod_toeplitzBlockMatrix_succ`,
  `vertRecurrentMatrix_inv_eq_prod_toeplitzBlockMatrix_inv`,
  `vertRecurrentMatrix_inv_eq_prod_toeplitzBlockMatrix_inv_succ`.
- Section 2 Cases 1 and 2: `lowerToeplitzMatrix_const`, `eq_2_5_literal_counterexample`,
  `geomToeplitzMatrix_mul_pascalFunctionalMatrix`, `geomToeplitzMatrix_eq_mul_pascal`,
  `lowerToeplitzMatrix_const_eq_mul_pascal`, `lowerToeplitzMatrix_geom_eq_geomToeplitz`,
  `lowerToeplitzMatrix_geom_eq_mul_pascal`.

## Formalization Notes

1. In Definition 2.1, the second branch condition is printed as `j ≥ i ≥ 1` while the third branch
   sets entries with `i < j` to `0` and Equation `\label{GenVertRec1}` requires `i ≥ j ≥ 1`. We
   define `vertRecurrentEntry` for arbitrary `Λ : ℕ → R` with column `0` equal to `Λ`, strictly
   upper-triangular entries `0`, and lower-triangular entries in columns `j ≥ 1` given by the
   generalized hockey-stick recurrence, making `Λ 0 = 1` explicit where unit diagonal is used.
2. In the definition of `T_n[Λ]`, the subscript range is printed as `0 ≤ i ≤ j ≤ n` rather than
   `0 ≤ j ≤ i ≤ n`.
3. In Corollary 2.5(i)–(ii), the factor order and index range are printed as
   `\overline{T}_n[Λ] \overline{T}_{n-1}[Λ] \cdots \overline{T}_1[Λ]` and
   `\overline{T}_1^{-1}[Λ] \overline{T}_2^{-1}[Λ] \cdots \overline{T}_k^{-1}[Λ]`. Counterexamples
   for `Λ_m = 1` at `n = 2` are proved in `corollary_2_5_i_literal_counterexample` and
   `corollary_2_5_ii_literal_counterexample`, alongside the sharp ascending/descending products in
   `vertRecurrentMatrix_eq_prod_toeplitzBlockMatrix` and
   `vertRecurrentMatrix_inv_eq_prod_toeplitzBlockMatrix_inv`.
4. In Equation (2.5) of Case 1 (line 316), `\overline{T}_n[Λ] = λ S_n[1]` is printed for
   `T_n[Λ] = λ S_n[1]` (as written on line 331); the literal bar notation is refuted at `n = 1`,
   `λ = 1` in `eq_2_5_literal_counterexample`.
-/

public section

namespace Papers.arxiv_2206_02758

/-! ### 1. Telescoping Vertical Sums, Hockey-Stick Identity, and Binomial Convolutions -/

section TelescopingAndBinomial

/-- Telescoping vertical sum identity: if `w (i - 1) = u i + w i` for `1 ≤ i < l` and
`w (l - 1) = u l` with `1 ≤ l`, then `w 0 = ∑ i ∈ Finset.Icc 1 l, u i`. -/
theorem telescoping_vertical_sum {R : Type*} [AddCommMonoid R] (u w : ℕ → R) (l : ℕ)
    (hl : 1 ≤ l) (hstep : ∀ i, 1 ≤ i → i < l → w (i - 1) = u i + w i)
    (hbase : w (l - 1) = u l) :
    w 0 = ∑ i ∈ Finset.Icc 1 l, u i := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : l ≠ 0)
  clear hl
  induction m generalizing u w with
  | zero => simpa using hbase
  | succ m ih =>
    have hw0 : w 0 = u 1 + w 1 := hstep 1 (le_refl 1) (by omega)
    have hshift : w 1 = ∑ i ∈ Finset.Icc 1 (m + 1), u (i + 1) := by
      refine ih (fun i ↦ u (i + 1)) (fun i ↦ w (i + 1)) (fun i hi1 him ↦ ?_) (by simpa using hbase)
      have h := hstep (i + 1) (by omega) (by omega)
      rw [Nat.add_sub_cancel] at h
      rwa [Nat.sub_add_cancel hi1]
    have hsum :
        ∑ i ∈ Finset.Icc 1 (m + 1 + 1), u i = u 1 + ∑ i ∈ Finset.Icc 1 (m + 1), u (i + 1) := by
      rw [← Finset.insert_Icc_add_one_left_eq_Icc (by omega : 1 ≤ m + 1 + 1),
        Finset.sum_insert (by simp)]
      congr 1
      refine Finset.sum_bij (fun x _ ↦ x - 1) ?_ ?_ ?_ ?_
      · intro x hx; simp only [Finset.mem_Icc] at hx ⊢; omega
      · intro x₁ hx₁ x₂ hx₂ h; simp only [Finset.mem_Icc] at hx₁ hx₂; omega
      · intro y hy; refine ⟨y + 1, ?_, by omega⟩; simp only [Finset.mem_Icc] at hy ⊢; omega
      · intro x hx; simp only [Finset.mem_Icc] at hx; congr 1; omega
    rw [hw0, hshift, hsum]

/-- Hockey-stick and puck identity on inclusive intervals: for `1 ≤ k ≤ n`,
`n.choose k = ∑ l ∈ Finset.Icc (k - 1) (n - 1), l.choose (k - 1)`. -/
theorem hockey_stick_choose (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) :
    n.choose k = ∑ l ∈ Finset.Icc (k - 1) (n - 1), l.choose (k - 1) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  simpa using (Nat.sum_Icc_choose m j).symm

/-- Master binomial convolution identity: for all `d, N, B : ℕ`,
`∑ r ∈ Finset.range (N + 1), (N - r + d).choose d * r.choose B = (N + d + 1).choose (B + d + 1)`. -/
theorem sum_choose_add_mul_choose (d N B : ℕ) :
    ∑ r ∈ Finset.range (N + 1), (N - r + d).choose d * r.choose B =
      (N + d + 1).choose (B + d + 1) := by
  induction d generalizing N with
  | zero =>
    simp only [add_zero, Nat.choose_zero_right, one_mul]
    induction N with
    | zero =>
      rcases B with _ | B
      · simp
      · simp [Nat.choose_eq_zero_of_lt (by omega : 1 < B + 1 + 1)]
    | succ N ih => rw [Finset.sum_range_succ, ih, add_comm, ← Nat.choose_succ_succ']
  | succ d ih =>
    induction N with
    | zero =>
      simp only [Finset.sum_range_one, Nat.sub_zero, zero_add]
      rcases B with _ | B
      · simp
      · rw [Nat.choose_zero_succ, mul_zero,
          Nat.choose_eq_zero_of_lt (by omega : d + 1 + 1 < B + 1 + (d + 1) + 1)]
    | succ N ihN =>
      have hstep :
          ∑ r ∈ Finset.range (N + 1 + 1), (N + 1 - r + (d + 1)).choose (d + 1) * r.choose B =
            ∑ r ∈ Finset.range (N + 1), (N - r + (d + 1)).choose (d + 1) * r.choose B +
              ∑ r ∈ Finset.range (N + 1 + 1), (N + 1 - r + d).choose d * r.choose B := by
        rw [Finset.sum_range_succ (f := fun r ↦ (N + 1 - r + (d + 1)).choose (d + 1) * r.choose B),
          Finset.sum_range_succ (f := fun r ↦ (N + 1 - r + d).choose d * r.choose B)]
        simp only [Nat.sub_self, zero_add, Nat.choose_self, one_mul]
        have hsum :
            ∑ r ∈ Finset.range (N + 1), (N + 1 - r + (d + 1)).choose (d + 1) * r.choose B =
              ∑ r ∈ Finset.range (N + 1),
                ((N + 1 - r + d).choose d + (N - r + (d + 1)).choose (d + 1)) * r.choose B := by
          refine Finset.sum_congr rfl fun r hr ↦ ?_
          have hrle : r ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
          rw [show N + 1 - r + (d + 1) = (N - r + d + 1) + 1 by omega,
            show N + 1 - r + d = N - r + d + 1 by omega,
            show N - r + (d + 1) = N - r + d + 1 by omega, Nat.choose_succ_succ']
        rw [hsum]
        simp only [add_mul, Finset.sum_add_distrib]
        ac_rfl
      rw [hstep, ihN, ih (N + 1), show N + 1 + d + 1 = N + (d + 1) + 1 by omega,
        show B + (d + 1) + 1 = (B + d + 1) + 1 by omega,
        show N + 1 + (d + 1) + 1 = (N + (d + 1) + 1) + 1 by omega, add_comm,
        ← Nat.choose_succ_succ']

end TelescopingAndBinomial

/-! ### 2. Vertically-Recurrent Entries, Matrices, and Bell Riordan Bridge -/

section VerticallyRecurrentEntries

variable {R : Type*} [Semiring R]

/-- Entries of the infinite vertically-recurrent array associated with `Λ : ℕ → R`: column `0` is
`Λ`, row `0` vanishes in positive columns, and row `m + 1`, column `k + 1` satisfies
`∑ l ∈ Finset.Icc k m, Λ (m - l) * vertRecurrentEntry Λ l k`. -/
def vertRecurrentEntry (Λ : ℕ → R) : ℕ → ℕ → R
  | i, 0 => Λ i
  | 0, _ + 1 => 0
  | m + 1, k + 1 => ∑ l ∈ Finset.Icc k m, Λ (m - l) * vertRecurrentEntry Λ l k

/-- Definitional unfolding of `vertRecurrentEntry`. -/
theorem vertRecurrentEntry_def (Λ : ℕ → R) (i j : ℕ) :
    vertRecurrentEntry Λ i j =
      match i, j with
      | i, 0 => Λ i
      | 0, _ + 1 => 0
      | m + 1, k + 1 => ∑ l ∈ Finset.Icc k m, Λ (m - l) * vertRecurrentEntry Λ l k := by
  cases i <;> cases j <;> rfl

@[simp, grind =]
theorem vertRecurrentEntry_zero_right (Λ : ℕ → R) (i : ℕ) :
    vertRecurrentEntry Λ i 0 = Λ i := by cases i <;> rfl

@[simp, grind =]
theorem vertRecurrentEntry_zero_left_succ (Λ : ℕ → R) (k : ℕ) :
    vertRecurrentEntry Λ 0 (k + 1) = 0 := by rfl

@[simp, grind =]
theorem vertRecurrentEntry_succ_succ (Λ : ℕ → R) (m k : ℕ) :
    vertRecurrentEntry Λ (m + 1) (k + 1) =
      ∑ l ∈ Finset.Icc k m, Λ (m - l) * vertRecurrentEntry Λ l k := by rfl

/-- Entries strictly above the main diagonal vanish: `vertRecurrentEntry Λ i j = 0` for `i < j`. -/
theorem vertRecurrentEntry_eq_zero_of_lt (Λ : ℕ → R) {i j : ℕ} (hij : i < j) :
    vertRecurrentEntry Λ i j = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  cases i with
  | zero => rfl
  | succ m => rw [vertRecurrentEntry_succ_succ, Finset.Icc_eq_empty (by omega), Finset.sum_empty]

/-- Diagonal evaluation: `vertRecurrentEntry Λ k k = Λ 0 ^ (k + 1)`. -/
@[simp, grind =]
theorem vertRecurrentEntry_diag (Λ : ℕ → R) (k : ℕ) :
    vertRecurrentEntry Λ k k = Λ 0 ^ (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [vertRecurrentEntry_succ_succ, Finset.Icc_self, Finset.sum_singleton, Nat.sub_self, ih,
      ← pow_succ']

/-- Normalized diagonal evaluation: when `Λ 0 = 1`, `vertRecurrentEntry Λ k k = 1`. -/
theorem vertRecurrentEntry_diag_of_zero_eq_one {Λ : ℕ → R} (hΛ : Λ 0 = 1) (k : ℕ) :
    vertRecurrentEntry Λ k k = 1 := by rw [vertRecurrentEntry_diag, hΛ, one_pow]

/-- Generalized hockey-stick recurrence on inclusive intervals: for `1 ≤ k ≤ n`,
`vertRecurrentEntry Λ n k = ∑ l ∈ Finset.Icc (k - 1) (n - 1), Λ (n - 1 - l) *
  vertRecurrentEntry Λ l (k - 1)`. -/
theorem vertRecurrentEntry_eq_sum_Icc (Λ : ℕ → R) {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    vertRecurrentEntry Λ n k =
      ∑ l ∈ Finset.Icc (k - 1) (n - 1), Λ (n - 1 - l) * vertRecurrentEntry Λ l (k - 1) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  simp

/-- Vertically-recurrent entries for the constant sequence `fun _ ↦ 1` coincide with Pascal's
triangle `(i.choose j : R)` on and below the diagonal and `0` above it. -/
theorem vertRecurrentEntry_const_one (i j : ℕ) :
    vertRecurrentEntry (fun _ ↦ (1 : R)) i j = if j ≤ i then (i.choose j : R) else 0 := by
  induction j generalizing i with
  | zero => simp
  | succ k ih =>
    by_cases hki : k + 1 ≤ i
    · rw [ite_eq_left hki, vertRecurrentEntry_eq_sum_Icc _ (by omega) hki,
        hockey_stick_choose i (k + 1) (by omega) hki]
      simp only [Nat.add_sub_cancel, one_mul, Nat.cast_sum]
      exact Finset.sum_congr rfl fun l hl ↦ by rw [ih l, ite_eq_left (Finset.mem_Icc.mp hl).1]
    · rw [ite_eq_right hki, vertRecurrentEntry_eq_zero_of_lt _ (by omega)]

/-- The `(n + 1) × (n + 1)` vertically-recurrent matrix `V_n[Λ]` associated with `Λ : ℕ → R`. -/
def vertRecurrentMatrix (n : ℕ) (Λ : ℕ → R) : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  Matrix.of fun i j ↦ vertRecurrentEntry Λ i.1 j.1

/-- Unfolding formula for `vertRecurrentMatrix`. -/
theorem vertRecurrentMatrix_def (n : ℕ) (Λ : ℕ → R) :
    vertRecurrentMatrix n Λ = Matrix.of fun i j ↦ vertRecurrentEntry Λ i.1 j.1 := by rfl

@[simp, grind =]
theorem vertRecurrentMatrix_apply (n : ℕ) (Λ : ℕ → R) (i j : Fin (n + 1)) :
    vertRecurrentMatrix n Λ i j = vertRecurrentEntry Λ i.1 j.1 := by rfl

/-- Column `0` of `vertRecurrentMatrix n Λ` evaluates to `Λ`. -/
theorem vertRecurrentMatrix_col_zero (n : ℕ) (Λ : ℕ → R) (i : Fin (n + 1)) :
    vertRecurrentMatrix n Λ i 0 = Λ i.1 := by simp

/-- Entries strictly above the main diagonal of `vertRecurrentMatrix n Λ` vanish. -/
theorem vertRecurrentMatrix_eq_zero_of_lt (n : ℕ) (Λ : ℕ → R) {i j : Fin (n + 1)} (hij : i < j) :
    vertRecurrentMatrix n Λ i j = 0 :=
  vertRecurrentEntry_eq_zero_of_lt Λ hij

/-- Every vertically-recurrent matrix `vertRecurrentMatrix n Λ` is lower triangular. -/
theorem isLowerTriangular_vertRecurrentMatrix (n : ℕ) (Λ : ℕ → R) :
    (vertRecurrentMatrix n Λ).IsLowerTriangular :=
  fun _ _ hij ↦ vertRecurrentEntry_eq_zero_of_lt Λ (OrderDual.toDual_lt_toDual.mp hij)

/-- Main-diagonal entries of `vertRecurrentMatrix n Λ` equal `Λ 0 ^ (k + 1)`. -/
theorem vertRecurrentMatrix_diag (n : ℕ) (Λ : ℕ → R) (k : Fin (n + 1)) :
    vertRecurrentMatrix n Λ k k = Λ 0 ^ (k.1 + 1) :=
  vertRecurrentEntry_diag Λ k.1

/-- When `Λ 0 = 1`, every main-diagonal entry of `vertRecurrentMatrix n Λ` equals `1`. -/
theorem vertRecurrentMatrix_diag_of_zero_eq_one {n : ℕ} {Λ : ℕ → R} (hΛ : Λ 0 = 1)
    (k : Fin (n + 1)) : vertRecurrentMatrix n Λ k k = 1 :=
  vertRecurrentEntry_diag_of_zero_eq_one hΛ k.1

end VerticallyRecurrentEntries

section VerticallyRecurrentCommRing

variable {R : Type*} [CommRing R]

/-- Determinant of a normalized vertically-recurrent matrix: when `Λ 0 = 1`,
`(vertRecurrentMatrix n Λ).det = 1`. -/
theorem det_vertRecurrentMatrix_of_zero_eq_one (n : ℕ) {Λ : ℕ → R} (hΛ : Λ 0 = 1) :
    (vertRecurrentMatrix n Λ).det = 1 := by
  rw [Matrix.det_of_isLowerTriangular _ (isLowerTriangular_vertRecurrentMatrix n Λ)]
  exact Finset.prod_eq_one fun i _ ↦ vertRecurrentMatrix_diag_of_zero_eq_one hΛ i

/-- When `Λ 0 = 1`, the determinant of `vertRecurrentMatrix n Λ` is a unit in `R`. -/
theorem isUnit_det_vertRecurrentMatrix_of_zero_eq_one (n : ℕ) {Λ : ℕ → R} (hΛ : Λ 0 = 1) :
    IsUnit (vertRecurrentMatrix n Λ).det := by
  rw [det_vertRecurrentMatrix_of_zero_eq_one n hΛ]; exact isUnit_one

/-- Every Bell Riordan array `D = (g, f)` satisfying `D.f = X * D.g` has entries equal to the
vertically-recurrent entries associated with the coefficient sequence of `D.g`. -/
theorem entry_eq_vertRecurrentEntry_of_bell (D : Combinatorics.RiordanArray R)
    (hbell : D.f = PowerSeries.X * D.g) (i j : ℕ) :
    D.entry i j = vertRecurrentEntry (fun m ↦ PowerSeries.coeff m D.g) i j := by
  induction j generalizing i with
  | zero => simp [Combinatorics.RiordanArray.entry_def]
  | succ k ih =>
    cases i with
    | zero => simpa using D.entry_eq_zero_of_lt (Nat.zero_lt_succ k)
    | succ m =>
      by_cases hkm : k ≤ m
      · have hmul : D.g * D.f ^ (k + 1) = PowerSeries.X * (D.g * (D.g * D.f ^ k)) := by
          rw [pow_succ', hbell]; ring
        rw [Combinatorics.RiordanArray.entry_def, hmul, PowerSeries.coeff_succ_X_mul,
          PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ fun a b ↦
            PowerSeries.coeff a D.g * PowerSeries.coeff b (D.g * D.f ^ k)]
        simp_rw [← Combinatorics.RiordanArray.entry_def, ih]
        rw [vertRecurrentEntry_succ_succ]
        have hflip :
            ∑ a ∈ Finset.range (m + 1),
              PowerSeries.coeff a D.g *
                vertRecurrentEntry (fun r ↦ PowerSeries.coeff r D.g) (m - a) k =
            ∑ l ∈ Finset.range (m + 1),
              PowerSeries.coeff (m - l) D.g *
                vertRecurrentEntry (fun r ↦ PowerSeries.coeff r D.g) l k := by
          refine Finset.sum_bij (fun a _ ↦ m - a) ?_ ?_ ?_ ?_
          · intro a ha; simp only [Finset.mem_range] at ha ⊢; omega
          · intro a₁ ha₁ a₂ ha₂ h; simp only [Finset.mem_range] at ha₁ ha₂; omega
          · intro l hl; refine ⟨m - l, ?_, ?_⟩ <;> simp only [Finset.mem_range] at hl ⊢ <;> omega
          · intro a ha; rw [Nat.sub_sub_self (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha))]
        rw [hflip]
        symm
        refine Finset.sum_subset (fun l hl ↦ ?_) fun l hl1 hl2 ↦ ?_
        · exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hl).2)
        · have hlm : l ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl1)
          have hlk : l < k := by
            simp only [Finset.mem_Icc, not_and_or, not_le] at hl2
            rcases hl2 with hlk | hml
            · exact hlk
            · omega
          rw [vertRecurrentEntry_eq_zero_of_lt _ hlk, mul_zero]
      · rw [D.entry_eq_zero_of_lt (by omega), vertRecurrentEntry_eq_zero_of_lt _ (by omega)]

/-- Leading principal submatrices of any Bell Riordan array `D = (g, X * g)` coincide with the
vertically-recurrent matrices `vertRecurrentMatrix n (fun m ↦ PowerSeries.coeff m D.g)`. -/
theorem leadPrincipal_eq_vertRecurrentMatrix_of_bell (D : Combinatorics.RiordanArray R)
    (hbell : D.f = PowerSeries.X * D.g) (n : ℕ) :
    D.toMatrix.leadPrincipal n = vertRecurrentMatrix n (fun m ↦ PowerSeries.coeff m D.g) := by
  ext i j; simp [entry_eq_vertRecurrentEntry_of_bell D hbell]

end VerticallyRecurrentCommRing

/-! ### 3. Pascal Functional, Pascal Eliminated, and Geometric Toeplitz Matrices -/

section PascalMatrices

variable {R : Type*} [Semiring R]

/-- The `(n + 1) × (n + 1)` Pascal functional matrix `P_n[x]`, with `(i, j)`-entry
`(i.choose j : R) * x ^ (i - j)` for `j ≤ i` and `0` for `i < j`. -/
def pascalFunctionalMatrix (n : ℕ) (x : R) : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  Matrix.of fun i j ↦ if j ≤ i then (i.1.choose j.1 : R) * x ^ (i.1 - j.1) else 0

/-- Unfolding formula for `pascalFunctionalMatrix`. -/
theorem pascalFunctionalMatrix_def (n : ℕ) (x : R) :
    pascalFunctionalMatrix n x =
      Matrix.of fun i j ↦ if j ≤ i then (i.1.choose j.1 : R) * x ^ (i.1 - j.1) else 0 := by rfl

@[simp, grind =]
theorem pascalFunctionalMatrix_apply (n : ℕ) (x : R) (i j : Fin (n + 1)) :
    pascalFunctionalMatrix n x i j =
      if j ≤ i then (i.1.choose j.1 : R) * x ^ (i.1 - j.1) else 0 := by rfl

/-- Every Pascal functional matrix `pascalFunctionalMatrix n x` is lower triangular. -/
theorem isLowerTriangular_pascalFunctionalMatrix (n : ℕ) (x : R) :
    (pascalFunctionalMatrix n x).IsLowerTriangular := fun _ _ hij ↦ by
  simp [not_le.mpr (OrderDual.toDual_lt_toDual.mp hij)]

/-- Every main-diagonal entry of `pascalFunctionalMatrix n x` equals `1`. -/
theorem pascalFunctionalMatrix_diag (n : ℕ) (x : R) (i : Fin (n + 1)) :
    pascalFunctionalMatrix n x i i = 1 := by simp

/-- Evaluating `pascalFunctionalMatrix n x` at `x = 0` yields the identity matrix `1`. -/
@[simp]
theorem pascalFunctionalMatrix_zero (n : ℕ) : pascalFunctionalMatrix n (0 : R) = 1 := by
  ext i j
  rw [pascalFunctionalMatrix_apply, Matrix.one_apply]
  by_cases hji : j ≤ i
  · rw [ite_eq_left hji]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : i.1 - j.1 ≠ 0 := by
        have hlt : j.1 < i.1 := lt_of_le_of_ne hji (fun h ↦ hij (Fin.ext h.symm)); omega
      rw [zero_pow hne, mul_zero, ite_eq_right hij]
  · rw [ite_eq_right hji, ite_eq_right (fun h : i = j ↦ hji (h ▸ le_rfl))]

end PascalMatrices

section PascalMatrixDef

/-- The `(n + 1) × (n + 1)` Pascal matrix `P_n = P_n[1]` over `R`. -/
def pascalMatrix (n : ℕ) (R : Type*) [Semiring R] : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  pascalFunctionalMatrix n (1 : R)

/-- Unfolding formula for `pascalMatrix`. -/
theorem pascalMatrix_def (n : ℕ) (R : Type*) [Semiring R] :
    pascalMatrix n R = pascalFunctionalMatrix n (1 : R) := by rfl

@[simp, grind =]
theorem pascalMatrix_apply {R : Type*} [Semiring R] (n : ℕ) (i j : Fin (n + 1)) :
    pascalMatrix n R i j = if j ≤ i then (i.1.choose j.1 : R) else 0 := by
  simp [pascalMatrix_def]

/-- The vertically-recurrent matrix associated with `fun _ ↦ 1` is `pascalMatrix n R`. -/
theorem vertRecurrentMatrix_const_one {R : Type*} [Semiring R] (n : ℕ) :
    vertRecurrentMatrix n (fun _ ↦ (1 : R)) = pascalMatrix n R := by
  ext i j; simp [vertRecurrentEntry_const_one]

end PascalMatrixDef

section PascalEliminatedAndGeomToeplitz

variable {R : Type*} [Semiring R]

/-- The `(n + 1) × (n + 1)` Pascal `k`-eliminated functional matrix `P_{n,k}[x]`, with
`(i, j)`-entry `((i + k).choose (j + k) : R) * x ^ (i - j)` for `j ≤ i` and `0` for `i < j`. -/
def pascalEliminatedMatrix (n k : ℕ) (x : R) : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  Matrix.of fun i j ↦
    if j ≤ i then ((i.1 + k).choose (j.1 + k) : R) * x ^ (i.1 - j.1) else 0

/-- Unfolding formula for `pascalEliminatedMatrix`. -/
theorem pascalEliminatedMatrix_def (n k : ℕ) (x : R) :
    pascalEliminatedMatrix n k x =
      Matrix.of fun i j ↦
        if j ≤ i then ((i.1 + k).choose (j.1 + k) : R) * x ^ (i.1 - j.1) else 0 := by rfl

@[simp, grind =]
theorem pascalEliminatedMatrix_apply (n k : ℕ) (x : R) (i j : Fin (n + 1)) :
    pascalEliminatedMatrix n k x i j =
      if j ≤ i then ((i.1 + k).choose (j.1 + k) : R) * x ^ (i.1 - j.1) else 0 := by rfl

@[simp]
theorem pascalEliminatedMatrix_zero_elim (n : ℕ) (x : R) :
    pascalEliminatedMatrix n 0 x = pascalFunctionalMatrix n x := by ext i j; simp

/-- The `(n + 1) × (n + 1)` lower-triangular geometric Toeplitz matrix `S_n[x]`, with
`(i, j)`-entry `x ^ (i - j)` for `j ≤ i` and `0` for `i < j`. -/
def geomToeplitzMatrix (n : ℕ) (x : R) : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  Matrix.of fun i j ↦ if j ≤ i then x ^ (i.1 - j.1) else 0

/-- Unfolding formula for `geomToeplitzMatrix`. -/
theorem geomToeplitzMatrix_def (n : ℕ) (x : R) :
    geomToeplitzMatrix n x = Matrix.of fun i j ↦ if j ≤ i then x ^ (i.1 - j.1) else 0 := by rfl

@[simp, grind =]
theorem geomToeplitzMatrix_apply (n : ℕ) (x : R) (i j : Fin (n + 1)) :
    geomToeplitzMatrix n x i j = if j ≤ i then x ^ (i.1 - j.1) else 0 := by rfl

private lemma sum_fin_mul_eq_sum_Icc {n : ℕ} {A B : Matrix (Fin (n + 1)) (Fin (n + 1)) R}
    (hA : A.IsLowerTriangular) (hB : B.IsLowerTriangular) {i j : Fin (n + 1)}
    (f : ℕ → R) (hf : ∀ k (hk : k < n + 1), j.1 ≤ k → k ≤ i.1 → A i ⟨k, hk⟩ * B ⟨k, hk⟩ j = f k) :
    ∑ k : Fin (n + 1), A i k * B k j = ∑ k ∈ Finset.Icc j.1 i.1, f k := by
  rw [Finset.sum_fin_eq_sum_range]; symm
  refine Finset.sum_bij_ne_zero (fun k _ _ ↦ k) ?_ (fun _ _ _ _ _ _ h ↦ h) ?_ ?_
  · intro k hk _; exact Finset.mem_range.mpr (lt_of_le_of_lt (Finset.mem_Icc.mp hk).2 i.isLt)
  · intro k hk hne
    have hklt : k < n + 1 := Finset.mem_range.mp hk
    rw [dite_eq_left hklt] at hne
    have hjk : j.1 ≤ k := by
      by_contra h
      rw [hB (OrderDual.toDual_lt_toDual.mpr (lt_of_not_ge h)), mul_zero] at hne; exact hne rfl
    have hki : k ≤ i.1 := by
      by_contra h
      rw [hA (OrderDual.toDual_lt_toDual.mpr (lt_of_not_ge h)), zero_mul] at hne; exact hne rfl
    exact ⟨k, Finset.mem_Icc.mpr ⟨hjk, hki⟩, by rwa [← hf k hklt hjk hki], rfl⟩
  · intro k hk _
    have hklt : k < n + 1 := lt_of_le_of_lt (Finset.mem_Icc.mp hk).2 i.isLt
    rw [dite_eq_left hklt, hf k hklt (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2]

theorem isLowerTriangular_geomToeplitzMatrix (n : ℕ) (x : R) :
    (geomToeplitzMatrix n x).IsLowerTriangular := fun _ _ hij ↦ by
  simp [not_le.mpr (OrderDual.toDual_lt_toDual.mp hij)]

end PascalEliminatedAndGeomToeplitz

section PascalCommSemiring

variable {R : Type*} [CommSemiring R]

/-- Vertically-recurrent entries for `fun m ↦ x ^ m` evaluate to `(i.choose j : R) * x ^ (i - j)`
for `j ≤ i` and `0` for `i < j`. -/
theorem vertRecurrentEntry_geom (x : R) (i j : ℕ) :
    vertRecurrentEntry (fun m ↦ x ^ m) i j =
      if j ≤ i then (i.choose j : R) * x ^ (i - j) else 0 := by
  induction j generalizing i with
  | zero => simp
  | succ k ih =>
    by_cases hki : k + 1 ≤ i
    · rw [ite_eq_left hki, vertRecurrentEntry_eq_sum_Icc _ (by omega) hki,
        hockey_stick_choose i (k + 1) (by omega) hki]
      simp only [Nat.add_sub_cancel, Nat.cast_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      have hkl : k ≤ l := (Finset.mem_Icc.mp hl).1
      have hli : l ≤ i - 1 := (Finset.mem_Icc.mp hl).2
      rw [ih l, ite_eq_left hkl, mul_left_comm, ← pow_add]
      congr 2; omega
    · rw [ite_eq_right hki, vertRecurrentEntry_eq_zero_of_lt _ (by omega)]

/-- The vertically-recurrent matrix associated with `fun m ↦ x ^ m` is `pascalFunctionalMatrix n x`.
-/
theorem vertRecurrentMatrix_geom (n : ℕ) (x : R) :
    vertRecurrentMatrix n (fun m ↦ x ^ m) = pascalFunctionalMatrix n x := by
  ext i j; simp [vertRecurrentEntry_geom]

/-- Exponential addition law for Pascal functional matrices:
`pascalFunctionalMatrix n x * pascalFunctionalMatrix n y = pascalFunctionalMatrix n (x + y)`. -/
theorem pascalFunctionalMatrix_mul (n : ℕ) (x y : R) :
    pascalFunctionalMatrix n x * pascalFunctionalMatrix n y =
      pascalFunctionalMatrix n (x + y) := by
  ext i j
  by_cases hji : j ≤ i
  · rw [Matrix.mul_apply, pascalFunctionalMatrix_apply, ite_eq_left hji,
      sum_fin_mul_eq_sum_Icc (isLowerTriangular_pascalFunctionalMatrix n x)
        (isLowerTriangular_pascalFunctionalMatrix n y)
        (fun k ↦ ((i.1.choose k : R) * x ^ (i.1 - k)) * ((k.choose j.1 : R) * y ^ (k - j.1)))
        (fun k _ hjk hki ↦ by
          simp only [pascalFunctionalMatrix_apply, Fin.le_def]
          rw [ite_eq_left hki, ite_eq_left hjk])]
    have hshift :
        ∑ k ∈ Finset.Icc j.1 i.1,
          ((i.1.choose k : R) * x ^ (i.1 - k)) * ((k.choose j.1 : R) * y ^ (k - j.1)) =
        ∑ r ∈ Finset.range (i.1 - j.1 + 1),
          (i.1.choose (j.1 + r) : R) * x ^ (i.1 - (j.1 + r)) *
            (((j.1 + r).choose j.1 : R) * y ^ r) := by
      refine Finset.sum_bij (fun k _ ↦ k - j.1) ?_ ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢; omega
      · intro k₁ hk₁ k₂ hk₂ h; simp only [Finset.mem_Icc] at hk₁ hk₂; omega
      · intro r hr; refine ⟨j.1 + r, ?_, by omega⟩
        simp only [Finset.mem_range, Finset.mem_Icc] at hr ⊢; omega
      · intro k hk; rw [Nat.add_sub_of_le (Finset.mem_Icc.mp hk).1, mul_assoc]
    rw [hshift, add_comm x y, add_pow y x (i.1 - j.1), Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hrle : r ≤ i.1 - j.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hchoose :
        i.1.choose (j.1 + r) * (j.1 + r).choose j.1 = i.1.choose j.1 * (i.1 - j.1).choose r := by
      simpa [Nat.add_sub_cancel_left] using
        Nat.choose_mul (n := i.1) (k := j.1 + r) (s := j.1) (Nat.le_add_right j.1 r)
    calc
      (i.1.choose (j.1 + r) : R) * x ^ (i.1 - (j.1 + r)) * (((j.1 + r).choose j.1 : R) * y ^ r)
          = ((i.1.choose (j.1 + r) * (j.1 + r).choose j.1 : ℕ) : R) *
              (x ^ (i.1 - (j.1 + r)) * y ^ r) := by push_cast; ring
      _ = ((i.1.choose j.1 * (i.1 - j.1).choose r : ℕ) : R) *
            (x ^ (i.1 - j.1 - r) * y ^ r) := by
          rw [hchoose, show i.1 - (j.1 + r) = i.1 - j.1 - r by omega]
      _ = (i.1.choose j.1 : R) * (y ^ r * x ^ (i.1 - j.1 - r) * ((i.1 - j.1).choose r : R)) := by
          push_cast; ring
  · have hlt : OrderDual.toDual j < OrderDual.toDual i :=
      OrderDual.toDual_lt_toDual.mpr (lt_of_not_ge hji)
    rw [((isLowerTriangular_pascalFunctionalMatrix n x).mul
      (isLowerTriangular_pascalFunctionalMatrix n y)) hlt,
      isLowerTriangular_pascalFunctionalMatrix n (x + y) hlt]

/-- Power law for Pascal functional matrices:
`(pascalFunctionalMatrix n x) ^ m = pascalFunctionalMatrix n ((m : R) * x)`. -/
theorem pascalFunctionalMatrix_pow (n : ℕ) (x : R) (m : ℕ) :
    pascalFunctionalMatrix n x ^ m = pascalFunctionalMatrix n ((m : R) * x) := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, ih, pascalFunctionalMatrix_mul]; congr 1; push_cast; ring

/-- Product of `geomToeplitzMatrix n x` and `pascalFunctionalMatrix n x` equals the `1`-eliminated
Pascal functional matrix `pascalEliminatedMatrix n 1 x`. -/
theorem geomToeplitzMatrix_mul_pascalFunctionalMatrix (n : ℕ) (x : R) :
    geomToeplitzMatrix n x * pascalFunctionalMatrix n x = pascalEliminatedMatrix n 1 x := by
  ext i j
  by_cases hji : j ≤ i
  · rw [Matrix.mul_apply, pascalEliminatedMatrix_apply, ite_eq_left hji,
      sum_fin_mul_eq_sum_Icc (isLowerTriangular_geomToeplitzMatrix n x)
        (isLowerTriangular_pascalFunctionalMatrix n x)
        (fun k ↦ x ^ (i.1 - k) * ((k.choose j.1 : R) * x ^ (k - j.1)))
        (fun k _ hjk hki ↦ by
          simp only [geomToeplitzMatrix_apply, pascalFunctionalMatrix_apply, Fin.le_def]
          rw [ite_eq_left hki, ite_eq_left hjk])]
    have hpow_sum :
        ∑ k ∈ Finset.Icc j.1 i.1, x ^ (i.1 - k) * ((k.choose j.1 : R) * x ^ (k - j.1)) =
          (∑ k ∈ Finset.Icc j.1 i.1, (k.choose j.1 : R)) * x ^ (i.1 - j.1) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hjk : j.1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hki : k ≤ i.1 := (Finset.mem_Icc.mp hk).2
      rw [mul_left_comm, ← pow_add, show i.1 - k + (k - j.1) = i.1 - j.1 by omega]
    rw [hpow_sum, ← Nat.cast_sum, Nat.sum_Icc_choose i.1 j.1]
  · have hlt : OrderDual.toDual j < OrderDual.toDual i :=
      OrderDual.toDual_lt_toDual.mpr (lt_of_not_ge hji)
    rw [((isLowerTriangular_geomToeplitzMatrix n x).mul
      (isLowerTriangular_pascalFunctionalMatrix n x)) hlt,
      pascalEliminatedMatrix_apply, ite_eq_right hji]

end PascalCommSemiring

section PascalCommRing

variable {R : Type*} [CommRing R]

/-- Multiplicative inverse identity for Pascal functional matrices:
`pascalFunctionalMatrix n x * pascalFunctionalMatrix n (-x) = 1`. -/
@[simp]
theorem pascalFunctionalMatrix_mul_neg (n : ℕ) (x : R) :
    pascalFunctionalMatrix n x * pascalFunctionalMatrix n (-x) = 1 := by
  rw [pascalFunctionalMatrix_mul, add_neg_cancel, pascalFunctionalMatrix_zero]

@[simp]
theorem neg_mul_pascalFunctionalMatrix (n : ℕ) (x : R) :
    pascalFunctionalMatrix n (-x) * pascalFunctionalMatrix n x = 1 := by
  rw [pascalFunctionalMatrix_mul, neg_add_cancel, pascalFunctionalMatrix_zero]

/-- Nonsingular inverse of a Pascal functional matrix:
`(pascalFunctionalMatrix n x)⁻¹ = pascalFunctionalMatrix n (-x)`. -/
@[simp]
theorem pascalFunctionalMatrix_inv (n : ℕ) (x : R) :
    (pascalFunctionalMatrix n x)⁻¹ = pascalFunctionalMatrix n (-x) :=
  Matrix.inv_eq_right_inv (pascalFunctionalMatrix_mul_neg n x)

/-- Concrete `4 × 4` Pascal matrix evaluation for `n = 3` and `Λ = fun _ ↦ (1 : ℤ)`. -/
theorem vertRecurrentMatrix_three_const_one_int :
    vertRecurrentMatrix 3 (fun _ ↦ (1 : ℤ)) =
      Matrix.of ![![1, 0, 0, 0], ![1, 1, 0, 0], ![1, 2, 1, 0], ![1, 3, 3, 1]] := by
  ext i j; rw [vertRecurrentMatrix_const_one, pascalMatrix_apply]
  fin_cases i <;> fin_cases j <;> decide

/-- Concrete `4 × 4` Pascal functional matrix evaluation for `n = 3` and `Λ_m = 2 ^ m` over `ℤ`. -/
theorem vertRecurrentMatrix_three_pow_two_int :
    vertRecurrentMatrix 3 (fun m ↦ (2 : ℤ) ^ m) =
      Matrix.of ![![1, 0, 0, 0], ![2, 1, 0, 0], ![4, 4, 1, 0], ![8, 12, 6, 1]] := by
  ext i j; rw [vertRecurrentMatrix_geom, pascalFunctionalMatrix_apply]
  fin_cases i <;> fin_cases j <;> decide

end PascalCommRing

/-! ### 4. Lower-Triangular Toeplitz Matrices, Toeplitz-Block Matrices, and Decompositions -/

section ToeplitzDefs

/-- The `(n + 1) × (n + 1)` lower-triangular Toeplitz matrix `T_n[Λ]`, with `(i, j)`-entry
`Λ (i - j)` for `j ≤ i` and `0` for `i < j`. -/
def lowerToeplitzMatrix {R : Type*} [Zero R] (n : ℕ) (Λ : ℕ → R) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  Matrix.of fun i j ↦ if j ≤ i then Λ (i.1 - j.1) else 0

/-- Unfolding formula for `lowerToeplitzMatrix`. -/
theorem lowerToeplitzMatrix_def {R : Type*} [Zero R] (n : ℕ) (Λ : ℕ → R) :
    lowerToeplitzMatrix n Λ = Matrix.of fun i j ↦ if j ≤ i then Λ (i.1 - j.1) else 0 := by rfl

@[simp, grind =]
theorem lowerToeplitzMatrix_apply {R : Type*} [Zero R] (n : ℕ) (Λ : ℕ → R) (i j : Fin (n + 1)) :
    lowerToeplitzMatrix n Λ i j = if j ≤ i then Λ (i.1 - j.1) else 0 := by rfl

/-- Every lower-triangular Toeplitz matrix `lowerToeplitzMatrix n Λ` is lower triangular. -/
theorem isLowerTriangular_lowerToeplitzMatrix {R : Type*} [Zero R] (n : ℕ) (Λ : ℕ → R) :
    (lowerToeplitzMatrix n Λ).IsLowerTriangular := fun _ _ hij ↦ by
  simp [not_le.mpr (OrderDual.toDual_lt_toDual.mp hij)]

/-- Every main-diagonal entry of `lowerToeplitzMatrix n Λ` equals `Λ 0`. -/
theorem lowerToeplitzMatrix_diag {R : Type*} [Zero R] (n : ℕ) (Λ : ℕ → R) (i : Fin (n + 1)) :
    lowerToeplitzMatrix n Λ i i = Λ 0 := by simp

/-- Direct sum `[1] ⊕ A` of the `1 × 1` identity matrix with an `m × m` matrix `A`, reindexed to
`Matrix (Fin (m + 1)) (Fin (m + 1)) R` along `finSumFinEquiv.trans (finCongr (Nat.add_comm 1 m))`.
-/
def oneDirectSum {R : Type*} [Zero R] [One R] {m : ℕ} (A : Matrix (Fin m) (Fin m) R) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
  (Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) R) 0 0 A).reindex
    (finSumFinEquiv.trans (finCongr (Nat.add_comm 1 m)))
    (finSumFinEquiv.trans (finCongr (Nat.add_comm 1 m)))

/-- Unfolding formula for `oneDirectSum`. -/
theorem oneDirectSum_def {R : Type*} [Zero R] [One R] {m : ℕ} (A : Matrix (Fin m) (Fin m) R) :
    oneDirectSum A =
      (Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) R) 0 0 A).reindex
        (finSumFinEquiv.trans (finCongr (Nat.add_comm 1 m)))
        (finSumFinEquiv.trans (finCongr (Nat.add_comm 1 m))) := by rfl

/-- Explicit `Matrix.fromBlocks` presentation of `oneDirectSum` along the canonical equivalence
`finSumFinEquiv.trans (finCongr (Nat.add_comm 1 m))`. -/
theorem oneDirectSum_eq_reindex_fromBlocks {R : Type*} [Zero R] [One R] {m : ℕ}
    (A : Matrix (Fin m) (Fin m) R) :
    oneDirectSum A =
      (Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) R) 0 0 A).reindex
        (finSumFinEquiv.trans (finCongr (Nat.add_comm 1 m)))
        (finSumFinEquiv.trans (finCongr (Nat.add_comm 1 m))) :=
  oneDirectSum_def A

private lemma finOneSum_symm_zero (m : ℕ) :
    (finSumFinEquiv.trans (finCongr (Nat.add_comm 1 m))).symm 0 = Sum.inl 0 := by
  apply (finSumFinEquiv.trans (finCongr (Nat.add_comm 1 m))).injective; ext; simp

private lemma finOneSum_symm_succ (m : ℕ) (x : Fin m) :
    (finSumFinEquiv.trans (finCongr (Nat.add_comm 1 m))).symm x.succ = Sum.inr x := by
  apply (finSumFinEquiv.trans (finCongr (Nat.add_comm 1 m))).injective; ext; simp

@[simp, grind =]
theorem oneDirectSum_zero_zero {R : Type*} [Zero R] [One R] {m : ℕ}
    (A : Matrix (Fin m) (Fin m) R) : oneDirectSum A 0 0 = 1 := by
  rw [oneDirectSum_def, Matrix.reindex_apply, Matrix.submatrix_apply, finOneSum_symm_zero]; rfl

@[simp, grind =]
theorem oneDirectSum_zero_succ {R : Type*} [Zero R] [One R] {m : ℕ}
    (A : Matrix (Fin m) (Fin m) R) (j : Fin m) : oneDirectSum A 0 j.succ = 0 := by
  rw [oneDirectSum_def, Matrix.reindex_apply, Matrix.submatrix_apply, finOneSum_symm_zero,
    finOneSum_symm_succ]; rfl

@[simp, grind =]
theorem oneDirectSum_succ_zero {R : Type*} [Zero R] [One R] {m : ℕ}
    (A : Matrix (Fin m) (Fin m) R) (i : Fin m) : oneDirectSum A i.succ 0 = 0 := by
  rw [oneDirectSum_def, Matrix.reindex_apply, Matrix.submatrix_apply, finOneSum_symm_succ,
    finOneSum_symm_zero]; rfl

@[simp, grind =]
theorem oneDirectSum_succ_succ {R : Type*} [Zero R] [One R] {m : ℕ}
    (A : Matrix (Fin m) (Fin m) R) (i j : Fin m) : oneDirectSum A i.succ j.succ = A i j := by
  rw [oneDirectSum_def, Matrix.reindex_apply, Matrix.submatrix_apply, finOneSum_symm_succ,
    finOneSum_symm_succ]; rfl

@[simp]
theorem oneDirectSum_one {R : Type*} [Zero R] [One R] (m : ℕ) :
    oneDirectSum (1 : Matrix (Fin m) (Fin m) R) = 1 := by
  ext i j
  refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
  · simp
  · simp [(Fin.succ_ne_zero j').symm]
  · simp
  · simp [Matrix.one_apply]

/-- `oneDirectSum` distributes over matrix multiplication. -/
theorem oneDirectSum_mul {R : Type*} [Semiring R] {m : ℕ} (A B : Matrix (Fin m) (Fin m) R) :
    oneDirectSum (A * B) = oneDirectSum A * oneDirectSum B := by
  ext i j
  refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_succ]

/-- `oneDirectSum` distributes over finite list products of matrices. -/
theorem oneDirectSum_list_prod {R : Type*} [Semiring R] {m : ℕ}
    (L : List (Matrix (Fin m) (Fin m) R)) : oneDirectSum L.prod = (L.map oneDirectSum).prod := by
  induction L with
  | nil => simp
  | cons A L ih => simp [oneDirectSum_mul, ih]

/-- The `(n + 1) × (n + 1)` Toeplitz-block matrix `\overline{T}_k[Λ] = I_k ⊕ T_{n-k}[Λ]`. -/
def toeplitzBlockMatrix {R : Type*} [Zero R] [One R] (n k : ℕ) (Λ : ℕ → R) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  Matrix.of fun i j ↦
    if i.1 < k ∨ j.1 < k then (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R) i j
    else if j ≤ i then Λ (i.1 - j.1) else 0

/-- Unfolding formula for `toeplitzBlockMatrix`. -/
theorem toeplitzBlockMatrix_def {R : Type*} [Zero R] [One R] (n k : ℕ) (Λ : ℕ → R) :
    toeplitzBlockMatrix n k Λ =
      Matrix.of fun i j ↦
        if i.1 < k ∨ j.1 < k then (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R) i j
        else if j ≤ i then Λ (i.1 - j.1) else 0 := by rfl

@[simp, grind =]
theorem toeplitzBlockMatrix_apply {R : Type*} [Zero R] [One R] (n k : ℕ) (Λ : ℕ → R)
    (i j : Fin (n + 1)) :
    toeplitzBlockMatrix n k Λ i j =
      if i.1 < k ∨ j.1 < k then (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R) i j
      else if j ≤ i then Λ (i.1 - j.1) else 0 := by rfl

/-- Canonical `Matrix.fromBlocks` presentation of `toeplitzBlockMatrix n k Λ` as
`I_k ⊕ T_{n - k}[Λ]` whenever `k ≤ n`. -/
theorem toeplitzBlockMatrix_eq_reindex_fromBlocks {R : Type*} [Zero R] [One R] {n k : ℕ}
    (hk : k ≤ n) (Λ : ℕ → R) :
    toeplitzBlockMatrix n k Λ =
      (Matrix.fromBlocks (1 : Matrix (Fin k) (Fin k) R) 0 0
        (lowerToeplitzMatrix (n - k) Λ)).reindex
        (finSumFinEquiv.trans (finCongr (by omega : k + (n - k + 1) = n + 1)))
        (finSumFinEquiv.trans (finCongr (by omega : k + (n - k + 1) = n + 1))) := by
  let e : Fin k ⊕ Fin (n - k + 1) ≃ Fin (n + 1) :=
    finSumFinEquiv.trans (finCongr (by omega : k + (n - k + 1) = n + 1))
  change toeplitzBlockMatrix n k Λ =
    (Matrix.fromBlocks (1 : Matrix (Fin k) (Fin k) R) 0 0
      (lowerToeplitzMatrix (n - k) Λ)).reindex e e
  ext i j
  obtain ⟨i', rfl⟩ := e.surjective i
  obtain ⟨j', rfl⟩ := e.surjective j
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
  rcases i' with i₁ | i₂ <;> rcases j' with j₁ | j₂
  · rw [toeplitzBlockMatrix_apply, ite_eq_left (Or.inl (by simp [e]))]
    simp [Matrix.one_apply, e.injective.eq_iff]
  · rw [toeplitzBlockMatrix_apply, ite_eq_left (Or.inl (by simp [e]))]; simp [e.injective.eq_iff]
  · rw [toeplitzBlockMatrix_apply, ite_eq_left (Or.inr (by simp [e]))]; simp [e.injective.eq_iff]
  · have hnot : ¬((e (Sum.inr i₂)).1 < k ∨ (e (Sum.inr j₂)).1 < k) :=
      not_or.mpr ⟨by simp [e], by simp [e]⟩
    rw [toeplitzBlockMatrix_apply, ite_eq_right hnot]
    simp only [Matrix.fromBlocks_apply₂₂, lowerToeplitzMatrix_apply, Fin.le_def, e,
      Equiv.trans_apply, finCongr_apply, Fin.val_cast, finSumFinEquiv_apply_right, Fin.val_natAdd,
      Nat.add_le_add_iff_left, Nat.add_sub_add_left]

@[simp]
theorem toeplitzBlockMatrix_zero {R : Type*} [Zero R] [One R] (n : ℕ) (Λ : ℕ → R) :
    toeplitzBlockMatrix n 0 Λ = lowerToeplitzMatrix n Λ := by ext i j; simp

/-- At `k = n`, if `Λ 0 = 1`, `toeplitzBlockMatrix n n Λ` equals `1`. -/
theorem toeplitzBlockMatrix_self_of_zero_eq_one {R : Type*} [Zero R] [One R] (n : ℕ) {Λ : ℕ → R}
    (hΛ : Λ 0 = 1) : toeplitzBlockMatrix n n Λ = 1 := by
  ext i j
  rw [toeplitzBlockMatrix_apply]
  split_ifs with h hji
  · rfl
  · push Not at h; have hij : i = j := by ext; omega
    subst hij; simp [hΛ]
  · exact (ite_eq_right (fun heq : i = j ↦ hji (heq ▸ le_rfl))).symm

/-- Recursive direct-sum shift:
`toeplitzBlockMatrix (n + 1) (k + 1) Λ = oneDirectSum (toeplitzBlockMatrix n k Λ)`. -/
theorem toeplitzBlockMatrix_succ_eq_oneDirectSum {R : Type*} [Zero R] [One R] (n k : ℕ)
    (Λ : ℕ → R) :
    toeplitzBlockMatrix (n + 1) (k + 1) Λ = oneDirectSum (toeplitzBlockMatrix n k Λ) := by
  ext i j
  refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
  · simp
  · simp [(Fin.succ_ne_zero j').symm]
  · simp
  · simp [toeplitzBlockMatrix_apply, Matrix.one_apply]

/-- Every Toeplitz-block matrix `toeplitzBlockMatrix n k Λ` is lower triangular. -/
theorem isLowerTriangular_toeplitzBlockMatrix {R : Type*} [Zero R] [One R] (n k : ℕ) (Λ : ℕ → R) :
    (toeplitzBlockMatrix n k Λ).IsLowerTriangular := by
  intro i j hij
  have hlt : i < j := OrderDual.toDual_lt_toDual.mp hij
  rw [toeplitzBlockMatrix_apply]
  split_ifs with h hji
  · simp [ne_of_lt hlt]
  · exact absurd hji (not_le.mpr hlt)
  · rfl

theorem toeplitzBlockMatrix_diag_of_zero_eq_one {R : Type*} [Zero R] [One R] (n k : ℕ)
    {Λ : ℕ → R} (hΛ : Λ 0 = 1) (i : Fin (n + 1)) : toeplitzBlockMatrix n k Λ i i = 1 := by
  rw [toeplitzBlockMatrix_apply]
  split_ifs with h hle
  · simp
  · simp [hΛ]
  · exact absurd (le_refl i) hle

end ToeplitzDefs

section ToeplitzDeterminant

variable {R : Type*} [CommRing R]

/-- When `Λ 0 = 1`, `(toeplitzBlockMatrix n k Λ).det = 1`. -/
theorem det_toeplitzBlockMatrix_of_zero_eq_one (n k : ℕ) {Λ : ℕ → R} (hΛ : Λ 0 = 1) :
    (toeplitzBlockMatrix n k Λ).det = 1 := by
  rw [Matrix.det_of_isLowerTriangular _ (isLowerTriangular_toeplitzBlockMatrix n k Λ)]
  exact Finset.prod_eq_one fun i _ ↦ toeplitzBlockMatrix_diag_of_zero_eq_one n k hΛ i

/-- When `Λ 0 = 1`, `(toeplitzBlockMatrix n k Λ).det` is a unit in `R`. -/
theorem isUnit_det_toeplitzBlockMatrix_of_zero_eq_one (n k : ℕ) {Λ : ℕ → R} (hΛ : Λ 0 = 1) :
    IsUnit (toeplitzBlockMatrix n k Λ).det := by
  rw [det_toeplitzBlockMatrix_of_zero_eq_one n k hΛ]; exact isUnit_one

end ToeplitzDeterminant

section ToeplitzDecompositions

/-- Recursive multiplicative decomposition:
`vertRecurrentMatrix (n + 1) Λ = lowerToeplitzMatrix (n + 1) Λ *
  oneDirectSum (vertRecurrentMatrix n Λ)`. -/
theorem vertRecurrentMatrix_succ_eq_mul_oneDirectSum {R : Type*} [Semiring R] (n : ℕ)
    (Λ : ℕ → R) :
    vertRecurrentMatrix (n + 1) Λ =
      lowerToeplitzMatrix (n + 1) Λ * oneDirectSum (vertRecurrentMatrix n Λ) := by
  ext i j
  refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
  · rw [Matrix.mul_apply, Fintype.sum_eq_single 0]; · simp
    intro l hl; obtain ⟨l', rfl⟩ := Fin.eq_succ_of_ne_zero hl; simp
  · rw [Matrix.mul_apply, show vertRecurrentMatrix (n + 1) Λ 0 j'.succ = 0 by simp]
    symm
    refine Finset.sum_eq_zero fun l _ ↦ Fin.cases (by simp) (fun l' ↦ ?_) l
    rw [lowerToeplitzMatrix_apply, ite_eq_right (not_le.mpr (Fin.succ_pos l')), zero_mul]
  · rw [Matrix.mul_apply, Fintype.sum_eq_single 0]; · simp
    intro l hl; obtain ⟨l', rfl⟩ := Fin.eq_succ_of_ne_zero hl; simp
  · rw [Matrix.mul_apply, vertRecurrentMatrix_apply, Fin.val_succ, Fin.val_succ,
      vertRecurrentEntry_succ_succ, Fin.sum_univ_succ]
    simp only [oneDirectSum_zero_succ, mul_zero, zero_add, oneDirectSum_succ_succ,
      vertRecurrentMatrix_apply]
    have hmat :
        ∑ l : Fin (n + 1),
          lowerToeplitzMatrix (n + 1) Λ i'.succ l.succ * vertRecurrentEntry Λ l.1 j'.1 =
        ∑ l : Fin (n + 1), lowerToeplitzMatrix n Λ i' l * vertRecurrentMatrix n Λ l j' :=
      Finset.sum_congr rfl fun l _ ↦ by simp [lowerToeplitzMatrix_apply]
    rw [hmat]
    by_cases hji : j' ≤ i'
    · rw [sum_fin_mul_eq_sum_Icc (isLowerTriangular_lowerToeplitzMatrix n Λ)
        (isLowerTriangular_vertRecurrentMatrix n Λ)
        (fun l ↦ Λ (i'.1 - l) * vertRecurrentEntry Λ l j'.1)
        (fun l _ _ hli ↦ by
          simp only [lowerToeplitzMatrix_apply, vertRecurrentMatrix_apply, Fin.le_def]
          rw [ite_eq_left hli])]
    · have hji' : i'.1 < j'.1 := lt_of_not_ge hji
      rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
      have hmul := ((isLowerTriangular_lowerToeplitzMatrix n Λ).mul
        (isLowerTriangular_vertRecurrentMatrix n Λ)) (OrderDual.toDual_lt_toDual.mpr hji')
      simpa [Matrix.mul_apply] using hmul.symm

/-- Sharp ascending Toeplitz-block product decomposition of `vertRecurrentMatrix n Λ` for
`Λ 0 = 1`: `vertRecurrentMatrix n Λ = ((List.range n).map fun k ↦ toeplitzBlockMatrix n k Λ).prod`.
-/
theorem vertRecurrentMatrix_eq_prod_toeplitzBlockMatrix {R : Type*} [Semiring R] (n : ℕ)
    {Λ : ℕ → R} (hΛ : Λ 0 = 1) :
    vertRecurrentMatrix n Λ = ((List.range n).map fun k ↦ toeplitzBlockMatrix n k Λ).prod := by
  induction n with
  | zero => ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]; simp [hΛ]
  | succ n ih =>
    rw [vertRecurrentMatrix_succ_eq_mul_oneDirectSum, ih, oneDirectSum_list_prod,
      List.range_succ_eq_map, List.map_cons, List.prod_cons, toeplitzBlockMatrix_zero,
      List.map_map, List.map_map]
    congr 3; funext k; exact (toeplitzBlockMatrix_succ_eq_oneDirectSum n k Λ).symm

/-- Ascending Toeplitz-block product decomposition over `List.range (n + 1)` when `Λ 0 = 1`. -/
theorem vertRecurrentMatrix_eq_prod_toeplitzBlockMatrix_succ {R : Type*} [Semiring R] (n : ℕ)
    {Λ : ℕ → R} (hΛ : Λ 0 = 1) :
    vertRecurrentMatrix n Λ =
      ((List.range (n + 1)).map fun k ↦ toeplitzBlockMatrix n k Λ).prod := by
  rw [List.range_succ, List.map_append, List.prod_append, List.map_singleton, List.prod_singleton,
    toeplitzBlockMatrix_self_of_zero_eq_one n hΛ, mul_one,
    vertRecurrentMatrix_eq_prod_toeplitzBlockMatrix n hΛ]

end ToeplitzDecompositions

section ToeplitzInversesAndCounterexamples

private lemma matrix_inv_list_prod {R : Type*} [CommRing R] {m : ℕ}
    {L : List (Matrix (Fin m) (Fin m) R)} (hL : ∀ A ∈ L, IsUnit A.det) :
    L.prod⁻¹ = (L.reverse.map fun A ↦ A⁻¹).prod := by
  refine Matrix.inv_eq_right_inv ?_
  induction L with
  | nil => simp
  | cons A L ih =>
    rw [List.prod_cons, List.reverse_cons, List.map_append, List.prod_append, List.map_singleton,
      List.prod_singleton, Matrix.mul_assoc, ← Matrix.mul_assoc L.prod,
      ih (fun B hB ↦ hL B (List.mem_cons_of_mem A hB)), Matrix.one_mul,
      Matrix.mul_nonsing_inv A (hL A List.mem_cons_self)]

/-- Sharp descending inverse Toeplitz-block decomposition: when `Λ 0 = 1`,
`(vertRecurrentMatrix n Λ)⁻¹ = ((List.range n).reverse.map fun k ↦
  (toeplitzBlockMatrix n k Λ)⁻¹).prod`. -/
theorem vertRecurrentMatrix_inv_eq_prod_toeplitzBlockMatrix_inv {R : Type*} [CommRing R] (n : ℕ)
    {Λ : ℕ → R} (hΛ : Λ 0 = 1) :
    (vertRecurrentMatrix n Λ)⁻¹ =
      ((List.range n).reverse.map fun k ↦ (toeplitzBlockMatrix n k Λ)⁻¹).prod := by
  rw [vertRecurrentMatrix_eq_prod_toeplitzBlockMatrix n hΛ, matrix_inv_list_prod]
  · rw [← List.map_reverse, List.map_map]; rfl
  · intro A hA; rcases List.mem_map.mp hA with ⟨k, _, rfl⟩
    exact isUnit_det_toeplitzBlockMatrix_of_zero_eq_one n k hΛ

/-- Descending inverse Toeplitz-block product over `(List.range (n + 1)).reverse` when `Λ 0 = 1`. -/
theorem vertRecurrentMatrix_inv_eq_prod_toeplitzBlockMatrix_inv_succ {R : Type*} [CommRing R]
    (n : ℕ) {Λ : ℕ → R} (hΛ : Λ 0 = 1) :
    (vertRecurrentMatrix n Λ)⁻¹ =
      ((List.range (n + 1)).reverse.map fun k ↦ (toeplitzBlockMatrix n k Λ)⁻¹).prod := by
  rw [List.range_succ, List.reverse_append, List.map_append, List.prod_append,
    List.reverse_singleton, List.map_singleton, List.prod_singleton,
    toeplitzBlockMatrix_self_of_zero_eq_one n hΛ, inv_one, Matrix.one_mul,
    vertRecurrentMatrix_inv_eq_prod_toeplitzBlockMatrix_inv n hΛ]

/-- Counterexample over `ℤ` (`n = 2`, `Λ_m = 1`) showing that neither
`\overline{T}_2[Λ] * \overline{T}_1[Λ]` nor
`\overline{T}_2[Λ] * \overline{T}_1[Λ] * \overline{T}_0[Λ]` equals `vertRecurrentMatrix 2 Λ`. -/
theorem corollary_2_5_i_literal_counterexample :
    toeplitzBlockMatrix 2 2 (fun _ ↦ (1 : ℤ)) * toeplitzBlockMatrix 2 1 (fun _ ↦ (1 : ℤ)) ≠
        vertRecurrentMatrix 2 (fun _ ↦ (1 : ℤ)) ∧
      toeplitzBlockMatrix 2 2 (fun _ ↦ (1 : ℤ)) * toeplitzBlockMatrix 2 1 (fun _ ↦ (1 : ℤ)) *
          toeplitzBlockMatrix 2 0 (fun _ ↦ (1 : ℤ)) ≠
        vertRecurrentMatrix 2 (fun _ ↦ (1 : ℤ)) := by
  constructor <;> intro h
  · have h10 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℤ ↦ M 1 0) h
    rw [vertRecurrentMatrix_const_one] at h10
    simp [Matrix.mul_apply, toeplitzBlockMatrix_apply, pascalMatrix_apply, Matrix.one_apply] at h10
  · have h20 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℤ ↦ M 2 0) h
    rw [vertRecurrentMatrix_const_one] at h20
    simp [Matrix.mul_apply, Fin.sum_univ_three, toeplitzBlockMatrix_apply, pascalMatrix_apply,
      Matrix.one_apply] at h20

/-- Counterexample over `ℤ` (`n = 2`, `Λ_m = 1`) showing that neither
`\overline{T}_1[Λ]⁻¹ * \overline{T}_2[Λ]⁻¹` nor
`\overline{T}_0[Λ]⁻¹ * \overline{T}_1[Λ]⁻¹ * \overline{T}_2[Λ]⁻¹` equals
`(vertRecurrentMatrix 2 Λ)⁻¹`. -/
theorem corollary_2_5_ii_literal_counterexample :
    (toeplitzBlockMatrix 2 1 (fun _ ↦ (1 : ℤ)))⁻¹ *
          (toeplitzBlockMatrix 2 2 (fun _ ↦ (1 : ℤ)))⁻¹ ≠
        (vertRecurrentMatrix 2 (fun _ ↦ (1 : ℤ)))⁻¹ ∧
      (toeplitzBlockMatrix 2 0 (fun _ ↦ (1 : ℤ)))⁻¹ *
          (toeplitzBlockMatrix 2 1 (fun _ ↦ (1 : ℤ)))⁻¹ *
          (toeplitzBlockMatrix 2 2 (fun _ ↦ (1 : ℤ)))⁻¹ ≠
        (vertRecurrentMatrix 2 (fun _ ↦ (1 : ℤ)))⁻¹ := by
  have hT2 : toeplitzBlockMatrix 2 2 (fun _ ↦ (1 : ℤ)) = 1 :=
    toeplitzBlockMatrix_self_of_zero_eq_one 2 rfl
  have hT1 : IsUnit (toeplitzBlockMatrix 2 1 (fun _ ↦ (1 : ℤ))).det :=
    isUnit_det_toeplitzBlockMatrix_of_zero_eq_one 2 1 rfl
  have hT0 : IsUnit (toeplitzBlockMatrix 2 0 (fun _ ↦ (1 : ℤ))).det :=
    isUnit_det_toeplitzBlockMatrix_of_zero_eq_one 2 0 rfl
  constructor <;> intro h
  · rw [hT2, inv_one, Matrix.mul_one] at h
    have h10 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℤ ↦ M 1 0) (Matrix.inv_inj h hT1)
    rw [vertRecurrentMatrix_const_one] at h10
    simp [toeplitzBlockMatrix_apply, pascalMatrix_apply] at h10
  · rw [hT2, inv_one, Matrix.mul_one] at h
    have hinv :
        (toeplitzBlockMatrix 2 1 (fun _ ↦ (1 : ℤ)) *
          toeplitzBlockMatrix 2 0 (fun _ ↦ (1 : ℤ)))⁻¹ =
        (toeplitzBlockMatrix 2 0 (fun _ ↦ (1 : ℤ)))⁻¹ *
          (toeplitzBlockMatrix 2 1 (fun _ ↦ (1 : ℤ)))⁻¹ :=
      Matrix.inv_eq_right_inv (by
        rw [Matrix.mul_assoc, ← Matrix.mul_assoc (toeplitzBlockMatrix 2 0 _),
          Matrix.mul_nonsing_inv _ hT0, Matrix.one_mul, Matrix.mul_nonsing_inv _ hT1])
    rw [← hinv] at h
    have hp : IsUnit (toeplitzBlockMatrix 2 1 (fun _ ↦ (1 : ℤ)) *
        toeplitzBlockMatrix 2 0 (fun _ ↦ (1 : ℤ))).det := by rw [Matrix.det_mul]; exact hT1.mul hT0
    have h20 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℤ ↦ M 2 0) (Matrix.inv_inj h hp)
    rw [vertRecurrentMatrix_const_one] at h20
    simp [Matrix.mul_apply, Fin.sum_univ_three, toeplitzBlockMatrix_apply, pascalMatrix_apply,
      Matrix.one_apply] at h20

end ToeplitzInversesAndCounterexamples

/-! ### 5. Pascal Factorizations of Constant and Geometric Toeplitz Matrices -/

section SpecialCases

/-- Constant-sequence lower-triangular Toeplitz matrix as a scalar multiple of `S_n[1]`:
`lowerToeplitzMatrix n (fun _ ↦ c) = c • geomToeplitzMatrix n (1 : R)`. -/
theorem lowerToeplitzMatrix_const {R : Type*} [Semiring R] (n : ℕ) (c : R) :
    lowerToeplitzMatrix n (fun _ ↦ c) = c • geomToeplitzMatrix n (1 : R) := by
  ext i j
  rw [lowerToeplitzMatrix_apply, Matrix.smul_apply, geomToeplitzMatrix_apply, smul_eq_mul]
  split_ifs <;> simp

/-- Counterexample over `ℤ` at `n = 1`, `λ = 1` (satisfying `Λ 0 = 1`) refuting the literal
overline-bar equation `\overline{T}_n[Λ] = λ S_n[1]` printed in Equation (2.5)
(`VertRecuMatricesJune2022.tex:316`), whose intended left-hand side is `T_n[Λ]`
(`lowerToeplitzMatrix_const`). -/
theorem eq_2_5_literal_counterexample :
    toeplitzBlockMatrix 1 1 (fun _ ↦ (1 : ℤ)) ≠ (1 : ℤ) • geomToeplitzMatrix 1 (1 : ℤ) := by
  intro h
  have h10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ ↦ M 1 0) h
  simp [toeplitzBlockMatrix_apply, geomToeplitzMatrix_apply] at h10

/-- Geometric-sequence lower-triangular Toeplitz matrix equals `geomToeplitzMatrix n c`:
`lowerToeplitzMatrix n (fun m ↦ c ^ m) = geomToeplitzMatrix n c`. -/
theorem lowerToeplitzMatrix_geom_eq_geomToeplitz {R : Type*} [Semiring R] (n : ℕ) (c : R) :
    lowerToeplitzMatrix n (fun m ↦ c ^ m) = geomToeplitzMatrix n c := by ext i j; simp

/-- Factorization of the geometric Toeplitz matrix `S_n[x]` into a `1`-eliminated Pascal functional
matrix and an inverse Pascal functional matrix:
`geomToeplitzMatrix n x = pascalEliminatedMatrix n 1 x * pascalFunctionalMatrix n (-x)`. -/
theorem geomToeplitzMatrix_eq_mul_pascal {R : Type*} [CommRing R] (n : ℕ) (x : R) :
    geomToeplitzMatrix n x = pascalEliminatedMatrix n 1 x * pascalFunctionalMatrix n (-x) := by
  rw [← geomToeplitzMatrix_mul_pascalFunctionalMatrix n x, Matrix.mul_assoc,
    pascalFunctionalMatrix_mul_neg, Matrix.mul_one]

/-- Pascal factorization of a constant lower-triangular Toeplitz matrix:
`lowerToeplitzMatrix n (fun _ ↦ c) =
  c • (pascalEliminatedMatrix n 1 1 * pascalFunctionalMatrix n (-1))`. -/
theorem lowerToeplitzMatrix_const_eq_mul_pascal {R : Type*} [CommRing R] (n : ℕ) (c : R) :
    lowerToeplitzMatrix n (fun _ ↦ c) =
      c • (pascalEliminatedMatrix n 1 1 * pascalFunctionalMatrix n (-1)) := by
  rw [lowerToeplitzMatrix_const, geomToeplitzMatrix_eq_mul_pascal]

/-- Pascal factorization of a geometric lower-triangular Toeplitz matrix:
`lowerToeplitzMatrix n (fun m ↦ c ^ m) =
  pascalEliminatedMatrix n 1 c * pascalFunctionalMatrix n (-c)`. -/
theorem lowerToeplitzMatrix_geom_eq_mul_pascal {R : Type*} [CommRing R] (n : ℕ) (c : R) :
    lowerToeplitzMatrix n (fun m ↦ c ^ m) =
      pascalEliminatedMatrix n 1 c * pascalFunctionalMatrix n (-c) := by
  rw [lowerToeplitzMatrix_geom_eq_geomToeplitz, geomToeplitzMatrix_eq_mul_pascal]

end SpecialCases

end Papers.arxiv_2206_02758
