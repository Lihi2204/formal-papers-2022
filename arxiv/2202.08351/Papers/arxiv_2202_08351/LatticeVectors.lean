module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chiu-Yen Kao, Braxton Osting, Jackson C.
   Turner, "Flat tori with large Laplacian eigenvalues in dimensions up to eight",
   arXiv:2202.08351 (v1), https://arxiv.org/abs/2202.08351, DOI:
   https://doi.org/10.1137/22m1478823. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_08351.CandidateLatticeData
public import Mathlib.Data.Set.Card

import Mathlib.Data.Int.Interval

/-!
# Candidate Lattice Minimal Vectors

Complete classification of the minimal-norm dual lattice vectors of the candidate flat tori
$T^\circ_{k,d}$ ($1 \le d \le 8$, $k \ge 1$) tabulated in `LattVecs.tex`.

## Main declarations

- **Tables and counts**: `Papers.arxiv_2202_08351.lattVecsK12`, `lattVecsK3Idx`, `lattVecsK3`,
  `candHalfMultK12`, `candHalfMultK3`, `lattVecsK12Dim`, `lattVecsK3Dim`, `lattVecsK12_quadForm`,
  `lattVecsK3_quadForm`, `lattVecsK12_injective`, `lattVecsK12_ne_neg`, `lattVecsK3_injective`,
  `lattVecsK3_ne_neg`, `lattVecsK12Dim_injective`, `lattVecsK12Dim_ne_neg`,
  `lattVecsK3Dim_injective`, `lattVecsK3Dim_ne_neg`.
- **Complete minimal-vector classification**: `calGInt_four_eq_eight_iff`,
  `calGInt_eq_two_K_iff`, `candGramInt_eq_two_K_iff_k12`, `candGramInt_eq_two_K_iff_k3`,
  `candGramInt_lt_two_K_iff`, `ncard_candGramInt_lt_two_K`, `ncard_candGramInt_eq_two_K_k12`,
  `ncard_candGramInt_eq_two_K_k3`.
## Source correspondence

- `LattVecs.tex`: `lattVecsK12`, `lattVecsK3Idx`, `lattVecsK3`,
  `candHalfMultK12`, `candHalfMultK3`.
- `main.tex`: exact minimal-vector enumeration and multiplicities.
- All results are proved under standard Lean axioms.
-/

public section

open Matrix
open scoped BigOperators

namespace Papers.arxiv_2202_08351

section LatticeVectorTables

/-- The 120 rows of `LattVecs.tex` for $k = 1, 2$ partitioned into 6 chunks of 20 rows. -/
@[expose] def lattVecsK12Chunk (b : Fin 6) : List (List ℤ) := match b.1 with
  | 0 => [
    [0,0,0,0,0,0,0,1], [0,0,0,0,0,0,1,0], [0,0,0,0,0,0,1,1], [0,0,0,0,0,1,0,0],
    [0,0,0,0,0,1,1,0], [0,0,0,0,0,1,1,1], [0,0,0,0,1,0,0,0], [0,0,0,0,1,0,-1,0],
    [0,0,0,0,1,-1,-1,0], [0,0,0,0,1,0,-1,-1], [0,0,0,0,1,-1,-1,-1], [0,0,0,0,1,-1,-2,-1],
    [0,0,0,1,0,0,0,0], [0,0,0,1,0,-1,0,0], [0,0,0,1,1,-1,0,0], [0,0,0,1,1,0,0,0],
    [0,0,0,1,0,0,1,1], [0,0,0,1,0,0,1,0], [0,0,0,1,1,-1,-1,-1], [0,0,0,1,1,-1,-1,0]]
  | 1 => [
    [0,0,1,0,0,0,0,0], [0,0,1,-1,-1,1,0,0], [0,0,1,0,-1,0,0,0], [0,0,1,-1,-1,0,0,0],
    [0,0,1,0,-1,0,1,1], [0,0,1,0,-1,0,1,0], [0,0,1,0,-1,1,1,1], [0,0,1,-1,-1,1,1,1],
    [0,0,1,0,-1,1,1,0], [0,0,1,-1,-1,1,1,0], [0,0,1,-1,-2,1,1,1], [0,0,1,-1,-2,1,1,0],
    [0,0,1,-1,-2,2,2,1], [0,0,1,0,-1,1,2,1], [0,0,1,0,-2,1,2,1], [0,0,1,-1,-2,1,2,1],
    [0,1,0,0,0,0,0,0], [0,1,0,0,0,-1,-1,0], [0,1,0,0,0,0,-1,0], [0,1,0,-1,0,0,-1,0]]
  | 2 => [
    [0,1,0,0,1,0,-1,0], [0,1,-1,0,1,0,-1,0], [0,1,0,0,1,-1,-1,0], [0,1,-1,0,1,-1,-1,0],
    [0,1,0,1,1,-1,-1,0], [0,1,-1,1,1,-1,-1,0], [0,1,-1,1,2,-1,-1,0], [0,1,0,0,1,-1,-2,0],
    [0,1,-1,0,1,-1,-2,0], [0,1,0,0,1,-1,-2,-1], [0,1,-1,0,1,-1,-2,-1], [0,1,-1,1,2,-2,-2,0],
    [0,1,-1,1,2,-2,-2,-1], [0,1,0,0,0,0,0,1], [0,1,-1,0,2,-1,-2,0], [0,1,-1,1,2,-1,-2,0],
    [0,1,-1,0,2,-1,-2,-1], [0,1,-1,1,2,-1,-2,-1], [0,1,-2,1,3,-2,-3,-1], [0,1,-1,1,2,-2,-3,-1]]
  | 3 => [
    [0,1,-1,0,2,-2,-3,-1], [0,1,-1,0,2,-1,-3,-1], [0,1,-1,1,3,-2,-3,-1], [1,0,0,0,0,0,0,0],
    [1,0,0,-1,-1,0,-1,0], [1,0,0,0,0,-1,-1,0], [1,1,-1,0,1,-1,-2,0], [1,0,0,0,0,0,-1,0],
    [1,0,0,-1,0,0,-1,0], [1,0,-1,0,0,-1,-1,0], [1,-1,0,-1,-1,1,0,0], [1,-1,0,0,-1,0,0,0],
    [1,-1,0,-1,-1,0,0,0], [1,0,-1,0,0,0,-1,0], [1,0,-1,-1,0,0,-1,0], [1,-1,-1,0,0,0,0,0],
    [1,-1,0,0,0,0,0,0], [1,0,-1,0,1,0,-1,0], [1,0,-1,0,1,-1,-1,0], [1,0,-1,1,1,-1,-1,0]]
  | 4 => [
    [1,-1,0,-1,-2,1,1,0], [1,-1,0,0,-1,0,1,0], [1,-1,0,0,-1,0,1,1], [1,0,-1,0,1,-1,-2,-1],
    [1,0,-1,0,1,-1,-2,0], [1,-1,0,0,-1,1,1,0], [1,-1,0,-1,-1,1,1,0], [1,-1,0,0,-1,1,1,1],
    [1,-1,0,-1,-1,1,1,1], [1,0,0,-1,-1,1,0,0], [1,-1,0,-1,-2,1,1,1], [1,0,0,0,-1,0,0,0],
    [1,0,0,-1,-1,0,0,0], [1,0,0,0,0,0,0,1], [1,0,-1,0,0,0,0,0], [1,0,0,-1,-1,1,0,1],
    [1,0,0,0,-1,0,0,1], [1,0,0,-1,-1,0,0,1], [1,0,-1,0,0,0,0,1], [1,-1,1,-1,-2,1,1,0]]
  | _ => [
    [1,-1,1,-1,-2,1,1,1], [1,-1,0,0,-1,1,2,1], [1,-1,1,-1,-3,2,2,1], [1,-1,1,-2,-3,2,2,1],
    [1,-1,0,0,-2,1,2,1], [1,0,1,-1,-2,1,1,1], [1,-1,0,-1,-2,2,2,1], [1,0,0,0,-1,0,1,1],
    [1,-1,1,0,-2,1,2,1], [1,0,0,-1,-2,1,1,1], [1,0,0,-1,-1,1,1,1], [1,-1,1,-1,-3,2,3,1],
    [1,-2,1,-1,-3,2,3,1], [1,-1,1,-1,-3,2,3,2], [1,-1,1,-1,-2,2,2,1], [1,-1,1,-1,-3,1,2,1],
    [1,0,0,0,-1,1,1,1], [1,-1,0,-1,-2,1,2,1], [1,-1,1,-1,-2,1,2,1], [2,-1,0,-1,-2,1,1,1]]

/-- The 120 half-family minimal vectors for $k = 1, 2$ in dimension $d = 8$ from `LattVecs.tex`. -/
@[expose] def lattVecsK12 : Fin 120 → (Fin 8 → ℤ) := fun i r ↦
  ((lattVecsK12Chunk ⟨i.1 / 20, by omega⟩).getD (i.1 % 20) []).getD r.1 0

/-- Definitional unfolding of `lattVecsK12`. -/
theorem lattVecsK12_def : lattVecsK12 = fun i r ↦
    ((lattVecsK12Chunk ⟨i.1 / 20, by omega⟩).getD (i.1 % 20) []).getD r.1 0 := by rfl

/-- Index map from the 91 rows for $k \ge 3$ into the 120 rows of `lattVecsK12`. -/
@[expose] def lattVecsK3Idx : Fin 91 → Fin 120 := fun i ↦ ([
  0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23,
  24, 25, 26, 27, 28, 29, 30, 31, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50,
  51, 52, 53, 54, 55, 56, 57, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78,
  79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100
] : List (Fin 120)).getD i.1 0

/-- Definitional unfolding of `lattVecsK3Idx`. -/
theorem lattVecsK3Idx_def : lattVecsK3Idx = fun i ↦ ([
  0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23,
  24, 25, 26, 27, 28, 29, 30, 31, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50,
  51, 52, 53, 54, 55, 56, 57, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78,
  79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100
] : List (Fin 120)).getD i.1 0 := by rfl

/-- The 91 half-family minimal vectors for $k \ge 3$ in dimension $d = 8$ from `LattVecs.tex`. -/
@[expose] def lattVecsK3 (k : ℕ) : Fin 91 → (Fin 8 → ℤ) := fun i ↦
  if i = 0 then ![0, 0, 0, 0, 0, 0, 0, (((k + 1) / 2 : ℕ) : ℤ)]
  else lattVecsK12 (lattVecsK3Idx i)

/-- Definitional unfolding of `lattVecsK3`. -/
theorem lattVecsK3_def (k : ℕ) : lattVecsK3 k = fun i ↦
    if i = 0 then ![0, 0, 0, 0, 0, 0, 0, (((k + 1) / 2 : ℕ) : ℤ)]
    else lattVecsK12 (lattVecsK3Idx i) := by rfl

@[simp] theorem lattVecsK3_zero (k : ℕ) :
    lattVecsK3 k 0 = ![0, 0, 0, 0, 0, 0, 0, (((k + 1) / 2 : ℕ) : ℤ)] := by simp [lattVecsK3_def]

/-- For `i ≠ 0`, `lattVecsK3 k i` agrees with `lattVecsK12 (lattVecsK3Idx i)`. -/
theorem lattVecsK3_of_ne_zero (k : ℕ) {i : Fin 91} (hi : i ≠ 0) :
    lattVecsK3 k i = lattVecsK12 (lattVecsK3Idx i) := by simp [lattVecsK3_def, hi]

/-- Half-multiplicity $m/2$ of the $k$-th eigenvalue for $k = 1, 2$ in dimension $d$. -/
@[expose] def candHalfMultK12 (d : ℕ) : ℕ := match d with
  | 1 => 1 | 2 => 3 | 3 => 6 | 4 => 12 | 5 => 20 | 6 => 36 | 7 => 63 | 8 => 120 | _ => 0

/-- Definitional unfolding of `candHalfMultK12`. -/
theorem candHalfMultK12_def (d : ℕ) : candHalfMultK12 d = match d with
    | 1 => 1 | 2 => 3 | 3 => 6 | 4 => 12 | 5 => 20 | 6 => 36 | 7 => 63 | 8 => 120 | _ => 0 := by rfl

/-- Half-multiplicity $m/2$ of the $k$-th eigenvalue for $k \ge 3$ in dimension $d$. -/
@[expose] def candHalfMultK3 (d : ℕ) : ℕ := match d with
  | 1 => 1 | 2 => 3 | 3 => 6 | 4 => 11 | 5 => 19 | 6 => 31 | 7 => 53 | 8 => 91 | _ => 0

/-- Definitional unfolding of `candHalfMultK3`. -/
theorem candHalfMultK3_def (d : ℕ) : candHalfMultK3 d = match d with
    | 1 => 1 | 2 => 3 | 3 => 6 | 4 => 11 | 5 => 19 | 6 => 31 | 7 => 53 | 8 => 91 | _ => 0 := by rfl

/-- Upper bound `candHalfMultK12 d ≤ 120`. -/
theorem candHalfMultK12_le_120 (d : ℕ) : candHalfMultK12 d ≤ 120 := by
  rcases d with _ | _ | _ | _ | _ | _ | _ | _ | _ | d <;> simp [candHalfMultK12_def]

/-- Upper bound `candHalfMultK3 d ≤ 91`. -/
theorem candHalfMultK3_le_91 (d : ℕ) : candHalfMultK3 d ≤ 91 := by
  rcases d with _ | _ | _ | _ | _ | _ | _ | _ | _ | d <;> simp [candHalfMultK3_def]

/-- Dimension-restricted minimal-vector half-family for $k = 1, 2$ in dimension $1 \le d \le 8$. -/
@[expose] def lattVecsK12Dim (d : ℕ) (_hd1 : 1 ≤ d) (hd8 : d ≤ 8) :
    Fin (candHalfMultK12 d) → (Fin d → ℤ) :=
  fun j r ↦ lattVecsK12 ⟨j.1, lt_of_lt_of_le j.2 (candHalfMultK12_le_120 d)⟩ ⟨8 - d + r.1, by omega⟩

/-- Definitional unfolding of `lattVecsK12Dim`. -/
theorem lattVecsK12Dim_def (d : ℕ) (hd1 : 1 ≤ d) (hd8 : d ≤ 8) :
    lattVecsK12Dim d hd1 hd8 = fun j r ↦
      lattVecsK12 ⟨j.1, lt_of_lt_of_le j.2 (candHalfMultK12_le_120 d)⟩ ⟨8 - d + r.1, by omega⟩ := by
  rfl

@[simp] theorem lattVecsK12Dim_apply {d : ℕ} (hd1 : 1 ≤ d) (hd8 : d ≤ 8)
    (j : Fin (candHalfMultK12 d)) (r : Fin d) :
    lattVecsK12Dim d hd1 hd8 j r =
      lattVecsK12 ⟨j.1, lt_of_lt_of_le j.2 (candHalfMultK12_le_120 d)⟩ ⟨8 - d + r.1, by omega⟩ := by
  rfl

/-- Dimension-restricted minimal-vector half-family for $k \ge 3$ in dimension $1 \le d \le 8$. -/
@[expose] def lattVecsK3Dim (k d : ℕ) (_hd1 : 1 ≤ d) (hd8 : d ≤ 8) :
    Fin (candHalfMultK3 d) → (Fin d → ℤ) :=
  fun j r ↦ lattVecsK3 k ⟨j.1, lt_of_lt_of_le j.2 (candHalfMultK3_le_91 d)⟩ ⟨8 - d + r.1, by omega⟩

/-- Definitional unfolding of `lattVecsK3Dim`. -/
theorem lattVecsK3Dim_def (k d : ℕ) (hd1 : 1 ≤ d) (hd8 : d ≤ 8) :
    lattVecsK3Dim k d hd1 hd8 = fun j r ↦
      lattVecsK3 k ⟨j.1, lt_of_lt_of_le j.2 (candHalfMultK3_le_91 d)⟩ ⟨8 - d + r.1, by omega⟩ := by
  rfl

@[simp] theorem lattVecsK3Dim_apply {k d : ℕ} (hd1 : 1 ≤ d) (hd8 : d ≤ 8)
    (j : Fin (candHalfMultK3 d)) (r : Fin d) :
    lattVecsK3Dim k d hd1 hd8 j r =
      lattVecsK3 k ⟨j.1, lt_of_lt_of_le j.2 (candHalfMultK3_le_91 d)⟩ ⟨8 - d + r.1, by omega⟩ := by
  rfl

private def calGIntLoc (K : ℕ) : Matrix (Fin 8) (Fin 8) ℤ := let k : ℤ := K; Matrix.of ![
  ![2 * k, k, k, 0, k, 0, k, -4], ![k, 2 * k, 0, 0, 0, 0, k, -4],
  ![k, 0, 2 * k, 0, k, 0, 0, 0], ![0, 0, 0, 2 * k, -k, k, -k, 0],
  ![k, 0, k, -k, 2 * k, 0, k, 0], ![0, 0, 0, k, 0, 2 * k, -k, 0],
  ![k, k, 0, -k, k, -k, 2 * k, -4], ![-4, -4, 0, 0, 0, 0, -4, 8]]

private def m7Loc : Matrix (Fin 7) (Fin 7) ℤ := (calGIntLoc 1).submatrix Fin.castSucc Fin.castSucc

private lemma calGIntLoc_eq (K : ℕ) : calGIntLoc K = calGInt K := by
  ext i j; simp only [calGIntLoc, calGInt_apply, Matrix.of_apply]

private lemma m7Loc_eq : m7Loc = upperLeftM7 := by
  ext i j; simp [m7Loc, upperLeftM7_apply, calGIntLoc_eq]

private lemma lattVecsK12_quadForm_bool :
    (List.finRange 120).all (fun i ↦
      decide (lattVecsK12 i ⬝ᵥ (calGIntLoc 4 *ᵥ lattVecsK12 i) = 8)) = true := by decide

/-- Every vector in `lattVecsK12` satisfies $v^t \mathcal{G}_1 v = 8$. -/
theorem lattVecsK12_quadForm :
    ∀ i : Fin 120, lattVecsK12 i ⬝ᵥ (calGInt 4 *ᵥ lattVecsK12 i) = 8 := fun i ↦ by
  rw [← calGIntLoc_eq]
  exact of_decide_eq_true (List.all_eq_true.mp lattVecsK12_quadForm_bool i (List.mem_finRange i))

private lemma lattVecsK3Idx_m7_eq_two_bool :
    (List.finRange 91).all (fun i ↦ if i = 0 then true else
      let x : Fin 7 → ℤ := fun r ↦ lattVecsK12 (lattVecsK3Idx i) r.castSucc
      decide (x ⬝ᵥ (m7Loc *ᵥ x) = 2)) = true := by decide

private lemma lattVecsK3Idx_m7_eq_two {i : Fin 91} (hi : i ≠ 0) :
    (fun r : Fin 7 ↦ lattVecsK12 (lattVecsK3Idx i) r.castSucc) ⬝ᵥ
      (upperLeftM7 *ᵥ fun r : Fin 7 ↦ lattVecsK12 (lattVecsK3Idx i) r.castSucc) = 2 := by
  rw [← m7Loc_eq]
  simpa [hi] using List.all_eq_true.mp lattVecsK3Idx_m7_eq_two_bool i (List.mem_finRange i)

private lemma snoc_vec8 (v : Fin 8 → ℤ) :
    Fin.snoc (α := fun _ ↦ ℤ) (fun r : Fin 7 ↦ v r.castSucc) (v (Fin.last 7)) = v := by
  ext j; induction j using Fin.lastCases <;> simp only [Fin.snoc_last, Fin.snoc_castSucc]

private lemma calGInt_snoc_zero (K : ℕ) (x7 : ℤ) :
    Fin.snoc (α := fun _ ↦ ℤ) 0 x7 ⬝ᵥ (calGInt K *ᵥ Fin.snoc (α := fun _ ↦ ℤ) 0 x7) =
      8 * x7 ^ 2 := by
  simp only [dotProduct, mulVec, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
    Pi.zero_apply, zero_mul, mul_zero, Finset.sum_const_zero, zero_add]
  have h77 : calGInt K (Fin.last 7) (Fin.last 7) = 8 := by simp [calGInt_apply]
  rw [h77]; ring

/-- Every vector in `lattVecsK3 k` (`1 ≤ k`) satisfies $v^t \mathcal{G}_k v = 2 \kappa(k)^2$. -/
theorem lattVecsK3_quadForm :
    ∀ (k : ℕ), 1 ≤ k → ∀ i : Fin 91,
      lattVecsK3 k i ⬝ᵥ (calGInt (kappa k ^ 2) *ᵥ lattVecsK3 k i) = 2 * (kappa k : ℤ) ^ 2 := by
  intro k _ i
  by_cases hi : i = 0
  · subst hi
    have h0 : lattVecsK3 k 0 = Fin.snoc (α := fun _ ↦ ℤ) 0 (((k + 1) / 2 : ℕ) : ℤ) := by
      ext j; fin_cases j <;> rfl
    rw [h0, calGInt_snoc_zero, kappa_def]; push_cast; ring
  · rw [lattVecsK3_of_ne_zero k hi]
    set v := lattVecsK12 (lattVecsK3Idx i)
    have hsplit := dotProduct_calGInt_split (kappa k ^ 2)
      (fun r : Fin 7 ↦ v r.castSucc) (v (Fin.last 7))
    rw [snoc_vec8 v] at hsplit
    rw [hsplit, lattVecsK3Idx_m7_eq_two hi, lattVecsK12_quadForm (lattVecsK3Idx i)]
    push_cast; ring

private lemma lattVecsK12_distinct_bool :
    (List.finRange 6).all (fun b1 ↦ (List.finRange 20).all (fun k1 ↦
      (List.finRange 6).all (fun b2 ↦ (List.finRange 20).all (fun k2 ↦
        let i : Fin 120 := ⟨b1.1 * 20 + k1.1, by omega⟩
        let j : Fin 120 := ⟨b2.1 * 20 + k2.1, by omega⟩
        if i = j then true else
          (List.finRange 8).any
            (fun r ↦ decide (lattVecsK12 i r ≠ lattVecsK12 j r)))))) = true := by
  decide

private lemma lattVecsK12_ne_neg_bool :
    (List.finRange 6).all (fun b1 ↦ (List.finRange 20).all (fun k1 ↦
      (List.finRange 6).all (fun b2 ↦ (List.finRange 20).all (fun k2 ↦
        let i : Fin 120 := ⟨b1.1 * 20 + k1.1, by omega⟩
        let j : Fin 120 := ⟨b2.1 * 20 + k2.1, by omega⟩
        (List.finRange 8).any (fun r ↦ decide (lattVecsK12 i r ≠ -lattVecsK12 j r)))))) = true := by
  decide

/-- The 120 vectors in `lattVecsK12` are pairwise distinct. -/
theorem lattVecsK12_injective : Function.Injective lattVecsK12 := by
  intro i j hij; by_contra hne
  have hi : (⟨(i.1 / 20) * 20 + (i.1 % 20), by omega⟩ : Fin 120) = i := Fin.ext (by dsimp; omega)
  have hj : (⟨(j.1 / 20) * 20 + (j.1 % 20), by omega⟩ : Fin 120) = j := Fin.ext (by dsimp; omega)
  have h := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp lattVecsK12_distinct_bool ⟨i.1 / 20, by omega⟩ (List.mem_finRange _))
    ⟨i.1 % 20, by omega⟩ (List.mem_finRange _))
    ⟨j.1 / 20, by omega⟩ (List.mem_finRange _)) ⟨j.1 % 20, by omega⟩ (List.mem_finRange _)
  simp only [hi, hj, hne, ↓reduceIte, List.any_eq_true] at h
  obtain ⟨r, _, hr⟩ := h; exact of_decide_eq_true hr (congrFun hij r)

/-- No vector in `lattVecsK12` is the negation of another (or itself). -/
theorem lattVecsK12_ne_neg (i j : Fin 120) : lattVecsK12 i ≠ -lattVecsK12 j := by
  intro hij
  have hi : (⟨(i.1 / 20) * 20 + (i.1 % 20), by omega⟩ : Fin 120) = i := Fin.ext (by dsimp; omega)
  have hj : (⟨(j.1 / 20) * 20 + (j.1 % 20), by omega⟩ : Fin 120) = j := Fin.ext (by dsimp; omega)
  have h := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp lattVecsK12_ne_neg_bool ⟨i.1 / 20, by omega⟩ (List.mem_finRange _))
    ⟨i.1 % 20, by omega⟩ (List.mem_finRange _))
    ⟨j.1 / 20, by omega⟩ (List.mem_finRange _)) ⟨j.1 % 20, by omega⟩ (List.mem_finRange _)
  simp only [hi, hj, List.any_eq_true] at h
  obtain ⟨r, _, hr⟩ := h; exact of_decide_eq_true hr (congrFun hij r)

private lemma lattVecsK3Idx_injective : Function.Injective lattVecsK3Idx := by
  have h : (List.finRange 91).all (fun i ↦ (List.finRange 91).all (fun j ↦
      if i = j then true else decide (lattVecsK3Idx i ≠ lattVecsK3Idx j))) = true := by decide
  intro i j hij; by_contra hne
  have h' := List.all_eq_true.mp (List.all_eq_true.mp h i (List.mem_finRange i)) j
    (List.mem_finRange j)
  exact (by simpa [hne] using h' : lattVecsK3Idx i ≠ lattVecsK3Idx j) hij

private lemma lattVecsK3Idx_eq_zero_iff (i : Fin 91) : lattVecsK3Idx i = 0 ↔ i = 0 :=
  ⟨fun h ↦ lattVecsK3Idx_injective (by rw [h]; rfl), fun h ↦ by subst h; rfl⟩

private lemma lattVecsK12_prefix_ne_zero :
    ∀ j : Fin 120, j ≠ 0 → ∃ r : Fin 7, lattVecsK12 j r.castSucc ≠ 0 := by
  have h : (List.finRange 120).all (fun j ↦ if j = 0 then true
      else (List.finRange 7).any (fun r ↦ decide (lattVecsK12 j r.castSucc ≠ 0))) = true := by
    decide
  intro j hj
  have h' := List.all_eq_true.mp h j (List.mem_finRange j)
  simp only [hj, ↓reduceIte, List.any_eq_true] at h'
  obtain ⟨r, _, hr⟩ := h'; exact ⟨r, of_decide_eq_true hr⟩

/-- The 91 vectors in `lattVecsK3 k` (`1 ≤ k`) are pairwise distinct. -/
theorem lattVecsK3_injective {k : ℕ} (_hk : 1 ≤ k) : Function.Injective (lattVecsK3 k) := by
  intro i j hij
  have h0r : ∀ r : Fin 7, lattVecsK3 k 0 r.castSucc = 0 := fun r ↦ by
    rw [lattVecsK3_zero]; fin_cases r <;> rfl
  by_cases hi : i = 0 <;> by_cases hj : j = 0
  · exact hi.trans hj.symm
  · subst hi; rw [lattVecsK3_of_ne_zero k hj] at hij
    obtain ⟨r, hr⟩ := lattVecsK12_prefix_ne_zero _ (mt (lattVecsK3Idx_eq_zero_iff j).mp hj)
    exact absurd ((congrFun hij r.castSucc).symm.trans (h0r r)) hr
  · subst hj; rw [lattVecsK3_of_ne_zero k hi] at hij
    obtain ⟨r, hr⟩ := lattVecsK12_prefix_ne_zero _ (mt (lattVecsK3Idx_eq_zero_iff i).mp hi)
    exact absurd ((congrFun hij r.castSucc).trans (h0r r)) hr
  · rw [lattVecsK3_of_ne_zero k hi, lattVecsK3_of_ne_zero k hj] at hij
    exact lattVecsK3Idx_injective (lattVecsK12_injective hij)

/-- No vector in `lattVecsK3 k` (`1 ≤ k`) is the negation of another (or itself). -/
theorem lattVecsK3_ne_neg {k : ℕ} (hk : 1 ≤ k) (i j : Fin 91) :
    lattVecsK3 k i ≠ -lattVecsK3 k j := by
  intro hij
  have h0r : ∀ r : Fin 7, lattVecsK3 k 0 r.castSucc = 0 := fun r ↦ by
    rw [lattVecsK3_zero]; fin_cases r <;> rfl
  by_cases hi : i = 0 <;> by_cases hj : j = 0
  · subst hi; subst hj; have hlast := congrFun hij (Fin.last 7)
    simp only [lattVecsK3_zero, Pi.neg_apply] at hlast
    change (((k + 1) / 2 : ℕ) : ℤ) = -(((k + 1) / 2 : ℕ) : ℤ) at hlast; omega
  · subst hi; rw [lattVecsK3_of_ne_zero k hj] at hij
    obtain ⟨r, hr⟩ := lattVecsK12_prefix_ne_zero _ (mt (lattVecsK3Idx_eq_zero_iff j).mp hj)
    have h' := congrFun hij r.castSucc; simp only [Pi.neg_apply, h0r r] at h'; exact hr (by omega)
  · subst hj; rw [lattVecsK3_of_ne_zero k hi] at hij
    obtain ⟨r, hr⟩ := lattVecsK12_prefix_ne_zero _ (mt (lattVecsK3Idx_eq_zero_iff i).mp hi)
    have h' := congrFun hij r.castSucc; simp only [Pi.neg_apply, h0r r, neg_zero] at h'; exact hr h'
  · rw [lattVecsK3_of_ne_zero k hi, lattVecsK3_of_ne_zero k hj] at hij
    exact lattVecsK12_ne_neg _ _ hij

private lemma lattVecsK12_leading_zeros_iff_bool :
    (List.finRange 9).all (fun d ↦ if d.1 = 0 then true else (List.finRange 120).all (fun j ↦
      decide (((List.finRange 8).all (fun r ↦
        if r.1 < 8 - d.1 then decide (lattVecsK12 j r = 0) else true)) ↔
        j.1 < candHalfMultK12 d.1))) = true := by decide

/-- Leading `8 - d` entries of `lattVecsK12 j` vanish iff `j < candHalfMultK12 d`. -/
theorem lattVecsK12_leading_zeros_iff {d : ℕ} (hd1 : 1 ≤ d) (hd8 : d ≤ 8) (j : Fin 120) :
    (∀ r : Fin 8, r.1 < 8 - d → lattVecsK12 j r = 0) ↔ j.1 < candHalfMultK12 d := by
  have hd_ne : (⟨d, by omega⟩ : Fin 9).1 ≠ 0 := by dsimp; omega
  have h := List.all_eq_true.mp lattVecsK12_leading_zeros_iff_bool ⟨d, by omega⟩
    (List.mem_finRange _)
  simp only [hd_ne, ↓reduceIte] at h
  have hj := of_decide_eq_true (List.all_eq_true.mp h j (List.mem_finRange j))
  rw [← hj, List.all_eq_true]
  refine ⟨fun h0 r _ ↦ ?_, fun h0 r hr ↦ by simpa [hr] using h0 r (List.mem_finRange r)⟩
  split_ifs with hr
  · exact decide_eq_true (h0 r hr)
  · rfl

private lemma lattVecsK3Idx_leading_zeros_iff_bool :
    (List.finRange 9).all (fun d ↦ if d.1 = 0 then true else (List.finRange 91).all (fun i ↦
      decide (((List.finRange 8).all (fun r ↦
        if r.1 < 8 - d.1 then decide (lattVecsK12 (lattVecsK3Idx i) r = 0) else true)) ↔
        i.1 < candHalfMultK3 d.1))) = true := by decide

/-- Leading `8 - d` entries of `lattVecsK3 k i` vanish iff `i < candHalfMultK3 d`. -/
theorem lattVecsK3_leading_zeros_iff {k d : ℕ} (hd1 : 1 ≤ d) (hd8 : d ≤ 8) (i : Fin 91) :
    (∀ r : Fin 8, r.1 < 8 - d → lattVecsK3 k i r = 0) ↔ i.1 < candHalfMultK3 d := by
  by_cases hi : i = 0
  · subst hi
    have hpos : 0 < candHalfMultK3 d := by
      have : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    simp only [Fin.val_zero, hpos, iff_true]
    intro r hr; rw [lattVecsK3_zero]; have hr7 : r.1 < 7 := by omega
    fin_cases r <;> first | rfl | (exfalso; dsimp at hr7; omega)
  · rw [lattVecsK3_of_ne_zero k hi]
    have hd_ne : (⟨d, by omega⟩ : Fin 9).1 ≠ 0 := by dsimp; omega
    have h := List.all_eq_true.mp lattVecsK3Idx_leading_zeros_iff_bool ⟨d, by omega⟩
      (List.mem_finRange _)
    simp only [hd_ne, ↓reduceIte] at h
    have hi' := of_decide_eq_true (List.all_eq_true.mp h i (List.mem_finRange i))
    rw [← hi', List.all_eq_true]
    refine ⟨fun h0 r _ ↦ ?_, fun h0 r hr ↦ by simpa [hr] using h0 r (List.mem_finRange r)⟩
    split_ifs with hr
    · exact decide_eq_true (h0 r hr)
    · rfl

private lemma trim_injective {n m d : ℕ} (hd8 : d ≤ 8) (hm : m ≤ n) (f : Fin n → (Fin 8 → ℤ))
    (hinj : Function.Injective f)
    (hlead : ∀ i : Fin m, ∀ r : Fin 8, r.1 < 8 - d → f ⟨i.1, lt_of_lt_of_le i.2 hm⟩ r = 0) :
    Function.Injective (fun (i : Fin m) (r : Fin d) ↦
      f ⟨i.1, lt_of_lt_of_le i.2 hm⟩ ⟨8 - d + r.1, by omega⟩) := by
  intro i j hij
  have heq : f ⟨i.1, lt_of_lt_of_le i.2 hm⟩ = f ⟨j.1, lt_of_lt_of_le j.2 hm⟩ := by
    ext r; by_cases hr : r.1 < 8 - d
    · rw [hlead i r hr, hlead j r hr]
    · have hr' : (⟨8 - d + (r.1 - (8 - d)), by omega⟩ : Fin 8) = r := Fin.ext (by dsimp; omega)
      simpa [hr'] using congrFun hij ⟨r.1 - (8 - d), by omega⟩
  exact Fin.ext (by simpa using congrArg Fin.val (hinj heq))

private lemma trim_ne_neg {n m d : ℕ} (hd8 : d ≤ 8) (hm : m ≤ n) (f : Fin n → (Fin 8 → ℤ))
    (hne : ∀ i j : Fin n, f i ≠ -f j)
    (hlead : ∀ i : Fin m, ∀ r : Fin 8, r.1 < 8 - d → f ⟨i.1, lt_of_lt_of_le i.2 hm⟩ r = 0)
    (i j : Fin m) :
    (fun r : Fin d ↦ f ⟨i.1, lt_of_lt_of_le i.2 hm⟩ ⟨8 - d + r.1, by omega⟩) ≠
      -(fun r : Fin d ↦ f ⟨j.1, lt_of_lt_of_le j.2 hm⟩ ⟨8 - d + r.1, by omega⟩) := by
  intro hij
  refine hne ⟨i.1, lt_of_lt_of_le i.2 hm⟩ ⟨j.1, lt_of_lt_of_le j.2 hm⟩ ?_
  ext r; by_cases hr : r.1 < 8 - d
  · simp [hlead i r hr, hlead j r hr]
  · have hr' : (⟨8 - d + (r.1 - (8 - d)), by omega⟩ : Fin 8) = r := Fin.ext (by dsimp; omega)
    simpa [hr'] using congrFun hij ⟨r.1 - (8 - d), by omega⟩

/-- The dimension-restricted vectors `lattVecsK12Dim d` are pairwise distinct. -/
theorem lattVecsK12Dim_injective {d : ℕ} (hd1 : 1 ≤ d) (hd8 : d ≤ 8) :
    Function.Injective (lattVecsK12Dim d hd1 hd8) :=
  trim_injective hd8 (candHalfMultK12_le_120 d) lattVecsK12 lattVecsK12_injective fun i ↦
    (lattVecsK12_leading_zeros_iff hd1 hd8
      ⟨i.1, lt_of_lt_of_le i.2 (candHalfMultK12_le_120 d)⟩).mpr i.2

/-- No vector in `lattVecsK12Dim d` is the negation of another (or itself). -/
theorem lattVecsK12Dim_ne_neg {d : ℕ} (hd1 : 1 ≤ d) (hd8 : d ≤ 8)
    (i j : Fin (candHalfMultK12 d)) :
    lattVecsK12Dim d hd1 hd8 i ≠ -lattVecsK12Dim d hd1 hd8 j :=
  trim_ne_neg hd8 (candHalfMultK12_le_120 d) lattVecsK12 lattVecsK12_ne_neg (fun t ↦
    (lattVecsK12_leading_zeros_iff hd1 hd8
      ⟨t.1, lt_of_lt_of_le t.2 (candHalfMultK12_le_120 d)⟩).mpr t.2) i j

/-- The dimension-restricted vectors `lattVecsK3Dim k d` (`1 ≤ k`) are pairwise distinct. -/
theorem lattVecsK3Dim_injective {k d : ℕ} (hk : 1 ≤ k) (hd1 : 1 ≤ d) (hd8 : d ≤ 8) :
    Function.Injective (lattVecsK3Dim k d hd1 hd8) :=
  trim_injective hd8 (candHalfMultK3_le_91 d) (lattVecsK3 k) (lattVecsK3_injective hk) fun i ↦
    (lattVecsK3_leading_zeros_iff hd1 hd8
      ⟨i.1, lt_of_lt_of_le i.2 (candHalfMultK3_le_91 d)⟩).mpr i.2

/-- No vector in `lattVecsK3Dim k d` (`1 ≤ k`) is the negation of another (or itself). -/
theorem lattVecsK3Dim_ne_neg {k d : ℕ} (hk : 1 ≤ k) (hd1 : 1 ≤ d) (hd8 : d ≤ 8)
    (i j : Fin (candHalfMultK3 d)) :
    lattVecsK3Dim k d hd1 hd8 i ≠ -lattVecsK3Dim k d hd1 hd8 j :=
  trim_ne_neg hd8 (candHalfMultK3_le_91 d) (lattVecsK3 k) (lattVecsK3_ne_neg hk) (fun t ↦
    (lattVecsK3_leading_zeros_iff hd1 hd8
      ⟨t.1, lt_of_lt_of_le t.2 (candHalfMultK3_le_91 d)⟩).mpr t.2) i j

end LatticeVectorTables

section MinimalVectorClassification

private def e8Emb : Matrix (Fin 8) (Fin 8) ℤ := Matrix.of ![
  ![-1, -1, 0, 1, 0, 2, -2, 2], ![1, 1, 0, 1, 0, 2, 0, -2],
  ![-1, -1, 0, 1, -2, 0, -2, 0], ![-1, 1, -2, 1, -2, 0, 0, 0],
  ![1, 1, 2, 1, 0, 0, 0, 0], ![-1, -1, 0, 1, 0, 0, 0, 0],
  ![1, -1, 0, 1, 0, 0, 0, 0], ![1, 1, 0, 1, 0, 0, 0, 0]]

private def e8EmbInv : Matrix (Fin 8) (Fin 8) ℤ := Matrix.of ![
  ![0, 0, 0, 0, 0, -2, 2, 0], ![0, 0, 0, 0, 0, 0, -2, 2],
  ![0, 0, 0, 0, 2, 0, 0, -2], ![0, 0, 0, 0, 0, 2, 0, 2],
  ![0, 0, 0, -2, -2, 2, -2, 4], ![1, 1, -1, 1, 1, -1, 1, -3],
  ![0, 0, -2, 2, 2, 0, 2, -4], ![1, -1, -1, 1, 1, -1, 1, -1]]

private lemma e8Emb_transpose_mul_self : e8Embᵀ * e8Emb = calGInt 4 := by
  rw [← calGIntLoc_eq]
  have h : (List.finRange 8).all (fun i ↦ (List.finRange 8).all (fun j ↦
      decide ((∑ k : Fin 8, e8Emb k i * e8Emb k j) = calGIntLoc 4 i j))) = true := by decide
  ext i j; exact of_decide_eq_true (List.all_eq_true.mp
    (List.all_eq_true.mp h i (List.mem_finRange i)) j (List.mem_finRange j))

private lemma e8EmbInv_mul_e8Emb :
    e8EmbInv * e8Emb = (4 : ℤ) • (1 : Matrix (Fin 8) (Fin 8) ℤ) := by
  have h : (List.finRange 8).all (fun i ↦ (List.finRange 8).all (fun j ↦
      decide ((∑ k : Fin 8, e8EmbInv i k * e8Emb k j) =
        ((4 : ℤ) • (1 : Matrix (Fin 8) (Fin 8) ℤ)) i j))) = true := by decide
  ext i j; exact of_decide_eq_true (List.all_eq_true.mp
    (List.all_eq_true.mp h i (List.mem_finRange i)) j (List.mem_finRange j))

private lemma e8Emb_mulVec_injective : Function.Injective (fun v : Fin 8 → ℤ ↦ e8Emb *ᵥ v) := by
  intro u v huv; have h := congrArg (e8EmbInv *ᵥ ·) huv
  simp only [mulVec_mulVec, e8EmbInv_mul_e8Emb, smul_mulVec, one_mulVec] at h
  ext i; have hi : (4 : ℤ) * u i = 4 * v i := congrFun h i; omega

private def e8EvenVec (a b : Fin 8) (sa sb : Bool) : Fin 8 → ℤ := fun i ↦
  if i = a then (if sa then 2 else -2) else if i = b then (if sb then 2 else -2) else 0

private def e8OddOf7 (s : Fin 7 → Bool) : Fin 8 → ℤ :=
  Fin.snoc (α := fun _ ↦ ℤ) (fun i ↦ if s i then 1 else -1)
    (if (∑ i : Fin 7, if s i then (1 : ℤ) else -1) % 4 = 1 then -1 else 1)

private def e8EvenSet : Set (Fin 8 → ℤ) :=
  Set.range fun q : {p : Fin 8 × Fin 8 // p.1 < p.2} × Bool × Bool ↦
    e8EvenVec q.1.1.1 q.1.1.2 q.2.1 q.2.2

private def e8OddSet : Set (Fin 8 → ℤ) := Set.range e8OddOf7

private lemma e8EvenSet_ncard_le : e8EvenSet.ncard ≤ 112 := by
  rw [e8EvenSet, ← Set.image_univ]
  refine (Set.ncard_image_le (Set.toFinite _)).trans ?_
  rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_prod,
    Fintype.card_bool]
  have h28 : Fintype.card {p : Fin 8 × Fin 8 // p.1 < p.2} = 28 := by decide
  rw [h28]

private lemma e8OddSet_ncard_le : e8OddSet.ncard ≤ 128 := by
  rw [e8OddSet, ← Set.image_univ]
  refine (Set.ncard_image_le (Set.toFinite _)).trans ?_
  rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin]
  norm_num

private lemma e8Emb_mem_union_of_quad_eq_eight {v : Fin 8 → ℤ}
    (hv : v ⬝ᵥ (calGInt 4 *ᵥ v) = 8) :
    e8Emb *ᵥ v ∈ e8EvenSet ∪ e8OddSet := by
  set z : Fin 8 → ℤ := e8Emb *ᵥ v
  have hdot : ∑ i : Fin 8, z i * z i = 8 := by
    have h1 : v ⬝ᵥ (calGInt 4 *ᵥ v) = ∑ i : Fin 8, z i * z i := by
      rw [← e8Emb_transpose_mul_self, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]; rfl
    linarith
  have hcp : ∀ i j : Fin 8, (e8Emb i j - e8Emb 0 j) % 2 = 0 := by decide
  have hcs : ∀ j : Fin 8, (∑ i : Fin 8, e8Emb i j) % 4 = 0 := by decide
  have hpar : ∀ i : Fin 8, (z i - z 0) % 2 = 0 := fun i ↦ by
    have hdiff : z i - z 0 = ∑ j : Fin 8, (e8Emb i j - e8Emb 0 j) * v j := by
      simp only [z, mulVec, dotProduct, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hdiff, Finset.sum_int_mod, Finset.sum_eq_zero fun j _ ↦ by
      rw [Int.mul_emod, hcp i j, zero_mul, Int.zero_emod], Int.zero_emod]
  have hsum4 : (∑ i : Fin 8, z i) % 4 = 0 := by
    have hswap : ∑ i : Fin 8, z i = ∑ j : Fin 8, (∑ i : Fin 8, e8Emb i j) * v j := by
      simp only [z, mulVec, dotProduct, Finset.sum_mul]; exact Finset.sum_comm
    rw [hswap, Finset.sum_int_mod, Finset.sum_eq_zero fun j _ ↦ by
      rw [Int.mul_emod, hcs j, zero_mul, Int.zero_emod], Int.zero_emod]
  by_cases hodd : z 0 % 2 = 0
  · left
    let u : Fin 8 → ℤ := fun i ↦ z i / 2
    have hu_eq : ∀ i : Fin 8, z i = 2 * u i := fun i ↦ by have := hpar i; dsimp [u]; omega
    have hu_sq : ∑ i : Fin 8, u i * u i = 2 := by
      have h4 : ∑ i : Fin 8, z i * z i = 4 * ∑ i : Fin 8, u i * u i := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [hu_eq i]; ring
      omega
    have hu_vals : ∀ i : Fin 8, u i = 0 ∨ u i = 1 ∨ u i = -1 := fun i ↦ by
      have hle := Finset.single_le_sum (f := fun j : Fin 8 ↦ u j * u j)
        (fun j _ ↦ mul_self_nonneg (u j)) (Finset.mem_univ i)
      by_contra h; push Not at h
      rcases (by omega : 2 ≤ u i ∨ u i ≤ -2) with h1 | h1 <;> nlinarith
    let S : Finset (Fin 8) := Finset.univ.filter (fun i ↦ u i ≠ 0)
    have hS_card : S.card = 2 := by
      have hsumS : ∑ i ∈ S, u i * u i = 2 := by
        rw [← hu_sq, Finset.sum_filter]
        exact Finset.sum_congr rfl fun i _ ↦ by by_cases h : u i = 0 <;> simp [h]
      have hones : ∀ i ∈ S, u i * u i = 1 := fun i hi ↦ by
        have hne : u i ≠ 0 := (Finset.mem_filter.mp hi).2
        rcases hu_vals i with h | h | h <;> simp_all
      rw [Finset.sum_congr rfl hones, Finset.sum_const, nsmul_eq_mul, mul_one] at hsumS
      exact Int.ofNat.inj hsumS
    obtain ⟨a, b, hab, hSab⟩ := Finset.card_eq_two.mp hS_card
    wlog hlt : a < b generalizing a b
    · exact this b a hab.symm (by rw [Finset.pair_comm]; exact hSab)
        (lt_of_le_of_ne (not_lt.mp hlt) hab.symm)
    have hnz : ∀ x : Fin 8, x ∈ S → (if u x = 1 then (2 : ℤ) else -2) = z x := fun x hx ↦ by
      have hne : u x ≠ 0 := (Finset.mem_filter.mp hx).2
      rcases hu_vals x with h | h | h
      · exact absurd h hne
      · simp [h, hu_eq x]
      · simp [h, hu_eq x]
    refine ⟨(⟨(a, b), hlt⟩, (decide (u a = 1), decide (u b = 1))), ?_⟩
    ext i; simp only [e8EvenVec]
    by_cases hia : i = a
    · subst hia; simp [hnz i (by rw [hSab]; simp)]
    · by_cases hib : i = b
      · subst hib; simp [hia, hnz i (by rw [hSab]; simp)]
      · have hu0 : u i = 0 := by
          by_contra hne; have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
          rw [hSab] at hiS; simp [hia, hib] at hiS
        simp [hia, hib, hu_eq i, hu0]
  · right
    have hge1 : ∀ i : Fin 8, 1 ≤ z i * z i := fun i ↦ by
      have hne : z i ≠ 0 := fun h0 ↦ by have := hpar i; omega
      have := Int.one_le_abs hne; rcases abs_choice (z i) with h | h <;> nlinarith
    have hz_pm : ∀ i : Fin 8, z i = 1 ∨ z i = -1 := fun i ↦ by
      have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Fin 8)) (fun j ↦ z j * z j)
        (Finset.mem_univ i)
      have hrest : (7 : ℤ) ≤ ∑ j ∈ Finset.univ.erase i, z j * z j :=
        calc (7 : ℤ) = ∑ _j ∈ Finset.univ.erase i, (1 : ℤ) := by
              rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i)]; norm_num
          _ ≤ _ := Finset.sum_le_sum fun j _ ↦ hge1 j
      have : (z i - 1) * (z i + 1) = 0 := by have := hge1 i; nlinarith
      rcases mul_eq_zero.mp this with h | h <;> [left; right] <;> omega
    let s : Fin 7 → Bool := fun i ↦ decide (z i.castSucc = 1)
    refine ⟨s, ?_⟩
    have h7 : ∀ i : Fin 7, (if s i then (1 : ℤ) else -1) = z i.castSucc := fun i ↦ by
      rcases hz_pm i.castSucc with h | h <;> simp [s, h]
    have hsum_split : ∑ i : Fin 8, z i = (∑ i : Fin 7, z i.castSucc) + z (Fin.last 7) :=
      Fin.sum_univ_castSucc z
    ext r; induction r using Fin.lastCases
    · simp only [e8OddOf7, Fin.snoc_last, h7]
      rcases hz_pm (Fin.last 7) with h | h <;> rw [h] at hsum_split ⊢ <;> split_ifs <;> omega
    · rename_i i; simp only [e8OddOf7, Fin.snoc_castSucc, h7]

/-- Complete classification of minimal vectors of the $E_8$ Gram matrix `calGInt 4`:
$v^t \mathcal{G}_1 v = 8$ holds if and only if $v = \pm v_i$ for one of the 120 rows of
`lattVecsK12`. -/
theorem calGInt_four_eq_eight_iff (v : Fin 8 → ℤ) :
    v ⬝ᵥ (calGInt 4 *ᵥ v) = 8 ↔ ∃ i : Fin 120, v = lattVecsK12 i ∨ v = -lattVecsK12 i := by
  constructor
  · intro hv
    let f : Fin 120 × Bool → (Fin 8 → ℤ) :=
      fun p ↦ e8Emb *ᵥ (if p.2 then lattVecsK12 p.1 else -lattVecsK12 p.1)
    have hf_inj : Function.Injective f := by
      intro ⟨i, b1⟩ ⟨j, b2⟩ h; have h' := e8Emb_mulVec_injective h
      cases b1 <;> cases b2
      · simp only [Bool.false_eq_true, ↓reduceIte, neg_inj] at h'
        exact Prod.ext (lattVecsK12_injective h') rfl
      · simp only [Bool.false_eq_true, ↓reduceIte] at h'
        exact absurd h'.symm (lattVecsK12_ne_neg j i)
      · simp only [Bool.false_eq_true, ↓reduceIte] at h'; exact absurd h' (lattVecsK12_ne_neg i j)
      · simp only [↓reduceIte] at h'; exact Prod.ext (lattVecsK12_injective h') rfl
    have hT_card : (Set.range f).ncard = 240 := by
      rw [Set.ncard_range_of_injective hf_inj, Nat.card_eq_fintype_card, Fintype.card_prod,
        Fintype.card_fin, Fintype.card_bool]
    have hT_sub : Set.range f ⊆ e8EvenSet ∪ e8OddSet := by
      rintro _ ⟨⟨i, b⟩, rfl⟩
      refine e8Emb_mem_union_of_quad_eq_eight ?_
      cases b <;> simp [mulVec_neg, dotProduct_neg, neg_dotProduct, lattVecsK12_quadForm]
    have hU_fin : (e8EvenSet ∪ e8OddSet).Finite := (Set.finite_range _).union (Set.finite_range _)
    have hU_card : (e8EvenSet ∪ e8OddSet).ncard ≤ (Set.range f).ncard :=
      (Set.ncard_union_le _ _).trans (by linarith [e8EvenSet_ncard_le, e8OddSet_ncard_le])
    have hmem : e8Emb *ᵥ v ∈ Set.range f :=
      (Set.eq_of_subset_of_ncard_le hT_sub hU_card hU_fin) ▸ e8Emb_mem_union_of_quad_eq_eight hv
    obtain ⟨⟨i, b⟩, hib⟩ := hmem
    have hv' := e8Emb_mulVec_injective hib.symm
    cases b
    · exact ⟨i, Or.inr (by simpa using hv')⟩
    · exact ⟨i, Or.inl (by simpa using hv')⟩
  · rintro ⟨i, rfl | rfl⟩
    · exact lattVecsK12_quadForm i
    · simp only [mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg, lattVecsK12_quadForm]

private lemma lattVecsK12_m7_eq_two_imp_k3Idx_bool :
    (List.finRange 120).all (fun j ↦ if j = 0 then true else
      let x : Fin 7 → ℤ := fun r ↦ lattVecsK12 j r.castSucc
      if x ⬝ᵥ (m7Loc *ᵥ x) = 2 then
        (List.finRange 91).any (fun i ↦ decide (i ≠ 0 ∧ lattVecsK3Idx i = j))
      else true) = true := by decide

private lemma lattVecsK12_m7_eq_two_imp_k3Idx {j : Fin 120} (hj : j ≠ 0)
    (hm7 : (fun r : Fin 7 ↦ lattVecsK12 j r.castSucc) ⬝ᵥ
      (upperLeftM7 *ᵥ fun r : Fin 7 ↦ lattVecsK12 j r.castSucc) = 2) :
    ∃ i : Fin 91, i ≠ 0 ∧ lattVecsK3Idx i = j := by
  rw [← m7Loc_eq] at hm7
  have h := List.all_eq_true.mp lattVecsK12_m7_eq_two_imp_k3Idx_bool j (List.mem_finRange j)
  simp only [hj, ↓reduceIte, hm7, List.any_eq_true] at h
  obtain ⟨i, _, hi⟩ := h; exact ⟨i, of_decide_eq_true hi⟩

/-- Complete classification of minimal vectors of $\mathcal{G}_k$ for $k \ge 3$:
$v^t \mathcal{G}_k v = 2 \kappa(k)^2$ holds if and only if $v = \pm v_i$ for one of the 91 rows of
`lattVecsK3 k`. -/
theorem calGInt_eq_two_K_iff {k : ℕ} (hk : 3 ≤ k) (v : Fin 8 → ℤ) :
    v ⬝ᵥ (calGInt (kappa k ^ 2) *ᵥ v) = 2 * (kappa k : ℤ) ^ 2 ↔
      ∃ i : Fin 91, v = lattVecsK3 k i ∨ v = -lattVecsK3 k i := by
  constructor
  · intro hv
    let x : Fin 7 → ℤ := fun r ↦ v r.castSucc; let x7 : ℤ := v (Fin.last 7)
    have hsplit := dotProduct_calGInt_split (kappa k ^ 2) x x7; rw [snoc_vec8 v] at hsplit
    have hK_gt : (4 : ℤ) < (kappa k : ℤ) ^ 2 := by
      have : (4 : ℤ) ≤ (kappa k : ℤ) := by exact_mod_cast kappa_ge_four_of_three_le hk
      nlinarith
    by_cases hx : x = 0
    · have hv_snoc : v = Fin.snoc (α := fun _ ↦ ℤ) 0 x7 := by
        rw [← snoc_vec8 v]; exact congrArg (fun y ↦ Fin.snoc (α := fun _ ↦ ℤ) y x7) hx
      have h8 : 8 * x7 ^ 2 = 2 * (kappa k : ℤ) ^ 2 := by
        rw [← calGInt_snoc_zero (kappa k ^ 2) x7, ← hv_snoc, hv]
      have h2x : (2 * x7 - (kappa k : ℤ)) * (2 * x7 + (kappa k : ℤ)) = 0 := by linarith
      have hk0 : lattVecsK3 k 0 = Fin.snoc (α := fun _ ↦ ℤ) 0 (((k + 1) / 2 : ℕ) : ℤ) := by
        ext r; fin_cases r <;> rfl
      refine ⟨0, ?_⟩
      rcases mul_eq_zero.mp h2x with h | h
      · left; rw [hv_snoc, hk0]
        have hx7 : x7 = (((k + 1) / 2 : ℕ) : ℤ) := by rw [kappa_def] at h; push_cast at h; omega
        rw [hx7]
      · right; rw [hv_snoc, hk0]
        have hx7 : x7 = -(((k + 1) / 2 : ℕ) : ℤ) := by rw [kappa_def] at h; push_cast at h; omega
        ext r; induction r using Fin.lastCases <;>
          simp only [Pi.neg_apply, Fin.snoc_last, Fin.snoc_castSucc, Pi.zero_apply, neg_zero, hx7]
    · have hv_ne : v ≠ 0 := fun h0 ↦ hx (by ext r; simp [x, h0])
      have hm7_ge := dotProduct_upperLeftM7_ge_two x hx
      have h4_ge := dotProduct_calGInt_four_ge_eight v hv_ne
      push_cast at hsplit
      have hmul : ((kappa k : ℤ) ^ 2 - 4) * 2 ≤
          ((kappa k : ℤ) ^ 2 - 4) * (x ⬝ᵥ (upperLeftM7 *ᵥ x)) :=
        mul_le_mul_of_nonneg_left hm7_ge (by omega)
      have hm7_eq : x ⬝ᵥ (upperLeftM7 *ᵥ x) = 2 := by nlinarith
      have h4_eq : v ⬝ᵥ (calGInt 4 *ᵥ v) = 8 := by nlinarith
      have h0z : ∀ r : Fin 7, lattVecsK12 0 r.castSucc = 0 := fun r ↦ by fin_cases r <;> rfl
      obtain ⟨j, hjv | hjv⟩ := (calGInt_four_eq_eight_iff v).mp h4_eq
      · have hj_ne : j ≠ 0 := fun h0 ↦ hx (by ext r; simp only [x, hjv, h0, h0z r, Pi.zero_apply])
        obtain ⟨i, hi_ne, hij⟩ := lattVecsK12_m7_eq_two_imp_k3Idx hj_ne
          (by simpa [x, hjv] using hm7_eq)
        exact ⟨i, Or.inl (by rw [lattVecsK3_of_ne_zero k hi_ne, hij, hjv])⟩
      · have hj_ne : j ≠ 0 := fun h0 ↦ hx (by
          ext r; simp only [x, hjv, h0, Pi.neg_apply, h0z r, neg_zero, Pi.zero_apply])
        have hneg : x = -(fun r : Fin 7 ↦ lattVecsK12 j r.castSucc) := by ext r; simp [x, hjv]
        obtain ⟨i, hi_ne, hij⟩ := lattVecsK12_m7_eq_two_imp_k3Idx hj_ne
          (by simpa [hneg, mulVec_neg, dotProduct_neg, neg_dotProduct] using hm7_eq)
        exact ⟨i, Or.inr (by rw [lattVecsK3_of_ne_zero k hi_ne, hij, hjv])⟩
  · rintro ⟨i, rfl | rfl⟩
    · exact lattVecsK3_quadForm k (by omega) i
    · simp only [mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg,
        lattVecsK3_quadForm k (by omega) i]

private def padVec {d : ℕ} (hd : d ≤ 8) (w : Fin d → ℤ) : Fin 8 → ℤ :=
  fun r ↦ if h : 8 - d ≤ r.1 then w ⟨r.1 - (8 - d), by omega⟩ else 0

private lemma dotProduct_candGramInt_eq_pad {k d : ℕ} (hd : d ≤ 8) (w : Fin d → ℤ) :
    w ⬝ᵥ (candGramInt k d *ᵥ w) = padVec hd w ⬝ᵥ (calGInt (kappa k ^ 2) *ᵥ padVec hd w) := by
  have hsum : ∀ M : Fin 8 → ℤ,
      ∑ j : Fin 8, padVec hd w j * M j = ∑ i : Fin d, w i * M ⟨8 - d + i.1, by omega⟩ := fun M ↦ by
    let f : Fin d → Fin 8 := fun i ↦ ⟨8 - d + i.1, by omega⟩
    have hf_inj : Function.Injective f := fun _ _ h ↦
      Fin.ext (by have := congrArg Fin.val h; dsimp [f] at this; omega)
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.image f Finset.univ)) (fun j _ hj ↦ by
      simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists] at hj
      have hjlt : j.1 < 8 - d := by
        by_contra! hge; exact hj ⟨j.1 - (8 - d), by omega⟩ (Fin.ext (by simp [f]; omega))
      simp [padVec, not_le.mpr hjlt]), Finset.sum_image (fun _ _ _ _ h ↦ hf_inj h)]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [f, padVec, show 8 - d ≤ (f i).1 by simp [f]]
  simp only [dotProduct, mulVec]; rw [hsum]
  refine Finset.sum_congr rfl fun i _ ↦ congrArg (w i * ·) ?_
  have h1 : ∑ j : Fin d, candGramInt k d i j * w j =
      ∑ j : Fin d, w j * calGInt (kappa k ^ 2) ⟨8 - d + i.1, by omega⟩ ⟨8 - d + j.1, by omega⟩ :=
    Finset.sum_congr rfl fun j _ ↦ by rw [candGramInt_apply hd, mul_comm]
  rw [h1, ← hsum]; exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

private lemma pad_eq_pm_iff {n m d : ℕ} (hd8 : d ≤ 8) (hm : m ≤ n) (f : Fin n → (Fin 8 → ℤ))
    (hlead : ∀ j : Fin n, (∀ r : Fin 8, r.1 < 8 - d → f j r = 0) ↔ j.1 < m) (w : Fin d → ℤ) :
    (∃ j : Fin n, padVec hd8 w = f j ∨ padVec hd8 w = -f j) ↔
      ∃ i : Fin m, w = (fun r ↦ f ⟨i.1, lt_of_lt_of_le i.2 hm⟩ ⟨8 - d + r.1, by omega⟩) ∨
        w = -(fun r ↦ f ⟨i.1, lt_of_lt_of_le i.2 hm⟩ ⟨8 - d + r.1, by omega⟩) := by
  constructor
  · rintro ⟨j, hj | hj⟩
    · have h0 : ∀ r : Fin 8, r.1 < 8 - d → f j r = 0 := fun r hr ↦ by
        have := congrFun hj r; simp [padVec, not_le.mpr hr] at this; exact this.symm
      refine ⟨⟨j.1, (hlead j).mp h0⟩, Or.inl ?_⟩
      ext r; simpa [padVec] using congrFun hj ⟨8 - d + r.1, by omega⟩
    · have h0 : ∀ r : Fin 8, r.1 < 8 - d → f j r = 0 := fun r hr ↦ by
        have := congrFun hj r; simp [padVec, not_le.mpr hr] at this; omega
      refine ⟨⟨j.1, (hlead j).mp h0⟩, Or.inr ?_⟩
      ext r; simpa [padVec] using congrFun hj ⟨8 - d + r.1, by omega⟩
  · rintro ⟨i, rfl | rfl⟩
    · refine ⟨⟨i.1, lt_of_lt_of_le i.2 hm⟩, Or.inl ?_⟩
      ext r; by_cases hr : r.1 < 8 - d
      · simp [padVec, not_le.mpr hr, (hlead ⟨i.1, lt_of_lt_of_le i.2 hm⟩).mpr i.2 r hr]
      · simp [padVec, not_lt.mp hr]
    · refine ⟨⟨i.1, lt_of_lt_of_le i.2 hm⟩, Or.inr ?_⟩
      ext r; by_cases hr : r.1 < 8 - d
      · simp [padVec, not_le.mpr hr, (hlead ⟨i.1, lt_of_lt_of_le i.2 hm⟩).mpr i.2 r hr]
      · simp [padVec, not_lt.mp hr]

/-- Complete classification of minimal vectors of `candGramInt k d` for $k \in \{1, 2\}$ and
$1 \le d \le 8$. -/
theorem candGramInt_eq_two_K_iff_k12 {k d : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ 2) (hd1 : 1 ≤ d)
    (hd8 : d ≤ 8) (w : Fin d → ℤ) :
    w ⬝ᵥ (candGramInt k d *ᵥ w) = 2 * (kappa k : ℤ) ^ 2 ↔
      ∃ i : Fin (candHalfMultK12 d),
        w = lattVecsK12Dim d hd1 hd8 i ∨ w = -lattVecsK12Dim d hd1 hd8 i := by
  have hkap : kappa k = 2 := by rcases (by omega : k = 1 ∨ k = 2) with rfl | rfl <;> simp
  rw [dotProduct_candGramInt_eq_pad hd8 w, hkap]; norm_num only; rw [calGInt_four_eq_eight_iff]
  exact pad_eq_pm_iff hd8 (candHalfMultK12_le_120 d) lattVecsK12
    (lattVecsK12_leading_zeros_iff hd1 hd8) w

/-- Complete classification of minimal vectors of `candGramInt k d` for $k \ge 3$ and
$1 \le d \le 8$. -/
theorem candGramInt_eq_two_K_iff_k3 {k d : ℕ} (hk : 3 ≤ k) (hd1 : 1 ≤ d) (hd8 : d ≤ 8)
    (w : Fin d → ℤ) :
    w ⬝ᵥ (candGramInt k d *ᵥ w) = 2 * (kappa k : ℤ) ^ 2 ↔
      ∃ i : Fin (candHalfMultK3 d),
        w = lattVecsK3Dim k d hd1 hd8 i ∨ w = -lattVecsK3Dim k d hd1 hd8 i := by
  rw [dotProduct_candGramInt_eq_pad hd8 w, calGInt_eq_two_K_iff hk]
  exact pad_eq_pm_iff hd8 (candHalfMultK3_le_91 d) (lattVecsK3 k)
    (lattVecsK3_leading_zeros_iff hd1 hd8) w

/-- Complete classification of strictly shorter dual vectors (`wᵀ G w < 2 κ(k)²`) for
$k \ge 1$ and $1 \le d \le 8$. -/
theorem candGramInt_lt_two_K_iff {k d : ℕ} (hk : 1 ≤ k) (hd1 : 1 ≤ d) (hd8 : d ≤ 8)
    (w : Fin d → ℤ) :
    w ⬝ᵥ (candGramInt k d *ᵥ w) < 2 * (kappa k : ℤ) ^ 2 ↔
      (∀ i : Fin d, i.1 + 1 < d → w i = 0) ∧
        |w ⟨d - 1, by omega⟩| < ((kappa k / 2 : ℕ) : ℤ) := by
  have hkap_eq : (kappa k : ℤ) = 2 * ((kappa k / 2 : ℕ) : ℤ) := by rw [kappa_def]; omega
  have hquad_last : (∀ i : Fin d, i.1 + 1 < d → w i = 0) →
      w ⬝ᵥ (candGramInt k d *ᵥ w) = 8 * w ⟨d - 1, by omega⟩ ^ 2 := fun h0 ↦ by
    rw [dotProduct_candGramInt_eq_pad hd8 w]
    have hpad : padVec hd8 w = Fin.snoc (α := fun _ ↦ ℤ) 0 (w ⟨d - 1, by omega⟩) := by
      ext r; induction r using Fin.lastCases
      · simp only [Fin.snoc_last, padVec, Fin.val_last, show 8 - d ≤ 7 by omega, ↓reduceDIte]
        exact congrArg w (Fin.ext (by dsimp; omega))
      · rename_i r'; simp only [Fin.snoc_castSucc, Pi.zero_apply, padVec, Fin.val_castSucc]
        split_ifs with hle
        · exact h0 ⟨r'.1 - (8 - d), by omega⟩ (by dsimp; omega)
        · rfl
    rw [hpad, calGInt_snoc_zero]
  constructor
  · intro hlt
    have h0 : ∀ i : Fin d, i.1 + 1 < d → w i = 0 := fun i hi ↦ by
      by_contra hne
      have := dotProduct_candGramInt_ge hk hd1 hd8 (w := w) ⟨⟨i.1, by omega⟩, hne⟩; omega
    refine ⟨h0, ?_⟩; rw [hquad_last h0, hkap_eq] at hlt
    have hnn : (0 : ℤ) ≤ ((kappa k / 2 : ℕ) : ℤ) := Int.natCast_nonneg _
    rcases abs_choice (w ⟨d - 1, by omega⟩) with h | h <;> nlinarith
  · rintro ⟨h0, hlt⟩
    rw [hquad_last h0, hkap_eq, ← sq_abs (w ⟨d - 1, by omega⟩)]
    have : (0 : ℤ) ≤ |w ⟨d - 1, by omega⟩| := abs_nonneg _; nlinarith

/-- Exact count of dual vectors with $w^t G^\circ_{k,d} w < 2 \kappa(k)^2$: there are
$\kappa(k) - 1$ such vectors (including $0$). -/
theorem ncard_candGramInt_lt_two_K {k d : ℕ} (hk : 1 ≤ k) (hd1 : 1 ≤ d) (hd8 : d ≤ 8) :
    {w : Fin d → ℤ | w ⬝ᵥ (candGramInt k d *ᵥ w) < 2 * (kappa k : ℤ) ^ 2}.ncard =
      kappa k - 1 := by
  set m : ℕ := kappa k / 2
  have hkap : kappa k = 2 * m := by dsimp [m]; rw [kappa_def]; omega
  have hm_pos : 1 ≤ m := by have := kappa_ge_two_of_pos (by omega : 0 < k); omega
  let e : ℤ → (Fin d → ℤ) := fun t i ↦ if i.1 = d - 1 then t else 0
  have he_inj : Function.Injective e := fun s t h ↦ by
    simpa [e] using congrFun h ⟨d - 1, by omega⟩
  let S : Finset ℤ := Finset.Ioo (-(m : ℤ)) (m : ℤ)
  have hset : {w : Fin d → ℤ | w ⬝ᵥ (candGramInt k d *ᵥ w) < 2 * (kappa k : ℤ) ^ 2} =
      ↑(S.image e) := by
    ext w
    simp only [Set.mem_ofPred_eq, candGramInt_lt_two_K_iff hk hd1 hd8, Finset.coe_image,
      Set.mem_image, Finset.mem_coe, S, Finset.mem_Ioo]
    constructor
    · rintro ⟨h0, hlt⟩
      refine ⟨w ⟨d - 1, by omega⟩, abs_lt.mp hlt, ?_⟩
      ext i; simp only [e]
      by_cases hi : i.1 = d - 1
      · simp [hi, show (⟨d - 1, by omega⟩ : Fin d) = i from Fin.ext hi.symm]
      · simp [hi, h0 i (by omega)]
    · rintro ⟨t, ht, rfl⟩
      refine ⟨fun i hi ↦ by simp [e, show i.1 ≠ d - 1 by omega], ?_⟩
      have hlast : e t ⟨d - 1, by omega⟩ = t := by simp [e]
      rw [hlast]; exact abs_lt.mpr ht
  rw [hset, Set.ncard_coe_finset, Finset.card_image_of_injective _ he_inj, Int.card_Ioo]; omega

private lemma ncard_pm_range {α : Type*} {n : ℕ} (f : Fin n → (α → ℤ))
    (hinj : Function.Injective f) (hne : ∀ i j, f i ≠ -f j) :
    {w : α → ℤ | ∃ i : Fin n, w = f i ∨ w = -f i}.ncard = 2 * n := by
  classical
  let g : Fin n × Bool → (α → ℤ) := fun p ↦ if p.2 then f p.1 else -f p.1
  have hg_inj : Function.Injective g := by
    intro ⟨i, b1⟩ ⟨j, b2⟩ h
    cases b1 <;> cases b2
    · simp only [g, Bool.false_eq_true, ↓reduceIte, neg_inj] at h; exact Prod.ext (hinj h) rfl
    · simp only [g, Bool.false_eq_true, ↓reduceIte] at h; exact absurd h.symm (hne j i)
    · simp only [g, Bool.false_eq_true, ↓reduceIte] at h; exact absurd h (hne i j)
    · simp only [g, ↓reduceIte] at h; exact Prod.ext (hinj h) rfl
  have hset : {w : α → ℤ | ∃ i : Fin n, w = f i ∨ w = -f i} = ↑(Finset.univ.image g) := by
    ext w; simp only [Set.mem_ofPred_eq, Finset.coe_image, Set.mem_image, Finset.mem_coe,
      Finset.mem_univ, true_and, Prod.exists, Bool.exists_bool, g]
    exact ⟨fun ⟨i, h⟩ ↦ h.elim (fun h ↦ ⟨i, Or.inr h.symm⟩) (fun h ↦ ⟨i, Or.inl h.symm⟩),
      fun ⟨i, h⟩ ↦ h.elim (fun h ↦ ⟨i, Or.inr h.symm⟩) (fun h ↦ ⟨i, Or.inl h.symm⟩)⟩
  rw [hset, Set.ncard_coe_finset, Finset.card_image_of_injective _ hg_inj, Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, mul_comm]

/-- Exact multiplicity count of minimal vectors for $k \in \{1, 2\}$ and $1 \le d \le 8$. -/
theorem ncard_candGramInt_eq_two_K_k12 {k d : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ 2) (hd1 : 1 ≤ d)
    (hd8 : d ≤ 8) :
    {w : Fin d → ℤ | w ⬝ᵥ (candGramInt k d *ᵥ w) = 2 * (kappa k : ℤ) ^ 2}.ncard =
      2 * candHalfMultK12 d := by
  simp_rw [candGramInt_eq_two_K_iff_k12 hk1 hk2 hd1 hd8]
  exact ncard_pm_range _ (lattVecsK12Dim_injective hd1 hd8) (lattVecsK12Dim_ne_neg hd1 hd8)

/-- Exact multiplicity count of minimal vectors for $k \ge 3$ and $1 \le d \le 8$. -/
theorem ncard_candGramInt_eq_two_K_k3 {k d : ℕ} (hk : 3 ≤ k) (hd1 : 1 ≤ d) (hd8 : d ≤ 8) :
    {w : Fin d → ℤ | w ⬝ᵥ (candGramInt k d *ᵥ w) = 2 * (kappa k : ℤ) ^ 2}.ncard =
      2 * candHalfMultK3 d := by
  simp_rw [candGramInt_eq_two_K_iff_k3 hk hd1 hd8]
  exact ncard_pm_range _ (lattVecsK3Dim_injective (by omega) hd1 hd8)
    (lattVecsK3Dim_ne_neg (by omega) hd1 hd8)

end MinimalVectorClassification

end Papers.arxiv_2202_08351
