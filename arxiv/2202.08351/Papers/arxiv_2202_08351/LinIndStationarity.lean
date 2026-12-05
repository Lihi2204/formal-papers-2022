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

public import Papers.arxiv_2202_08351.LatticeVectors
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Span.Basic

import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Linear Independence and Stationarity Certificates for Candidate Tori

Linear independence and spanning of the rank-one outer products $v_j v_j^t$ (Section 4.1) and
exact algebraic verification of the stationarity coefficients $c^\circ$ (Section 4.2, Numerical
Observation `no:Stat`) for the candidate flat tori $T^\circ_{k,d}$ ($1 \le d \le 8$, $k \ge 1$).

## Main declarations

- **Linear independence and spanning (Section 4.1)**: `Papers.arxiv_2202_08351.linIndIndices`,
  `symmPair8`, `linIndMatrix`, `linIndBlock`, `abs_det_linIndBlock`, `outerProducts_span_symm_k3`,
  `outerProducts_span_symm_k12`.
- **Stationarity (Section 4.2)**: `statCoeffA`, `statCoeffB`, `statRedIndices`,
  `candStatCoeffK12`, `candStatCoeffK3`, `candStatCoeffK12_pos`, `candStatCoeffK3_pos`,
  `candStat_sum_outerProducts_mul_candGram_k12`, `candStat_sum_outerProducts_mul_candGram_k3`,
  `candGram_three_inv`, `sum_candStatCoeffK3_three`, `sum_candStatCoeffK3_outerProducts_three`.

## Source correspondence

- `main.tex`: Sections 4.1 and 4.2.
- All results are proved under standard Lean axioms.
-/

public section

open Matrix
open scoped BigOperators

namespace Papers.arxiv_2202_08351

private def calGIntLoc (K : ℕ) : Matrix (Fin 8) (Fin 8) ℤ := let k : ℤ := K; Matrix.of ![
  ![2 * k, k, k, 0, k, 0, k, -4], ![k, 2 * k, 0, 0, 0, 0, k, -4],
  ![k, 0, 2 * k, 0, k, 0, 0, 0], ![0, 0, 0, 2 * k, -k, k, -k, 0],
  ![k, 0, k, -k, 2 * k, 0, k, 0], ![0, 0, 0, k, 0, 2 * k, -k, 0],
  ![k, k, 0, -k, k, -k, 2 * k, -4], ![-4, -4, 0, 0, 0, 0, -4, 8]]

private lemma calGIntLoc_eq (K : ℕ) : calGIntLoc K = calGInt K := by
  ext i j; simp only [calGIntLoc, calGInt_apply, Matrix.of_apply]

section LinearIndependence

/-- Triangular number bound `d * (d + 1) / 2 ≤ 36` for `d ≤ 8`. -/
theorem tri_le_36 {d : ℕ} (hd : d ≤ 8) : d * (d + 1) / 2 ≤ 36 := by
  have : d * (d + 1) ≤ 72 := by nlinarith
  omega

/-- The 36 indices $J$ (0-indexed into `lattVecsK3`) from Section 4.1 (`s:LinInd`). -/
def linIndIndices : Fin 36 → Fin 91 := fun c ↦ ([
  0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 15, 16, 19, 20, 21,
  22, 23, 24, 31, 32, 33, 34, 35, 36, 48, 53, 55, 63, 65, 66, 81, 82, 83
] : List (Fin 91)).getD c.1 0

/-- Definitional unfolding of `linIndIndices`. -/
theorem linIndIndices_def : linIndIndices = fun c ↦ ([
  0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 15, 16, 19, 20, 21,
  22, 23, 24, 31, 32, 33, 34, 35, 36, 48, 53, 55, 63, 65, 66, 81, 82, 83
] : List (Fin 91)).getD c.1 0 := by rfl

/-- Row-major enumeration of the 36 upper-triangular index pairs $(i, j)$ with $0 \le i \le j < 8$.
-/
def symmPair8 : Fin 36 → Fin 8 × Fin 8 := fun r ↦ ([
  (0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(1,1),(1,2),(1,3),(1,4),
  (1,5),(1,6),(1,7),(2,2),(2,3),(2,4),(2,5),(2,6),(2,7),(3,3),(3,4),(3,5),
  (3,6),(3,7),(4,4),(4,5),(4,6),(4,7),(5,5),(5,6),(5,7),(6,6),(6,7),(7,7)
] : List (Fin 8 × Fin 8)).getD r.1 (0, 0)

/-- Definitional unfolding of `symmPair8`. -/
theorem symmPair8_def : symmPair8 = fun r ↦ ([
  (0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(1,1),(1,2),(1,3),(1,4),
  (1,5),(1,6),(1,7),(2,2),(2,3),(2,4),(2,5),(2,6),(2,7),(3,3),(3,4),(3,5),
  (3,6),(3,7),(4,4),(4,5),(4,6),(4,7),(5,5),(5,6),(5,7),(6,6),(6,7),(7,7)
] : List (Fin 8 × Fin 8)).getD r.1 (0, 0) := by rfl

/-- The $36 \times 36$ matrix $F$ from Section 4.1 whose columns are the vectorized upper-triangular
parts of $v_j v_j^t$ for $j \in J$. -/
noncomputable def linIndMatrix (k : ℕ) : Matrix (Fin 36) (Fin 36) ℝ := Matrix.of fun r c ↦
  (lattVecsK3 k (linIndIndices c) (symmPair8 r).1 : ℝ) *
    (lattVecsK3 k (linIndIndices c) (symmPair8 r).2 : ℝ)

/-- Definitional unfolding of `linIndMatrix`. -/
theorem linIndMatrix_def (k : ℕ) : linIndMatrix k = Matrix.of fun r c ↦
    (lattVecsK3 k (linIndIndices c) (symmPair8 r).1 : ℝ) *
      (lattVecsK3 k (linIndIndices c) (symmPair8 r).2 : ℝ) := by rfl

@[simp] theorem linIndMatrix_apply (k : ℕ) (r c : Fin 36) :
    linIndMatrix k r c =
      (lattVecsK3 k (linIndIndices c) (symmPair8 r).1 : ℝ) *
        (lattVecsK3 k (linIndIndices c) (symmPair8 r).2 : ℝ) := by rfl

/-- The lower-left $\binom{d+1}{2} \times \binom{d+1}{2}$ block $F_d$ of `linIndMatrix k`
(zero for `d > 8`). -/
noncomputable def linIndBlock (k d : ℕ) :
    Matrix (Fin (d * (d + 1) / 2)) (Fin (d * (d + 1) / 2)) ℝ :=
  if hd : d ≤ 8 then
    (linIndMatrix k).submatrix
      (fun r ↦ ⟨36 - d * (d + 1) / 2 + r.1, by have := tri_le_36 hd; omega⟩)
      (fun c ↦ ⟨c.1, lt_of_lt_of_le c.2 (tri_le_36 hd)⟩)
  else 0

/-- Definitional unfolding of `linIndBlock`. -/
theorem linIndBlock_def (k d : ℕ) : linIndBlock k d =
    if hd : d ≤ 8 then
      (linIndMatrix k).submatrix
        (fun r ↦ ⟨36 - d * (d + 1) / 2 + r.1, by have := tri_le_36 hd; omega⟩)
        (fun c ↦ ⟨c.1, lt_of_lt_of_le c.2 (tri_le_36 hd)⟩)
    else 0 := by rfl

@[simp] theorem linIndBlock_apply {k d : ℕ} (hd : d ≤ 8) (r c : Fin (d * (d + 1) / 2)) :
    linIndBlock k d r c =
      linIndMatrix k ⟨36 - d * (d + 1) / 2 + r.1, by have := tri_le_36 hd; omega⟩
        ⟨c.1, lt_of_lt_of_le c.2 (tri_le_36 hd)⟩ := by simp [linIndBlock_def, hd]

private def linIndMatrixInt : Matrix (Fin 36) (Fin 36) ℤ := Matrix.of fun r c ↦
  let p := symmPair8 r; let v := lattVecsK12 (lattVecsK3Idx (linIndIndices c)); v p.1 * v p.2

private def linIndRowOrder : List ℕ :=
  [35, 33, 34, 30, 31, 32, 26, 28, 29, 27, 21, 24, 25, 23, 22, 15, 17, 19,
   20, 16, 18, 8, 14, 13, 12, 11, 10, 9, 0, 7, 1, 2, 6, 5, 4, 3]

private def linIndColOrder : List ℕ :=
  [0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 14, 13, 11, 12, 15, 17, 20,
   19, 18, 16, 21, 27, 23, 22, 25, 24, 26, 28, 35, 32, 31, 30, 29, 33, 34]

private lemma linIndOrders_valid_bool :
    (List.finRange 9).all (fun d ↦ if d.1 = 0 then true else
      let m := d.1 * (d.1 + 1) / 2
      (List.finRange m).all (fun i ↦
        let ri := linIndRowOrder.getD i.1 0; let ci := linIndColOrder.getD i.1 0
        decide (36 - m ≤ ri ∧ ri < 36 ∧ ci < m) && (List.finRange m).all (fun j ↦
          if i = j then true else decide (linIndRowOrder.getD i.1 0 ≠ linIndRowOrder.getD j.1 0 ∧
            linIndColOrder.getD i.1 0 ≠ linIndColOrder.getD j.1 0)))) = true := by decide

private lemma linIndMatrixInt_tri_bool :
    (List.finRange 36).all (fun i ↦ (List.finRange 36).all (fun j ↦
      let ri : Fin 36 := ⟨linIndRowOrder.getD i.1 0,
        (by decide : ∀ t : Fin 36, linIndRowOrder.getD t.1 0 < 36) i⟩
      let cj : Fin 36 := ⟨linIndColOrder.getD j.1 0,
        (by decide : ∀ t : Fin 36, linIndColOrder.getD t.1 0 < 36) j⟩
      if j < i then decide (linIndMatrixInt ri cj = 0)
      else if i = j then decide (linIndMatrixInt ri cj = 1 ∨ linIndMatrixInt ri cj = -1)
      else true)) = true := by decide

private lemma linIndMatrix_eq_int_of_ne_zero (k : ℕ) (r c : Fin 36) (hc : c ≠ 0) :
    linIndMatrix k r c = (linIndMatrixInt r c : ℝ) := by
  have hne : linIndIndices c ≠ 0 := by
    have h : (List.finRange 36).all (fun c ↦
      if c = 0 then true else decide (linIndIndices c ≠ 0)) = true := by decide
    simpa [hc] using List.all_eq_true.mp h c (List.mem_finRange c)
  simp [linIndMatrix_apply, linIndMatrixInt, lattVecsK3_of_ne_zero k hne]

private lemma linIndMatrix_col_zero (k : ℕ) (r : Fin 36) :
    linIndMatrix k r 0 = if r.1 = 35 then (kappa k : ℝ) ^ 2 / 4 else 0 := by
  have h0 : linIndIndices 0 = 0 := rfl
  rw [linIndMatrix_apply, h0, lattVecsK3_zero]
  by_cases hr : r.1 = 35
  · have hr' : r = ⟨35, by omega⟩ := Fin.ext hr
    simp only [hr, ↓reduceIte]; rw [hr']
    have hp : symmPair8 ⟨35, by omega⟩ = (7, 7) := rfl; rw [hp]
    have h2 : (2 : ℝ) * (((k + 1) / 2 : ℕ) : ℝ) = (kappa k : ℝ) := by
      rw [kappa_def]; push_cast; ring
    change (((((k + 1) / 2 : ℕ) : ℤ) : ℝ) * ((((k + 1) / 2 : ℕ) : ℤ) : ℝ)) =
      (kappa k : ℝ) ^ 2 / 4
    rw [Int.cast_natCast, ← h2]; ring
  · simp only [hr, ↓reduceIte]
    have hlt : (symmPair8 r).1.1 < 7 := by
      have h : (List.finRange 36).all (fun r ↦
        if r.1 = 35 then true else decide ((symmPair8 r).1.1 < 7)) = true := by decide
      simpa [hr] using List.all_eq_true.mp h r (List.mem_finRange r)
    have hz : (![0, 0, 0, 0, 0, 0, 0, (((k + 1) / 2 : ℕ) : ℤ)] : Fin 8 → ℤ)
        (symmPair8 r).1 = 0 := by
      generalize (symmPair8 r).1 = idx at hlt ⊢
      fin_cases idx <;> first | rfl | (exfalso; dsimp at hlt; omega)
    rw [hz, Int.cast_zero, zero_mul]

/-- Determinant identity of Section 4.1 (`main.tex:717`):
$|\det F_d| = \kappa(k)^2 / 4$ for every $k \ge 1$ and $1 \le d \le 8$. -/
theorem abs_det_linIndBlock {k d : ℕ} (_hk : 1 ≤ k) (hd1 : 1 ≤ d) (hd8 : d ≤ 8) :
    |(linIndBlock k d).det| = (kappa k : ℝ) ^ 2 / 4 := by
  set m := d * (d + 1) / 2
  have hm_le : m ≤ 36 := tri_le_36 hd8
  have hm_pos : 0 < m := by
    have h2 : 2 ≤ d * (d + 1) := by nlinarith
    exact Nat.div_pos h2 (by norm_num)
  have hval := List.all_eq_true.mp linIndOrders_valid_bool ⟨d, by omega⟩ (List.mem_finRange _)
  have hd_ne : (⟨d, by omega⟩ : Fin 9).1 ≠ 0 := by dsimp; omega
  simp only [hd_ne, ↓reduceIte] at hval
  have hbounds : ∀ i : Fin m, 36 - m ≤ linIndRowOrder.getD i.1 0 ∧
      linIndRowOrder.getD i.1 0 < 36 ∧ linIndColOrder.getD i.1 0 < m := fun i ↦
    of_decide_eq_true (Bool.and_eq_true_iff.mp (List.all_eq_true.mp hval i (List.mem_finRange i))).1
  have hneq : ∀ i j : Fin m, i ≠ j →
      linIndRowOrder.getD i.1 0 ≠ linIndRowOrder.getD j.1 0 ∧
        linIndColOrder.getD i.1 0 ≠ linIndColOrder.getD j.1 0 := fun i j hij ↦ by
    have hi := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp hval i (List.mem_finRange i))).2
    simpa [hij] using List.all_eq_true.mp hi j (List.mem_finRange j)
  let rpFun : Fin m → Fin m := fun i ↦
    ⟨linIndRowOrder.getD i.1 0 - (36 - m), by have := hbounds i; omega⟩
  let cpFun : Fin m → Fin m := fun i ↦ ⟨linIndColOrder.getD i.1 0, (hbounds i).2.2⟩
  have hrp_inj : Function.Injective rpFun := fun i j h ↦ by
    by_contra hij; have := (hneq i j hij).1; have h2 := congrArg Fin.val h
    have bi := hbounds i; have bj := hbounds j; dsimp [rpFun] at h2; omega
  have hcp_inj : Function.Injective cpFun := fun i j h ↦ by
    by_contra hij; have := (hneq i j hij).2; have h2 := congrArg Fin.val h
    dsimp [cpFun] at h2; omega
  let rp : Equiv.Perm (Fin m) := Equiv.ofBijective rpFun (Finite.injective_iff_bijective.mp hrp_inj)
  let cp : Equiv.Perm (Fin m) := Equiv.ofBijective cpFun (Finite.injective_iff_bijective.mp hcp_inj)
  let M : Matrix (Fin m) (Fin m) ℝ := (linIndBlock k d).submatrix rp cp
  have hdet_eq : |M.det| = |(linIndBlock k d).det| := by
    have hrow : ((linIndBlock k d).submatrix rp id).det =
        (Equiv.Perm.sign rp : ℝ) * (linIndBlock k d).det := by
      simpa using Matrix.det_permute rp (linIndBlock k d)
    have hcol : M.det = (Equiv.Perm.sign cp : ℝ) * ((linIndBlock k d).submatrix rp id).det := by
      have := Matrix.det_permute cp ((linIndBlock k d).submatrix rp id)ᵀ
      rw [Matrix.det_transpose, ← Matrix.transpose_submatrix, Matrix.det_transpose] at this
      simpa [M] using this
    rw [hcol, hrow, abs_mul, abs_mul]
    have hs : ∀ u : ℤˣ, |(u : ℝ)| = 1 := fun u ↦ by
      rcases Int.units_eq_one_or u with h | h <;> simp [h]
    rw [hs, hs, one_mul, one_mul]
  have hM_entry : ∀ i j : Fin m,
      M i j = linIndMatrix k ⟨linIndRowOrder.getD i.1 0, (hbounds i).2.1⟩
        ⟨linIndColOrder.getD j.1 0, lt_of_lt_of_le (hbounds j).2.2 hm_le⟩ := fun i j ↦ by
    simp only [M, Matrix.submatrix_apply, linIndBlock_apply hd8]
    congr 1; apply Fin.ext
    change 36 - m + (linIndRowOrder.getD i.1 0 - (36 - m)) = linIndRowOrder.getD i.1 0
    have := hbounds i; omega
  have hM_tri : M.BlockTriangular id := by
    intro i j hij; rw [hM_entry i j]
    by_cases hj0 : j.1 = 0
    · have hcj : (⟨linIndColOrder.getD j.1 0, lt_of_lt_of_le (hbounds j).2.2 hm_le⟩ : Fin 36) = 0 :=
        Fin.ext (by dsimp; rw [hj0]; rfl)
      rw [hcj, linIndMatrix_col_zero]
      have hri_ne : linIndRowOrder.getD i.1 0 ≠ 35 := by
        have h1 := (hneq i j (ne_of_gt hij)).1; rw [hj0] at h1; exact h1
      exact ite_eq_right_iff.mpr fun h ↦ absurd h hri_ne
    · have hcj_ne :
          (⟨linIndColOrder.getD j.1 0, lt_of_lt_of_le (hbounds j).2.2 hm_le⟩ : Fin 36) ≠ 0 :=
        fun hc0 ↦ (hneq j ⟨0, hm_pos⟩ (fun h ↦ hj0 (congrArg Fin.val h))).2 (congrArg Fin.val hc0)
      rw [linIndMatrix_eq_int_of_ne_zero k _ _ hcj_ne]
      have htri := List.all_eq_true.mp
        (List.all_eq_true.mp linIndMatrixInt_tri_bool ⟨i.1, lt_of_lt_of_le i.2 hm_le⟩
          (List.mem_finRange _)) ⟨j.1, lt_of_lt_of_le j.2 hm_le⟩ (List.mem_finRange _)
      have hlt' : (⟨j.1, lt_of_lt_of_le j.2 hm_le⟩ : Fin 36) < ⟨i.1, lt_of_lt_of_le i.2 hm_le⟩ :=
        hij
      have hzero : linIndMatrixInt ⟨linIndRowOrder.getD i.1 0, (hbounds i).2.1⟩
          ⟨linIndColOrder.getD j.1 0, lt_of_lt_of_le (hbounds j).2.2 hm_le⟩ = 0 := by
        simpa [hlt'] using htri
      rw [hzero, Int.cast_zero]
  rw [← hdet_eq, Matrix.det_of_isUpperTriangular hM_tri, Finset.abs_prod]
  let i0 : Fin m := ⟨0, hm_pos⟩
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i0)]
  have hdiag0 : |M i0 i0| = (kappa k : ℝ) ^ 2 / 4 := by
    rw [hM_entry i0 i0]
    have hr0 : (⟨linIndRowOrder.getD 0 0, (hbounds i0).2.1⟩ : Fin 36) = ⟨35, by omega⟩ := rfl
    have hc0 : (⟨linIndColOrder.getD 0 0, lt_of_lt_of_le (hbounds i0).2.2 hm_le⟩ : Fin 36) = 0 :=
      rfl
    rw [hr0, hc0, linIndMatrix_col_zero]; simp only [↓reduceIte]
    exact abs_of_nonneg (div_nonneg (sq_nonneg _) (by norm_num))
  have hdiag_rest : ∀ i ∈ Finset.univ.erase i0, |M i i| = 1 := fun i hi ↦ by
    have hci_ne :
        (⟨linIndColOrder.getD i.1 0, lt_of_lt_of_le (hbounds i).2.2 hm_le⟩ : Fin 36) ≠ 0 :=
      fun hc0 ↦ (hneq i i0 (Finset.mem_erase.mp hi).1).2 (congrArg Fin.val hc0)
    rw [hM_entry i i, linIndMatrix_eq_int_of_ne_zero k _ _ hci_ne]
    have htri := List.all_eq_true.mp
      (List.all_eq_true.mp linIndMatrixInt_tri_bool ⟨i.1, lt_of_lt_of_le i.2 hm_le⟩
        (List.mem_finRange _)) ⟨i.1, lt_of_lt_of_le i.2 hm_le⟩ (List.mem_finRange _)
    have hpm : linIndMatrixInt ⟨linIndRowOrder.getD i.1 0, (hbounds i).2.1⟩
        ⟨linIndColOrder.getD i.1 0, lt_of_lt_of_le (hbounds i).2.2 hm_le⟩ = 1 ∨
        linIndMatrixInt ⟨linIndRowOrder.getD i.1 0, (hbounds i).2.1⟩
        ⟨linIndColOrder.getD i.1 0, lt_of_lt_of_le (hbounds i).2.2 hm_le⟩ = -1 := by
      simpa using htri
    rcases hpm with h | h <;> rw [h] <;> norm_num
  rw [hdiag0, Finset.prod_eq_one hdiag_rest, mul_one]

private lemma linIndIndices_lt_candHalfMultK3_bool :
    (List.finRange 9).all (fun d ↦ if d.1 = 0 then true else
      (List.finRange (d.1 * (d.1 + 1) / 2)).all (fun c ↦
        decide ((linIndIndices ⟨c.1, lt_of_lt_of_le c.2 (tri_le_36 (by omega))⟩).1 <
          candHalfMultK3 d.1))) = true := by decide

private lemma symmPair8_tail_ge_bool :
    (List.finRange 9).all (fun d ↦ if d.1 = 0 then true else
      let m := d.1 * (d.1 + 1) / 2
      (List.finRange m).all (fun r ↦
        let pair := symmPair8 ⟨36 - m + r.1, by have := tri_le_36 (d := d.1) (by omega); omega⟩
        decide (8 - d.1 ≤ pair.1.1 ∧ 8 - d.1 ≤ pair.2.1))) = true := by decide

private lemma symmPair8_tail_range_bool :
    (List.finRange 9).all (fun d ↦ if d.1 = 0 then true else
      let m := d.1 * (d.1 + 1) / 2
      (List.finRange d.1).all (fun p ↦ (List.finRange d.1).all (fun q ↦
        if p.1 ≤ q.1 then (List.finRange m).any (fun r ↦
          let pair := symmPair8
            ⟨36 - m + r.1, by have := tri_le_36 (d := d.1) (by omega); omega⟩
          decide (pair.1.1 = 8 - d.1 + p.1 ∧ pair.2.1 = 8 - d.1 + q.1))
        else true))) = true := by decide

/-- Section 4.1 spanning theorem (`main.tex:642-646`) for $k \ge 1$ using the 91-vector family:
every symmetric $d \times d$ real matrix lies in the span of the outer products $v_j v_j^t$
of `lattVecsK3Dim k d`. -/
theorem outerProducts_span_symm_k3 {k d : ℕ} (hk : 1 ≤ k) (hd1 : 1 ≤ d) (hd8 : d ≤ 8)
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsSymm) :
    A ∈ Submodule.span ℝ (Set.range fun j : Fin (candHalfMultK3 d) ↦
      Matrix.vecMulVec (fun i ↦ (lattVecsK3Dim k d hd1 hd8 j i : ℝ))
        (fun i ↦ (lattVecsK3Dim k d hd1 hd8 j i : ℝ))) := by
  set m := d * (d + 1) / 2; have hm_le : m ≤ 36 := tri_le_36 hd8
  have hd_ne : (⟨d, by omega⟩ : Fin 9).1 ≠ 0 := by dsimp; omega
  have hdet_ne : (linIndBlock k d).det ≠ 0 := fun h0 ↦ by
    have h1 := abs_det_linIndBlock (k := k) (d := d) hk hd1 hd8; rw [h0, abs_zero] at h1
    have hkap : (0 : ℝ) < (kappa k : ℝ) := by exact_mod_cast kappa_pos_of_pos (by omega)
    nlinarith
  have hpair_ge : ∀ r : Fin m, 8 - d ≤ (symmPair8 ⟨36 - m + r.1, by omega⟩).1.1 ∧
      8 - d ≤ (symmPair8 ⟨36 - m + r.1, by omega⟩).2.1 := fun r ↦ by
    have hd' := List.all_eq_true.mp symmPair8_tail_ge_bool ⟨d, by omega⟩ (List.mem_finRange _)
    simp only [hd_ne, ↓reduceIte] at hd'
    exact of_decide_eq_true (List.all_eq_true.mp hd' r (List.mem_finRange r))
  let a : Fin m → ℝ := fun r ↦
    let pair := symmPair8 ⟨36 - m + r.1, by omega⟩
    A ⟨pair.1.1 - (8 - d), by have := hpair_ge r; omega⟩
      ⟨pair.2.1 - (8 - d), by have := hpair_ge r; omega⟩
  let x : Fin m → ℝ := (linIndBlock k d)⁻¹ *ᵥ a
  have hmul : linIndBlock k d *ᵥ x = a := by
    simp only [x, mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet_ne),
      one_mulVec]
  have hidx_lt : ∀ c : Fin m,
      (linIndIndices ⟨c.1, lt_of_lt_of_le c.2 hm_le⟩).1 < candHalfMultK3 d :=
    fun c ↦ by
      have hd' := List.all_eq_true.mp linIndIndices_lt_candHalfMultK3_bool ⟨d, by omega⟩
        (List.mem_finRange _)
      simp only [hd_ne, ↓reduceIte] at hd'
      exact of_decide_eq_true (List.all_eq_true.mp hd' c (List.mem_finRange c))
  let idx (c : Fin m) : Fin (candHalfMultK3 d) :=
    ⟨(linIndIndices ⟨c.1, lt_of_lt_of_le c.2 hm_le⟩).1, hidx_lt c⟩
  have hupper : ∀ p q : Fin d, p.1 ≤ q.1 →
      A p q = ∑ c : Fin m, x c * ((lattVecsK3Dim k d hd1 hd8 (idx c) p : ℝ) *
        (lattVecsK3Dim k d hd1 hd8 (idx c) q : ℝ)) := fun p q hpq ↦ by
    have hd' := List.all_eq_true.mp symmPair8_tail_range_bool ⟨d, by omega⟩ (List.mem_finRange _)
    simp only [hd_ne, ↓reduceIte] at hd'
    have hpq' := List.all_eq_true.mp (List.all_eq_true.mp hd' p (List.mem_finRange p)) q
      (List.mem_finRange q)
    simp only [hpq, ↓reduceIte, List.any_eq_true] at hpq'
    obtain ⟨r, _, hr⟩ := hpq'; obtain ⟨hr1, hr2⟩ := of_decide_eq_true hr
    have ha_eq : a r = A p q := by
      simp only [a]; congr 1 <;> apply Fin.ext <;> dsimp only [m] at hr1 hr2 ⊢ <;> omega
    rw [← ha_eq, ← congrFun hmul r]; simp only [mulVec, dotProduct]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [linIndBlock_apply hd8, linIndMatrix_apply, lattVecsK3Dim_apply, lattVecsK3Dim_apply]
    have h1 : (symmPair8 ⟨36 - m + r.1, by omega⟩).1 = ⟨8 - d + p.1, by omega⟩ := Fin.ext hr1
    have h2 : (symmPair8 ⟨36 - m + r.1, by omega⟩).2 = ⟨8 - d + q.1, by omega⟩ := Fin.ext hr2
    have h3 : (⟨(idx c).1, lt_of_lt_of_le (idx c).2 (candHalfMultK3_le_91 d)⟩ : Fin 91) =
        linIndIndices ⟨c.1, lt_of_lt_of_le c.2 hm_le⟩ := Fin.ext rfl
    rw [h1, h2, h3, mul_comm]
  have hA_eq : A = ∑ c : Fin m, x c • Matrix.vecMulVec
      (fun i ↦ (lattVecsK3Dim k d hd1 hd8 (idx c) i : ℝ))
      (fun i ↦ (lattVecsK3Dim k d hd1 hd8 (idx c) i : ℝ)) := by
    ext p q; simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply]
    by_cases hpq : p.1 ≤ q.1
    · exact hupper p q hpq
    · rw [hA.apply q p, hupper q p (by omega)]; exact Finset.sum_congr rfl fun c _ ↦ by ring
  rw [hA_eq]
  exact Submodule.sum_mem _ fun c _ ↦
    Submodule.smul_mem _ (x c) (Submodule.subset_span ⟨idx c, rfl⟩)

/-- Section 4.1 spanning theorem (`main.tex:642-646`) for $k \in \{1, 2\}$ using the 120-vector
family `lattVecsK12Dim d`. -/
theorem outerProducts_span_symm_k12 {d : ℕ} (hd1 : 1 ≤ d) (hd8 : d ≤ 8)
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsSymm) :
    A ∈ Submodule.span ℝ (Set.range fun j : Fin (candHalfMultK12 d) ↦
      Matrix.vecMulVec (fun i ↦ (lattVecsK12Dim d hd1 hd8 j i : ℝ))
        (fun i ↦ (lattVecsK12Dim d hd1 hd8 j i : ℝ))) := by
  refine Submodule.span_mono ?_ (outerProducts_span_symm_k3 (k := 1) le_rfl hd1 hd8 hA)
  rintro M ⟨j, rfl⟩
  let j91 : Fin 91 := ⟨j.1, lt_of_lt_of_le j.2 (candHalfMultK3_le_91 d)⟩
  have h1 : lattVecsK3 1 j91 = lattVecsK12 (lattVecsK3Idx j91) := by
    by_cases hj : j91 = 0
    · rw [hj]; ext r; fin_cases r <;> rfl
    · exact lattVecsK3_of_ne_zero 1 hj
  have hlt : (lattVecsK3Idx j91).1 < candHalfMultK12 d := by
    rw [← lattVecsK12_leading_zeros_iff hd1 hd8, ← h1]
    exact (lattVecsK3_leading_zeros_iff hd1 hd8 j91).mpr j.2
  refine ⟨⟨(lattVecsK3Idx j91).1, hlt⟩, ?_⟩
  have hv : ∀ i : Fin d, lattVecsK12Dim d hd1 hd8 ⟨(lattVecsK3Idx j91).1, hlt⟩ i =
      lattVecsK3Dim 1 d hd1 hd8 j i := fun i ↦ by
    simp only [lattVecsK12Dim_apply, lattVecsK3Dim_apply]
    exact (congrFun h1 ⟨8 - d + i.1, by omega⟩).symm
  simp_rw [hv]

end LinearIndependence

section Stationarity

/-- Table `t:c` stationarity weight $a_{k,d}$ (`main.tex:731-738`) for the first lattice vector. -/
noncomputable def statCoeffA (k d : ℕ) : ℝ :=
  let K : ℝ := (kappa k : ℝ) ^ 2
  match d with
  | 2 => (2 * K - 4) / K | 3 => (3 * K - 8) / K | 4 => 4 * (K - 4) / K
  | 5 => 6 * (K - 4) / K | 6 => 8 * (K - 5) / K | 7 => 4 * (3 * K - 16) / K
  | 8 => 18 * (K - 6) / K | _ => 1

/-- Definitional unfolding of `statCoeffA`. -/
theorem statCoeffA_def (k d : ℕ) : statCoeffA k d =
    let K : ℝ := (kappa k : ℝ) ^ 2
    match d with
    | 2 => (2 * K - 4) / K | 3 => (3 * K - 8) / K | 4 => 4 * (K - 4) / K
    | 5 => 6 * (K - 4) / K | 6 => 8 * (K - 5) / K | 7 => 4 * (3 * K - 16) / K
    | 8 => 18 * (K - 6) / K | _ => 1 := by rfl

/-- Table `t:c` stationarity weight $b_{k,d}$ (`main.tex:740-747`) for the red index set $I$. -/
noncomputable def statCoeffB (k d : ℕ) : ℝ :=
  let K : ℝ := (kappa k : ℝ) ^ 2
  match d with
  | 3 => (2 * K - 4) / K | 4 => 2 * (K - 4) / K | 5 => 2 * (K - 3) / K
  | 6 => 2 * (K - 4) / K | 7 => 2 * (K - 4) / K | 8 => (2 * K - 9) / K | _ => 1

/-- Definitional unfolding of `statCoeffB`. -/
theorem statCoeffB_def (k d : ℕ) : statCoeffB k d =
    let K : ℝ := (kappa k : ℝ) ^ 2
    match d with
    | 3 => (2 * K - 4) / K | 4 => 2 * (K - 4) / K | 5 => 2 * (K - 3) / K
    | 6 => 2 * (K - 4) / K | 7 => 2 * (K - 4) / K | 8 => (2 * K - 9) / K | _ => 1 := by rfl

/-- The 0-indexed red index set $I = \{4, 7, 12..15, 20..23, 33..42, 55..70\}$ (1-indexed)
from Section 4.2 (`main.tex:768-774`). -/
def statRedIndices : Finset (Fin 91) :=
  {3, 6, 11, 12, 13, 14, 19, 20, 21, 22, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41,
   54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69}

/-- Definitional unfolding of `statRedIndices`. -/
theorem statRedIndices_def : statRedIndices =
    {3, 6, 11, 12, 13, 14, 19, 20, 21, 22, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41,
     54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69} := by rfl

/-- Stationarity weights $c^\circ = (1,\dots,1)$ for $k \in \{1, 2\}$. -/
def candStatCoeffK12 (d : ℕ) (_hd1 : 1 ≤ d) (_hd8 : d ≤ 8) :
    Fin (candHalfMultK12 d) → ℝ := fun _ ↦ 1

/-- Definitional unfolding of `candStatCoeffK12`. -/
theorem candStatCoeffK12_def (d : ℕ) (hd1 : 1 ≤ d) (hd8 : d ≤ 8) :
    candStatCoeffK12 d hd1 hd8 = fun _ ↦ 1 := by rfl

@[simp] theorem candStatCoeffK12_apply {d : ℕ} (hd1 : 1 ≤ d) (hd8 : d ≤ 8)
    (j : Fin (candHalfMultK12 d)) : candStatCoeffK12 d hd1 hd8 j = 1 := by rfl

/-- Stationarity weights $c^\circ$ for $k \ge 3$ (`main.tex:759-765`). -/
noncomputable def candStatCoeffK3 (k d : ℕ) (_hd1 : 1 ≤ d) (_hd8 : d ≤ 8) :
    Fin (candHalfMultK3 d) → ℝ := fun j ↦
  if j.1 = 0 then statCoeffA k d
  else if ⟨j.1, lt_of_lt_of_le j.2 (candHalfMultK3_le_91 d)⟩ ∈ statRedIndices then statCoeffB k d
  else 1

/-- Definitional unfolding of `candStatCoeffK3`. -/
theorem candStatCoeffK3_def (k d : ℕ) (hd1 : 1 ≤ d) (hd8 : d ≤ 8) :
    candStatCoeffK3 k d hd1 hd8 = fun j ↦
      if j.1 = 0 then statCoeffA k d
      else if ⟨j.1, lt_of_lt_of_le j.2 (candHalfMultK3_le_91 d)⟩ ∈ statRedIndices then
        statCoeffB k d
      else 1 := by rfl

/-- Every stationarity weight for $k \in \{1, 2\}$ is strictly positive. -/
theorem candStatCoeffK12_pos {d : ℕ} (hd1 : 1 ≤ d) (hd8 : d ≤ 8)
    (j : Fin (candHalfMultK12 d)) : 0 < candStatCoeffK12 d hd1 hd8 j := by simp

/-- Every stationarity weight for $k \ge 3$ and $2 \le d \le 8$ is strictly positive. -/
theorem candStatCoeffK3_pos {k d : ℕ} (hk : 3 ≤ k) (hd2 : 2 ≤ d) (hd8 : d ≤ 8)
    (j : Fin (candHalfMultK3 d)) : 0 < candStatCoeffK3 k d (by omega) hd8 j := by
  have hK : (16 : ℝ) ≤ (kappa k : ℝ) ^ 2 := by
    have : (4 : ℝ) ≤ (kappa k : ℝ) := by exact_mod_cast kappa_ge_four_of_three_le hk
    nlinarith
  have hd_cases : d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 := by omega
  rw [candStatCoeffK3_def]; dsimp only
  split_ifs
  · rcases hd_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      · simp only [statCoeffA_def]; exact div_pos (by linarith) (by linarith)
  · rcases hd_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [statCoeffB_def]; norm_num
    all_goals simp only [statCoeffB_def]; exact div_pos (by linarith) (by linarith)
  · norm_num

private def candG4Loc (d : ℕ) (hd8 : d ≤ 8) : Matrix (Fin d) (Fin d) ℤ :=
  (calGIntLoc 4).submatrix
    (fun i : Fin d ↦ ⟨8 - d + i.1, by omega⟩) (fun j : Fin d ↦ ⟨8 - d + j.1, by omega⟩)

private def sumOuterK12 (d : ℕ) (hd1 : 1 ≤ d) (hd8 : d ≤ 8) : Matrix (Fin d) (Fin d) ℤ :=
  Matrix.of fun r c ↦ ∑ j : Fin (candHalfMultK12 d),
    lattVecsK12Dim d hd1 hd8 j r * lattVecsK12Dim d hd1 hd8 j c

private def chunkSum {n : ℕ} (f : Fin n → ℤ) : ℤ :=
  ∑ b : Fin 12, ∑ t : Fin 10, if h : b.1 * 10 + t.1 < n then f ⟨b.1 * 10 + t.1, h⟩ else 0

private lemma sum_eq_chunkSum {n : ℕ} (hn0 : 0 < n) (hn : n ≤ 120) (f : Fin n → ℤ) :
    (∑ j : Fin n, f j) = chunkSum f := by
  rw [chunkSum, ← Fintype.sum_prod_type']
  symm
  rw [← Finset.sum_filter_of_ne (p := fun p : Fin 12 × Fin 10 ↦ p.1.1 * 10 + p.2.1 < n)
    (fun p _ hp ↦ by by_contra h; exact hp (by simp [h]))]
  refine Finset.sum_nbij'
    (fun p ↦ if h : p.1.1 * 10 + p.2.1 < n then ⟨p.1.1 * 10 + p.2.1, h⟩ else ⟨0, hn0⟩)
    (fun j ↦ (⟨j.1 / 10, by omega⟩, ⟨j.1 % 10, by omega⟩)) ?_ ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro j _; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
  · intro p hp
    have hlt : p.1.1 * 10 + p.2.1 < n := (Finset.mem_filter.mp hp).2
    simp only [hlt, ↓reduceDIte]; ext <;> dsimp <;> omega
  · intro j _
    have hlt : j.1 / 10 * 10 + j.1 % 10 < n := by omega
    simp only [hlt, ↓reduceDIte]; ext; dsimp; omega
  · intro p hp
    have hlt : p.1.1 * 10 + p.2.1 < n := (Finset.mem_filter.mp hp).2
    simp [hlt]

private lemma candHalfMultK12_pos {d : ℕ} (hd1 : 1 ≤ d) (hd8 : d ≤ 8) :
    0 < candHalfMultK12 d := by
  rcases (by omega : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private lemma candHalfMultK3_pos {d : ℕ} (hd1 : 1 ≤ d) (hd8 : d ≤ 8) :
    0 < candHalfMultK3 d := by
  rcases (by omega : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private def sumOuterK12Fast (d : ℕ) (hd1 : 1 ≤ d) (hd8 : d ≤ 8) : Matrix (Fin d) (Fin d) ℤ :=
  Matrix.of fun r c ↦ chunkSum fun j : Fin (candHalfMultK12 d) ↦
    lattVecsK12Dim d hd1 hd8 j r * lattVecsK12Dim d hd1 hd8 j c

private lemma sumOuterK12_eq_fast (d : ℕ) (hd1 : 1 ≤ d) (hd8 : d ≤ 8) :
    sumOuterK12 d hd1 hd8 = sumOuterK12Fast d hd1 hd8 := by
  ext r c
  exact sum_eq_chunkSum (candHalfMultK12_pos hd1 hd8) (candHalfMultK12_le_120 d) _

private lemma candStat_k12_int_bool :
    (List.finRange 9).all (fun d ↦ if h : 2 ≤ d.1 then
      (List.finRange d.1).all (fun r ↦ (List.finRange d.1).all (fun c ↦
        decide ((d.1 : ℤ) * (sumOuterK12Fast d.1 (by omega) (by omega) *
          candG4Loc d.1 (by omega)) r c =
          ((8 * (candHalfMultK12 d.1 : ℤ)) • (1 : Matrix (Fin d.1) (Fin d.1) ℤ)) r c)))
      else true) = true := by decide

private lemma candStat_k12_int (d : ℕ) (hd2 : 2 ≤ d) (hd8 : d ≤ 8) (r c : Fin d) :
    (d : ℤ) * (sumOuterK12 d (by omega) hd8 * candG4Loc d hd8) r c =
      ((8 * (candHalfMultK12 d : ℤ)) • (1 : Matrix (Fin d) (Fin d) ℤ)) r c := by
  rw [sumOuterK12_eq_fast]
  have hd' := List.all_eq_true.mp candStat_k12_int_bool ⟨d, by omega⟩ (List.mem_finRange _)
  simp only [hd2, ↓reduceDIte] at hd'
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp hd' r (List.mem_finRange r))
    c (List.mem_finRange c))

private lemma int_smul_one_cast {d : ℕ} (m : ℤ) (r c : Fin d) :
    (((m • (1 : Matrix (Fin d) (Fin d) ℤ)) r c : ℤ) : ℝ) =
      (m : ℝ) * (1 : Matrix (Fin d) (Fin d) ℝ) r c := by
  by_cases h : r = c <;> simp [h, Matrix.one_apply]

/-- Exact algebraic stationarity identity (`no:Stat`) for $k \in \{1, 2\}$ and $2 \le d \le 8$. -/
theorem candStat_sum_outerProducts_mul_candGram_k12 {k d : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ 2)
    (hd2 : 2 ≤ d) (hd8 : d ≤ 8) :
    (∑ j : Fin (candHalfMultK12 d),
      candStatCoeffK12 d (by omega) hd8 j •
        Matrix.vecMulVec (fun i ↦ (lattVecsK12Dim d (by omega) hd8 j i : ℝ))
          (fun i ↦ (lattVecsK12Dim d (by omega) hd8 j i : ℝ))) * candGram k d =
      ((2 * (kappa k : ℝ) ^ 2 / (d : ℝ)) *
        ∑ j : Fin (candHalfMultK12 d), candStatCoeffK12 d (by omega) hd8 j) •
        (1 : Matrix (Fin d) (Fin d) ℝ) := by
  have hkap : kappa k = 2 := by rcases (by omega : k = 1 ∨ k = 2) with rfl | rfl <;> simp
  have hG : candGramInt k d = candG4Loc d hd8 := by
    ext r c; simp [candGramInt_apply hd8, candG4Loc, calGIntLoc_eq, hkap]
  have hd_ne : (d : ℝ) ≠ 0 := by positivity
  ext r c
  have hrcR : (d : ℝ) * ((sumOuterK12 d (by omega) hd8 * candG4Loc d hd8) r c : ℝ) =
      8 * (candHalfMultK12 d : ℝ) * (1 : Matrix (Fin d) (Fin d) ℝ) r c := by
    have hcast := congrArg (Int.cast : ℤ → ℝ) (candStat_k12_int d hd2 hd8 r c)
    rw [int_smul_one_cast] at hcast; push_cast at hcast; exact hcast
  have hlhs : ((∑ j : Fin (candHalfMultK12 d),
      candStatCoeffK12 d (by omega) hd8 j •
        Matrix.vecMulVec (fun i ↦ (lattVecsK12Dim d (by omega) hd8 j i : ℝ))
          (fun i ↦ (lattVecsK12Dim d (by omega) hd8 j i : ℝ))) * candGram k d) r c =
      ((sumOuterK12 d (by omega) hd8 * candG4Loc d hd8) r c : ℝ) := by
    simp only [Matrix.mul_apply, Matrix.sum_apply, candStatCoeffK12_apply, one_smul,
      Matrix.vecMulVec_apply, candGram_apply_cast, hG, sumOuterK12, Matrix.of_apply]
    push_cast; rfl
  rw [hlhs, Matrix.smul_apply, smul_eq_mul, hkap]
  simp only [candStatCoeffK12_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, Nat.cast_ofNat]
  apply mul_left_cancel₀ hd_ne
  rw [show (d : ℝ) * (2 * (2 : ℝ) ^ 2 / (d : ℝ) * (candHalfMultK12 d : ℝ) *
      (1 : Matrix (Fin d) (Fin d) ℝ) r c) =
      8 * (candHalfMultK12 d : ℝ) * (1 : Matrix (Fin d) (Fin d) ℝ) r c by field_simp; ring]
  exact hrcR

private def statA1 (d : ℕ) : ℤ := match d with
  | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 6 | 6 => 8 | 7 => 12 | 8 => 18 | _ => 1
private def statA0 (d : ℕ) : ℤ := match d with
  | 2 => -4 | 3 => -8 | 4 => -16 | 5 => -24 | 6 => -40 | 7 => -64 | 8 => -108 | _ => 0
private def statB1 (d : ℕ) : ℤ := match d with
  | 2 => 0 | 3 => 2 | 4 => 2 | 5 => 2 | 6 => 2 | 7 => 2 | 8 => 2 | _ => 1
private def statB0 (d : ℕ) : ℤ := match d with
  | 2 => 0 | 3 => -4 | 4 => -8 | 5 => -6 | 6 => -8 | 7 => -8 | 8 => -9 | _ => 0

private lemma statCoeffA_eq_poly {k d : ℕ} (hd2 : 2 ≤ d) (hd8 : d ≤ 8) :
    statCoeffA k d = ((statA1 d : ℝ) * (kappa k : ℝ) ^ 2 + (statA0 d : ℝ)) / (kappa k : ℝ) ^ 2 := by
  rcases (by omega : d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    · simp only [statCoeffA_def, statA1, statA0]; push_cast; ring

private lemma statCoeffB_eq_poly {k d : ℕ} (hd3 : 3 ≤ d) (hd8 : d ≤ 8) :
    statCoeffB k d = ((statB1 d : ℝ) * (kappa k : ℝ) ^ 2 + (statB0 d : ℝ)) / (kappa k : ℝ) ^ 2 := by
  rcases (by omega : d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8) with
    rfl | rfl | rfl | rfl | rfl | rfl <;>
    · simp only [statCoeffB_def, statB1, statB0]; push_cast; ring

private def candGHiInt (d : ℕ) (hd8 : d ≤ 8) : Matrix (Fin d) (Fin d) ℤ :=
  (calGIntLoc 1 - calGIntLoc 0).submatrix
    (fun i : Fin d ↦ ⟨8 - d + i.1, by omega⟩) (fun j : Fin d ↦ ⟨8 - d + j.1, by omega⟩)

private def candGLoInt (d : ℕ) (hd8 : d ≤ 8) : Matrix (Fin d) (Fin d) ℤ :=
  (calGIntLoc 0).submatrix
    (fun i : Fin d ↦ ⟨8 - d + i.1, by omega⟩) (fun j : Fin d ↦ ⟨8 - d + j.1, by omega⟩)

private lemma candGram_eq_K_hi_add_lo (k d : ℕ) (hd8 : d ≤ 8) :
    candGram k d = (kappa k : ℝ) ^ 2 • (candGHiInt d hd8).map Int.cast +
      (candGLoInt d hd8).map Int.cast := by
  have h8 : ∀ K : ℕ, calGIntLoc K = (K : ℤ) • (calGIntLoc 1 - calGIntLoc 0) + calGIntLoc 0 := by
    intro K; ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, calGIntLoc,
      Matrix.of_apply]
    fin_cases i <;> fin_cases j <;> simp <;> ring
  ext r c
  have hrc := congrArg (fun M : Matrix (Fin 8) (Fin 8) ℤ ↦
    (M ⟨8 - d + r.1, by omega⟩ ⟨8 - d + c.1, by omega⟩ : ℝ)) (h8 (kappa k ^ 2))
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, Int.cast_add,
    Int.cast_mul, Int.cast_sub, Nat.cast_pow] at hrc
  simpa [candGram_apply_cast, candGramInt_apply hd8, calGIntLoc_eq,
    candGHiInt, candGLoInt] using hrc

private def isRedIdx (d : ℕ) (j : Fin (candHalfMultK3 d)) : Bool :=
  decide (j.1 ≠ 0 ∧ ⟨j.1, lt_of_lt_of_le j.2 (candHalfMultK3_le_91 d)⟩ ∈ statRedIndices)

private def statFI (d : ℕ) : Finset (Fin (candHalfMultK3 d)) :=
  Finset.univ.filter (fun j ↦ isRedIdx d j)

private def statFR (d : ℕ) : Finset (Fin (candHalfMultK3 d)) :=
  Finset.univ.filter (fun j ↦ j.1 ≠ 0 ∧ !isRedIdx d j)

private def statSumI (d : ℕ) (hd1 : 1 ≤ d) (hd8 : d ≤ 8) : Matrix (Fin d) (Fin d) ℤ :=
  Matrix.of fun r c ↦ ∑ j ∈ statFI d,
    lattVecsK3Dim 1 d hd1 hd8 j r * lattVecsK3Dim 1 d hd1 hd8 j c

private def statSumR (d : ℕ) (hd1 : 1 ≤ d) (hd8 : d ≤ 8) : Matrix (Fin d) (Fin d) ℤ :=
  Matrix.of fun r c ↦ ∑ j ∈ statFR d,
    lattVecsK3Dim 1 d hd1 hd8 j r * lattVecsK3Dim 1 d hd1 hd8 j c

private def statLastE (d : ℕ) : Matrix (Fin d) (Fin d) ℤ :=
  Matrix.of fun r c ↦ if r.1 = d - 1 ∧ c.1 = d - 1 then 1 else 0

private def statP2 (d : ℕ) : Matrix (Fin d) (Fin d) ℤ := statA1 d • statLastE d
private def statP1 (d : ℕ) (hd1 : 1 ≤ d) (hd8 : d ≤ 8) : Matrix (Fin d) (Fin d) ℤ :=
  statA0 d • statLastE d + (4 * statB1 d) • statSumI d hd1 hd8 + (4 : ℤ) • statSumR d hd1 hd8
private def statP0 (d : ℕ) (hd1 : 1 ≤ d) (hd8 : d ≤ 8) : Matrix (Fin d) (Fin d) ℤ :=
  (4 * statB0 d) • statSumI d hd1 hd8

private def statFICardFast (d : ℕ) : ℤ :=
  chunkSum fun j : Fin (candHalfMultK3 d) ↦ if isRedIdx d j then 1 else 0

private def statFRCardFast (d : ℕ) : ℤ :=
  chunkSum fun j : Fin (candHalfMultK3 d) ↦ if j.1 ≠ 0 ∧ !isRedIdx d j then 1 else 0

private def statSumIFast (d : ℕ) (hd1 : 1 ≤ d) (hd8 : d ≤ 8) : Matrix (Fin d) (Fin d) ℤ :=
  Matrix.of fun r c ↦ chunkSum fun j : Fin (candHalfMultK3 d) ↦
    if isRedIdx d j then lattVecsK3Dim 1 d hd1 hd8 j r * lattVecsK3Dim 1 d hd1 hd8 j c else 0

private def statSumRFast (d : ℕ) (hd1 : 1 ≤ d) (hd8 : d ≤ 8) : Matrix (Fin d) (Fin d) ℤ :=
  Matrix.of fun r c ↦ chunkSum fun j : Fin (candHalfMultK3 d) ↦
    if j.1 ≠ 0 ∧ !isRedIdx d j then
      lattVecsK3Dim 1 d hd1 hd8 j r * lattVecsK3Dim 1 d hd1 hd8 j c
    else 0

private lemma statFI_card_eq_fast {d : ℕ} (hd1 : 1 ≤ d) (hd8 : d ≤ 8) :
    ((statFI d).card : ℤ) = statFICardFast d := by
  rw [statFI, statFICardFast, ← sum_eq_chunkSum (candHalfMultK3_pos hd1 hd8)
    ((candHalfMultK3_le_91 d).trans (by decide)), Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun j _ ↦ by cases isRedIdx d j <;> simp

private lemma statFR_card_eq_fast {d : ℕ} (hd1 : 1 ≤ d) (hd8 : d ≤ 8) :
    ((statFR d).card : ℤ) = statFRCardFast d := by
  rw [statFR, statFRCardFast, ← sum_eq_chunkSum (candHalfMultK3_pos hd1 hd8)
    ((candHalfMultK3_le_91 d).trans (by decide)), Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun j _ ↦ by
    by_cases h : j.1 ≠ 0 ∧ !isRedIdx d j = true <;> simp [h]

private lemma statSumI_eq_fast (d : ℕ) (hd1 : 1 ≤ d) (hd8 : d ≤ 8) :
    statSumI d hd1 hd8 = statSumIFast d hd1 hd8 := by
  ext r c
  rw [statSumI, statSumIFast, Matrix.of_apply, Matrix.of_apply, statFI, Finset.sum_filter,
    ← sum_eq_chunkSum (candHalfMultK3_pos hd1 hd8) ((candHalfMultK3_le_91 d).trans (by decide))]

private lemma statSumR_eq_fast (d : ℕ) (hd1 : 1 ≤ d) (hd8 : d ≤ 8) :
    statSumR d hd1 hd8 = statSumRFast d hd1 hd8 := by
  ext r c
  rw [statSumR, statSumRFast, Matrix.of_apply, Matrix.of_apply, statFR, Finset.sum_filter,
    ← sum_eq_chunkSum (candHalfMultK3_pos hd1 hd8) ((candHalfMultK3_le_91 d).trans (by decide))]

private def statP1Fast (d : ℕ) (hd1 : 1 ≤ d) (hd8 : d ≤ 8) : Matrix (Fin d) (Fin d) ℤ :=
  statA0 d • statLastE d + (4 * statB1 d) • statSumIFast d hd1 hd8 +
    (4 : ℤ) • statSumRFast d hd1 hd8

private def statP0Fast (d : ℕ) (hd1 : 1 ≤ d) (hd8 : d ≤ 8) : Matrix (Fin d) (Fin d) ℤ :=
  (4 * statB0 d) • statSumIFast d hd1 hd8

private lemma candStat_k3_poly_int_bool :
    (List.finRange 9).all (fun d ↦ if h : 2 ≤ d.1 then
      let hd1 : 1 ≤ d.1 := by omega
      let hd8 : d.1 ≤ 8 := by omega
      let r2 : ℤ := 8 * (statA1 d.1 + statFICardFast d.1 * statB1 d.1 + statFRCardFast d.1)
      let r1 : ℤ := 8 * (statA0 d.1 + statFICardFast d.1 * statB0 d.1)
      (List.finRange d.1).all (fun r ↦ (List.finRange d.1).all (fun c ↦
        decide (
          (d.1 : ℤ) * (statP2 d.1 * candGHiInt d.1 hd8) r c = 0 ∧
          (d.1 : ℤ) * ((statP2 d.1 * candGLoInt d.1 hd8) r c +
            (statP1Fast d.1 hd1 hd8 * candGHiInt d.1 hd8) r c) =
            (r2 • (1 : Matrix (Fin d.1) (Fin d.1) ℤ)) r c ∧
          (d.1 : ℤ) * ((statP1Fast d.1 hd1 hd8 * candGLoInt d.1 hd8) r c +
            (statP0Fast d.1 hd1 hd8 * candGHiInt d.1 hd8) r c) =
            (r1 • (1 : Matrix (Fin d.1) (Fin d.1) ℤ)) r c ∧
          (d.1 : ℤ) * (statP0Fast d.1 hd1 hd8 * candGLoInt d.1 hd8) r c = 0)))
      else true) = true := by decide

private lemma candStat_k3_poly_int (d : ℕ) (hd2 : 2 ≤ d) (hd8 : d ≤ 8) (r c : Fin d) :
    let hd1 : 1 ≤ d := by omega
    let r2 : ℤ := 8 * (statA1 d + ((statFI d).card : ℤ) * statB1 d + ((statFR d).card : ℤ))
    let r1 : ℤ := 8 * (statA0 d + ((statFI d).card : ℤ) * statB0 d)
    (d : ℤ) * (statP2 d * candGHiInt d hd8) r c = 0 ∧
    (d : ℤ) * ((statP2 d * candGLoInt d hd8) r c + (statP1 d hd1 hd8 * candGHiInt d hd8) r c) =
      (r2 • (1 : Matrix (Fin d) (Fin d) ℤ)) r c ∧
    (d : ℤ) * ((statP1 d hd1 hd8 * candGLoInt d hd8) r c +
      (statP0 d hd1 hd8 * candGHiInt d hd8) r c) = (r1 • (1 : Matrix (Fin d) (Fin d) ℤ)) r c ∧
    (d : ℤ) * (statP0 d hd1 hd8 * candGLoInt d hd8) r c = 0 := by
  dsimp only
  have hd1 : 1 ≤ d := by omega
  have hp1 : statP1 d hd1 hd8 = statP1Fast d hd1 hd8 := by
    simp [statP1, statP1Fast, statSumI_eq_fast, statSumR_eq_fast]
  have hp0 : statP0 d hd1 hd8 = statP0Fast d hd1 hd8 := by
    simp [statP0, statP0Fast, statSumI_eq_fast]
  rw [hp1, hp0, statFI_card_eq_fast hd1 hd8, statFR_card_eq_fast hd1 hd8]
  have hd' := List.all_eq_true.mp candStat_k3_poly_int_bool ⟨d, by omega⟩ (List.mem_finRange _)
  simp only [hd2, ↓reduceDIte] at hd'
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp hd' r (List.mem_finRange r))
    c (List.mem_finRange c))

/-- Exact algebraic stationarity identity (`no:Stat`) for $k \ge 3$ and $2 \le d \le 8$. -/
theorem candStat_sum_outerProducts_mul_candGram_k3 {k d : ℕ} (hk : 3 ≤ k) (hd2 : 2 ≤ d)
    (hd8 : d ≤ 8) :
    (∑ j : Fin (candHalfMultK3 d),
      candStatCoeffK3 k d (by omega) hd8 j •
        Matrix.vecMulVec (fun i ↦ (lattVecsK3Dim k d (by omega) hd8 j i : ℝ))
          (fun i ↦ (lattVecsK3Dim k d (by omega) hd8 j i : ℝ))) * candGram k d =
      ((2 * (kappa k : ℝ) ^ 2 / (d : ℝ)) *
        ∑ j : Fin (candHalfMultK3 d), candStatCoeffK3 k d (by omega) hd8 j) •
        (1 : Matrix (Fin d) (Fin d) ℝ) := by
  have hd1 : 1 ≤ d := by omega
  set K : ℝ := (kappa k : ℝ) ^ 2 with hK_def
  have hK_ne : K ≠ 0 := by
    have : (0 : ℝ) < (kappa k : ℝ) := by exact_mod_cast kappa_pos_of_pos (by omega)
    positivity
  have hd_ne : (d : ℝ) ≠ 0 := by positivity
  have h0_lt : 0 < candHalfMultK3 d := by
    rcases (by omega : d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  let j0 : Fin (candHalfMultK3 d) := ⟨0, h0_lt⟩
  have hB_poly : ∀ j ∈ statFI d,
      statCoeffB k d = ((statB1 d : ℝ) * K + (statB0 d : ℝ)) / K := fun j hj ↦ by
    by_cases hd3 : 3 ≤ d
    · exact statCoeffB_eq_poly hd3 hd8
    · have : d = 2 := by omega
      subst this; exact absurd hj (by rw [show statFI 2 = ∅ by decide]; simp)
  have hunion : Finset.univ.erase j0 = statFI d ∪ statFR d := by
    ext j; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
      statFI, statFR, Finset.mem_filter, true_and]
    constructor
    · intro hne; have hj : j.1 ≠ 0 := fun h ↦ hne (Fin.ext h)
      cases hr : isRedIdx d j
      · exact Or.inr ⟨hj, by simp⟩
      · exact Or.inl rfl
    · rintro (hr | ⟨hj, _⟩)
      · exact fun h ↦ (of_decide_eq_true hr).1 (congrArg Fin.val h)
      · exact fun h ↦ hj (congrArg Fin.val h)
  have hdisj : Disjoint (statFI d) (statFR d) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by simp [h1] at h2
  have hc0 : candStatCoeffK3 k d hd1 hd8 j0 = ((statA1 d : ℝ) * K + (statA0 d : ℝ)) / K := by
    rw [candStatCoeffK3_def]; simp only [j0, ↓reduceIte, statCoeffA_eq_poly hd2 hd8, hK_def]
  have hcI : ∀ j ∈ statFI d, candStatCoeffK3 k d hd1 hd8 j =
      ((statB1 d : ℝ) * K + (statB0 d : ℝ)) / K := fun j hj ↦ by
    obtain ⟨hjne, hmem⟩ := of_decide_eq_true (Finset.mem_filter.mp hj).2
    rw [candStatCoeffK3_def]; simp only [hjne, ↓reduceIte, hmem, hB_poly j hj]
  have hcR : ∀ j ∈ statFR d, candStatCoeffK3 k d hd1 hd8 j = 1 := fun j hj ↦ by
    obtain ⟨hjne, hnred⟩ := (Finset.mem_filter.mp hj).2
    have hmem : ⟨j.1, lt_of_lt_of_le j.2 (candHalfMultK3_le_91 d)⟩ ∉ statRedIndices :=
      fun hm ↦ by simp [isRedIdx, hjne, hm] at hnred
    rw [candStatCoeffK3_def]; simp only [hjne, ↓reduceIte, hmem]
  have hvec_ne : ∀ j : Fin (candHalfMultK3 d), j.1 ≠ 0 →
      lattVecsK3Dim k d hd1 hd8 j = lattVecsK3Dim 1 d hd1 hd8 j := fun j hj ↦ by
    ext r; have hj91 : (⟨j.1, lt_of_lt_of_le j.2 (candHalfMultK3_le_91 d)⟩ : Fin 91) ≠ 0 :=
      fun h ↦ hj (congrArg Fin.val h)
    simp only [lattVecsK3Dim_apply, lattVecsK3_of_ne_zero k hj91, lattVecsK3_of_ne_zero 1 hj91]
  have hvec0 : ∀ r c : Fin d, (lattVecsK3Dim k d hd1 hd8 j0 r : ℝ) *
      (lattVecsK3Dim k d hd1 hd8 j0 c : ℝ) = (K / 4) * (statLastE d r c : ℝ) := fun r c ↦ by
    simp only [statLastE, Matrix.of_apply, lattVecsK3Dim_apply, j0]
    rw [show (⟨0, lt_of_lt_of_le h0_lt (candHalfMultK3_le_91 d)⟩ : Fin 91) = 0 from rfl,
      lattVecsK3_zero]
    by_cases hrc : r.1 = d - 1 ∧ c.1 = d - 1
    · rw [show (⟨8 - d + r.1, by omega⟩ : Fin 8) = Fin.last 7 from Fin.ext (by dsimp; omega),
        show (⟨8 - d + c.1, by omega⟩ : Fin 8) = Fin.last 7 from Fin.ext (by dsimp; omega)]
      simp only [hrc, and_self, ↓reduceIte, Int.cast_one, mul_one]
      have h2 : (2 : ℝ) * (((k + 1) / 2 : ℕ) : ℝ) = (kappa k : ℝ) := by
        rw [kappa_def]; push_cast; ring
      change (((((k + 1) / 2 : ℕ) : ℤ) : ℝ) * ((((k + 1) / 2 : ℕ) : ℤ) : ℝ)) = K / 4
      rw [Int.cast_natCast, hK_def, ← h2]; ring
    · simp only [hrc, ↓reduceIte, Int.cast_zero, mul_zero]
      have hz : ∀ idx : Fin 8, idx.1 < 7 →
          (![0, 0, 0, 0, 0, 0, 0, (((k + 1) / 2 : ℕ) : ℤ)] : Fin 8 → ℤ) idx = 0 := fun idx h7 ↦ by
        fin_cases idx <;> first | rfl | (exfalso; dsimp at h7; omega)
      rcases not_and_or.mp hrc with hr | hc
      · rw [hz ⟨8 - d + r.1, by omega⟩ (by dsimp; omega), Int.cast_zero, zero_mul]
      · rw [hz ⟨8 - d + c.1, by omega⟩ (by dsimp; omega), Int.cast_zero, mul_zero]
  have hS_split : (4 * K) • (∑ j : Fin (candHalfMultK3 d),
      candStatCoeffK3 k d hd1 hd8 j •
        Matrix.vecMulVec (fun i ↦ (lattVecsK3Dim k d hd1 hd8 j i : ℝ))
          (fun i ↦ (lattVecsK3Dim k d hd1 hd8 j i : ℝ))) =
      K ^ 2 • (statP2 d).map Int.cast + K • (statP1 d hd1 hd8).map Int.cast +
        (statP0 d hd1 hd8).map Int.cast := by
    ext r c
    simp only [Matrix.smul_apply, Matrix.sum_apply, Matrix.add_apply, Matrix.map_apply,
      smul_eq_mul, statP2, statP1, statP0, statSumI, statSumR, Matrix.of_apply,
      Matrix.vecMulVec_apply, Int.cast_add, Int.cast_mul, Int.cast_sum, Int.cast_ofNat]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j0), hunion, Finset.sum_union hdisj,
      hc0, hvec0 r c]
    have hI : ∑ j ∈ statFI d, candStatCoeffK3 k d hd1 hd8 j *
        ((lattVecsK3Dim k d hd1 hd8 j r : ℝ) * (lattVecsK3Dim k d hd1 hd8 j c : ℝ)) =
        (((statB1 d : ℝ) * K + (statB0 d : ℝ)) / K) *
          ∑ j ∈ statFI d, (lattVecsK3Dim 1 d hd1 hd8 j r : ℝ) *
            (lattVecsK3Dim 1 d hd1 hd8 j c : ℝ) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j hj ↦ by
        rw [hcI j hj, hvec_ne j (of_decide_eq_true (Finset.mem_filter.mp hj).2).1]
    have hR : ∑ j ∈ statFR d, candStatCoeffK3 k d hd1 hd8 j *
        ((lattVecsK3Dim k d hd1 hd8 j r : ℝ) * (lattVecsK3Dim k d hd1 hd8 j c : ℝ)) =
        ∑ j ∈ statFR d, (lattVecsK3Dim 1 d hd1 hd8 j r : ℝ) *
          (lattVecsK3Dim 1 d hd1 hd8 j c : ℝ) :=
      Finset.sum_congr rfl fun j hj ↦ by
        rw [hcR j hj, one_mul, hvec_ne j (Finset.mem_filter.mp hj).2.1]
    rw [hI, hR]; field_simp; ring
  have hcsum : K * (∑ j : Fin (candHalfMultK3 d), candStatCoeffK3 k d hd1 hd8 j) =
      ((statA1 d : ℝ) + ((statFI d).card : ℝ) * (statB1 d : ℝ) + ((statFR d).card : ℝ)) * K +
        ((statA0 d : ℝ) + ((statFI d).card : ℝ) * (statB0 d : ℝ)) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j0), hunion, Finset.sum_union hdisj,
      hc0, Finset.sum_congr rfl hcI, Finset.sum_congr rfl hcR, Finset.sum_const, Finset.sum_const,
      nsmul_eq_mul, nsmul_eq_mul, mul_one]; field_simp; ring
  have hmap_mul : ∀ A B : Matrix (Fin d) (Fin d) ℤ,
      A.map (Int.cast : ℤ → ℝ) * B.map Int.cast = (A * B).map Int.cast := fun A B ↦ by
    ext r c; simp [Matrix.mul_apply]
  refine smul_right_injective (Matrix (Fin d) (Fin d) ℝ) (by positivity : 4 * (d : ℝ) * K ≠ 0) ?_
  dsimp only
  rw [show (4 * (d : ℝ) * K) = (d : ℝ) * (4 * K) by ring, mul_smul, ← Matrix.smul_mul,
    hS_split, candGram_eq_K_hi_add_lo k d hd8, ← hK_def]
  ext r c
  obtain ⟨hc3, hc2, hc1, hc0'⟩ := candStat_k3_poly_int d hd2 hd8 r c
  have hc3R : (d : ℝ) * ((statP2 d * candGHiInt d hd8) r c : ℝ) = 0 := by exact_mod_cast hc3
  have hc0R : (d : ℝ) * ((statP0 d hd1 hd8 * candGLoInt d hd8) r c : ℝ) = 0 := by
    exact_mod_cast hc0'
  have hc2R : (d : ℝ) * (((statP2 d * candGLoInt d hd8) r c : ℝ) +
      ((statP1 d hd1 hd8 * candGHiInt d hd8) r c : ℝ)) =
      8 * ((statA1 d : ℝ) + ((statFI d).card : ℝ) * (statB1 d : ℝ) + ((statFR d).card : ℝ)) *
        (1 : Matrix (Fin d) (Fin d) ℝ) r c := by
    have h := congrArg (Int.cast : ℤ → ℝ) hc2; rw [int_smul_one_cast] at h; push_cast at h; exact h
  have hc1R : (d : ℝ) * (((statP1 d hd1 hd8 * candGLoInt d hd8) r c : ℝ) +
      ((statP0 d hd1 hd8 * candGHiInt d hd8) r c : ℝ)) =
      8 * ((statA0 d : ℝ) + ((statFI d).card : ℝ) * (statB0 d : ℝ)) *
        (1 : Matrix (Fin d) (Fin d) ℝ) r c := by
    have h := congrArg (Int.cast : ℤ → ℝ) hc1; rw [int_smul_one_cast] at h; push_cast at h; exact h
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, hmap_mul,
    Matrix.smul_apply, Matrix.add_apply, Matrix.map_apply, smul_eq_mul]
  rw [← mul_assoc, show (d : ℝ) * (4 * K) * (2 * K / (d : ℝ) *
      (∑ j : Fin (candHalfMultK3 d), candStatCoeffK3 k d hd1 hd8 j)) =
      8 * K * (K * ∑ j : Fin (candHalfMultK3 d), candStatCoeffK3 k d hd1 hd8 j) by field_simp; ring,
    hcsum]
  linear_combination K ^ 3 * hc3R + K ^ 2 * hc2R + K * hc1R + hc0R

/-- Explicit inverse formula for $G^\circ_{k,3}$ (`main.tex:793-798`). -/
theorem candGram_three_inv {k : ℕ} (hk : 1 ≤ k) :
    (candGram k 3)⁻¹ =
      (1 / (8 * (3 * (kappa k : ℝ) ^ 2 - 4))) • Matrix.of ![
        ![16 * ((kappa k : ℝ) ^ 2 - 1) / (kappa k : ℝ) ^ 2, 8, 4],
        ![8, 16, 8],
        ![4, 8, 3 * (kappa k : ℝ) ^ 2]] := by
  have hK4 : (4 : ℝ) ≤ (kappa k : ℝ) ^ 2 := by exact_mod_cast kappa_sq_ge_four_of_pos hk
  have hkap_ne : (kappa k : ℝ) ≠ 0 := by exact_mod_cast (kappa_pos_of_pos (by omega)).ne'
  have hden8 : 8 * (3 * (kappa k : ℝ) ^ 2 - 4) ≠ 0 := by linarith
  have hG3 : candGram k 3 = Matrix.of ![
      ![2 * (kappa k : ℝ) ^ 2, -(kappa k : ℝ) ^ 2, 0],
      ![-(kappa k : ℝ) ^ 2, 2 * (kappa k : ℝ) ^ 2, -4],
      ![0, -4, 8]] := by
    ext r c; fin_cases r <;> fin_cases c <;> simp [calG_apply, calGInt_apply]
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.mul_smul]
  refine smul_right_injective (Matrix (Fin 3) (Fin 3) ℝ) hden8 ?_
  dsimp only
  rw [smul_smul, mul_one_div_cancel hden8, one_smul, hG3]
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.smul_apply, smul_eq_mul,
    Matrix.of_apply, Matrix.one_apply]
  fin_cases i <;> fin_cases j <;> simp <;> field_simp [hkap_ne] <;> ring

private lemma statCoeffK3_three_val (k : ℕ) :
    candStatCoeffK3 k 3 (by omega) (by omega) ⟨0, by decide⟩ = statCoeffA k 3 ∧
    candStatCoeffK3 k 3 (by omega) (by omega) ⟨1, by decide⟩ = 1 ∧
    candStatCoeffK3 k 3 (by omega) (by omega) ⟨2, by decide⟩ = 1 ∧
    candStatCoeffK3 k 3 (by omega) (by omega) ⟨3, by decide⟩ = statCoeffB k 3 ∧
    candStatCoeffK3 k 3 (by omega) (by omega) ⟨4, by decide⟩ = 1 ∧
    candStatCoeffK3 k 3 (by omega) (by omega) ⟨5, by decide⟩ = 1 := by
  have h1 : (1 : Fin 91) ∉ statRedIndices := by decide
  have h2 : (2 : Fin 91) ∉ statRedIndices := by decide
  have h3 : (3 : Fin 91) ∈ statRedIndices := by decide
  have h4 : (4 : Fin 91) ∉ statRedIndices := by decide
  have h5 : (5 : Fin 91) ∉ statRedIndices := by decide
  simp [candStatCoeffK3_def, h1, h2, h3, h4, h5]

/-- Exact sum of stationarity coefficients in dimension $d = 3$ (`main.tex:859`). -/
theorem sum_candStatCoeffK3_three {k : ℕ} (hk : 1 ≤ k) :
    ∑ j : Fin (candHalfMultK3 3), candStatCoeffK3 k 3 (by omega) (by omega) j =
      3 * (3 * (kappa k : ℝ) ^ 2 - 4) / (kappa k : ℝ) ^ 2 := by
  have hkap_ne : (kappa k : ℝ) ≠ 0 := by exact_mod_cast (kappa_pos_of_pos (by omega)).ne'
  obtain ⟨c0, c1, c2, c3, c4, c5⟩ := statCoeffK3_three_val k
  have h6 : candHalfMultK3 3 = 6 := rfl
  rw [← (finCongr h6).symm.sum_comp, Fin.sum_univ_six]
  change candStatCoeffK3 k 3 _ _ ⟨0, by decide⟩ + candStatCoeffK3 k 3 _ _ ⟨1, by decide⟩ +
    candStatCoeffK3 k 3 _ _ ⟨2, by decide⟩ + candStatCoeffK3 k 3 _ _ ⟨3, by decide⟩ +
    candStatCoeffK3 k 3 _ _ ⟨4, by decide⟩ + candStatCoeffK3 k 3 _ _ ⟨5, by decide⟩ = _
  simp only [c0, c1, c2, c3, c4, c5, statCoeffA_def, statCoeffB_def]; field_simp; ring

/-- Explicit weighted outer-product sum in dimension $d = 3$ (`main.tex:860-865`). -/
theorem sum_candStatCoeffK3_outerProducts_three {k : ℕ} (hk : 1 ≤ k) :
    ∑ j : Fin (candHalfMultK3 3),
      candStatCoeffK3 k 3 (by omega) (by omega) j •
        Matrix.vecMulVec (fun i ↦ (lattVecsK3Dim k 3 (by omega) (by omega) j i : ℝ))
          (fun i ↦ (lattVecsK3Dim k 3 (by omega) (by omega) j i : ℝ)) =
      Matrix.of ![
        ![4 * ((kappa k : ℝ) ^ 2 - 1) / (kappa k : ℝ) ^ 2, 2, 1],
        ![2, 4, 2],
        ![1, 2, 3 * (kappa k : ℝ) ^ 2 / 4]] := by
  have hkap_ne : (kappa k : ℝ) ≠ 0 := by exact_mod_cast (kappa_pos_of_pos (by omega)).ne'
  obtain ⟨c0, c1, c2, c3, c4, c5⟩ := statCoeffK3_three_val k
  have hv0 : ∀ r : Fin 3, (lattVecsK3Dim k 3 (by omega) (by omega) ⟨0, by decide⟩ r : ℝ) =
      if r.1 = 2 then (kappa k : ℝ) / 2 else 0 := fun r ↦ by
    simp only [lattVecsK3Dim_apply]
    rw [show (⟨0, lt_of_lt_of_le (by decide : 0 < candHalfMultK3 3)
        (candHalfMultK3_le_91 3)⟩ : Fin 91) = 0 from rfl, lattVecsK3_zero]
    have h2 : (2 : ℝ) * (((k + 1) / 2 : ℕ) : ℝ) = (kappa k : ℝ) := by
      rw [kappa_def]; push_cast; ring
    fin_cases r
    · simp
    · simp
    · change ((((k + 1) / 2 : ℕ) : ℤ) : ℝ) = (kappa k : ℝ) / 2; rw [Int.cast_natCast, ← h2]; ring
  have hv1 : lattVecsK3Dim k 3 (by omega) (by omega) ⟨1, by decide⟩ = ![0, 1, 0] := by
    ext r; fin_cases r <;> rfl
  have hv2 : lattVecsK3Dim k 3 (by omega) (by omega) ⟨2, by decide⟩ = ![0, 1, 1] := by
    ext r; fin_cases r <;> rfl
  have hv3 : lattVecsK3Dim k 3 (by omega) (by omega) ⟨3, by decide⟩ = ![1, 0, 0] := by
    ext r; fin_cases r <;> rfl
  have hv4 : lattVecsK3Dim k 3 (by omega) (by omega) ⟨4, by decide⟩ = ![1, 1, 0] := by
    ext r; fin_cases r <;> rfl
  have hv5 : lattVecsK3Dim k 3 (by omega) (by omega) ⟨5, by decide⟩ = ![1, 1, 1] := by
    ext r; fin_cases r <;> rfl
  ext r c
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply,
    Matrix.of_apply]
  have h6 : candHalfMultK3 3 = 6 := rfl
  rw [← (finCongr h6).symm.sum_comp, Fin.sum_univ_six]
  let f : Fin (candHalfMultK3 3) → ℝ := fun j ↦ candStatCoeffK3 k 3 (by omega) (by omega) j *
    ((lattVecsK3Dim k 3 (by omega) (by omega) j r : ℝ) *
      (lattVecsK3Dim k 3 (by omega) (by omega) j c : ℝ))
  change f ⟨0, by decide⟩ + f ⟨1, by decide⟩ + f ⟨2, by decide⟩ + f ⟨3, by decide⟩ +
    f ⟨4, by decide⟩ + f ⟨5, by decide⟩ = _
  simp only [f, c0, c1, c2, c3, c4, c5, hv0, hv1, hv2, hv3, hv4, hv5,
    statCoeffA_def, statCoeffB_def]
  fin_cases r <;> fin_cases c <;> simp <;> field_simp <;> ring

end Stationarity

end Papers.arxiv_2202_08351
