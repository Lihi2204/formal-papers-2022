/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jerad Ipsen, Sudipta Mallik, "Incidence and
   Laplacian matrices of wheel graphs and their inverses", arXiv:2201.02579,
   https://arxiv.org/abs/2201.02579. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.HadamardMatrix.BackCirculant
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Circulant Matrix Properties and Searle's Tridiagonal Inverse Formula

This module formalizes the circulant-matrix foundations from Ipsen–Mallik (`arXiv:2201.02579`):

- **Proposition 1.1**: commutativity, closure of invertibility under
  row-circulant and symmetric row-circulant matrices, and the reciprocal row-sum identity.
- Strict diagonal dominance and invertibility for `circ(3, 1, 0, ..., 0, 1)` and
  `circ(3, -1, 0, ..., 0, -1)`.
- **Theorem 2.4** (, Searle 1979 Theorem 1): explicit inverse of the
  tridiagonal circulant matrix `circ(a, b, 0, ..., 0, c)`.
- **Corollary 2.5**: explicit inverse of `circ(3, 1, 0, ..., 0, 1)`.
- **Corollary 3.3**: explicit inverse of `circ(3, -1, 0, ..., 0, -1)`.
-/

public section

namespace Papers.arxiv_2201_02579

open Matrix BigOperators

/-! ### Basic block helpers (`J_m`, all-ones vectors, and tridiagonal circulant vectors) -/

/-- The `m × m` all-ones matrix `J_m`. -/
def allOnes (m : ℕ) (R : Type*) [One R] : Matrix (Fin m) (Fin m) R :=
  Matrix.of fun _ _ ↦ (1 : R)

/-- Definitional unfolding of `allOnes`. -/
theorem allOnes_def (m : ℕ) (R : Type*) [One R] :
    allOnes m R = Matrix.of fun _ _ ↦ (1 : R) := by unfold allOnes; rfl

@[simp]
theorem allOnes_apply {m : ℕ} {R : Type*} [One R] (i j : Fin m) :
    allOnes m R i j = 1 := by unfold allOnes; rfl

@[simp]
theorem allOnes_transpose (m : ℕ) (R : Type*) [One R] :
    (allOnes m R)ᵀ = allOnes m R := by ext i j; simp

theorem isSymm_allOnes (m : ℕ) (R : Type*) [One R] :
    (allOnes m R).IsSymm := allOnes_transpose m R

theorem allOnes_eq_rowCirculant (m : ℕ) (R : Type*) [One R] :
    allOnes m R = rowCirculant (fun _ : Fin m ↦ (1 : R)) := by ext i j; simp

theorem isRowCirculant_allOnes (m : ℕ) (R : Type*) [One R] :
    IsRowCirculant (allOnes m R) :=
  ⟨fun _ ↦ 1, allOnes_eq_rowCirculant m R⟩

/-- The `m × 1` all-ones column matrix `𝟏`. -/
def onesCol (m : ℕ) (R : Type*) [One R] : Matrix (Fin m) Unit R :=
  Matrix.of fun _ _ ↦ (1 : R)

/-- Definitional unfolding of `onesCol`. -/
theorem onesCol_def (m : ℕ) (R : Type*) [One R] :
    onesCol m R = Matrix.of fun _ _ ↦ (1 : R) := by unfold onesCol; rfl

@[simp]
theorem onesCol_apply {m : ℕ} {R : Type*} [One R] (i : Fin m) (u : Unit) :
    onesCol m R i u = 1 := by unfold onesCol; rfl

/-- The `1 × m` all-ones row matrix `𝟏ᵀ`. -/
def onesRow (m : ℕ) (R : Type*) [One R] : Matrix Unit (Fin m) R :=
  Matrix.of fun _ _ ↦ (1 : R)

/-- Definitional unfolding of `onesRow`. -/
theorem onesRow_def (m : ℕ) (R : Type*) [One R] :
    onesRow m R = Matrix.of fun _ _ ↦ (1 : R) := by unfold onesRow; rfl

@[simp]
theorem onesRow_apply {m : ℕ} {R : Type*} [One R] (u : Unit) (j : Fin m) :
    onesRow m R u j = 1 := by unfold onesRow; rfl

@[simp]
theorem onesCol_transpose (m : ℕ) (R : Type*) [One R] :
    (onesCol m R)ᵀ = onesRow m R := by ext ⟨⟩ j; simp

@[simp]
theorem onesRow_transpose (m : ℕ) (R : Type*) [One R] :
    (onesRow m R)ᵀ = onesCol m R := by ext i ⟨⟩; simp

theorem onesRow_mul_onesCol (m : ℕ) (R : Type*) [NonAssocSemiring R] :
    onesRow m R * onesCol m R = Matrix.of fun _ _ ↦ (m : R) := by
  ext ⟨⟩ ⟨⟩
  simp [Matrix.mul_apply]

theorem onesCol_mul_onesRow (m : ℕ) (R : Type*) [NonAssocSemiring R] :
    onesCol m R * onesRow m R = allOnes m R := by
  ext i j
  simp [Matrix.mul_apply]

theorem allOnes_mul_allOnes (m : ℕ) (R : Type*) [NonAssocSemiring R] :
    allOnes m R * allOnes m R = (m : R) • allOnes m R := by
  ext i j
  simp [Matrix.mul_apply]

theorem allOnes_mul_onesCol (m : ℕ) (R : Type*) [NonAssocSemiring R] :
    allOnes m R * onesCol m R = (m : R) • onesCol m R := by
  ext i ⟨⟩
  simp [Matrix.mul_apply]

theorem onesRow_mul_allOnes (m : ℕ) (R : Type*) [NonAssocSemiring R] :
    onesRow m R * allOnes m R = (m : R) • onesRow m R := by
  ext ⟨⟩ j
  simp [Matrix.mul_apply]

/-- First-row generator of the tridiagonal circulant matrix `circ(a, b, 0, ..., 0, c)` of order `n`,
for `n ≥ 3` (where `0`, `1`, and `-1` are pairwise distinct in `Fin n`). -/
def circTridiagVec {R : Type*} [Zero R] (n : ℕ) (a b c : R) : Fin n → R :=
  fun k ↦ if k.1 = 0 then a else if k.1 = 1 then b else if k.1 = n - 1 then c else 0

/-- Definitional unfolding of `circTridiagVec`. -/
theorem circTridiagVec_def {R : Type*} [Zero R] (n : ℕ) (a b c : R) :
    circTridiagVec n a b c =
      fun k ↦ if k.1 = 0 then a else if k.1 = 1 then b else if k.1 = n - 1 then c else 0 := by
  unfold circTridiagVec; rfl

@[simp]
theorem circTridiagVec_apply {R : Type*} [Zero R] (n : ℕ) (a b c : R) (k : Fin n) :
    circTridiagVec n a b c k =
      if k.1 = 0 then a else if k.1 = 1 then b else if k.1 = n - 1 then c else 0 := by
  unfold circTridiagVec; rfl

/-- The tridiagonal circulant matrix `circ(a, b, 0, ..., 0, c)` of order `n`. -/
def circTridiag {R : Type*} [Zero R] (n : ℕ) (a b c : R) : Matrix (Fin n) (Fin n) R :=
  rowCirculant (circTridiagVec n a b c)

/-- Definitional unfolding of `circTridiag`. -/
theorem circTridiag_def {R : Type*} [Zero R] (n : ℕ) (a b c : R) :
    circTridiag n a b c = rowCirculant (circTridiagVec n a b c) := by
  unfold circTridiag; rfl

theorem isRowCirculant_circTridiag {R : Type*} [Zero R] (n : ℕ) (a b c : R) :
    IsRowCirculant (circTridiag n a b c) := by
  rw [circTridiag_def]; exact isRowCirculant_rowCirculant _

theorem isSymm_circTridiag {R : Type*} [Zero R] {n : ℕ} (hn : 3 ≤ n) (a b : R) :
    (circTridiag n a b b).IsSymm := by
  rw [circTridiag_def, isSymm_rowCirculant_iff]
  intro k
  by_cases h0 : k.1 = 0
  · have hneg : -k = k := by
      apply Fin.ext
      rw [Fin.val_neg', h0]
      simp
    rw [hneg]
  · have hneg_val : (-k).1 = n - k.1 := by
      have hpos : 0 < k.1 := Nat.pos_of_ne_zero h0
      rw [Fin.val_neg']
      exact Nat.mod_eq_of_lt (by omega)
    by_cases h1 : k.1 = 1
    · simp [h1, hneg_val, show n - 1 ≠ 0 by omega, show n - 1 ≠ 1 by omega]
    · by_cases hm : k.1 = n - 1
      · have hne : n - (n - 1) = 1 := by omega
        simp [hm, hneg_val, hne, show n - 1 ≠ 0 by omega, show n - 1 ≠ 1 by omega]
      · simp [h0, h1, hm, hneg_val, show n - k.1 ≠ 0 by omega,
          show n - k.1 ≠ 1 by omega, show n - k.1 ≠ n - 1 by omega]

/-! ### Proposition 1.1: Basic properties of circulant matrices -/

/-- The cyclic forward-shift matrix `P` with `P i j = 1` iff `j - i = 1` in `Fin n`. -/
private def shiftMatrix (n : ℕ) [NeZero n] (R : Type*) [Zero R] [One R] :
    Matrix (Fin n) (Fin n) R :=
  rowCirculant (Pi.single (1 : Fin n) (1 : R))

private lemma shiftMatrix_mul_apply {n : ℕ} [NeZero n] {R : Type*} [Semiring R]
    (A : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    (shiftMatrix n R * A) i j = A (i + 1) j := by
  rw [Matrix.mul_apply]
  have h1 : ∀ k : Fin n, shiftMatrix n R i k * A k j =
      if k = i + 1 then A k j else 0 := by
    intro k
    rw [shiftMatrix, rowCirculant_apply, Pi.single_apply]
    have hiff : k - i = 1 ↔ k = i + 1 := sub_eq_iff_eq_add'
    by_cases hk : k = i + 1
    · simp [hk]
    · simp [show k - i ≠ 1 from fun h ↦ hk (hiff.mp h), hk]
  simp [h1]

private lemma mul_shiftMatrix_apply {n : ℕ} [NeZero n] {R : Type*} [Semiring R]
    (A : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    (A * shiftMatrix n R) i j = A i (j - 1) := by
  rw [Matrix.mul_apply]
  have h1 : ∀ k : Fin n, A i k * shiftMatrix n R k j =
      if k = j - 1 then A i k else 0 := by
    intro k
    rw [shiftMatrix, rowCirculant_apply, Pi.single_apply]
    have hiff : j - k = 1 ↔ k = j - 1 := by
      constructor
      · intro h; rw [← h]; abel
      · intro h; rw [h]; abel
    by_cases hk : k = j - 1
    · simp [hk]
    · simp [show j - k ≠ 1 from fun h ↦ hk (hiff.mp h), hk]
  simp [h1]

private lemma isRowCirculant_iff_commute_shiftMatrix {n : ℕ} [NeZero n] {R : Type*} [Semiring R]
    (A : Matrix (Fin n) (Fin n) R) :
    IsRowCirculant A ↔ shiftMatrix n R * A = A * shiftMatrix n R := by
  rw [isRowCirculant_iff_apply_eq_zero_sub]
  constructor
  · intro hA
    ext i j
    rw [shiftMatrix_mul_apply, mul_shiftMatrix_apply, hA (i + 1) j, hA i (j - 1)]
    congr 1
    abel
  · intro hcomm
    have hstep : ∀ i j : Fin n, A (i + 1) (j + 1) = A i j := by
      intro i j
      have h := congrFun (congrFun hcomm i) (j + 1)
      rw [shiftMatrix_mul_apply, mul_shiftMatrix_apply] at h
      simpa using h
    have hnat : ∀ (k : ℕ) (i j : Fin n),
        A (i + k • (1 : Fin n)) (j + k • (1 : Fin n)) = A i j := by
      intro k
      induction k with
      | zero => intro i j; simp
      | succ k ih =>
        intro i j
        have h1 : i + (k + 1) • (1 : Fin n) = (i + k • (1 : Fin n)) + 1 := by
          rw [add_nsmul, one_nsmul, add_assoc]
        have h2 : j + (k + 1) • (1 : Fin n) = (j + k • (1 : Fin n)) + 1 := by
          rw [add_nsmul, one_nsmul, add_assoc]
        rw [h1, h2, hstep, ih]
    have hval : ∀ k : ℕ, k < n → (k • (1 : Fin n)).1 = k := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
        rw [add_nsmul, one_nsmul, Fin.val_add, ih (by omega), Fin.val_one',
          Nat.mod_eq_of_lt (show 1 < n by omega), Nat.mod_eq_of_lt hk]
    intro i j
    have hi : i.1 • (1 : Fin n) = i := Fin.ext (hval i.1 i.2)
    have h := hnat i.1 0 (j - i)
    rw [hi] at h
    simpa [zero_add, sub_add_cancel] using h

/-- **Proposition 1.1(a)**: Circulant matrices commute under
multiplication. -/
theorem prop_1_1_a {R : Type*} [CommSemiring R] {n : ℕ} {A B : Matrix (Fin n) (Fin n) R}
    (hA : IsRowCirculant A) (hB : IsRowCirculant B) :
    A * B = B * A :=
  hA.mul_comm hB

/-- **Proposition 1.1(b)**: The inverse of an invertible circulant
matrix is a circulant matrix. -/
theorem prop_1_1_b {R : Type*} [CommRing R] {n : ℕ} {A : Matrix (Fin n) (Fin n) R}
    (hA : IsRowCirculant A) (hu : IsUnit A) :
    IsRowCirculant A⁻¹ := by
  by_cases hn : n = 0
  · subst hn
    exact ⟨fun i ↦ Fin.elim0 i, by ext i; exact Fin.elim0 i⟩
  · have : NeZero n := ⟨hn⟩
    rw [isRowCirculant_iff_commute_shiftMatrix] at hA ⊢
    have hmul : A * A⁻¹ = 1 := mul_nonsing_inv A (isUnit_iff_isUnit_det A |>.mp hu)
    have hmul' : A⁻¹ * A = 1 := nonsing_inv_mul A (isUnit_iff_isUnit_det A |>.mp hu)
    calc shiftMatrix n R * A⁻¹
        = (A⁻¹ * A) * (shiftMatrix n R * A⁻¹) := by rw [hmul', Matrix.one_mul]
      _ = A⁻¹ * (A * shiftMatrix n R) * A⁻¹ := by simp [Matrix.mul_assoc]
      _ = A⁻¹ * (shiftMatrix n R * A) * A⁻¹ := by rw [← hA]
      _ = A⁻¹ * shiftMatrix n R * (A * A⁻¹) := by simp [Matrix.mul_assoc]
      _ = A⁻¹ * shiftMatrix n R := by rw [hmul, Matrix.mul_one]

/-- **Proposition 1.1(c)**: The inverse of an invertible symmetric
circulant matrix is a symmetric circulant matrix. -/
theorem prop_1_1_c {R : Type*} [CommRing R] {n : ℕ} {A : Matrix (Fin n) (Fin n) R}
    (hA : IsRowCirculant A) (hsym : A.IsSymm) (hu : IsUnit A) :
    A⁻¹.IsSymm ∧ IsRowCirculant A⁻¹ := by
  refine ⟨?_, prop_1_1_b hA hu⟩
  rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hsym.eq]

/-- Every row of `rowCirculant a` has the same sum `∑ k, a k`. -/
theorem rowSum_rowCirculant {R : Type*} [AddCommMonoid R] {n : ℕ} (a : Fin n → R) (i : Fin n) :
    ∑ j : Fin n, rowCirculant a i j = ∑ k : Fin n, a k := by
  by_cases hn : n = 0
  · subst hn; exact Fin.elim0 i
  · have : NeZero n := ⟨hn⟩
    simp only [rowCirculant_apply]
    exact Fintype.sum_equiv (Equiv.subRight i) _ _ (fun _ ↦ rfl)

/-- Every column of `rowCirculant a` has the same sum `∑ k, a k`. -/
theorem colSum_rowCirculant {R : Type*} [AddCommMonoid R] {n : ℕ} (a : Fin n → R) (j : Fin n) :
    ∑ i : Fin n, rowCirculant a i j = ∑ k : Fin n, a k := by
  by_cases hn : n = 0
  · subst hn; exact Fin.elim0 j
  · have : NeZero n := ⟨hn⟩
    simp only [rowCirculant_apply]
    exact Fintype.sum_equiv (Equiv.subLeft j) _ _ (fun _ ↦ rfl)

/-- If `C` is row-circulant with common row sum `s`, then `C * 𝟏 = s • 𝟏`. -/
theorem mul_onesCol_of_isRowCirculant {R : Type*} [Semiring R] {n : ℕ}
    {C : Matrix (Fin n) (Fin n) R} {s : R}
    (_hC : IsRowCirculant C) (hs : ∀ i : Fin n, ∑ j : Fin n, C i j = s) :
    C * onesCol n R = s • onesCol n R := by
  ext i ⟨⟩
  simp [Matrix.mul_apply, hs i]

/-- If `C` is row-circulant with common row sum `s`, then `𝟏ᵀ * C = s • 𝟏ᵀ`. -/
theorem onesRow_mul_of_isRowCirculant {R : Type*} [Semiring R] {n : ℕ} [NeZero n]
    {C : Matrix (Fin n) (Fin n) R} {s : R}
    (hC : IsRowCirculant C) (hs : ∀ i : Fin n, ∑ j : Fin n, C i j = s) :
    onesRow n R * C = s • onesRow n R := by
  obtain ⟨a, rfl⟩ := hC
  have ha : ∑ k : Fin n, a k = s := by
    simpa [rowSum_rowCirculant] using hs 0
  ext ⟨⟩ j
  simp only [Matrix.mul_apply, onesRow_apply, one_mul, Matrix.smul_apply, smul_eq_mul, mul_one]
  rw [colSum_rowCirculant, ha]

/-- If `C` is row-circulant with common row sum `s`, then `C * J = s • J`. -/
theorem mul_allOnes_of_isRowCirculant {R : Type*} [Semiring R] {n : ℕ}
    {C : Matrix (Fin n) (Fin n) R} {s : R}
    (_hC : IsRowCirculant C) (hs : ∀ i : Fin n, ∑ j : Fin n, C i j = s) :
    C * allOnes n R = s • allOnes n R := by
  ext i j
  simp [Matrix.mul_apply, hs i]

/-- If `C` is row-circulant with common row sum `s`, then `J * C = s • J`. -/
theorem allOnes_mul_of_isRowCirculant {R : Type*} [Semiring R] {n : ℕ} [NeZero n]
    {C : Matrix (Fin n) (Fin n) R} {s : R}
    (hC : IsRowCirculant C) (hs : ∀ i : Fin n, ∑ j : Fin n, C i j = s) :
    allOnes n R * C = s • allOnes n R := by
  obtain ⟨a, rfl⟩ := hC
  have ha : ∑ k : Fin n, a k = s := by
    simpa [rowSum_rowCirculant] using hs 0
  ext i j
  simp only [Matrix.mul_apply, allOnes_apply, one_mul, Matrix.smul_apply, smul_eq_mul, mul_one]
  rw [colSum_rowCirculant, ha]

/-- **Proposition 1.1(d)**: If `s` is the row sum of an invertible
circulant matrix `C` of positive order `n` over a field `K`, then `s ≠ 0` and `s⁻¹` is the row
sum of `C⁻¹`. -/
theorem prop_1_1_d {K : Type*} [Field K] {n : ℕ} [NeZero n]
    {C : Matrix (Fin n) (Fin n) K} {s : K}
    (hC : IsRowCirculant C) (hu : IsUnit C)
    (hs : ∀ i : Fin n, ∑ j : Fin n, C i j = s) :
    s ≠ 0 ∧ ∀ i : Fin n, ∑ j : Fin n, C⁻¹ i j = s⁻¹ := by
  have hmul : C⁻¹ * C = 1 := nonsing_inv_mul C (isUnit_iff_isUnit_det C |>.mp hu)
  have hC1 : C * onesCol n K = s • onesCol n K := mul_onesCol_of_isRowCirculant hC hs
  have h1 : s • (C⁻¹ * onesCol n K) = onesCol n K := by
    calc s • (C⁻¹ * onesCol n K)
        = C⁻¹ * (s • onesCol n K) := by rw [Matrix.mul_smul]
      _ = C⁻¹ * (C * onesCol n K) := by rw [hC1]
      _ = (C⁻¹ * C) * onesCol n K := by rw [Matrix.mul_assoc]
      _ = onesCol n K := by rw [hmul, Matrix.one_mul]
  have hs0 : s ≠ 0 := by
    intro hzero
    have h00 := congrFun (congrFun h1 0) ()
    simp [hzero] at h00
  refine ⟨hs0, fun i ↦ ?_⟩
  have hi := congrFun (congrFun h1 i) ()
  simp only [Matrix.smul_apply, smul_eq_mul, onesCol_apply, Matrix.mul_apply, mul_one] at hi
  exact eq_inv_of_mul_eq_one_right (by simpa [mul_comm] using hi)

/-! ### Strict diagonal dominance and invertibility of `circ(3, ±1, 0, ..., 0, ±1)` -/

/-- Any real matrix with strictly diagonally dominant rows (`|A i i| > ∑_{j ≠ i} |A i j|`) is
invertible. -/
theorem isUnit_of_strictlyDiagDominant {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hdom : ∀ i : Fin n, ∑ j ∈ Finset.univ.erase i, |A i j| < |A i i|) :
    IsUnit A := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨v, hv_ne, hv_zero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    apply hv_ne
    ext i
    exact (Finset.notMem_empty i (hempty ▸ Finset.mem_univ i)).elim
  obtain ⟨i, _, himax⟩ := Finset.exists_max_image Finset.univ (fun k ↦ |v k|) hne
  have hvi_pos : 0 < |v i| := by
    by_contra hle
    have hzero : |v i| = 0 := le_antisymm (not_lt.mp hle) (abs_nonneg _)
    apply hv_ne
    ext k
    exact abs_eq_zero.mp (le_antisymm (hzero ▸ himax k (Finset.mem_univ k)) (abs_nonneg _))
  have hrow : A i i * v i + ∑ j ∈ Finset.univ.erase i, A i j * v j = 0 := by
    have h := congrFun hv_zero i
    simpa [Matrix.mulVec, dotProduct, Finset.add_sum_erase _ _ (Finset.mem_univ i)] using h
  have hdiag : |A i i| * |v i| = |∑ j ∈ Finset.univ.erase i, A i j * v j| := by
    rw [← abs_mul, show A i i * v i = -(∑ j ∈ Finset.univ.erase i, A i j * v j) by linarith,
      abs_neg]
  have hbound : |∑ j ∈ Finset.univ.erase i, A i j * v j| ≤
      (∑ j ∈ Finset.univ.erase i, |A i j|) * |v i| := by
    calc |∑ j ∈ Finset.univ.erase i, A i j * v j|
        ≤ ∑ j ∈ Finset.univ.erase i, |A i j * v j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j ∈ Finset.univ.erase i, |A i j| * |v j| := by
          simp_rw [abs_mul]
      _ ≤ ∑ j ∈ Finset.univ.erase i, |A i j| * |v i| := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          exact mul_le_mul_of_nonneg_left (himax j (Finset.mem_univ j)) (abs_nonneg _)
      _ = (∑ j ∈ Finset.univ.erase i, |A i j|) * |v i| := by
          rw [Finset.sum_mul]
  have hlt : (∑ j ∈ Finset.univ.erase i, |A i j|) * |v i| < |A i i| * |v i| :=
    mul_lt_mul_of_pos_right (hdom i) hvi_pos
  linarith

/-- For `n ≥ 3` and `s ∈ {1, -1}`, `circ(3, s, 0, ..., 0, s)` is strictly diagonally dominant and
hence invertible. -/
theorem isUnit_circTridiag_three {n : ℕ} (hn : 3 ≤ n) {s : ℝ} (hs : |s| = 1) :
    IsUnit (circTridiag n (3 : ℝ) s s) := by
  have : NeZero n := ⟨by omega⟩
  apply isUnit_of_strictlyDiagDominant
  intro i
  have hsum : ∑ j : Fin n, |circTridiag n (3 : ℝ) s s i j| =
      ∑ k : Fin n, |circTridiagVec n (3 : ℝ) s s k| := by
    simp only [circTridiag_def, rowCirculant_apply]
    exact Fintype.sum_equiv (Equiv.subRight i) _ _ (fun _ ↦ rfl)
  have hdiag : |circTridiag n (3 : ℝ) s s i i| = 3 := by
    simp [circTridiag_def, rowCirculant_apply, circTridiagVec_apply]
  have htot : ∑ k : Fin n, |circTridiagVec n (3 : ℝ) s s k| = 5 := by
    let k0 : Fin n := ⟨0, by omega⟩
    let k1 : Fin n := ⟨1, by omega⟩
    let km : Fin n := ⟨n - 1, by omega⟩
    have h01 : k0 ≠ k1 := Fin.ne_of_val_ne (by dsimp [k0, k1]; omega)
    have h0m : k0 ≠ km := Fin.ne_of_val_ne (by dsimp [k0, km]; omega)
    have h1m : k1 ≠ km := Fin.ne_of_val_ne (by dsimp [k1, km]; omega)
    have hsupp : ∀ k : Fin n, k ∉ ({k0, k1, km} : Finset (Fin n)) →
        |circTridiagVec n (3 : ℝ) s s k| = 0 := by
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      have hne0 : k.1 ≠ 0 := fun h ↦ hk.1 (Fin.ext h)
      have hne1 : k.1 ≠ 1 := fun h ↦ hk.2.1 (Fin.ext h)
      have hnem : k.1 ≠ n - 1 := fun h ↦ hk.2.2 (Fin.ext h)
      simp [circTridiagVec_apply, hne0, hne1, hnem]
    rw [← Finset.sum_subset (Finset.subset_univ {k0, k1, km}) (fun k _ hk ↦ hsupp k hk)]
    rw [Finset.sum_insert (by simp [h01, h0m]), Finset.sum_insert (by simp [h1m]),
      Finset.sum_singleton]
    have h1 : |circTridiagVec n (3 : ℝ) s s k0| = 3 := by
      simp [k0, circTridiagVec_apply]
    have h2 : |circTridiagVec n (3 : ℝ) s s k1| = 1 := by
      simp [k1, circTridiagVec_apply, hs]
    have h3 : |circTridiagVec n (3 : ℝ) s s km| = 1 := by
      simp [km, circTridiagVec_apply, show n - 1 ≠ 0 by omega, show n - 1 ≠ 1 by omega, hs]
    linarith
  have herase : |circTridiag n (3 : ℝ) s s i i| +
      ∑ j ∈ Finset.univ.erase i, |circTridiag n (3 : ℝ) s s i j| = 5 := by
    have h := Finset.add_sum_erase Finset.univ
      (fun j : Fin n ↦ |circTridiag n (3 : ℝ) s s i j|) (Finset.mem_univ i)
    rw [h, hsum, htot]
  linarith

/-! ### Theorem 2.4 (`Searle1`): Explicit inverse of `circ(a, b, 0, ..., 0, c)` -/

/-- The first root `z₁ = (-a + √(a² - 4bc)) / (2c)` in Searle's Theorem 1 (Theorem 2.4). -/
noncomputable def searleZ1 (a b c : ℝ) : ℝ :=
  (-a + Real.sqrt (a ^ 2 - 4 * b * c)) / (2 * c)

/-- The second root `z₂ = (-a - √(a² - 4bc)) / (2c)` in Searle's Theorem 1 (Theorem 2.4). -/
noncomputable def searleZ2 (a b c : ℝ) : ℝ :=
  (-a - Real.sqrt (a ^ 2 - 4 * b * c)) / (2 * c)

/-- Definitional unfolding of `searleZ1`. -/
theorem searleZ1_def (a b c : ℝ) :
    searleZ1 a b c = (-a + Real.sqrt (a ^ 2 - 4 * b * c)) / (2 * c) := by
  unfold searleZ1; rfl

/-- Definitional unfolding of `searleZ2`. -/
theorem searleZ2_def (a b c : ℝ) :
    searleZ2 a b c = (-a - Real.sqrt (a ^ 2 - 4 * b * c)) / (2 * c) := by
  unfold searleZ2; rfl

/-- Entry `a_j` of `[circ(a, b, 0, ..., 0, c)]⁻¹` in Theorem 2.4 (Searle's Theorem 1). -/
noncomputable def searleInvEntry (n : ℕ) (a b c : ℝ) (j : Fin n) : ℝ :=
  let z1 := searleZ1 a b c
  let z2 := searleZ2 a b c
  (z1 * z2) / (b * (z1 - z2)) * (z1 ^ (j : ℕ) / (1 - z1 ^ n) - z2 ^ (j : ℕ) / (1 - z2 ^ n))

/-- Definitional unfolding of `searleInvEntry`. -/
theorem searleInvEntry_def (n : ℕ) (a b c : ℝ) (j : Fin n) :
    searleInvEntry n a b c j =
      (searleZ1 a b c * searleZ2 a b c) / (b * (searleZ1 a b c - searleZ2 a b c)) *
        (searleZ1 a b c ^ (j : ℕ) / (1 - searleZ1 a b c ^ n) -
          searleZ2 a b c ^ (j : ℕ) / (1 - searleZ2 a b c ^ n)) := by
  unfold searleInvEntry; rfl

private lemma searleZ1_quad {a b c : ℝ} (hdisc : 4 * b * c < a ^ 2) (hc : c ≠ 0) :
    c * searleZ1 a b c ^ 2 + a * searleZ1 a b c + b = 0 := by
  have hnn : 0 ≤ a ^ 2 - 4 * b * c := by linarith
  set s := Real.sqrt (a ^ 2 - 4 * b * c)
  have hsq : s ^ 2 = a ^ 2 - 4 * b * c := Real.sq_sqrt hnn
  rw [searleZ1_def]
  change c * ((-a + s) / (2 * c)) ^ 2 + a * ((-a + s) / (2 * c)) + b = 0
  field_simp [hc]
  linear_combination hsq

private lemma searleZ2_quad {a b c : ℝ} (hdisc : 4 * b * c < a ^ 2) (hc : c ≠ 0) :
    c * searleZ2 a b c ^ 2 + a * searleZ2 a b c + b = 0 := by
  have hnn : 0 ≤ a ^ 2 - 4 * b * c := by linarith
  set s := Real.sqrt (a ^ 2 - 4 * b * c)
  have hsq : s ^ 2 = a ^ 2 - 4 * b * c := Real.sq_sqrt hnn
  rw [searleZ2_def]
  change c * ((-a - s) / (2 * c)) ^ 2 + a * ((-a - s) / (2 * c)) + b = 0
  field_simp [hc]
  linear_combination hsq

private lemma searleZ1_mul_searleZ2 {a b c : ℝ} (hdisc : 4 * b * c < a ^ 2) (hc : c ≠ 0) :
    searleZ1 a b c * searleZ2 a b c = b / c := by
  have hnn : 0 ≤ a ^ 2 - 4 * b * c := by linarith
  set s := Real.sqrt (a ^ 2 - 4 * b * c)
  have hsq : s ^ 2 = a ^ 2 - 4 * b * c := Real.sq_sqrt hnn
  rw [searleZ1_def, searleZ2_def]
  change (-a + s) / (2 * c) * ((-a - s) / (2 * c)) = b / c
  field_simp [hc]
  linear_combination -hsq

private lemma searleZ1_sub_searleZ2_ne_zero {a b c : ℝ} (hdisc : 4 * b * c < a ^ 2)
    (hc : c ≠ 0) :
    searleZ1 a b c - searleZ2 a b c ≠ 0 := by
  have hpos : 0 < Real.sqrt (a ^ 2 - 4 * b * c) := Real.sqrt_pos.mpr (by linarith)
  rw [searleZ1_def, searleZ2_def]
  have h : (-a + Real.sqrt (a ^ 2 - 4 * b * c)) / (2 * c) -
      (-a - Real.sqrt (a ^ 2 - 4 * b * c)) / (2 * c) =
      Real.sqrt (a ^ 2 - 4 * b * c) / c := by ring
  rw [h]
  exact div_ne_zero (ne_of_gt hpos) hc

private lemma real_pow_eq_one_iff {n : ℕ} (hn : 0 < n) {z : ℝ} :
    z ^ n = 1 → z = 1 ∨ (Even n ∧ z = -1) := by
  intro hz
  have habs : |z| ^ n = 1 := by
    rw [← abs_pow, hz, abs_one]
  have habs1 : |z| = 1 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : |z| ^ n < 1 ^ n := pow_lt_pow_left₀ hlt (abs_nonneg z) (by omega)
      simp at this
      linarith
    · have : (1 : ℝ) ^ n < |z| ^ n := pow_lt_pow_left₀ hgt (by norm_num) (by omega)
      simp at this
      linarith
  rcases eq_or_eq_neg_of_abs_eq habs1 with rfl | rfl
  · exact Or.inl rfl
  · right
    refine ⟨?_, rfl⟩
    by_contra hnot
    rw [Nat.not_even_iff_odd] at hnot
    rw [hnot.neg_one_pow] at hz
    linarith

private lemma one_sub_pow_ne_zero_of_quad {n : ℕ} (hn : 0 < n) {a b c z : ℝ}
    (hquad : c * z ^ 2 + a * z + b = 0)
    (hsum : a + b + c ≠ 0) (heven : ¬ (Even n ∧ a = b + c)) :
    1 - z ^ n ≠ 0 := by
  intro h0
  have hz : z ^ n = 1 := by linarith
  rcases real_pow_eq_one_iff hn hz with rfl | ⟨he, rfl⟩
  · apply hsum; linarith
  · apply heven; exact ⟨he, by linarith⟩

private lemma fin_sub_one_val_eq_zero {n : ℕ} (hn : 3 ≤ n) (j : Fin n) (hj : j.1 = 0) :
    ((j - ⟨1, by omega⟩ : Fin n) : ℕ) = n - 1 := by
  rw [Fin.val_sub, hj]
  have : (n - 1 + 0) % n = n - 1 := by
    rw [add_zero]; exact Nat.mod_eq_of_lt (by omega)
  exact this

private lemma fin_sub_one_val_of_pos {n : ℕ} (hn : 3 ≤ n) (j : Fin n) (hj : j.1 ≠ 0) :
    ((j - ⟨1, by omega⟩ : Fin n) : ℕ) = j.1 - 1 := by
  rw [Fin.val_sub]
  have h1 : n - 1 + j.1 = n + (j.1 - 1) := by omega
  rw [h1, Nat.add_mod_left]
  exact Nat.mod_eq_of_lt (by omega)

private lemma fin_add_one_val_of_last {n : ℕ} (hn : 3 ≤ n) (j : Fin n) (hj : j.1 = n - 1) :
    ((j + ⟨1, by omega⟩ : Fin n) : ℕ) = 0 := by
  rw [Fin.val_add, hj]
  have h1 : n - 1 + 1 = n := by omega
  rw [h1, Nat.mod_self]

private lemma fin_add_one_val_of_ne_last {n : ℕ} (hn : 3 ≤ n) (j : Fin n) (hj : j.1 ≠ n - 1) :
    ((j + ⟨1, by omega⟩ : Fin n) : ℕ) = j.1 + 1 := by
  rw [Fin.val_add]
  dsimp only
  exact Nat.mod_eq_of_lt (by omega)

/-- Row-0 entry `(circTridiag n a b c * rowCirculant f) 0 j` for `n ≥ 3`. -/
private lemma circTridiag_mul_rowCirculant_row_zero {n : ℕ} (hn : 3 ≤ n) {R : Type*} [CommRing R]
    (a b c : R) (f : Fin n → R) (j : Fin n) :
    (circTridiag n a b c * rowCirculant f) ⟨0, by omega⟩ j =
      a * f j + b * f (j - ⟨1, by omega⟩) + c * f (j + ⟨1, by omega⟩) := by
  have : NeZero n := ⟨by omega⟩
  rw [Matrix.mul_apply]
  let k0 : Fin n := ⟨0, by omega⟩
  let k1 : Fin n := ⟨1, by omega⟩
  let km : Fin n := ⟨n - 1, by omega⟩
  have hk0_zero : k0 = 0 := rfl
  have h01 : k0 ≠ k1 := Fin.ne_of_val_ne (by dsimp [k0, k1]; omega)
  have h0m : k0 ≠ km := Fin.ne_of_val_ne (by dsimp [k0, km]; omega)
  have h1m : k1 ≠ km := Fin.ne_of_val_ne (by dsimp [k1, km]; omega)
  have hsupp : ∀ k : Fin n, k ∉ ({k0, k1, km} : Finset (Fin n)) →
      circTridiag n a b c k0 k * rowCirculant f k j = 0 := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    have hne0 : k.1 ≠ 0 := fun h ↦ hk.1 (Fin.ext h)
    have hne1 : k.1 ≠ 1 := fun h ↦ hk.2.1 (Fin.ext h)
    have hnem : k.1 ≠ n - 1 := fun h ↦ hk.2.2 (Fin.ext h)
    have hsub : k - k0 = k := by rw [hk0_zero, sub_zero]
    simp [circTridiag_def, rowCirculant_apply, circTridiagVec_apply, hsub, hne0, hne1, hnem]
  rw [← Finset.sum_subset (Finset.subset_univ {k0, k1, km}) (fun k _ hk ↦ hsupp k hk)]
  rw [Finset.sum_insert (by simp [h01, h0m]), Finset.sum_insert (by simp [h1m]),
    Finset.sum_singleton]
  have hkm_neg : j - km = j + k1 := by
    have hmk : km + k1 = 0 := by
      apply Fin.ext
      change (n - 1 + 1) % n = 0
      rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
    have : km = -k1 := eq_neg_of_add_eq_zero_left hmk
    rw [this, sub_neg_eq_add]
  have hk0_sub : j - k0 = j := by rw [hk0_zero, sub_zero]
  have hval0 : circTridiag n a b c k0 k0 = a := by
    simp [circTridiag_def, rowCirculant_apply, circTridiagVec_apply, hk0_zero]
  have hval1 : circTridiag n a b c k0 k1 = b := by
    have hsub : k1 - k0 = k1 := by rw [hk0_zero, sub_zero]
    simp [circTridiag_def, rowCirculant_apply, circTridiagVec_apply, hsub, k1]
  have hvalm : circTridiag n a b c k0 km = c := by
    have hsub : km - k0 = km := by rw [hk0_zero, sub_zero]
    simp [circTridiag_def, rowCirculant_apply, circTridiagVec_apply, hsub, km,
      show n - 1 ≠ 0 by omega, show n - 1 ≠ 1 by omega]
  rw [hval0, hval1, hvalm]
  simp only [rowCirculant_apply, hk0_sub, hkm_neg]
  ring

private lemma searle_single_root_eval {n : ℕ} (hn : 3 ≤ n) {a b c z : ℝ}
    (hquad : c * z ^ 2 + a * z + b = 0) (hz0 : z ≠ 0) (hzp : 1 - z ^ n ≠ 0) (j : Fin n) :
    a * (z ^ (j : ℕ) / (1 - z ^ n)) +
      b * (z ^ ((j - ⟨1, by omega⟩ : Fin n) : ℕ) / (1 - z ^ n)) +
      c * (z ^ ((j + ⟨1, by omega⟩ : Fin n) : ℕ) / (1 - z ^ n)) =
      if j.1 = 0 then -b / z else if j.1 = n - 1 then c else 0 := by
  by_cases hj0 : j.1 = 0
  · have hjm : ((j - ⟨1, by omega⟩ : Fin n) : ℕ) = n - 1 := fin_sub_one_val_eq_zero hn j hj0
    have hjp : ((j + ⟨1, by omega⟩ : Fin n) : ℕ) = 1 := by
      rw [fin_add_one_val_of_ne_last hn j (by omega), hj0]
    rw [hj0, hjm, hjp]
    simp only [↓reduceIte, pow_zero, pow_one]
    have hpow : z ^ (n - 1) * z = z ^ n := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    field_simp [hz0, hzp]
    linear_combination hquad + b * hpow
  · by_cases hjm : j.1 = n - 1
    · have hsub : ((j - ⟨1, by omega⟩ : Fin n) : ℕ) = n - 2 := by
        rw [fin_sub_one_val_of_pos hn j hj0, hjm]; omega
      have hadd : ((j + ⟨1, by omega⟩ : Fin n) : ℕ) = 0 :=
        fin_add_one_val_of_last hn j hjm
      rw [hjm, hsub, hadd]
      simp only [show ¬(n - 1 = 0) by omega, ↓reduceIte, pow_zero]
      have hp1 : z ^ (n - 1) = z ^ (n - 2) * z := by
        rw [← pow_succ]; congr 1; omega
      have hp2 : z ^ n = z ^ (n - 2) * z ^ 2 := by
        rw [← pow_add]; congr 1; omega
      field_simp [hzp]
      linear_combination z ^ (n - 2) * hquad + a * hp1 + c * hp2
    · have hsub : ((j - ⟨1, by omega⟩ : Fin n) : ℕ) = j.1 - 1 :=
        fin_sub_one_val_of_pos hn j hj0
      have hadd : ((j + ⟨1, by omega⟩ : Fin n) : ℕ) = j.1 + 1 :=
        fin_add_one_val_of_ne_last hn j hjm
      rw [hsub, hadd]
      simp only [hj0, hjm, ↓reduceIte]
      have hp1 : z ^ j.1 = z ^ (j.1 - 1) * z := by
        rw [← pow_succ]; congr 1; omega
      have hp2 : z ^ (j.1 + 1) = z ^ (j.1 - 1) * z ^ 2 := by
        rw [← pow_add]; congr 1; omega
      field_simp [hzp]
      linear_combination z ^ (j.1 - 1) * hquad + a * hp1 + c * hp2

/-- **Theorem 2.4** (, Searle 1979 Theorem 1, general `n ≥ 3`):
For `n ≥ 3` and real numbers `a, b, c` with `a² > 4bc`, `b ≠ 0`, `c ≠ 0` (domain condition for
`z₁, z₂ = (-a ± √(a² - 4bc)) / (2c)`), `a + b + c ≠ 0`, and `¬ (Even n ∧ a = b + c)`, the
tridiagonal circulant matrix `circ(a, b, 0, ..., 0, c)` is invertible and its inverse is
`circ(a_0, a_1, ..., a_{n-1})` with `a_j = searleInvEntry n a b c j`. -/
theorem searle_tridiag_circulant_inv_ge_three {n : ℕ} (hn : 3 ≤ n) {a b c : ℝ}
    (hdisc : 4 * b * c < a ^ 2) (hb : b ≠ 0) (hc : c ≠ 0)
    (hsum : a + b + c ≠ 0) (heven : ¬ (Even n ∧ a = b + c)) :
    IsUnit (circTridiag n a b c) ∧
      (circTridiag n a b c)⁻¹ = rowCirculant (searleInvEntry n a b c) := by
  have : NeZero n := ⟨by omega⟩
  set z1 := searleZ1 a b c
  set z2 := searleZ2 a b c
  have hq1 : c * z1 ^ 2 + a * z1 + b = 0 := searleZ1_quad hdisc hc
  have hq2 : c * z2 ^ 2 + a * z2 + b = 0 := searleZ2_quad hdisc hc
  have hprod : z1 * z2 = b / c := searleZ1_mul_searleZ2 hdisc hc
  have hprod_ne : z1 * z2 ≠ 0 := by rw [hprod]; exact div_ne_zero hb hc
  have hz1_ne : z1 ≠ 0 := left_ne_zero_of_mul hprod_ne
  have hz2_ne : z2 ≠ 0 := right_ne_zero_of_mul hprod_ne
  have hdiff : z1 - z2 ≠ 0 := searleZ1_sub_searleZ2_ne_zero hdisc hc
  have hp1 : 1 - z1 ^ n ≠ 0 := one_sub_pow_ne_zero_of_quad (by omega) hq1 hsum heven
  have hp2 : 1 - z2 ^ n ≠ 0 := one_sub_pow_ne_zero_of_quad (by omega) hq2 hsum heven
  have hmul : circTridiag n a b c * rowCirculant (searleInvEntry n a b c) = 1 := by
    have hcirc : IsRowCirculant (circTridiag n a b c * rowCirculant (searleInvEntry n a b c)) :=
      (isRowCirculant_circTridiag n a b c).mul (isRowCirculant_rowCirculant _)
    have hone : IsRowCirculant (1 : Matrix (Fin n) (Fin n) ℝ) :=
      ⟨Pi.single 0 1, rowCirculant_single_one.symm⟩
    apply eq_of_isRowCirculant_of_row_zero_eq hcirc hone
    ext j
    have h0 : (0 : Fin n) = ⟨0, by omega⟩ := rfl
    rw [h0, circTridiag_mul_rowCirculant_row_zero hn a b c (searleInvEntry n a b c) j]
    simp only [searleInvEntry_def]
    set coeff := (z1 * z2) / (b * (z1 - z2))
    have hlin :
        a * (coeff * (z1 ^ (j : ℕ) / (1 - z1 ^ n) - z2 ^ (j : ℕ) / (1 - z2 ^ n))) +
          b * (coeff * (z1 ^ ((j - ⟨1, by omega⟩ : Fin n) : ℕ) / (1 - z1 ^ n) -
            z2 ^ ((j - ⟨1, by omega⟩ : Fin n) : ℕ) / (1 - z2 ^ n))) +
          c * (coeff * (z1 ^ ((j + ⟨1, by omega⟩ : Fin n) : ℕ) / (1 - z1 ^ n) -
            z2 ^ ((j + ⟨1, by omega⟩ : Fin n) : ℕ) / (1 - z2 ^ n))) =
        coeff * ((a * (z1 ^ (j : ℕ) / (1 - z1 ^ n)) +
          b * (z1 ^ ((j - ⟨1, by omega⟩ : Fin n) : ℕ) / (1 - z1 ^ n)) +
          c * (z1 ^ ((j + ⟨1, by omega⟩ : Fin n) : ℕ) / (1 - z1 ^ n))) -
          (a * (z2 ^ (j : ℕ) / (1 - z2 ^ n)) +
          b * (z2 ^ ((j - ⟨1, by omega⟩ : Fin n) : ℕ) / (1 - z2 ^ n)) +
          c * (z2 ^ ((j + ⟨1, by omega⟩ : Fin n) : ℕ) / (1 - z2 ^ n)))) := by
      ring
    rw [hlin, searle_single_root_eval hn hq1 hz1_ne hp1 j,
      searle_single_root_eval hn hq2 hz2_ne hp2 j]
    by_cases hj0 : j.1 = 0
    · have hj : j = ⟨0, by omega⟩ := Fin.ext hj0
      simp only [hj0, ↓reduceIte]
      rw [hj, Matrix.one_apply_eq]
      dsimp only [coeff]
      field_simp [hb, hdiff, hz1_ne, hz2_ne]
      ring
    · have hjne : (⟨0, by omega⟩ : Fin n) ≠ j := fun h ↦ hj0 (congrArg Fin.val h).symm
      simp only [hj0, ↓reduceIte]
      rw [Matrix.one_apply_ne hjne]
      by_cases hjm : j.1 = n - 1
      · simp [hjm]
      · simp [hjm]
  have hmul' : rowCirculant (searleInvEntry n a b c) * circTridiag n a b c = 1 := by
    rw [prop_1_1_a (isRowCirculant_rowCirculant _) (isRowCirculant_circTridiag n a b c), hmul]
  have hu : IsUnit (circTridiag n a b c) :=
    ⟨⟨circTridiag n a b c, rowCirculant (searleInvEntry n a b c), hmul, hmul'⟩, rfl⟩
  refine ⟨hu, ?_⟩
  exact Matrix.inv_eq_right_inv hmul

/-- **Theorem 2.4** (, Searle 1979 Theorem 1): stated verbatim for `n > 3`. -/
theorem theorem_2_4 {n : ℕ} (hn : 3 < n) {a b c : ℝ}
    (hdisc : 4 * b * c < a ^ 2) (hb : b ≠ 0) (hc : c ≠ 0)
    (hsum : a + b + c ≠ 0) (heven : ¬ (Even n ∧ a = b + c)) :
    (circTridiag n a b c)⁻¹ = rowCirculant (searleInvEntry n a b c) :=
  (searle_tridiag_circulant_inv_ge_three (by omega) hdisc hb hc hsum heven).2

/-! ### Corollaries 2.5 and 3.3: Explicit inverses of `circ(3, ±1, 0, ..., 0, ±1)` -/

/-- Explicit entry `a_j` of `[circ(3, 1, 0, ..., 0, 1)]⁻¹` from Corollary 2.5. -/
noncomputable def signlessBInvEntry (n : ℕ) (j : Fin n) : ℝ :=
  (2 : ℝ) ^ (n - (j : ℕ)) / Real.sqrt 5 *
    ((-3 + Real.sqrt 5) ^ (j : ℕ) / ((2 : ℝ) ^ n - (-3 + Real.sqrt 5) ^ n) -
      (-3 - Real.sqrt 5) ^ (j : ℕ) / ((2 : ℝ) ^ n - (-3 - Real.sqrt 5) ^ n))

/-- Definitional unfolding of `signlessBInvEntry`. -/
theorem signlessBInvEntry_def (n : ℕ) (j : Fin n) :
    signlessBInvEntry n j =
      (2 : ℝ) ^ (n - (j : ℕ)) / Real.sqrt 5 *
        ((-3 + Real.sqrt 5) ^ (j : ℕ) / ((2 : ℝ) ^ n - (-3 + Real.sqrt 5) ^ n) -
          (-3 - Real.sqrt 5) ^ (j : ℕ) / ((2 : ℝ) ^ n - (-3 - Real.sqrt 5) ^ n)) := by
  unfold signlessBInvEntry; rfl

/-- Helper identity for rewriting `z^j / (1 - z^n)` when `z = u / 2`. -/
private lemma div_two_pow_ratio {n k : ℕ} (hk : k ≤ n) (u : ℝ)
    (hden : (2 : ℝ) ^ n - u ^ n ≠ 0) :
    (u / 2) ^ k / (1 - (u / 2) ^ n) = (2 : ℝ) ^ (n - k) * (u ^ k / ((2 : ℝ) ^ n - u ^ n)) := by
  have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
  have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
  have h2nk : (2 : ℝ) ^ k * (2 : ℝ) ^ (n - k) = (2 : ℝ) ^ n := by
    rw [← pow_add, Nat.add_sub_of_le hk]
  have h1 : 1 - (u / 2) ^ n = ((2 : ℝ) ^ n - u ^ n) / (2 : ℝ) ^ n := by
    rw [div_pow]; field_simp [h2n]
  rw [div_pow, h1]
  have hden' : ((2 : ℝ) ^ n - u ^ n) / (2 : ℝ) ^ n ≠ 0 := div_ne_zero hden h2n
  field_simp [h2k, h2n, hden, hden']
  rw [mul_assoc, h2nk]

/-- Denominator `2^n - (-3 + √5)^n ≠ 0` for `n ≥ 1`. -/
theorem two_pow_sub_neg_three_add_sqrt_five_pow_ne_zero {n : ℕ} (hn : 1 ≤ n) :
    (2 : ℝ) ^ n - (-3 + Real.sqrt 5) ^ n ≠ 0 := by
  have hs5 : Real.sqrt 5 < 3 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hs5_pos : 2 < Real.sqrt 5 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have habs : |-3 + Real.sqrt 5| < 2 := by
    rw [abs_lt]; constructor <;> linarith
  have hlt : |(-3 + Real.sqrt 5) ^ n| < (2 : ℝ) ^ n := by
    rw [abs_pow]
    exact pow_lt_pow_left₀ habs (abs_nonneg _) (by omega)
  intro h0
  have heq : (-3 + Real.sqrt 5) ^ n = (2 : ℝ) ^ n := by linarith
  have hpos : 0 < (2 : ℝ) ^ n := by positivity
  rw [heq, abs_of_pos hpos] at hlt
  exact lt_irrefl _ hlt

/-- Denominator `2^n - (-3 - √5)^n ≠ 0` for `n ≥ 1`. -/
theorem two_pow_sub_neg_three_sub_sqrt_five_pow_ne_zero {n : ℕ} (hn : 1 ≤ n) :
    (2 : ℝ) ^ n - (-3 - Real.sqrt 5) ^ n ≠ 0 := by
  have hs5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have habs : 2 < |-3 - Real.sqrt 5| := by
    rw [abs_of_neg (by linarith)]; linarith
  have hgt : (2 : ℝ) ^ n < |(-3 - Real.sqrt 5) ^ n| := by
    rw [abs_pow]
    exact pow_lt_pow_left₀ habs (by norm_num) (by omega)
  intro h0
  have heq : (-3 - Real.sqrt 5) ^ n = (2 : ℝ) ^ n := by linarith
  have hpos : 0 < (2 : ℝ) ^ n := by positivity
  rw [heq, abs_of_pos hpos] at hgt
  exact lt_irrefl _ hgt

/-- **Corollary 2.5** (general `n ≥ 3`): Explicit inverse of `circ(3, 1, 0, ..., 0, 1)`. -/
theorem inv_circTridiag_three_one_one_ge_three {n : ℕ} (hn : 3 ≤ n) :
    (circTridiag n (3 : ℝ) 1 1)⁻¹ = rowCirculant (signlessBInvEntry n) := by
  have hS := (searle_tridiag_circulant_inv_ge_three hn (a := (3 : ℝ)) (b := 1) (c := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2
  rw [hS]
  congr 1
  ext j
  rw [searleInvEntry_def, signlessBInvEntry_def]
  have hz1 : searleZ1 3 1 1 = (-3 + Real.sqrt 5) / 2 := by
    rw [searleZ1_def]; norm_num
  have hz2 : searleZ2 3 1 1 = (-3 - Real.sqrt 5) / 2 := by
    rw [searleZ2_def]; norm_num
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs5_ne : Real.sqrt 5 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hcoeff : (searleZ1 3 1 1 * searleZ2 3 1 1) /
      (1 * (searleZ1 3 1 1 - searleZ2 3 1 1)) = 1 / Real.sqrt 5 := by
    rw [hz1, hz2]
    have hnum : (-3 + Real.sqrt 5) / 2 * ((-3 - Real.sqrt 5) / 2) = 1 := by
      linear_combination -hsq5 / 4
    have hden : (-3 + Real.sqrt 5) / 2 - (-3 - Real.sqrt 5) / 2 = Real.sqrt 5 := by ring
    rw [hnum, hden, one_mul]
  rw [hcoeff, hz1, hz2,
    div_two_pow_ratio (le_of_lt j.2) (-3 + Real.sqrt 5)
      (two_pow_sub_neg_three_add_sqrt_five_pow_ne_zero (by omega)),
    div_two_pow_ratio (le_of_lt j.2) (-3 - Real.sqrt 5)
      (two_pow_sub_neg_three_sub_sqrt_five_pow_ne_zero (by omega))]
  ring

/-- **Corollary 2.5**: The inverse of `circ(3, 1, 0, ..., 0, 1)` of order `n > 3`. -/
theorem corollary_2_5 {n : ℕ} (hn : 3 < n) :
    (circTridiag n (3 : ℝ) 1 1)⁻¹ = rowCirculant (signlessBInvEntry n) :=
  inv_circTridiag_three_one_one_ge_three (by omega)

/-- Explicit entry `a_j` of `[circ(3, -1, 0, ..., 0, -1)]⁻¹` from Corollary 3.3. -/
noncomputable def laplacianBInvEntry (n : ℕ) (j : Fin n) : ℝ :=
  (2 : ℝ) ^ (n - (j : ℕ)) / Real.sqrt 5 *
    ((3 - Real.sqrt 5) ^ (j : ℕ) / ((2 : ℝ) ^ n - (3 - Real.sqrt 5) ^ n) -
      (3 + Real.sqrt 5) ^ (j : ℕ) / ((2 : ℝ) ^ n - (3 + Real.sqrt 5) ^ n))

/-- Definitional unfolding of `laplacianBInvEntry`. -/
theorem laplacianBInvEntry_def (n : ℕ) (j : Fin n) :
    laplacianBInvEntry n j =
      (2 : ℝ) ^ (n - (j : ℕ)) / Real.sqrt 5 *
        ((3 - Real.sqrt 5) ^ (j : ℕ) / ((2 : ℝ) ^ n - (3 - Real.sqrt 5) ^ n) -
          (3 + Real.sqrt 5) ^ (j : ℕ) / ((2 : ℝ) ^ n - (3 + Real.sqrt 5) ^ n)) := by
  unfold laplacianBInvEntry; rfl

/-- Denominator `2^n - (3 - √5)^n ≠ 0` for `n ≥ 1`. -/
theorem two_pow_sub_three_sub_sqrt_five_pow_ne_zero {n : ℕ} (hn : 1 ≤ n) :
    (2 : ℝ) ^ n - (3 - Real.sqrt 5) ^ n ≠ 0 := by
  have hs5 : Real.sqrt 5 < 3 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hs5_pos : 2 < Real.sqrt 5 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hlt : (3 - Real.sqrt 5) ^ n < (2 : ℝ) ^ n :=
    pow_lt_pow_left₀ (by linarith) (by linarith) (by omega)
  linarith

/-- Denominator `2^n - (3 + √5)^n ≠ 0` for `n ≥ 1`. -/
theorem two_pow_sub_three_add_sqrt_five_pow_ne_zero {n : ℕ} (hn : 1 ≤ n) :
    (2 : ℝ) ^ n - (3 + Real.sqrt 5) ^ n ≠ 0 := by
  have hs5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hgt : (2 : ℝ) ^ n < (3 + Real.sqrt 5) ^ n :=
    pow_lt_pow_left₀ (by linarith) (by norm_num) (by omega)
  linarith

/-- **Corollary 3.3** (general `n ≥ 3`): Explicit inverse of `circ(3, -1, 0, ..., 0, -1)`. -/
theorem inv_circTridiag_three_neg_one_ge_three {n : ℕ} (hn : 3 ≤ n) :
    (circTridiag n (3 : ℝ) (-1) (-1))⁻¹ = rowCirculant (laplacianBInvEntry n) := by
  have hS := (searle_tridiag_circulant_inv_ge_three hn (a := (3 : ℝ)) (b := -1) (c := -1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2
  rw [hS]
  congr 1
  ext j
  rw [searleInvEntry_def, laplacianBInvEntry_def]
  have hz1 : searleZ1 3 (-1) (-1) = (3 - Real.sqrt 5) / 2 := by
    rw [searleZ1_def]; norm_num; ring
  have hz2 : searleZ2 3 (-1) (-1) = (3 + Real.sqrt 5) / 2 := by
    rw [searleZ2_def]; norm_num; ring
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hcoeff : (searleZ1 3 (-1) (-1) * searleZ2 3 (-1) (-1)) /
      ((-1) * (searleZ1 3 (-1) (-1) - searleZ2 3 (-1) (-1))) = 1 / Real.sqrt 5 := by
    rw [hz1, hz2]
    have hnum : (3 - Real.sqrt 5) / 2 * ((3 + Real.sqrt 5) / 2) = 1 := by
      linear_combination -hsq5 / 4
    have hden : (-1 : ℝ) * ((3 - Real.sqrt 5) / 2 - (3 + Real.sqrt 5) / 2) = Real.sqrt 5 := by
      ring
    rw [hnum, hden]
  rw [hcoeff, hz1, hz2,
    div_two_pow_ratio (le_of_lt j.2) (3 - Real.sqrt 5)
      (two_pow_sub_three_sub_sqrt_five_pow_ne_zero (by omega)),
    div_two_pow_ratio (le_of_lt j.2) (3 + Real.sqrt 5)
      (two_pow_sub_three_add_sqrt_five_pow_ne_zero (by omega))]
  ring

/-- **Corollary 3.3**: The inverse of `circ(3, -1, 0, ..., 0, -1)` of order `n > 3`. -/
theorem corollary_3_3 {n : ℕ} (hn : 3 < n) :
    (circTridiag n (3 : ℝ) (-1) (-1))⁻¹ = rowCirculant (laplacianBInvEntry n) :=
  inv_circTridiag_three_neg_one_ge_three (by omega)

end Papers.arxiv_2201_02579
