/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuejun Guo, Xin Li, Zhengyu Tao, Tao Wei,
   "The eigenvectors-eigenvalues identity and Sun's conjectures on determinants and permanents",
   arXiv:2206.02592 (v1), https://arxiv.org/abs/2206.02592. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Combinatorics.Derangements.Basic
public import Mathlib.Combinatorics.Derangements.Finite
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Permanent
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Shared Definitions and Bridge Identities for Sun's Determinant and Permanent Identities

This module defines the finite derangement finsets (`derangementsFinset`), root-of-unity
Cauchy-type matrices (`offDiagRootMat`), and the shifted matrix (`cotangentShiftMat`) used in
Section 3 of `arXiv:2206.02592v1`, together with determinant/permanent bridge identities and
denominator non-vanishing guards.

## Main declarations

- `Papers.arxiv_2206_02592.derangementsFinset`, `derangementsFinset_def`,
  `mem_derangementsFinset_iff`, `mem_derangementsFinset_iff_mem_derangements`,
  `derangementsFinset_eq_toFinset_derangements`: canonical `Finset` of derangements of `Fin n`.
- `Papers.arxiv_2206_02592.offDiagRootMat`, `offDiagRootMat_def`,
  `offDiagRootMat_apply_self`, `offDiagRootMat_apply_ne`: the `m × m` complex matrix with
  off-diagonal entries `(1 - ζ ^ (j - k))⁻¹` and zero diagonal.
- `Papers.arxiv_2206_02592.cotangentShiftMat`, `cotangentShiftMat_def`,
  `cotangentShiftMat_apply_self`, `cotangentShiftMat_apply_ne`: the matrix
  `(1 - δ_ij)(1 - (1 - x^(i - j))⁻¹)`.
- `Papers.arxiv_2206_02592.permanent_offDiagRootMat_eq_sum`,
  `Papers.arxiv_2206_02592.det_offDiagRootMat_eq_sum`: bridges to `Matrix.permanent` and
  `Matrix.det`.
- `Papers.arxiv_2206_02592.one_sub_zpow_ne_zero_of_isPrimitiveRoot`: non-vanishing of
  `1 - ζ ^ (j - k)` for distinct indices `j ≠ k` in `Fin m` (`m ≤ n`).

## Source correspondence

- `main.tex` (`arXiv:2206.02592v1`):
  - Conjecture 1.1 (, lines 147-164): `derangementsFinset`, `offDiagRootMat`
  - Theorem (, lines 266-272): `cotangentShiftMat`

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2206_02592

open scoped BigOperators

/-- The canonical `Finset` of all derangements in `Equiv.Perm (Fin n)`. -/
abbrev derangementsFinset (n : ℕ) : Finset (Equiv.Perm (Fin n)) :=
  (derangements (Fin n)).toFinset

/-- Definitional unfolding of `derangementsFinset`. -/
theorem derangementsFinset_def (n : ℕ) :
    derangementsFinset n = (derangements (Fin n)).toFinset :=
  rfl

/-- Membership characterization for `derangementsFinset`. -/
theorem mem_derangementsFinset_iff {n : ℕ} {τ : Equiv.Perm (Fin n)} :
    τ ∈ derangementsFinset n ↔ ∀ j : Fin n, τ j ≠ j := by
  simp [derangementsFinset, mem_derangements_iff_fixedPoints_eq_empty, Set.ext_iff,
    Function.IsFixedPt]

/-- Equivalence between `derangementsFinset n` membership and Mathlib's `derangements (Fin n)`. -/
theorem mem_derangementsFinset_iff_mem_derangements {n : ℕ} {τ : Equiv.Perm (Fin n)} :
    τ ∈ derangementsFinset n ↔ τ ∈ derangements (Fin n) := by
  rw [derangementsFinset, Set.mem_toFinset]

/-- `derangementsFinset n` coincides with `(derangements (Fin n)).toFinset`. -/
theorem derangementsFinset_eq_toFinset_derangements (n : ℕ) :
    derangementsFinset n = (derangements (Fin n)).toFinset :=
  rfl

/-- The `m × m` complex matrix with zero diagonal and `(j, k)` entry `(1 - ζ ^ (j - k))⁻¹` for
`j ≠ k`. -/
noncomputable def offDiagRootMat (ζ : ℂ) (m : ℕ) : Matrix (Fin m) (Fin m) ℂ :=
  Matrix.of fun (j k : Fin m) ↦ if j = k then 0 else (1 - ζ ^ ((j : ℤ) - (k : ℤ)))⁻¹

/-- Definitional unfolding of `offDiagRootMat`. -/
theorem offDiagRootMat_def (ζ : ℂ) (m : ℕ) :
    offDiagRootMat ζ m =
      Matrix.of fun (j k : Fin m) ↦ if j = k then 0 else (1 - ζ ^ ((j : ℤ) - (k : ℤ)))⁻¹ := by
  rfl

/-- Diagonal entries of `offDiagRootMat ζ m` vanish. -/
@[simp]
theorem offDiagRootMat_apply_self (ζ : ℂ) {m : ℕ} (j : Fin m) :
    offDiagRootMat ζ m j j = 0 := by
  simp [offDiagRootMat_def]

/-- Off-diagonal entries of `offDiagRootMat ζ m` equal `(1 - ζ ^ (j - k))⁻¹`. -/
@[simp]
theorem offDiagRootMat_apply_ne (ζ : ℂ) {m : ℕ} {j k : Fin m} (hjk : j ≠ k) :
    offDiagRootMat ζ m j k = (1 - ζ ^ ((j : ℤ) - (k : ℤ)))⁻¹ := by
  simp [offDiagRootMat_def, hjk]

/-- The `n × n` matrix `(1 - δ_ij)(1 - (1 - x^(i - j))⁻¹)` appearing in Section 3. -/
noncomputable def cotangentShiftMat (x : ℂ) (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun (i j : Fin n) ↦ if i = j then 0 else 1 - 1 / (1 - x ^ ((i : ℤ) - (j : ℤ)))

/-- Definitional unfolding of `cotangentShiftMat`. -/
theorem cotangentShiftMat_def (x : ℂ) (n : ℕ) :
    cotangentShiftMat x n =
      Matrix.of fun (i j : Fin n) ↦
        if i = j then 0 else 1 - 1 / (1 - x ^ ((i : ℤ) - (j : ℤ))) := by
  rfl

/-- Diagonal entries of `cotangentShiftMat x n` vanish. -/
@[simp]
theorem cotangentShiftMat_apply_self (x : ℂ) {n : ℕ} (i : Fin n) :
    cotangentShiftMat x n i i = 0 := by
  simp [cotangentShiftMat_def]

/-- Off-diagonal entries of `cotangentShiftMat x n` equal `1 - 1 / (1 - x ^ (i - j))`. -/
@[simp]
theorem cotangentShiftMat_apply_ne (x : ℂ) {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    cotangentShiftMat x n i j = 1 - 1 / (1 - x ^ ((i : ℤ) - (j : ℤ))) := by
  simp [cotangentShiftMat_def, hij]

/-- The permanent of `offDiagRootMat ζ m` equals the derangement sum
`∑ τ ∈ D(m), ∏ j, 1 / (1 - ζ ^ (j - τ(j)))`. -/
theorem permanent_offDiagRootMat_eq_sum (ζ : ℂ) (m : ℕ) :
    (offDiagRootMat ζ m).permanent =
      ∑ τ ∈ derangementsFinset m, ∏ j : Fin m, 1 / (1 - ζ ^ ((j : ℤ) - (τ j : ℤ))) := by
  rw [Matrix.permanent]
  have hinv :
      ∑ τ : Equiv.Perm (Fin m), ∏ j : Fin m, offDiagRootMat ζ m (τ j) j =
        ∑ τ : Equiv.Perm (Fin m), ∏ j : Fin m, offDiagRootMat ζ m j (τ j) := by
    refine Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin m))) _ _ fun τ ↦ ?_
    refine Fintype.prod_equiv τ _ _ fun j ↦ ?_
    simp
  rw [hinv]
  have hsum :
      ∑ τ : Equiv.Perm (Fin m), ∏ j : Fin m, offDiagRootMat ζ m j (τ j) =
        ∑ τ ∈ derangementsFinset m, ∏ j : Fin m, offDiagRootMat ζ m j (τ j) := by
    refine (Finset.sum_subset (Finset.subset_univ (derangementsFinset m)) ?_).symm
    intro τ _ hτ
    rw [mem_derangementsFinset_iff, not_forall] at hτ
    obtain ⟨j₀, hj₀⟩ := hτ
    rw [not_ne_iff] at hj₀
    refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
    rw [hj₀, offDiagRootMat_apply_self]
  rw [hsum]
  refine Finset.sum_congr rfl fun τ hτ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
  have hne : j ≠ τ j := ((mem_derangementsFinset_iff.mp hτ) j).symm
  rw [offDiagRootMat_apply_ne _ hne, one_div]

/-- The determinant of `offDiagRootMat ζ m` equals the signed derangement sum
`∑ τ ∈ D(m), sign(τ) * ∏ j, 1 / (1 - ζ ^ (j - τ(j)))`. -/
theorem det_offDiagRootMat_eq_sum (ζ : ℂ) (m : ℕ) :
    (offDiagRootMat ζ m).det =
      ∑ τ ∈ derangementsFinset m,
        (Equiv.Perm.sign τ : ℂ) * ∏ j : Fin m, 1 / (1 - ζ ^ ((j : ℤ) - (τ j : ℤ))) := by
  rw [Matrix.det_apply']
  have hinv :
      ∑ τ : Equiv.Perm (Fin m), (Equiv.Perm.sign τ : ℂ) *
          ∏ j : Fin m, offDiagRootMat ζ m (τ j) j =
        ∑ τ : Equiv.Perm (Fin m), (Equiv.Perm.sign τ : ℂ) *
          ∏ j : Fin m, offDiagRootMat ζ m j (τ j) := by
    refine Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin m))) _ _ fun τ ↦ ?_
    simp only [Equiv.inv_apply, Equiv.Perm.sign_inv]
    congr 1
    refine Fintype.prod_equiv τ _ _ fun j ↦ ?_
    simp
  rw [hinv]
  have hsum :
      ∑ τ : Equiv.Perm (Fin m), (Equiv.Perm.sign τ : ℂ) *
          ∏ j : Fin m, offDiagRootMat ζ m j (τ j) =
        ∑ τ ∈ derangementsFinset m,
          (Equiv.Perm.sign τ : ℂ) * ∏ j : Fin m, offDiagRootMat ζ m j (τ j) := by
    refine (Finset.sum_subset (Finset.subset_univ (derangementsFinset m)) ?_).symm
    intro τ _ hτ
    rw [mem_derangementsFinset_iff, not_forall] at hτ
    obtain ⟨j₀, hj₀⟩ := hτ
    rw [not_ne_iff] at hj₀
    have hprod : ∏ j : Fin m, offDiagRootMat ζ m j (τ j) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j₀) (by rw [hj₀, offDiagRootMat_apply_self])
    rw [hprod, mul_zero]
  rw [hsum]
  refine Finset.sum_congr rfl fun τ hτ ↦ ?_
  congr 1
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hne : j ≠ τ j := ((mem_derangementsFinset_iff.mp hτ) j).symm
  rw [offDiagRootMat_apply_ne _ hne, one_div]

/-- For any primitive `n`-th root of unity `ζ` (`1 < n`) and distinct indices `j ≠ k` in `Fin m`
with `m ≤ n`, the denominator `1 - ζ ^ ((j : ℤ) - (k : ℤ))` is nonzero. -/
theorem one_sub_zpow_ne_zero_of_isPrimitiveRoot {n m : ℕ} (hn : 1 < n) (hm : m ≤ n) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ n) {j k : Fin m} (hjk : j ≠ k) :
    1 - ζ ^ ((j : ℤ) - (k : ℤ)) ≠ 0 := by
  intro h0
  have hpow : ζ ^ ((j : ℤ) - (k : ℤ)) = 1 := (sub_eq_zero.mp h0).symm
  obtain ⟨q, hq⟩ := (hζ.zpow_eq_one_iff_dvd ((j : ℤ) - (k : ℤ))).mp hpow
  have hq0 : q ≠ 0 := by
    rintro rfl
    simp only [mul_zero] at hq
    exact hjk (Fin.ext (by omega))
  have hle : (n : ℤ) ≤ |(j : ℤ) - (k : ℤ)| := by
    rw [hq, abs_mul, abs_of_pos (by omega : (0 : ℤ) < n)]
    exact le_mul_of_one_le_right (by omega) (Int.one_le_abs hq0)
  have hj := j.isLt
  have hk := k.isLt
  have hlt : |(j : ℤ) - (k : ℤ)| < n := abs_lt.mpr ⟨by omega, by omega⟩
  exact absurd hlt (not_lt.mpr hle)

end Papers.arxiv_2206_02592
