module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. A. Bovdi, V. P. Shchedryk, "Generating
   solutions of a linear equation and structure of elements of the Zelisko group II",
   arXiv:2201.02817, https://arxiv.org/abs/2201.02817. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Order.Interval.Finset.Nat

/-!
# Determinant Symmetry for Telescoping Subdiagonal and Superdiagonal Weights

This module formalizes the combinatorial determinant-term symmetry lemmas (Lemmas 3 and 4) from
Bovdi and Shchedryk (`arXiv:2201.02817v1`, Section 2, lines 320–424) over an arbitrary
commutative ring $R$, using zero division and no nonzero assumptions on the subdiagonal entries.

## Main declarations

- `telescopingWeight`: the product $\prod_{r \in [j, i)} a_r$ for $j < i$ and $1$ for $i \le j$.
- `prod_telescopingWeight_eq_prod_telescopingWeight_inv`: permutation invariance of the weight
  product, proving $\prod_i w(i, \sigma(i)) = \prod_i w(\sigma(i), i)$ over any commutative ring
  via a double-product cardinality argument.
- `detTerm`, `sum_detTerm_eq_det`, `detTerm_transpose`: individual signed Leibniz terms of a
  matrix determinant.
- `subdiagMatrix`, `lemma3_detTerm_eq_inv`, `lemma3_detTerm_eq_transpose`: Lemma 3 of the paper,
  showing $\gamma_\sigma = \gamma_{\sigma^{-1}} = \delta_\sigma$ for the telescoping lower
  matrix.
- `leftWeightedMatrix`, `rightWeightedMatrix`, `lemma4_detTerm_eq`, `lemma4_det_eq`: Lemma 4 of
  the paper, proving term-by-term equality and determinant equality for matrices weighted by
  telescoping products below vs. above the diagonal.
- `erratum_lemma4_proof_entry_mismatch`: formal verification of the typographical mismatch in
  the paper's display of Lemma 4, where the $(2,1)$ entries are printed with $h_{11}$ instead
  of $h_{21}$.

All theorems are proved under standard Lean axioms.
-/

namespace Papers.arxiv_2201_02817

open scoped Matrix

public section

section TelescopingWeight

variable {R : Type*} [CommRing R]

/-- Telescoping subdiagonal weight: the product `∏ r ∈ Finset.Ico j i, a r` when `j < i`,
and `1` when `i ≤ j`. In 1-based paper notation with `i', j'`, `a r` corresponds to the
first-subdiagonal entry `a_{r+2, r+1}`. -/
def telescopingWeight (a : ℕ → R) (i j : ℕ) : R :=
  if j < i then ∏ r ∈ Finset.Ico j i, a r else 1

/-- Unfolding identity for `telescopingWeight`. -/
theorem telescopingWeight_def (a : ℕ → R) (i j : ℕ) :
    telescopingWeight a i j = if j < i then ∏ r ∈ Finset.Ico j i, a r else 1 := by
  rfl

/-- Unconditional interval-product form of `telescopingWeight`. -/
theorem telescopingWeight_eq_prod_Ico (a : ℕ → R) (i j : ℕ) :
    telescopingWeight a i j = ∏ r ∈ Finset.Ico j i, a r := by
  rw [telescopingWeight_def]
  split_ifs with h
  · rfl
  · rw [Finset.Ico_eq_empty h, Finset.prod_empty]

/-- Diagonal entries of `telescopingWeight` equal `1`. -/
@[simp, grind =]
theorem telescopingWeight_self (a : ℕ → R) (i : ℕ) : telescopingWeight a i i = 1 := by
  rw [telescopingWeight_def, ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl i)]

/-- Entries on or above the diagonal of `telescopingWeight` equal `1`. -/
@[simp]
theorem telescopingWeight_of_le (a : ℕ → R) {i j : ℕ} (h : i ≤ j) :
    telescopingWeight a i j = 1 := by
  rw [telescopingWeight_def, ite_eq_right_iff.mpr fun hlt ↦ absurd hlt (not_lt.mpr h)]

/-- First-subdiagonal entry of `telescopingWeight`. -/
@[simp]
theorem telescopingWeight_succ_self (a : ℕ → R) (i : ℕ) :
    telescopingWeight a (i + 1) i = a i := by
  rw [telescopingWeight_eq_prod_Ico, Nat.Ico_succ_singleton, Finset.prod_singleton]

/-- Extending a telescoping weight downward by one row multiplies on the right by `a i`. -/
theorem telescopingWeight_succ_left (a : ℕ → R) {i j : ℕ} (h : j ≤ i) :
    telescopingWeight a (i + 1) j = telescopingWeight a i j * a i := by
  rw [telescopingWeight_eq_prod_Ico, telescopingWeight_eq_prod_Ico,
    Finset.prod_Ico_succ_top h]

/-- Extending a telescoping weight leftward by one column multiplies on the left by `a j`. -/
theorem telescopingWeight_succ_right (a : ℕ → R) {i j : ℕ} (h : j < i) :
    telescopingWeight a i j = a j * telescopingWeight a i (j + 1) := by
  rw [telescopingWeight_eq_prod_Ico, telescopingWeight_eq_prod_Ico,
    Finset.prod_eq_prod_Ico_succ_bot h]

/-- Multiplicative cocycle property along an ordered triple `j ≤ k ≤ i`. -/
theorem telescopingWeight_mul_telescopingWeight (a : ℕ → R) {i j k : ℕ}
    (hji : j ≤ k) (hki : k ≤ i) :
    telescopingWeight a i k * telescopingWeight a k j = telescopingWeight a i j := by
  rw [telescopingWeight_eq_prod_Ico, telescopingWeight_eq_prod_Ico,
    telescopingWeight_eq_prod_Ico, mul_comm, Finset.prod_Ico_consecutive a hji hki]

/-- Representation of `telescopingWeight a i.1 j.1` for `i, j : Fin n` as a product over
`Finset.range n`. -/
theorem telescopingWeight_eq_prod_range (a : ℕ → R) {n : ℕ} (i j : Fin n) :
    telescopingWeight a i.1 j.1 =
      ∏ r ∈ Finset.range n, if j.1 ≤ r ∧ r < i.1 then a r else 1 := by
  rw [telescopingWeight_eq_prod_Ico, ← Finset.prod_filter]
  congr 1
  ext r
  simp only [Finset.mem_Ico, Finset.mem_filter, Finset.mem_range]
  exact ⟨fun ⟨hj, hi⟩ ↦ ⟨lt_trans hi i.2, hj, hi⟩, fun ⟨_, hj, hi⟩ ↦ ⟨hj, hi⟩⟩

private theorem card_perm_le_lt_eq {n : ℕ} (σ : Equiv.Perm (Fin n)) (r : ℕ) :
    (Finset.univ.filter (fun i : Fin n ↦ (σ i).1 ≤ r ∧ r < i.1)).card =
      (Finset.univ.filter (fun i : Fin n ↦ i.1 ≤ r ∧ r < (σ i).1)).card := by
  let A : Finset (Fin n) := Finset.univ.filter (fun i ↦ (σ i).1 ≤ r)
  let B : Finset (Fin n) := Finset.univ.filter (fun i ↦ i.1 ≤ r)
  have hAB : A.card = B.card := by
    refine Finset.card_bij (fun i _ ↦ σ i) ?_ ?_ ?_
    · intro i hi
      simpa [A, B] using hi
    · intro i₁ _ i₂ _ h
      exact σ.injective h
    · intro j hj
      refine ⟨σ⁻¹ j, ?_, by simp⟩
      simpa [A, B] using hj
  have hA := Finset.card_filter_add_card_filter_not (s := A) (fun i ↦ i.1 ≤ r)
  have hB := Finset.card_filter_add_card_filter_not (s := B) (fun i ↦ (σ i).1 ≤ r)
  have hdiag : (A.filter (fun i ↦ i.1 ≤ r)).card =
      (B.filter (fun i ↦ (σ i).1 ≤ r)).card := by
    congr 1
    ext i
    simp [A, B, and_comm]
  have hA_compl : A.filter (fun i ↦ ¬ i.1 ≤ r) =
      Finset.univ.filter (fun i : Fin n ↦ (σ i).1 ≤ r ∧ r < i.1) := by
    ext i
    simp [A, not_le]
  have hB_compl : B.filter (fun i ↦ ¬ (σ i).1 ≤ r) =
      Finset.univ.filter (fun i : Fin n ↦ i.1 ≤ r ∧ r < (σ i).1) := by
    ext i
    simp [B, not_le]
  rw [hA_compl] at hA
  rw [hB_compl] at hB
  omega

/-- Permutation invariance of the telescoping weight product over `Fin n`:
`∏ i, w i (σ i) = ∏ i, w (σ i) i`. -/
theorem prod_telescopingWeight_eq_prod_telescopingWeight_inv (a : ℕ → R) {n : ℕ}
    (σ : Equiv.Perm (Fin n)) :
    (∏ i : Fin n, telescopingWeight a i.1 (σ i).1) =
      ∏ i : Fin n, telescopingWeight a (σ i).1 i.1 := by
  have hL : (∏ i : Fin n, telescopingWeight a i.1 (σ i).1) =
      ∏ r ∈ Finset.range n,
        a r ^ (Finset.univ.filter (fun i : Fin n ↦ (σ i).1 ≤ r ∧ r < i.1)).card := by
    calc
      (∏ i : Fin n, telescopingWeight a i.1 (σ i).1)
          = ∏ i : Fin n, ∏ r ∈ Finset.range n,
              if (σ i).1 ≤ r ∧ r < i.1 then a r else 1 := by
            refine Finset.prod_congr rfl fun i _ ↦ ?_
            exact telescopingWeight_eq_prod_range a i (σ i)
      _ = ∏ r ∈ Finset.range n, ∏ i : Fin n,
            if (σ i).1 ≤ r ∧ r < i.1 then a r else 1 := Finset.prod_comm
      _ = ∏ r ∈ Finset.range n,
            a r ^ (Finset.univ.filter (fun i : Fin n ↦ (σ i).1 ≤ r ∧ r < i.1)).card := by
          refine Finset.prod_congr rfl fun r _ ↦ ?_
          rw [← Finset.prod_filter, Finset.prod_const]
  have hR : (∏ i : Fin n, telescopingWeight a (σ i).1 i.1) =
      ∏ r ∈ Finset.range n,
        a r ^ (Finset.univ.filter (fun i : Fin n ↦ i.1 ≤ r ∧ r < (σ i).1)).card := by
    calc
      (∏ i : Fin n, telescopingWeight a (σ i).1 i.1)
          = ∏ i : Fin n, ∏ r ∈ Finset.range n,
              if i.1 ≤ r ∧ r < (σ i).1 then a r else 1 := by
            refine Finset.prod_congr rfl fun i _ ↦ ?_
            exact telescopingWeight_eq_prod_range a (σ i) i
      _ = ∏ r ∈ Finset.range n, ∏ i : Fin n,
            if i.1 ≤ r ∧ r < (σ i).1 then a r else 1 := Finset.prod_comm
      _ = ∏ r ∈ Finset.range n,
            a r ^ (Finset.univ.filter (fun i : Fin n ↦ i.1 ≤ r ∧ r < (σ i).1)).card := by
          refine Finset.prod_congr rfl fun r _ ↦ ?_
          rw [← Finset.prod_filter, Finset.prod_const]
  rw [hL, hR]
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  rw [card_perm_le_lt_eq σ r]

/-- Reindexed form of `prod_telescopingWeight_eq_prod_telescopingWeight_inv` replacing `σ`
by `σ⁻¹`. -/
theorem prod_telescopingWeight_eq_prod_inv (a : ℕ → R) {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (∏ i : Fin n, telescopingWeight a i.1 (σ i).1) =
      ∏ i : Fin n, telescopingWeight a i.1 (σ⁻¹ i).1 := by
  rw [prod_telescopingWeight_eq_prod_telescopingWeight_inv a σ]
  exact Fintype.prod_equiv σ _ _ fun i ↦ by simp

end TelescopingWeight

section DeterminantTerm

variable {n : Type*} [Fintype n] [DecidableEq n] {R : Type*} [CommRing R]

/-- Signed Leibniz term associated with permutation `σ` in the determinant of `M`. -/
def detTerm (M : Matrix n n R) (σ : Equiv.Perm n) : R :=
  (Equiv.Perm.sign σ : ℤ) • ∏ i : n, M i (σ i)

/-- Unfolding identity for `detTerm`. -/
theorem detTerm_def (M : Matrix n n R) (σ : Equiv.Perm n) :
    detTerm M σ = (Equiv.Perm.sign σ : ℤ) • ∏ i : n, M i (σ i) := by
  rfl

/-- Multiplication form of `detTerm` using the cast of `Equiv.Perm.sign σ` to `R`. -/
theorem detTerm_eq_sign_mul (M : Matrix n n R) (σ : Equiv.Perm n) :
    detTerm M σ = ((Equiv.Perm.sign σ : ℤ) : R) * ∏ i : n, M i (σ i) := by
  rw [detTerm_def, zsmul_eq_mul]

/-- Transposing a matrix inverts the permutation indexing a determinant term. -/
theorem detTerm_transpose (M : Matrix n n R) (σ : Equiv.Perm n) :
    detTerm Mᵀ σ = detTerm M σ⁻¹ := by
  rw [detTerm_def, detTerm_def, Equiv.Perm.sign_inv]
  congr 1
  refine Fintype.prod_equiv σ _ _ fun i ↦ ?_
  simp [Matrix.transpose_apply]

/-- Summing `detTerm M σ` over all permutations `σ` yields `M.det`. -/
theorem sum_detTerm_eq_det (M : Matrix n n R) :
    (∑ σ : Equiv.Perm n, detTerm M σ) = M.det := by
  have hsum : (∑ σ : Equiv.Perm n, detTerm M σ) = ∑ σ : Equiv.Perm n, detTerm M σ⁻¹ :=
    Fintype.sum_equiv (Equiv.inv (Equiv.Perm n)) _ _ fun σ ↦ rfl
  rw [hsum, Matrix.det_apply]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [detTerm_def, Equiv.Perm.sign_inv, Units.smul_def]
  congr 1
  refine Fintype.prod_equiv σ.symm _ _ fun i ↦ ?_
  simp

/-- A determinant term of an entrywise product `fun i j ↦ A i j * B i j` factors as
`detTerm A σ * ∏ i, B i (σ i)`. -/
theorem detTerm_of_mul (A B : Matrix n n R) (σ : Equiv.Perm n) :
    detTerm (Matrix.of fun i j ↦ A i j * B i j) σ = detTerm A σ * ∏ i : n, B i (σ i) := by
  rw [detTerm_def, detTerm_def, smul_mul_assoc]
  congr 1
  simp only [Matrix.of_apply]
  exact Finset.prod_mul_distrib

end DeterminantTerm

section Lemma3

variable {R : Type*} [CommRing R]

/-- The `n × n` matrix whose entries are `telescopingWeight a i.1 j.1` (matrix `A` of
Lemma 3 in Bovdi–Shchedryk). -/
def subdiagMatrix (a : ℕ → R) (n : ℕ) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ telescopingWeight a i.1 j.1

/-- Unfolding identity for `subdiagMatrix`. -/
theorem subdiagMatrix_def (a : ℕ → R) (n : ℕ) :
    subdiagMatrix a n = Matrix.of fun i j ↦ telescopingWeight a i.1 j.1 := by
  rfl

/-- Entry formula for `subdiagMatrix`. -/
@[simp]
theorem subdiagMatrix_apply (a : ℕ → R) (n : ℕ) (i j : Fin n) :
    subdiagMatrix a n i j = telescopingWeight a i.1 j.1 := by
  rfl

/-- Entries on or above the main diagonal of `subdiagMatrix` equal `1`. -/
theorem subdiagMatrix_of_le (a : ℕ → R) {n : ℕ} {i j : Fin n} (h : i ≤ j) :
    subdiagMatrix a n i j = 1 := by
  rw [subdiagMatrix_apply, telescopingWeight_of_le a h]

/-- First-subdiagonal entries of `subdiagMatrix` equal `a j.1`. -/
theorem subdiagMatrix_first_subdiag (a : ℕ → R) {n : ℕ} {i j : Fin n}
    (h : i.1 = j.1 + 1) : subdiagMatrix a n i j = a j.1 := by
  rw [subdiagMatrix_apply, h, telescopingWeight_succ_self]

/-- **Lemma 3 (first equality)**: Every determinant term `γ_σ` of `subdiagMatrix a n`
equals the term `γ_{σ⁻¹}` of its inverse permutation. -/
theorem lemma3_detTerm_eq_inv (a : ℕ → R) (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    detTerm (subdiagMatrix a n) σ = detTerm (subdiagMatrix a n) σ⁻¹ := by
  rw [detTerm_def, detTerm_def, Equiv.Perm.sign_inv]
  congr 1
  simp only [subdiagMatrix_apply]
  exact prod_telescopingWeight_eq_prod_inv a σ

/-- **Lemma 3 (second equality)**: Every determinant term `γ_σ` of `subdiagMatrix a n`
equals the corresponding term `δ_σ` of `(subdiagMatrix a n)ᵀ`. -/
theorem lemma3_detTerm_eq_transpose (a : ℕ → R) (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    detTerm (subdiagMatrix a n) σ = detTerm (subdiagMatrix a n)ᵀ σ := by
  rw [detTerm_transpose, lemma3_detTerm_eq_inv]

end Lemma3

section Lemma4

variable {R : Type*} [CommRing R] {n : ℕ}

/-- Matrix `A` of Lemma 4: `h` weighted below the main diagonal by `telescopingWeight`. -/
def leftWeightedMatrix (a : ℕ → R) (h : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ telescopingWeight a i.1 j.1 * h i j

/-- Matrix `B` of Lemma 4: `h` weighted above the main diagonal by `telescopingWeight`. -/
def rightWeightedMatrix (a : ℕ → R) (h : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ telescopingWeight a j.1 i.1 * h i j

/-- Unfolding identity for `leftWeightedMatrix`. -/
theorem leftWeightedMatrix_def (a : ℕ → R) (h : Matrix (Fin n) (Fin n) R) :
    leftWeightedMatrix a h = Matrix.of fun i j ↦ telescopingWeight a i.1 j.1 * h i j := by
  rfl

/-- Entry formula for `leftWeightedMatrix`. -/
@[simp]
theorem leftWeightedMatrix_apply (a : ℕ → R) (h : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    leftWeightedMatrix a h i j = telescopingWeight a i.1 j.1 * h i j := by
  rfl

/-- Unfolding identity for `rightWeightedMatrix`. -/
theorem rightWeightedMatrix_def (a : ℕ → R) (h : Matrix (Fin n) (Fin n) R) :
    rightWeightedMatrix a h = Matrix.of fun i j ↦ telescopingWeight a j.1 i.1 * h i j := by
  rfl

/-- Entry formula for `rightWeightedMatrix`. -/
@[simp]
theorem rightWeightedMatrix_apply (a : ℕ → R) (h : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    rightWeightedMatrix a h i j = telescopingWeight a j.1 i.1 * h i j := by
  rfl

/-- Factorization of a determinant term of `leftWeightedMatrix a h` through `subdiagMatrix`
and `h`. -/
theorem detTerm_leftWeightedMatrix (a : ℕ → R) (h : Matrix (Fin n) (Fin n) R)
    (σ : Equiv.Perm (Fin n)) :
    detTerm (leftWeightedMatrix a h) σ =
      detTerm (subdiagMatrix a n) σ * ∏ i : Fin n, h i (σ i) := by
  simpa [leftWeightedMatrix_def, subdiagMatrix_apply] using
    detTerm_of_mul (subdiagMatrix a n) h σ

/-- Factorization of a determinant term of `rightWeightedMatrix a h` through
`(subdiagMatrix a n)ᵀ` and `h`. -/
theorem detTerm_rightWeightedMatrix (a : ℕ → R) (h : Matrix (Fin n) (Fin n) R)
    (σ : Equiv.Perm (Fin n)) :
    detTerm (rightWeightedMatrix a h) σ =
      detTerm (subdiagMatrix a n)ᵀ σ * ∏ i : Fin n, h i (σ i) := by
  simpa [rightWeightedMatrix_def, subdiagMatrix_apply, Matrix.transpose_apply] using
    detTerm_of_mul (subdiagMatrix a n)ᵀ h σ

/-- **Lemma 4 (termwise equality)**: For every permutation `σ : Equiv.Perm (Fin n)`, the
corresponding determinant terms of `leftWeightedMatrix a h` and `rightWeightedMatrix a h`
coincide. -/
theorem lemma4_detTerm_eq (a : ℕ → R) (h : Matrix (Fin n) (Fin n) R)
    (σ : Equiv.Perm (Fin n)) :
    detTerm (leftWeightedMatrix a h) σ = detTerm (rightWeightedMatrix a h) σ := by
  rw [detTerm_leftWeightedMatrix, detTerm_rightWeightedMatrix, lemma3_detTerm_eq_transpose]

/-- **Lemma 4 (determinant equality)**: The determinants of `leftWeightedMatrix a h` and
`rightWeightedMatrix a h` are equal over any commutative ring `R`. -/
theorem lemma4_det_eq (a : ℕ → R) (h : Matrix (Fin n) (Fin n) R) :
    (leftWeightedMatrix a h).det = (rightWeightedMatrix a h).det := by
  rw [← sum_detTerm_eq_det, ← sum_detTerm_eq_det]
  refine Finset.sum_congr rfl fun σ _ ↦ lemma4_detTerm_eq a h σ

/-- Invertibility equivalence following directly from Lemma 4. -/
theorem lemma4_isUnit_iff (a : ℕ → R) (h : Matrix (Fin n) (Fin n) R) :
    IsUnit (leftWeightedMatrix a h) ↔ IsUnit (rightWeightedMatrix a h) := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.isUnit_iff_isUnit_det, lemma4_det_eq]

end Lemma4

section Erratum

/-- Formal verification of the typographical mismatch in the displayed matrices of Lemma 4
(`main.tex`, lines 379 and 386) versus the proof formulas
(lines 401 and 403). For `n = 2` over `ℤ` with `h₁₁ = 0`, `h₂₁ = 1`, `a₂₁ = 1` (0-based
`h 0 0 = 0`, `h 1 0 = 1`, `a 0 = 1`), the printed `(2,1)` entry `a₂₁ * h₁₁` in line 379
(and `h₁₁` in line 386) evaluates to `0`, whereas the proof formula `a₂₁ * h₂₁` at line 401
(i.e. `leftWeightedMatrix a h 1 0`) evaluates to `1`, and the resulting determinants differ. -/
theorem erratum_lemma4_proof_entry_mismatch :
    let a : ℕ → ℤ := fun _ ↦ 1
    let h : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![0, 1], ![1, 0]]
    let printedA : Matrix (Fin 2) (Fin 2) ℤ :=
      Matrix.of ![![h 0 0, h 0 1], ![a 0 * h 0 0, h 1 1]]
    let printedB : Matrix (Fin 2) (Fin 2) ℤ :=
      Matrix.of ![![h 0 0, a 0 * h 0 1], ![h 0 0, h 1 1]]
    leftWeightedMatrix a h 1 0 = 1 ∧
      printedA 1 0 = 0 ∧
      leftWeightedMatrix a h 1 0 ≠ printedA 1 0 ∧
      rightWeightedMatrix a h 1 0 ≠ printedB 1 0 ∧
      (leftWeightedMatrix a h).det ≠ printedA.det ∧
      (rightWeightedMatrix a h).det ≠ printedB.det := by
  intro a h printedA printedB
  have hL10 : leftWeightedMatrix a h 1 0 = 1 := by
    simp [leftWeightedMatrix_apply, a, h]
  have hR10 : rightWeightedMatrix a h 1 0 = 1 := by
    simp [rightWeightedMatrix_apply, a, h]
  have hPA10 : printedA 1 0 = 0 := by
    simp [printedA, h]
  have hPB10 : printedB 1 0 = 0 := by
    simp [printedB, h]
  have hdetL : (leftWeightedMatrix a h).det = -1 := by
    rw [Matrix.det_fin_two]
    simp [leftWeightedMatrix_apply, a, h]
  have hdetR : (rightWeightedMatrix a h).det = -1 := by
    rw [← lemma4_det_eq, hdetL]
  have hdetPA : printedA.det = 0 := by
    rw [Matrix.det_fin_two]
    simp [printedA, h]
  have hdetPB : printedB.det = 0 := by
    rw [Matrix.det_fin_two]
    simp [printedB, h]
  refine ⟨hL10, hPA10, ?_, ?_, ?_, ?_⟩
  · rw [hL10, hPA10]
    decide
  · rw [hR10, hPB10]
    decide
  · rw [hdetL, hdetPA]
    decide
  · rw [hdetR, hdetPB]
    decide

end Erratum

end

end Papers.arxiv_2201_02817
