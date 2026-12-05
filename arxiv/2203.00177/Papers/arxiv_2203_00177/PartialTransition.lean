module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lloyd Nesbitt, "Leveraging the Cayley
   Hamilton Theorem for Efficiently Solving the Jordan Canonical Form Problem",
   arXiv:2203.00177, https://arxiv.org/abs/2203.00177. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.JordanNormalForm.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Basis

/-!
# Partial Transition Matrices and Partial Jordan Matrices

This module formalizes the intermediate block-matrix constructions `P_i` and `J_i` of Lloyd
Nesbitt, *Leveraging the Cayley Hamilton Theorem for Efficiently Solving the Jordan Canonical Form
Problem* (`arXiv:2203.00177`, Section 4 Steps B.1–B.3 and Section 5 Special Case), under standard
Lean axioms:

1. **Partial transition matrices (`partialTransitionMatrixGen`, `partialTransitionMatrix`)**:
   completing `r` columns `B : Matrix (Fin n) (Fin r) R` (`r ≤ n`) to an `n × n` matrix with
   standard basis columns indexed by `σ : Fin (n - r) → Fin n` (`σ k = ⟨r + k, _⟩` in the
   standard lower-right identity case), Steinitz standard-basis column completion over a field
   (`exists_isUnit_partialTransitionMatrixGen`), and exact determinant and invertibility criteria
   via the leading `r × r` block (`det_partialTransitionMatrix`,
   `isUnit_partialTransitionMatrix_iff`).
2. **Partial Jordan matrices (`partialJordanMatrix`)**: block upper-left Jordan block `JB`,
   bottom-left zero block, and right-hand block `U`, with the exact intertwining equivalence
   `mul_partialTransitionMatrixGen_eq_iff` / `mul_partialTransitionMatrix_eq_iff`
   (`A * P_i = P_i * J_i` iff `A * B = B * JB` and `P_i *ᵥ u_k = a_{σ(k)}`) and unique solvability
   for `U` (`existsUnique_rightBlock_partialJordanMatrix`).

## Main declarations

* `partialTransitionMatrixGen`, `partialTransitionMatrixGen_def`,
  `partialTransitionMatrixGen_apply_lt`, `partialTransitionMatrixGen_apply_ge`,
  `partialTransitionMatrixGen_mulVec_single_lt`, `partialTransitionMatrixGen_mulVec_single_ge`,
  `partialTransitionMatrixGen_eq_of_eq_n`.
* `partialTransitionMatrix`, `partialTransitionMatrix_def`, `partialTransitionMatrix_apply_lt`,
  `partialTransitionMatrix_apply_ge`, `partialTransitionMatrix_apply_ge_top_zero`,
  `partialTransitionMatrix_apply_ge_bot_one`, `partialTransitionMatrix_apply_ge_ne`,
  `partialTransitionMatrix_mulVec_single_lt`, `partialTransitionMatrix_mulVec_single_ge`,
  `partialTransitionMatrix_eq_of_eq_n`, `det_partialTransitionMatrix`,
  `isUnit_partialTransitionMatrix_iff`, `exists_isUnit_partialTransitionMatrixGen`,
  `linearIndependent_cols_of_isUnit_partialTransitionMatrixGen`.
* `partialJordanMatrix`, `partialJordanMatrix_def`, `partialJordanMatrix_apply_lt_lt`,
  `partialJordanMatrix_apply_ge_lt`, `partialJordanMatrix_apply_ge`,
  `partialJordanMatrix_eq_of_eq_n`, `mul_partialTransitionMatrixGen_eq_iff`,
  `mul_partialTransitionMatrix_eq_iff`, `existsUnique_rightBlock_partialJordanMatrix`,
  `rightBlock_col_eq_of_conj_eq_partialJordanMatrix`.

## Source correspondence

Corresponds to `jordPap.tex`:
* Section 4, Steps B.1 & B.3 (lines 95–121, 126–170), including the TikZ block diagrams for
  `(P_1, J_1)` and `(P_i, J_i)`.
* Section 5, Implementation Notes (line 183): general standard-basis column completion `σ` when a
  standard basis vector `e_i` is an eigenvector of `A`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2203_00177

/-- General partial transition matrix `P` of size `n × n` formed by placing the `n × r` matrix `B`
in the first `r` columns (`r ≤ n`) and the standard basis vectors indexed by
`σ : Fin (n - r) → Fin n` in the remaining `n - r` columns. -/
def partialTransitionMatrixGen {n r : ℕ} {R : Type*} [Zero R] [One R] (hr : r ≤ n)
    (B : Matrix (Fin n) (Fin r) R) (σ : Fin (n - r) → Fin n) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun (i j : Fin n) ↦
    if hj : (j : ℕ) < r then B i ⟨j, hj⟩ else if i = σ ⟨(j : ℕ) - r, by omega⟩ then 1 else 0

/-- Definitional expansion of `partialTransitionMatrixGen`. -/
theorem partialTransitionMatrixGen_def {n r : ℕ} {R : Type*} [Zero R] [One R] (hr : r ≤ n)
    (B : Matrix (Fin n) (Fin r) R) (σ : Fin (n - r) → Fin n) :
    partialTransitionMatrixGen hr B σ = Matrix.of fun (i j : Fin n) ↦
      if hj : (j : ℕ) < r then B i ⟨j, hj⟩ else if i = σ ⟨(j : ℕ) - r, by omega⟩ then 1 else 0 :=
  rfl

/-- Evaluating `partialTransitionMatrixGen hr B σ` in column `j < r` yields `B i ⟨j, hj⟩`. -/
@[simp, grind =]
theorem partialTransitionMatrixGen_apply_lt {n r : ℕ} {R : Type*} [Zero R] [One R] (hr : r ≤ n)
    (B : Matrix (Fin n) (Fin r) R) (σ : Fin (n - r) → Fin n) (i j : Fin n) (hj : (j : ℕ) < r) :
    partialTransitionMatrixGen hr B σ i j = B i ⟨j, hj⟩ := by
  simp [partialTransitionMatrixGen_def, hj]

/-- Evaluating `partialTransitionMatrixGen hr B σ` in column `r ≤ j` yields the standard basis
column corresponding to `σ ⟨j - r, _⟩`. -/
@[simp, grind =]
theorem partialTransitionMatrixGen_apply_ge {n r : ℕ} {R : Type*} [Zero R] [One R] (hr : r ≤ n)
    (B : Matrix (Fin n) (Fin r) R) (σ : Fin (n - r) → Fin n) (i j : Fin n) (hj : r ≤ (j : ℕ)) :
    partialTransitionMatrixGen hr B σ i j = if i = σ ⟨(j : ℕ) - r, by omega⟩ then 1 else 0 := by
  have hnot : ¬ ((j : ℕ) < r) := by omega
  simp [partialTransitionMatrixGen_def, hnot]

/-- Multiplying `partialTransitionMatrixGen hr B σ` by `Pi.single j 1` (`j < r`) extracts column
`⟨j, hj⟩` of `B`. -/
@[grind =]
theorem partialTransitionMatrixGen_mulVec_single_lt {n r : ℕ} {R : Type*} [NonAssocSemiring R]
    (hr : r ≤ n) (B : Matrix (Fin n) (Fin r) R) (σ : Fin (n - r) → Fin n)
    (j : Fin n) (hj : (j : ℕ) < r) :
    partialTransitionMatrixGen hr B σ *ᵥ Pi.single j 1 = fun i ↦ B i ⟨j, hj⟩ := by ext i; simp [hj]

/-- Multiplying `partialTransitionMatrixGen hr B σ` by `Pi.single j 1` (`r ≤ j`) yields
`Pi.single (σ ⟨j - r, _⟩) 1`. -/
@[grind =]
theorem partialTransitionMatrixGen_mulVec_single_ge {n r : ℕ} {R : Type*} [NonAssocSemiring R]
    (hr : r ≤ n) (B : Matrix (Fin n) (Fin r) R) (σ : Fin (n - r) → Fin n)
    (j : Fin n) (hj : r ≤ (j : ℕ)) :
    partialTransitionMatrixGen hr B σ *ᵥ Pi.single j 1 =
      Pi.single (σ ⟨(j : ℕ) - r, by omega⟩) 1 := by
  ext i
  rw [Matrix.mulVec_single_one, Matrix.col_apply,
    partialTransitionMatrixGen_apply_ge hr B σ i j hj, Pi.single_apply, eq_comm]

/-- When `r = n`, `partialTransitionMatrixGen hr B σ` coincides with `B` reindexed by
`finCongr h.symm`. -/
theorem partialTransitionMatrixGen_eq_of_eq_n {n r : ℕ} {R : Type*} [Zero R] [One R]
    (hr : r ≤ n) (B : Matrix (Fin n) (Fin r) R) (σ : Fin (n - r) → Fin n) (h : r = n) :
    partialTransitionMatrixGen hr B σ = B.submatrix id (finCongr h.symm) := by
  ext i j; rw [partialTransitionMatrixGen_apply_lt hr B σ i j (by omega)]; rfl

/-- Standard partial transition matrix `P` placing `B` in the first `r` columns, `0` in the
top-right `r × (n - r)` block, and the `(n - r) × (n - r)` identity in the bottom-right block. -/
def partialTransitionMatrix {n r : ℕ} {R : Type*} [Zero R] [One R]
    (hr : r ≤ n) (B : Matrix (Fin n) (Fin r) R) : Matrix (Fin n) (Fin n) R :=
  partialTransitionMatrixGen hr B (fun k ↦ ⟨r + k, by omega⟩)

/-- Definitional expansion of `partialTransitionMatrix`. -/
theorem partialTransitionMatrix_def {n r : ℕ} {R : Type*} [Zero R] [One R]
    (hr : r ≤ n) (B : Matrix (Fin n) (Fin r) R) :
    partialTransitionMatrix hr B = partialTransitionMatrixGen hr B (fun k ↦ ⟨r + k, by omega⟩) :=
  rfl

/-- Evaluating `partialTransitionMatrix hr B` in column `j < r` yields `B i ⟨j, hj⟩`. -/
@[simp, grind =]
theorem partialTransitionMatrix_apply_lt {n r : ℕ} {R : Type*} [Zero R] [One R]
    (hr : r ≤ n) (B : Matrix (Fin n) (Fin r) R) (i j : Fin n) (hj : (j : ℕ) < r) :
    partialTransitionMatrix hr B i j = B i ⟨j, hj⟩ :=
  partialTransitionMatrixGen_apply_lt hr B _ i j hj

/-- Entrywise evaluation of `partialTransitionMatrix hr B` in columns `r ≤ j`. -/
theorem partialTransitionMatrix_apply_ge {n r : ℕ} {R : Type*} [Zero R] [One R]
    (hr : r ≤ n) (B : Matrix (Fin n) (Fin r) R) (i j : Fin n) (hj : r ≤ (j : ℕ)) :
    partialTransitionMatrix hr B i j = if i = j then 1 else 0 := by
  rw [partialTransitionMatrix_def, partialTransitionMatrixGen_apply_ge hr B _ i j hj]
  have hj_eq : (⟨r + ((j : ℕ) - r), by omega⟩ : Fin n) = j := Fin.ext (by dsimp; omega)
  rw [hj_eq]

/-- Entries of `partialTransitionMatrix hr B` in the top-right `r × (n - r)` block (`i < r ≤ j`)
vanish. -/
@[simp, grind =]
theorem partialTransitionMatrix_apply_ge_top_zero {n r : ℕ} {R : Type*} [Zero R] [One R]
    (hr : r ≤ n) (B : Matrix (Fin n) (Fin r) R) (i j : Fin n)
    (hi : (i : ℕ) < r) (hj : r ≤ (j : ℕ)) : partialTransitionMatrix hr B i j = 0 := by
  rw [partialTransitionMatrix_apply_ge hr B i j hj]
  have hne : i ≠ j := fun h ↦ by subst h; omega
  simp [hne]

/-- Diagonal entries of `partialTransitionMatrix hr B` in columns `r ≤ j` equal `1`. -/
@[simp, grind =]
theorem partialTransitionMatrix_apply_ge_bot_one {n r : ℕ} {R : Type*} [Zero R] [One R]
    (hr : r ≤ n) (B : Matrix (Fin n) (Fin r) R) (j : Fin n) (hj : r ≤ (j : ℕ)) :
    partialTransitionMatrix hr B j j = 1 := by
  rw [partialTransitionMatrix_apply_ge hr B j j hj]; simp

/-- Off-diagonal entries of `partialTransitionMatrix hr B` in columns `r ≤ j` (`i ≠ j`) vanish. -/
theorem partialTransitionMatrix_apply_ge_ne {n r : ℕ} {R : Type*} [Zero R] [One R]
    (hr : r ≤ n) (B : Matrix (Fin n) (Fin r) R) {i j : Fin n} (hj : r ≤ (j : ℕ)) (hne : i ≠ j) :
    partialTransitionMatrix hr B i j = 0 := by
  rw [partialTransitionMatrix_apply_ge hr B i j hj]; simp [hne]

/-- Multiplying `partialTransitionMatrix hr B` by `Pi.single j 1` (`j < r`) extracts column
`⟨j, hj⟩` of `B`. -/
@[grind =]
theorem partialTransitionMatrix_mulVec_single_lt {n r : ℕ} {R : Type*} [NonAssocSemiring R]
    (hr : r ≤ n) (B : Matrix (Fin n) (Fin r) R) (j : Fin n) (hj : (j : ℕ) < r) :
    partialTransitionMatrix hr B *ᵥ Pi.single j 1 = fun i ↦ B i ⟨j, hj⟩ :=
  partialTransitionMatrixGen_mulVec_single_lt hr B _ j hj

/-- Multiplying `partialTransitionMatrix hr B` by `Pi.single j 1` (`r ≤ j`) returns
`Pi.single j 1`. -/
@[grind =]
theorem partialTransitionMatrix_mulVec_single_ge {n r : ℕ} {R : Type*} [NonAssocSemiring R]
    (hr : r ≤ n) (B : Matrix (Fin n) (Fin r) R) (j : Fin n) (hj : r ≤ (j : ℕ)) :
    partialTransitionMatrix hr B *ᵥ Pi.single j 1 = Pi.single j 1 := by
  rw [partialTransitionMatrix_def, partialTransitionMatrixGen_mulVec_single_ge hr B _ j hj]
  have hj_eq : (⟨r + ((j : ℕ) - r), by omega⟩ : Fin n) = j := Fin.ext (by dsimp; omega)
  rw [hj_eq]

/-- When `r = n`, `partialTransitionMatrix hr B` coincides with `B` reindexed by
`finCongr h.symm`. -/
theorem partialTransitionMatrix_eq_of_eq_n {n r : ℕ} {R : Type*} [Zero R] [One R]
    (hr : r ≤ n) (B : Matrix (Fin n) (Fin r) R) (h : r = n) :
    partialTransitionMatrix hr B = B.submatrix id (finCongr h.symm) :=
  partialTransitionMatrixGen_eq_of_eq_n hr B _ h

/-- The determinant of `partialTransitionMatrix hr B` equals the determinant of the top `r × r`
submatrix `B.submatrix (Fin.castLE hr) id`. -/
theorem det_partialTransitionMatrix {n r : ℕ} {R : Type*} [CommRing R]
    (hr : r ≤ n) (B : Matrix (Fin n) (Fin r) R) :
    (partialTransitionMatrix hr B).det = (B.submatrix (Fin.castLE hr) id).det := by
  let e : Fin r ⊕ Fin (n - r) ≃ Fin n :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hr))
  let Btop : Matrix (Fin r) (Fin r) R := B.submatrix (Fin.castLE hr) id
  let Bbot : Matrix (Fin (n - r)) (Fin r) R :=
    Matrix.of fun (k : Fin (n - r)) (j : Fin r) ↦ B ⟨r + k, by omega⟩ j
  have hsub : (partialTransitionMatrix hr B).submatrix e e =
      Matrix.fromBlocks Btop 0 Bbot 1 := by
    ext a b
    rcases a with i | k <;> rcases b with j | l
    · exact partialTransitionMatrix_apply_lt hr B ⟨i, by omega⟩ ⟨j, by omega⟩ j.isLt
    · exact partialTransitionMatrix_apply_ge_top_zero hr B
        ⟨i, by omega⟩ ⟨r + l, by omega⟩ i.isLt (by dsimp; omega)
    · exact partialTransitionMatrix_apply_lt hr B ⟨r + k, by omega⟩ ⟨j, by omega⟩ j.isLt
    · change partialTransitionMatrix hr B ⟨r + k, by omega⟩ ⟨r + l, by omega⟩ =
        (1 : Matrix (Fin (n - r)) (Fin (n - r)) R) k l
      rw [partialTransitionMatrix_apply_ge hr B ⟨r + k, by omega⟩ ⟨r + l, by omega⟩
        (by dsimp; omega), Matrix.one_apply]
      simp [Fin.ext_iff]
  rw [← Matrix.det_reindex_self e.symm (partialTransitionMatrix hr B),
    Matrix.reindex_apply, Equiv.symm_symm, hsub, Matrix.det_fromBlocks_zero₁₂,
    Matrix.det_one, mul_one]

/-- Over any commutative ring, `partialTransitionMatrix hr B` is invertible (`IsUnit`) if and only
if the top `r × r` block `B.submatrix (Fin.castLE hr) id` is invertible. -/
theorem isUnit_partialTransitionMatrix_iff {n r : ℕ} {R : Type*} [CommRing R]
    (hr : r ≤ n) (B : Matrix (Fin n) (Fin r) R) :
    IsUnit (partialTransitionMatrix hr B) ↔ IsUnit (B.submatrix (Fin.castLE hr) id) := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.isUnit_iff_isUnit_det, det_partialTransitionMatrix]

private theorem isUnit_square_of_linearIndependent_cols {n : ℕ} {K : Type*} [Field K]
    {M : Matrix (Fin n) (Fin n) K}
    (hM : LinearIndependent K (fun k : Fin n ↦ fun i ↦ M i k)) :
    IsUnit M := by
  have hinj : Function.Injective M.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    rw [LinearMap.mem_ker] at hv
    have hsum : ∑ k : Fin n, v k • (fun i ↦ M i k) = 0 := by
      ext i
      have hvi := congrFun hv i
      rw [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.zero_apply] at hvi
      simpa [Finset.sum_apply, mul_comm] using hvi
    ext k
    exact Fintype.linearIndependent_iff.mp hM v hsum k
  let e : (Fin n → K) ≃ₗ[K] (Fin n → K) :=
    LinearEquiv.ofBijective M.mulVecLin ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  let Minv : Matrix (Fin n) (Fin n) K := LinearMap.toMatrixAlgEquiv' e.symm.toLinearMap
  have hM_eq : LinearMap.toMatrixAlgEquiv' e.toLinearMap = M := by
    change LinearMap.toMatrixAlgEquiv' (Matrix.toLinAlgEquiv' M) = M
    exact LinearMap.toMatrixAlgEquiv'_toLinAlgEquiv' M
  have hmul₁ : e.toLinearMap * e.symm.toLinearMap = 1 :=
    LinearMap.ext fun x ↦ e.apply_symm_apply x
  have hmul₂ : e.symm.toLinearMap * e.toLinearMap = 1 :=
    LinearMap.ext fun x ↦ e.symm_apply_apply x
  have hvi : M * Minv = 1 := by rw [← hM_eq, ← map_mul, hmul₁, map_one]
  have hiv : Minv * M = 1 := by rw [← hM_eq, ← map_mul, hmul₂, map_one]
  exact ⟨⟨M, Minv, hvi, hiv⟩, rfl⟩

private theorem exists_single_notMem_span_of_lt {n r : ℕ} {K : Type*} [Field K]
    (hr : r < n) {v : Fin r → Fin n → K} (hv : LinearIndependent K v) :
    ∃ j₀ : Fin n, (Pi.single j₀ 1 : Fin n → K) ∉ Submodule.span K (Set.range v) := by
  classical
  by_contra hall
  push Not at hall
  have htop : (⊤ : Submodule K (Fin n → K)) ≤ Submodule.span K (Set.range v) := by
    intro x _
    have hx : x = ∑ j : Fin n, x j • (Pi.single j 1 : Fin n → K) := by
      ext i; simp [Finset.sum_apply, Pi.single_apply]
    rw [hx]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ (x j) (hall j)
  have hfin : Module.finrank K (Submodule.span K (Set.range v)) = r := by
    simpa using finrank_span_eq_card hv
  rw [top_unique htop, finrank_top, Module.finrank_fin_fun] at hfin
  omega

private theorem linearIndependent_snoc_of_notMem_span {n r : ℕ} {K : Type*} [Field K]
    {v : Fin r → Fin n → K} (hv : LinearIndependent K v) {w : Fin n → K}
    (hw : w ∉ Submodule.span K (Set.range v)) :
    LinearIndependent K (fun k : Fin (r + 1) ↦ if hk : (k : ℕ) < r then v ⟨k, hk⟩ else w) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hsplit : (∑ j : Fin r, c (Fin.castSucc j) • v j) + c (Fin.last r) • w = 0 := by
    rw [Fin.sum_univ_castSucc] at hc
    simpa [Fin.castSucc_lt_last] using hc
  have hcr : c (Fin.last r) = 0 := by
    by_contra hne
    apply hw
    have hw_eq : w = -(c (Fin.last r))⁻¹ • ∑ j : Fin r, c (Fin.castSucc j) • v j := by
      have h1 := eq_neg_of_add_eq_zero_right hsplit
      simpa [smul_smul, inv_mul_cancel₀ hne] using congrArg ((c (Fin.last r))⁻¹ • ·) h1
    rw [hw_eq]
    exact Submodule.smul_mem _ _
      (Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))
  rw [hcr, zero_smul, add_zero] at hsplit
  have hc_lt := Fintype.linearIndependent_iff.mp hv (fun j ↦ c (Fin.castSucc j)) hsplit
  intro k
  by_cases hk : (k : ℕ) < r
  · have hk_eq : k = Fin.castSucc ⟨k, hk⟩ := Fin.ext rfl
    rw [hk_eq]; exact hc_lt ⟨k, hk⟩
  · have hk_eq : k = Fin.last r := Fin.ext (by dsimp; omega)
    rw [hk_eq]; exact hcr

/-- **Steinitz standard-basis completion for `partialTransitionMatrixGen`.** Over any field `K`,
if `B : Matrix (Fin n) (Fin r) K` (`r ≤ n`) has linearly independent columns, there exists an
injective selection `σ : Fin (n - r) → Fin n` of standard basis columns such that
`partialTransitionMatrixGen hr B σ` is invertible (`IsUnit`). -/
theorem exists_isUnit_partialTransitionMatrixGen {n r : ℕ} {K : Type*} [Field K]
    (hr : r ≤ n) (B : Matrix (Fin n) (Fin r) K)
    (hB : LinearIndependent K (fun k : Fin r ↦ fun i ↦ B i k)) :
    ∃ σ : Fin (n - r) → Fin n,
      Function.Injective σ ∧ IsUnit (partialTransitionMatrixGen hr B σ) := by
  suffices haux : ∀ d r : ℕ, r + d = n → (hr : r ≤ n) → (B : Matrix (Fin n) (Fin r) K) →
      LinearIndependent K (fun k : Fin r ↦ fun i ↦ B i k) →
      ∃ σ : Fin (n - r) → Fin n, IsUnit (partialTransitionMatrixGen hr B σ) by
    obtain ⟨σ, hP⟩ := haux (n - r) r (Nat.add_sub_of_le hr) hr B hB
    refine ⟨σ, fun k₁ k₂ hk ↦ ?_, hP⟩
    have hinj := Matrix.mulVec_injective_of_isUnit hP
    have heqVec :
        partialTransitionMatrixGen hr B σ *ᵥ (Pi.single ⟨r + k₁, by omega⟩ 1 : Fin n → K) =
          partialTransitionMatrixGen hr B σ *ᵥ Pi.single ⟨r + k₂, by omega⟩ 1 := by
      rw [partialTransitionMatrixGen_mulVec_single_ge hr B σ ⟨r + k₁, by omega⟩ (by dsimp; omega),
        partialTransitionMatrixGen_mulVec_single_ge hr B σ ⟨r + k₂, by omega⟩ (by dsimp; omega)]
      have hs₁ : (⟨r + k₁ - r, by omega⟩ : Fin (n - r)) = k₁ := Fin.ext (by dsimp; omega)
      have hs₂ : (⟨r + k₂ - r, by omega⟩ : Fin (n - r)) = k₂ := Fin.ext (by dsimp; omega)
      rw [hs₁, hs₂, hk]
    have hsingle := hinj heqVec
    have hj_eq : (⟨r + k₁, by omega⟩ : Fin n) = ⟨r + k₂, by omega⟩ := by
      by_contra hne
      have h10 := congrFun hsingle ⟨r + k₁, by omega⟩
      simp [Pi.single_eq_same, Pi.single_eq_of_ne hne] at h10
    exact Fin.ext (by have := congrArg Fin.val hj_eq; dsimp at this; omega)
  intro d
  induction d with
  | zero =>
    intro r hrd hr B hB
    have hrn : r = n := by omega
    refine ⟨fun k ↦ Fin.elim0 (Fin.cast (by omega) k), ?_⟩
    rw [partialTransitionMatrixGen_eq_of_eq_n hr B _ hrn]
    exact isUnit_square_of_linearIndependent_cols (hB.comp _ (finCongr hrn.symm).injective)
  | succ d ih =>
    intro r hrd hr B hB
    obtain ⟨j₀, hj₀⟩ := exists_single_notMem_span_of_lt (by omega) hB
    let B' : Matrix (Fin n) (Fin (r + 1)) K :=
      Matrix.of fun (i : Fin n) (k : Fin (r + 1)) ↦
        if hk : (k : ℕ) < r then B i ⟨k, hk⟩ else (Pi.single j₀ (1 : K) : Fin n → K) i
    have hB' : LinearIndependent K (fun k : Fin (r + 1) ↦ fun i ↦ B' i k) := by
      have hfun : (fun k : Fin (r + 1) ↦ fun i ↦ B' i k) =
          fun k : Fin (r + 1) ↦
            if hk : (k : ℕ) < r then (fun i ↦ B i ⟨k, hk⟩) else Pi.single j₀ 1 := by
        ext k i; dsimp [B']; split_ifs <;> rfl
      rw [hfun]
      exact linearIndependent_snoc_of_notMem_span hB hj₀
    have hr' : r + 1 ≤ n := by omega
    obtain ⟨σ', hP'⟩ := ih (r + 1) (by omega) hr' B' hB'
    let σ : Fin (n - r) → Fin n := fun k ↦
      if hk : (k : ℕ) = 0 then j₀ else σ' ⟨(k : ℕ) - 1, by omega⟩
    refine ⟨σ, ?_⟩
    have hmat : partialTransitionMatrixGen hr B σ = partialTransitionMatrixGen hr' B' σ' := by
      ext i j
      by_cases hj1 : (j : ℕ) < r
      · rw [partialTransitionMatrixGen_apply_lt hr B σ i j hj1,
          partialTransitionMatrixGen_apply_lt hr' B' σ' i j (by omega)]
        simp [B', hj1]
      · by_cases hjeq : (j : ℕ) = r
        · rw [partialTransitionMatrixGen_apply_ge hr B σ i j (by omega),
            partialTransitionMatrixGen_apply_lt hr' B' σ' i j (by omega)]
          have hsub0 : (j : ℕ) - r = 0 := by omega
          simp [B', hj1, σ, hsub0, Pi.single_apply, eq_comm]
        · rw [partialTransitionMatrixGen_apply_ge hr B σ i j (by omega),
            partialTransitionMatrixGen_apply_ge hr' B' σ' i j (by omega)]
          have hsub_ne : (j : ℕ) - r ≠ 0 := by omega
          have hidx : (⟨(j : ℕ) - r - 1, by omega⟩ :
              Fin (n - (r + 1))) = ⟨(j : ℕ) - (r + 1), by omega⟩ := Fin.ext (by dsimp; omega)
          simp [σ, hsub_ne, hidx]
    rwa [hmat]

/-- If `partialTransitionMatrixGen hr B σ` is invertible over a field `K`, then the `r` columns of
`B` are linearly independent over `K`. -/
theorem linearIndependent_cols_of_isUnit_partialTransitionMatrixGen {n r : ℕ} {K : Type*}
    [Field K] (hr : r ≤ n) {B : Matrix (Fin n) (Fin r) K} {σ : Fin (n - r) → Fin n}
    (hP : IsUnit (partialTransitionMatrixGen hr B σ)) :
    LinearIndependent K (fun k : Fin r ↦ fun i ↦ B i k) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hinj := Matrix.mulVec_injective_of_isUnit hP
  let v : Fin n → K := fun j ↦ if hj : (j : ℕ) < r then c ⟨j, hj⟩ else 0
  have hPv : partialTransitionMatrixGen hr B σ *ᵥ v = 0 := by
    ext i
    rw [Matrix.mulVec, dotProduct, Pi.zero_apply]
    let e : Fin r ⊕ Fin (n - r) ≃ Fin n :=
      finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hr))
    rw [← e.sum_comp, Fintype.sum_sum_type]
    have hright : ∑ l : Fin (n - r),
        partialTransitionMatrixGen hr B σ i (e (Sum.inr l)) * v (e (Sum.inr l)) = 0 :=
      Finset.sum_eq_zero fun l _ ↦ by
        have hge : ¬ (((e (Sum.inr l) : Fin n) : ℕ) < r) := by simp [e]
        simp [v, hge]
    have hleft : ∑ k : Fin r,
        partialTransitionMatrixGen hr B σ i (e (Sum.inl k)) * v (e (Sum.inl k)) =
          ∑ k : Fin r, B i k * c k :=
      Finset.sum_congr rfl fun k _ ↦ by
        have hlt : ((e (Sum.inl k) : Fin n) : ℕ) < r := by simp [e]
        have hek : (⟨(e (Sum.inl k) : ℕ), hlt⟩ : Fin r) = k := Fin.ext (by simp [e])
        rw [partialTransitionMatrixGen_apply_lt hr B σ i (e (Sum.inl k)) hlt]
        simp [v, hlt, hek]
    rw [hright, add_zero, hleft]
    simpa [Finset.sum_apply, mul_comm] using congrFun hc i
  have hv0 : v = 0 := hinj (hPv.trans (Matrix.mulVec_zero _).symm)
  intro k
  simpa [v, k.isLt] using congrFun hv0 (Fin.castLE hr k)

/-- Partial Jordan matrix `J` of size `n × n` with upper-left `r × r` block `JB`, lower-left
`(n - r) × r` zero block, and right `n × (n - r)` block `U`. -/
def partialJordanMatrix {n r : ℕ} {R : Type*} [Zero R] (hr : r ≤ n)
    (JB : Matrix (Fin r) (Fin r) R) (U : Matrix (Fin n) (Fin (n - r)) R) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.of fun (i j : Fin n) ↦
    if hj : (j : ℕ) < r then if hi : (i : ℕ) < r then JB ⟨i, hi⟩ ⟨j, hj⟩ else 0
    else U i ⟨(j : ℕ) - r, by omega⟩

/-- Definitional expansion of `partialJordanMatrix`. -/
theorem partialJordanMatrix_def {n r : ℕ} {R : Type*} [Zero R] (hr : r ≤ n)
    (JB : Matrix (Fin r) (Fin r) R) (U : Matrix (Fin n) (Fin (n - r)) R) :
    partialJordanMatrix hr JB U = Matrix.of fun (i j : Fin n) ↦
      if hj : (j : ℕ) < r then if hi : (i : ℕ) < r then JB ⟨i, hi⟩ ⟨j, hj⟩ else 0
      else U i ⟨(j : ℕ) - r, by omega⟩ := rfl

/-- Upper-left `r × r` block evaluation (`i < r`, `j < r`) of `partialJordanMatrix`. -/
@[simp, grind =]
theorem partialJordanMatrix_apply_lt_lt {n r : ℕ} {R : Type*} [Zero R] (hr : r ≤ n)
    (JB : Matrix (Fin r) (Fin r) R) (U : Matrix (Fin n) (Fin (n - r)) R)
    (i j : Fin n) (hi : (i : ℕ) < r) (hj : (j : ℕ) < r) :
    partialJordanMatrix hr JB U i j = JB ⟨i, hi⟩ ⟨j, hj⟩ := by
  simp [partialJordanMatrix_def, hi, hj]

/-- Lower-left `(n - r) × r` zero-block evaluation (`r ≤ i`, `j < r`) of `partialJordanMatrix`. -/
@[simp, grind =]
theorem partialJordanMatrix_apply_ge_lt {n r : ℕ} {R : Type*} [Zero R] (hr : r ≤ n)
    (JB : Matrix (Fin r) (Fin r) R) (U : Matrix (Fin n) (Fin (n - r)) R)
    (i j : Fin n) (hi : r ≤ (i : ℕ)) (hj : (j : ℕ) < r) : partialJordanMatrix hr JB U i j = 0 := by
  have hnot : ¬ ((i : ℕ) < r) := by omega
  simp [partialJordanMatrix_def, hnot, hj]

/-- Right `n × (n - r)` block evaluation (`r ≤ j`) of `partialJordanMatrix`. -/
@[simp, grind =]
theorem partialJordanMatrix_apply_ge {n r : ℕ} {R : Type*} [Zero R] (hr : r ≤ n)
    (JB : Matrix (Fin r) (Fin r) R) (U : Matrix (Fin n) (Fin (n - r)) R)
    (i j : Fin n) (hj : r ≤ (j : ℕ)) :
    partialJordanMatrix hr JB U i j = U i ⟨(j : ℕ) - r, by omega⟩ := by
  have hnot : ¬ ((j : ℕ) < r) := by omega
  simp [partialJordanMatrix_def, hnot]

/-- When `r = n`, `partialJordanMatrix hr JB U` equals `JB` reindexed by `finCongr h`. -/
theorem partialJordanMatrix_eq_of_eq_n {n r : ℕ} {R : Type*} [Zero R] (hr : r ≤ n)
    (JB : Matrix (Fin r) (Fin r) R) (U : Matrix (Fin n) (Fin (n - r)) R) (h : r = n) :
    partialJordanMatrix hr JB U = JB.reindex (finCongr h) (finCongr h) := by
  ext i j; rw [partialJordanMatrix_apply_lt_lt hr JB U i j (by omega) (by omega)]; rfl

/-- **Block-equation characterization for `partialTransitionMatrixGen`.** Over any commutative
ring, `A * partialTransitionMatrixGen hr B σ = partialTransitionMatrixGen hr B σ *
partialJordanMatrix hr JB U` holds if and only if `A * B = B * JB` and each column
`k : Fin (n - r)` of `U` satisfies the linear system
`partialTransitionMatrixGen hr B σ *ᵥ (fun i ↦ U i k) = fun i ↦ A i (σ k)`. -/
theorem mul_partialTransitionMatrixGen_eq_iff {n r : ℕ} {R : Type*} [CommRing R]
    (hr : r ≤ n) (A : Matrix (Fin n) (Fin n) R) (B : Matrix (Fin n) (Fin r) R)
    (σ : Fin (n - r) → Fin n) (JB : Matrix (Fin r) (Fin r) R)
    (U : Matrix (Fin n) (Fin (n - r)) R) :
    A * partialTransitionMatrixGen hr B σ =
        partialTransitionMatrixGen hr B σ * partialJordanMatrix hr JB U ↔
      A * B = B * JB ∧
        ∀ k : Fin (n - r),
          partialTransitionMatrixGen hr B σ *ᵥ (fun i ↦ U i k) = fun i ↦ A i (σ k) := by
  have hcol_lt (i j : Fin n) (hj : (j : ℕ) < r) :
      (A * partialTransitionMatrixGen hr B σ) i j = (A * B) i ⟨j, hj⟩ ∧
        (partialTransitionMatrixGen hr B σ * partialJordanMatrix hr JB U) i j =
          (B * JB) i ⟨j, hj⟩ := by
    refine ⟨by simp [Matrix.mul_apply, hj], ?_⟩
    rw [Matrix.mul_apply, Matrix.mul_apply]
    let e : Fin r ⊕ Fin (n - r) ≃ Fin n :=
      finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hr))
    rw [← e.sum_comp, Fintype.sum_sum_type]
    have hzero : ∑ l : Fin (n - r),
        partialTransitionMatrixGen hr B σ i (e (Sum.inr l)) *
          partialJordanMatrix hr JB U (e (Sum.inr l)) j = 0 :=
      Finset.sum_eq_zero fun l _ ↦ by
        have hge : r ≤ ((e (Sum.inr l) : Fin n) : ℕ) := by simp [e]
        rw [partialJordanMatrix_apply_ge_lt hr JB U (e (Sum.inr l)) j hge hj, mul_zero]
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hlt : ((e (Sum.inl k) : Fin n) : ℕ) < r := by simp [e]
    have hek : (⟨(e (Sum.inl k) : ℕ), hlt⟩ : Fin r) = k := Fin.ext (by simp [e])
    rw [partialTransitionMatrixGen_apply_lt hr B σ i (e (Sum.inl k)) hlt,
      partialJordanMatrix_apply_lt_lt hr JB U (e (Sum.inl k)) j hlt hj, hek]
  have hcol_ge (i j : Fin n) (hj : r ≤ (j : ℕ)) :
      (A * partialTransitionMatrixGen hr B σ) i j = A i (σ ⟨(j : ℕ) - r, by omega⟩) ∧
        (partialTransitionMatrixGen hr B σ * partialJordanMatrix hr JB U) i j =
          (partialTransitionMatrixGen hr B σ *ᵥ (fun l ↦ U l ⟨(j : ℕ) - r, by omega⟩)) i := by
    refine ⟨?_, ?_⟩
    · rw [Matrix.mul_apply]
      have hsum : ∑ l : Fin n, A i l * partialTransitionMatrixGen hr B σ l j =
          ∑ l : Fin n, A i l * (if l = σ ⟨(j : ℕ) - r, by omega⟩ then 1 else 0) :=
        Finset.sum_congr rfl fun l _ ↦ by
          rw [partialTransitionMatrixGen_apply_ge hr B σ l j hj]
      rw [hsum]; simp
    · rw [Matrix.mul_apply, Matrix.mulVec, dotProduct]
      exact Finset.sum_congr rfl fun l _ ↦ by rw [partialJordanMatrix_apply_ge hr JB U l j hj]
  constructor
  · intro hAP
    refine ⟨?_, ?_⟩
    · ext i k
      obtain ⟨hl, hr_eq⟩ := hcol_lt i (Fin.castLE hr k) k.isLt
      exact hl.symm.trans ((congrFun (congrFun hAP i) (Fin.castLE hr k)).trans hr_eq)
    · intro k; ext i
      obtain ⟨hl, hr_eq⟩ := hcol_ge i ⟨r + k, by omega⟩ (by dsimp; omega)
      have hsub : (⟨r + k - r, by omega⟩ : Fin (n - r)) = k := Fin.ext (by dsimp; omega)
      rw [hsub] at hl hr_eq
      exact hr_eq.symm.trans ((congrFun (congrFun hAP i) ⟨r + k, by omega⟩).symm.trans hl)
  · rintro ⟨hAB, hU⟩
    ext i j
    by_cases hj : (j : ℕ) < r
    · obtain ⟨hl, hr_eq⟩ := hcol_lt i j hj
      rw [hl, hr_eq, hAB]
    · obtain ⟨hl, hr_eq⟩ := hcol_ge i j (by omega)
      rw [hl, hr_eq, congrFun (hU ⟨(j : ℕ) - r, by omega⟩) i]

/-- **Block-equation characterization for `partialTransitionMatrix`.** Over any commutative ring,
`A * partialTransitionMatrix hr B = partialTransitionMatrix hr B * partialJordanMatrix hr JB U`
holds if and only if `A * B = B * JB` and each column `k : Fin (n - r)` of `U` satisfies
`partialTransitionMatrix hr B *ᵥ (fun i ↦ U i k) = fun i ↦ A i ⟨r + k, _⟩`. -/
theorem mul_partialTransitionMatrix_eq_iff {n r : ℕ} {R : Type*} [CommRing R]
    (hr : r ≤ n) (A : Matrix (Fin n) (Fin n) R) (B : Matrix (Fin n) (Fin r) R)
    (JB : Matrix (Fin r) (Fin r) R) (U : Matrix (Fin n) (Fin (n - r)) R) :
    A * partialTransitionMatrix hr B =
        partialTransitionMatrix hr B * partialJordanMatrix hr JB U ↔
      A * B = B * JB ∧
        ∀ k : Fin (n - r),
          partialTransitionMatrix hr B *ᵥ (fun i ↦ U i k) =
            fun i ↦ A i ⟨r + k, by omega⟩ :=
  mul_partialTransitionMatrixGen_eq_iff hr A B (fun k ↦ ⟨r + k, by omega⟩) JB U

private theorem conj_unit_eq_partialJordanMatrix_iff {n r : ℕ} {R : Type*} [CommRing R]
    (hr : r ≤ n) (A : Matrix (Fin n) (Fin n) R) (B : Matrix (Fin n) (Fin r) R)
    (σ : Fin (n - r) → Fin n) (JB : Matrix (Fin r) (Fin r) R)
    (U : Matrix (Fin n) (Fin (n - r)) R)
    (hP : IsUnit (partialTransitionMatrixGen hr B σ)) :
    (hP.unit)⁻¹.val * A * (hP.unit).val = partialJordanMatrix hr JB U ↔
      A * partialTransitionMatrixGen hr B σ =
        partialTransitionMatrixGen hr B σ * partialJordanMatrix hr JB U := by
  have hmul_inv : (hP.unit).val * (hP.unit)⁻¹.val = 1 := Units.mul_inv hP.unit
  have hinv_mul : (hP.unit)⁻¹.val * (hP.unit).val = 1 := Units.inv_mul hP.unit
  constructor
  · intro h
    have hmul : (hP.unit).val * ((hP.unit)⁻¹.val * A * (hP.unit).val) =
        (hP.unit).val * partialJordanMatrix hr JB U := congrArg ((hP.unit).val * ·) h
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hmul_inv, Matrix.one_mul] at hmul
    exact hmul
  · intro h
    have h' : A * (hP.unit).val = (hP.unit).val * partialJordanMatrix hr JB U := h
    rw [Matrix.mul_assoc, h', ← Matrix.mul_assoc, hinv_mul, Matrix.one_mul]

/-- **Existence and uniqueness of the right-hand block `U` of `partialJordanMatrix`.** Whenever
`A * B = B * JB` and `hP : IsUnit (partialTransitionMatrixGen hr B σ)` over a commutative ring,
there exists a unique `U : Matrix (Fin n) (Fin (n - r)) R` such that
`(hP.unit)⁻¹.val * A * (hP.unit).val = partialJordanMatrix hr JB U`, and its `k`-th column is
`(hP.unit)⁻¹.val *ᵥ (fun i ↦ A i (σ k))`. -/
theorem existsUnique_rightBlock_partialJordanMatrix {n r : ℕ} {R : Type*} [CommRing R] (hr : r ≤ n)
    (A : Matrix (Fin n) (Fin n) R) (B : Matrix (Fin n) (Fin r) R) (σ : Fin (n - r) → Fin n)
    (JB : Matrix (Fin r) (Fin r) R) (hAB : A * B = B * JB)
    (hP : IsUnit (partialTransitionMatrixGen hr B σ)) :
    ∃! U : Matrix (Fin n) (Fin (n - r)) R,
      (hP.unit)⁻¹.val * A * (hP.unit).val = partialJordanMatrix hr JB U := by
  let U₀ : Matrix (Fin n) (Fin (n - r)) R :=
    Matrix.of fun (i : Fin n) (k : Fin (n - r)) ↦ ((hP.unit)⁻¹.val *ᵥ (fun l ↦ A l (σ k))) i
  refine ⟨U₀, ?_, fun U hU ↦ ?_⟩
  · change (hP.unit)⁻¹.val * A * (hP.unit).val = partialJordanMatrix hr JB U₀
    rw [conj_unit_eq_partialJordanMatrix_iff hr A B σ JB U₀ hP,
      mul_partialTransitionMatrixGen_eq_iff]
    refine ⟨hAB, fun k ↦ ?_⟩
    change (hP.unit).val *ᵥ ((hP.unit)⁻¹.val *ᵥ (fun l ↦ A l (σ k))) = fun i ↦ A i (σ k)
    rw [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]
  · change (hP.unit)⁻¹.val * A * (hP.unit).val = partialJordanMatrix hr JB U at hU
    rw [conj_unit_eq_partialJordanMatrix_iff hr A B σ JB U hP,
      mul_partialTransitionMatrixGen_eq_iff] at hU
    ext i k
    have hk : (hP.unit)⁻¹.val *ᵥ ((hP.unit).val *ᵥ (fun l ↦ U l k)) =
        (hP.unit)⁻¹.val *ᵥ (fun l ↦ A l (σ k)) := congrArg ((hP.unit)⁻¹.val *ᵥ ·) (hU.2 k)
    rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec] at hk
    exact congrFun hk i

/-- Explicit column formula for the right-hand block `U` when
`(hP.unit)⁻¹.val * A * (hP.unit).val = partialJordanMatrix hr JB U`. -/
theorem rightBlock_col_eq_of_conj_eq_partialJordanMatrix {n r : ℕ} {R : Type*} [CommRing R]
    (hr : r ≤ n) {A : Matrix (Fin n) (Fin n) R} {B : Matrix (Fin n) (Fin r) R}
    {σ : Fin (n - r) → Fin n} {JB : Matrix (Fin r) (Fin r) R} {U : Matrix (Fin n) (Fin (n - r)) R}
    (hP : IsUnit (partialTransitionMatrixGen hr B σ))
    (hconj : (hP.unit)⁻¹.val * A * (hP.unit).val = partialJordanMatrix hr JB U)
    (k : Fin (n - r)) : (fun i ↦ U i k) = (hP.unit)⁻¹.val *ᵥ (fun i ↦ A i (σ k)) := by
  have hAP := (conj_unit_eq_partialJordanMatrix_iff hr A B σ JB U hP).mp hconj
  have hU := ((mul_partialTransitionMatrixGen_eq_iff hr A B σ JB U).mp hAP).2 k
  have hk : (hP.unit)⁻¹.val *ᵥ ((hP.unit).val *ᵥ (fun i ↦ U i k)) =
      (hP.unit)⁻¹.val *ᵥ (fun i ↦ A i (σ k)) := congrArg ((hP.unit)⁻¹.val *ᵥ ·) hU
  rwa [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec] at hk

end Papers.arxiv_2203_00177
