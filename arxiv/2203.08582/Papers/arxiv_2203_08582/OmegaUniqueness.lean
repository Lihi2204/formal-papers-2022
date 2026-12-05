module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Dutta, R. Deb, A. K. Das, "On some
   properties of $\omega$-uniqueness in tensor complementarity problem", arXiv:2203.08582,
   https://arxiv.org/abs/2203.08582. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: A. Dutta, R. Deb, and A. K. Das,
"On some properties of ω-uniqueness in tensor complementarity problem", arXiv:2203.08582 (v1),
https://arxiv.org/abs/2203.08582. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md.
-/

public import Papers.arxiv_2203_08582.AuxiliaryMatrix
public import Papers.arxiv_2203_08582.ColumnAdequateTensor

/-!
# Auxiliary Block Adequacy, Row-Diagonal Characterization, and ω-Uniqueness Equivalences for TCP

Formalization of the sufficient condition for column adequacy of an even-order tensor via its
auxiliary matrix, the `2 × 2` block decomposition of `A.auxMatrix` into the majorization matrix
`A.majorizationMatrix` (`M(A)`) and the mixed-monomial coefficient matrix `A.mixedCoeffMatrix`
(`B`), the necessary and sufficient block criterion for `A.auxMatrix.IsColAdequate`, the auxiliary
LCP truncation lemma, the five-way `ω`-uniqueness equivalence when `A.mixedCoeffMatrix = 0`, the
row-diagonal column-adequacy and `ω`-uniqueness characterizations, and non-degenerate order-`4`,
dimension-`2` intended-domain witnesses from A. Dutta, R. Deb, and A. K. Das, *On some properties
of ω-uniqueness in tensor complementarity problem* (`arXiv:2203.08582v1`), Section 3.1, proved in
standard Lean axioms.

## Main declarations

* **Auxiliary-matrix sufficiency and block decomposition (`CubicTensor`)**:
  `CubicTensor.isColAdequate_of_isColAdequate_auxMatrix`,
  `CubicTensor.mixedCoeffMatrix`, `CubicTensor.mixedCoeffMatrix_def`,
  `CubicTensor.mixedCoeffMatrix_apply`, `CubicTensor.auxBlockEquiv`,
  `CubicTensor.auxBlockEquiv_def`, `CubicTensor.auxBlockEquiv_inl`,
  `CubicTensor.auxBlockEquiv_inr`, `CubicTensor.auxMatrix_submatrix_auxBlockEquiv`,
  `CubicTensor.isColAdequate_auxMatrix_iff`,
  `CubicTensor.not_isColAdequate_auxMatrix_of_mixedCoeffMatrix_ne_zero`.
* **Auxiliary-vector truncation and vanishing-mixed-block contractions (`CubicTensor`,
  `Complementarity`)**:
  `CubicTensor.truncAuxVec`, `CubicTensor.truncAuxVec_def`, `CubicTensor.truncAuxVec_apply`,
  `CubicTensor.auxMatrix_mulVec_truncAuxVec_of_mixedCoeffMatrix_eq_zero`,
  `CubicTensor.vecContract_eq_majorizationMatrix_mulVec_of_mixedCoeffMatrix_eq_zero`,
  `Complementarity.isLCPSolution_auxMatrix_truncAuxVec`.
* **Five-way `ω`-uniqueness equivalence for vanishing mixed block (`CubicTensor`)**:
  `CubicTensor.hasWUniqueLCPSolution_auxMatrix_auxVec_iff_hasWUniqueTCPSolution`,
  `CubicTensor.forall_hasWUniqueLCPSolution_auxMatrix_auxVec_iff`,
  `CubicTensor.tfae_omegaUniqueness_of_mixedCoeffMatrix_eq_zero`,
  `isColAdequate_iff_forall_hasWUniqueTCPSolution_of_mixedCoeffMatrix_eq_zero`,
  `isColAdequate_majorizationMatrix_iff_hasWUniqueTCP_of_mixedCoeffMatrix_eq_zero`.
* **Row-diagonal `ω`-uniqueness characterizations (`CubicTensor`)**:
  `CubicTensor.IsRowDiagonal.mixedCoeffMatrix_eq_zero`,
  `CubicTensor.IsRowDiagonal.isColAdequate_iff_isColAdequate_majorizationMatrix`,
  `CubicTensor.IsRowDiagonal.hasWUniqueTCPSolution_iff_hasWUniqueLCPSolution_majorizationMatrix`,
  `CubicTensor.IsRowDiagonal.tfae_omegaUniqueness`,
  `CubicTensor.IsRowDiagonal.isColAdequate_iff_forall_hasWUniqueTCPSolution`,
  `CubicTensor.IsRowDiagonal.isColAdequate_majorizationMatrix_iff_forall_hasWUniqueTCPSolution`.
* **Non-degenerate intended-domain witnesses (`CubicTensor`)**:
  `CubicTensor.omegaUniqueNonRowDiagTensor`, `CubicTensor.omegaUniqueNonRowDiagTensor_def`,
  `CubicTensor.omegaUniqueNonRowDiagTensor_apply`,
  `CubicTensor.not_isRowDiagonal_omegaUniqueNonRowDiagTensor`,
  `CubicTensor.majorizationMatrix_omegaUniqueNonRowDiagTensor`,
  `CubicTensor.mixedCoeffMatrix_omegaUniqueNonRowDiagTensor`,
  `CubicTensor.not_isPTensor_omegaUniqueNonRowDiagTensor`,
  `CubicTensor.isColAdequate_majorizationMatrix_omegaUniqueNonRowDiagTensor`,
  `CubicTensor.isColAdequate_auxMatrix_omegaUniqueNonRowDiagTensor`,
  `CubicTensor.isColAdequate_omegaUniqueNonRowDiagTensor`,
  `CubicTensor.hasWUniqueTCPSolution_omegaUniqueNonRowDiagTensor`,
  `CubicTensor.omegaUniqueRowDiagTensor`, `CubicTensor.omegaUniqueRowDiagTensor_def`,
  `CubicTensor.omegaUniqueRowDiagTensor_apply`,
  `CubicTensor.isRowDiagonal_omegaUniqueRowDiagTensor`,
  `CubicTensor.not_isDiagonal_omegaUniqueRowDiagTensor`,
  `CubicTensor.majorizationMatrix_omegaUniqueRowDiagTensor`,
  `CubicTensor.not_isPTensor_omegaUniqueRowDiagTensor`,
  `CubicTensor.isColAdequate_omegaUniqueRowDiagTensor`,
  `CubicTensor.hasWUniqueTCPSolution_omegaUniqueRowDiagTensor`.

## Source correspondence

* `arXiv:2203.08582v1`, Section 3.1.1 (`Auxiliary matrix`, `document.tex`, lines 876–1138):
  - Theorem 3.9 (`document.tex`, lines 877–882, ):
    `CubicTensor.isColAdequate_of_isColAdequate_auxMatrix`.
  - Block decomposition of `A` and `\Bar{A}` (`document.tex`, lines 884–888):
    `CubicTensor.mixedCoeffMatrix`, `CubicTensor.auxBlockEquiv`,
    `CubicTensor.auxMatrix_submatrix_auxBlockEquiv`.
  - Theorem 3.10 (`document.tex`, lines 890–952,
    ):
    `CubicTensor.isColAdequate_auxMatrix_iff`.
  - Remark 3.6 (`document.tex`, lines 955–957):
    `CubicTensor.not_isColAdequate_auxMatrix_of_mixedCoeffMatrix_ne_zero`.
  - Lemma 3.1 (`document.tex`, lines 959–973, ):
    `CubicTensor.truncAuxVec`,
    `CubicTensor.auxMatrix_mulVec_truncAuxVec_of_mixedCoeffMatrix_eq_zero`,
    `Complementarity.isLCPSolution_auxMatrix_truncAuxVec`.
  - Equation (9) (`document.tex`, line 1000, ):
    `CubicTensor.vecContract_eq_majorizationMatrix_mulVec_of_mixedCoeffMatrix_eq_zero`.
  - Theorem 3.11 (`document.tex`, lines 977–1035,
    ):
    `CubicTensor.hasWUniqueLCPSolution_auxMatrix_auxVec_iff_hasWUniqueTCPSolution`,
    `CubicTensor.forall_hasWUniqueLCPSolution_auxMatrix_auxVec_iff`,
    `CubicTensor.tfae_omegaUniqueness_of_mixedCoeffMatrix_eq_zero`,
    `isColAdequate_iff_forall_hasWUniqueTCPSolution_of_mixedCoeffMatrix_eq_zero`,
    `isColAdequate_majorizationMatrix_iff_hasWUniqueTCP_of_mixedCoeffMatrix_eq_zero`
    (`CubicTensor`).
  - Lemma 3.2 (`document.tex`, lines 1038–1058, ):
    `CubicTensor.IsRowDiagonal.mixedCoeffMatrix_eq_zero`,
    `CubicTensor.IsRowDiagonal.isColAdequate_iff_isColAdequate_majorizationMatrix`.
  - Example 3.10 (`document.tex`, lines 1060–1114):
    `CubicTensor.omegaUniqueNonRowDiagTensor`,
    `CubicTensor.not_isRowDiagonal_omegaUniqueNonRowDiagTensor`,
    `CubicTensor.majorizationMatrix_omegaUniqueNonRowDiagTensor`,
    `CubicTensor.mixedCoeffMatrix_omegaUniqueNonRowDiagTensor`,
    `CubicTensor.not_isPTensor_omegaUniqueNonRowDiagTensor`,
    `CubicTensor.isColAdequate_majorizationMatrix_omegaUniqueNonRowDiagTensor`,
    `CubicTensor.isColAdequate_auxMatrix_omegaUniqueNonRowDiagTensor`,
    `CubicTensor.isColAdequate_omegaUniqueNonRowDiagTensor`,
    `CubicTensor.hasWUniqueTCPSolution_omegaUniqueNonRowDiagTensor`.
  - Theorem 3.12 (`document.tex`, lines 1119–1137) and row-diagonal intended-domain witness:
    `CubicTensor.IsRowDiagonal.hasWUniqueTCPSolution_iff_hasWUniqueLCPSolution_majorizationMatrix`,
    `CubicTensor.IsRowDiagonal.tfae_omegaUniqueness`,
    `CubicTensor.IsRowDiagonal.isColAdequate_iff_forall_hasWUniqueTCPSolution`,
    `CubicTensor.IsRowDiagonal.isColAdequate_majorizationMatrix_iff_forall_hasWUniqueTCPSolution`,
    `CubicTensor.omegaUniqueRowDiagTensor`,
    `CubicTensor.isRowDiagonal_omegaUniqueRowDiagTensor`,
    `CubicTensor.not_isDiagonal_omegaUniqueRowDiagTensor`,
    `CubicTensor.not_isPTensor_omegaUniqueRowDiagTensor`,
    `CubicTensor.isColAdequate_omegaUniqueRowDiagTensor`,
    `CubicTensor.hasWUniqueTCPSolution_omegaUniqueRowDiagTensor`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix
open CubicTensor Complementarity

namespace Papers.arxiv_2203_08582

namespace CubicTensor

/-! ### Section 1: Auxiliary-matrix column adequacy and block decomposition -/

section BlockAdequacy

/-- For an even-order real cubic tensor `A` (`2 ≤ m`, `Even m`), if the auxiliary matrix
`(auxMatrix A)` is column adequate, then `A` is a column adequate tensor. -/
theorem isColAdequate_of_isColAdequate_auxMatrix {m n : ℕ} (hm : 2 ≤ m) (heven : Even m)
    {A : CubicTensor m n ℝ} (hAux : (auxMatrix A).IsColAdequate) : IsColAdequate A := by
  rw [← isWeakColAdequate_iff_isColAdequate_of_even hm heven]
  rw [isWeakColAdequate_iff]
  intro x hx
  let y : Fin (monomialCount m n) → ℝ := monomialLift m x
  have hy : ∀ j : Fin (monomialCount m n), y j * (auxMatrix A *ᵥ y) j ≤ 0 := fun j ↦ by
    by_cases hj : j.val < n
    · let i : Fin n := ⟨j.val, hj⟩
      have hjeq : j = Fin.castLE (le_monomialCount hm) i := Fin.ext rfl
      rw [hjeq, show y (Fin.castLE (le_monomialCount hm) i) = x i ^ (m - 1) from
        monomialLift_castLE hm x i,
        show (auxMatrix A *ᵥ y) (Fin.castLE (le_monomialCount hm) i) = A.vecContract x i from
        auxMatrix_mulVec_monomialLift_castLE hm A x i]
      exact hx i
    · rw [auxMatrix_mulVec_of_le A y (Nat.not_lt.mp hj), mul_zero]
  have hAy : auxMatrix A *ᵥ y = 0 := hAux y hy
  ext i
  rw [Pi.zero_apply, ← auxMatrix_mulVec_monomialLift_castLE hm A x i,
    show auxMatrix A *ᵥ monomialLift m x = 0 from hAy, Pi.zero_apply]

/-- The `n × (N - n)` submatrix `B` of mixed-monomial coefficients of `A : CubicTensor m n ℝ`
occupying columns `n, …, N - 1` of `A.coeffMatrix` in MGLO order (`N = monomialCount m n`). -/
noncomputable def mixedCoeffMatrix {m n : ℕ} (A : CubicTensor m n ℝ) :
    Matrix (Fin n) (Fin (monomialCount m n - n)) ℝ :=
  Matrix.of fun i k ↦
    if hk : n + k.val < monomialCount m n then coeffMatrix A i ⟨n + k.val, hk⟩ else 0

/-- Definitional expansion of `mixedCoeffMatrix`. -/
theorem mixedCoeffMatrix_def {m n : ℕ} (A : CubicTensor m n ℝ) :
    mixedCoeffMatrix A = Matrix.of fun i k ↦
      if hk : n + k.val < monomialCount m n then coeffMatrix A i ⟨n + k.val, hk⟩ else 0 :=
  rfl

@[simp, grind =]
theorem mixedCoeffMatrix_apply {m n : ℕ} (A : CubicTensor m n ℝ)
    (i : Fin n) (k : Fin (monomialCount m n - n)) :
    mixedCoeffMatrix A i k =
      if hk : n + k.val < monomialCount m n then coeffMatrix A i ⟨n + k.val, hk⟩ else 0 :=
  rfl

/-- Canonical block-index equivalence splitting `Fin (monomialCount m n)` into the `n` pure-power
monomial indices and the `monomialCount m n - n` mixed-monomial indices when `2 ≤ m`. -/
def auxBlockEquiv {m : ℕ} (hm : 2 ≤ m) (n : ℕ) :
    Fin n ⊕ Fin (monomialCount m n - n) ≃ Fin (monomialCount m n) :=
  finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le (le_monomialCount hm)))

/-- Definitional expansion of `auxBlockEquiv`. -/
theorem auxBlockEquiv_def {m : ℕ} (hm : 2 ≤ m) (n : ℕ) :
    auxBlockEquiv hm n =
      finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le (le_monomialCount hm))) :=
  rfl

@[simp, grind =]
theorem auxBlockEquiv_inl {m : ℕ} (hm : 2 ≤ m) (n : ℕ) (i : Fin n) :
    auxBlockEquiv hm n (Sum.inl i) = Fin.castLE (le_monomialCount hm) i := by
  ext
  simp [auxBlockEquiv_def]

@[simp, grind =]
theorem auxBlockEquiv_inr {m : ℕ} (hm : 2 ≤ m) (n : ℕ) (k : Fin (monomialCount m n - n)) :
    auxBlockEquiv hm n (Sum.inr k) = ⟨n + k.val, Nat.add_lt_of_lt_sub' k.isLt⟩ := by
  ext
  simp [auxBlockEquiv_def]

/-- Reindexed along `auxBlockEquiv hm n`, the auxiliary matrix `auxMatrix A` decomposes as the
`2 × 2` block matrix `Matrix.fromBlocks (majorizationMatrix A) (mixedCoeffMatrix A) 0 0`. -/
theorem auxMatrix_submatrix_auxBlockEquiv {m n : ℕ} (hm : 2 ≤ m) (A : CubicTensor m n ℝ) :
    (auxMatrix A).submatrix (auxBlockEquiv hm n) (auxBlockEquiv hm n) =
      Matrix.fromBlocks (majorizationMatrix A) (mixedCoeffMatrix A) 0 0 := by
  ext (i | i) (j | k)
  · simp only [Matrix.submatrix_apply, auxBlockEquiv_inl, Matrix.fromBlocks_apply₁₁,
      auxMatrix_castLE hm, coeffMatrix_castLE hm, majorizationMatrix_apply]
  · have hk : n + k.val < monomialCount m n := Nat.add_lt_of_lt_sub' k.isLt
    simp only [Matrix.submatrix_apply, auxBlockEquiv_inl, auxBlockEquiv_inr,
      Matrix.fromBlocks_apply₁₂, auxMatrix_castLE hm, mixedCoeffMatrix_apply, hk, ↓reduceDIte]
  · simp only [Matrix.submatrix_apply, auxBlockEquiv_inr, Matrix.fromBlocks_apply₂₁,
      Matrix.zero_apply]
    exact auxMatrix_of_le A (Nat.le_add_right n i.val)
  · simp only [Matrix.submatrix_apply, auxBlockEquiv_inr, Matrix.fromBlocks_apply₂₂,
      Matrix.zero_apply]
    exact auxMatrix_of_le A (Nat.le_add_right n i.val)

/-- For `2 ≤ m`, the auxiliary matrix `auxMatrix A` is column adequate if and only if the
majorization matrix `majorizationMatrix A` is column adequate and the mixed-monomial block
`mixedCoeffMatrix A` vanishes. -/
theorem isColAdequate_auxMatrix_iff {m n : ℕ} (hm : 2 ≤ m) (A : CubicTensor m n ℝ) :
    (auxMatrix A).IsColAdequate ↔
      (majorizationMatrix A).IsColAdequate ∧ mixedCoeffMatrix A = 0 := by
  rw [← Matrix.isColAdequate_submatrix_equiv_iff (auxBlockEquiv hm n),
    auxMatrix_submatrix_auxBlockEquiv hm A, Matrix.isColAdequate_fromBlocks_zero_iff]

/-- For `2 ≤ m`, if the mixed-monomial coefficient matrix `mixedCoeffMatrix A` is nonzero, then
the auxiliary matrix `auxMatrix A` is not column adequate. -/
theorem not_isColAdequate_auxMatrix_of_mixedCoeffMatrix_ne_zero {m n : ℕ} (hm : 2 ≤ m)
    {A : CubicTensor m n ℝ} (hB : mixedCoeffMatrix A ≠ 0) : ¬ (auxMatrix A).IsColAdequate :=
  fun h ↦ hB ((isColAdequate_auxMatrix_iff hm A).mp h).2

end BlockAdequacy

/-! ### Section 2: Auxiliary-vector truncation and vanishing-mixed-block contractions -/

section Truncation

/-- Coordinatewise truncation of `y : Fin N → ℝ` retaining the first `n` entries (`i.val < n`) and
setting all remaining entries (`n ≤ i.val`) to `0`. -/
def truncAuxVec (n : ℕ) {N : ℕ} (y : Fin N → ℝ) : Fin N → ℝ :=
  fun i ↦ if i.val < n then y i else 0

/-- Definitional expansion of `truncAuxVec`. -/
theorem truncAuxVec_def (n : ℕ) {N : ℕ} (y : Fin N → ℝ) :
    truncAuxVec n y = fun i ↦ if i.val < n then y i else 0 :=
  rfl

@[simp, grind =]
theorem truncAuxVec_apply (n : ℕ) {N : ℕ} (y : Fin N → ℝ) (i : Fin N) :
    truncAuxVec n y i = if i.val < n then y i else 0 :=
  rfl

private lemma auxMatrix_mulVec_castLE_of_mixedCoeffMatrix_eq_zero {m n : ℕ} (hm : 2 ≤ m)
    {A : CubicTensor m n ℝ} (hB : mixedCoeffMatrix A = 0)
    (y : Fin (monomialCount m n) → ℝ) (i : Fin n) :
    (auxMatrix A *ᵥ y) (Fin.castLE (le_monomialCount hm) i) =
      (majorizationMatrix A *ᵥ fun k : Fin n ↦ y (Fin.castLE (le_monomialCount hm) k)) i := by
  have hsub := auxMatrix_submatrix_auxBlockEquiv hm A
  rw [Matrix.mulVec, dotProduct, ← Equiv.sum_comp (auxBlockEquiv hm n), Fintype.sum_sum_type]
  have hleft :
      (∑ k : Fin n,
        auxMatrix A (Fin.castLE (le_monomialCount hm) i) (auxBlockEquiv hm n (Sum.inl k)) *
          y (auxBlockEquiv hm n (Sum.inl k))) =
      (majorizationMatrix A *ᵥ fun k : Fin n ↦ y (Fin.castLE (le_monomialCount hm) k)) i := by
    rw [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hentry := congrFun (congrFun hsub (Sum.inl i)) (Sum.inl k)
    simp only [Matrix.submatrix_apply, auxBlockEquiv_inl, Matrix.fromBlocks_apply₁₁] at hentry ⊢
    rw [hentry]
  have hright :
      (∑ k : Fin (monomialCount m n - n),
        auxMatrix A (Fin.castLE (le_monomialCount hm) i) (auxBlockEquiv hm n (Sum.inr k)) *
          y (auxBlockEquiv hm n (Sum.inr k))) = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hentry := congrFun (congrFun hsub (Sum.inl i)) (Sum.inr k)
    simp only [Matrix.submatrix_apply, auxBlockEquiv_inl, Matrix.fromBlocks_apply₁₂, hB,
      Matrix.zero_apply] at hentry
    rw [hentry, zero_mul]
  rw [hleft, hright, add_zero]

/-- For `2 ≤ m`, when `mixedCoeffMatrix A = 0`, multiplying `auxMatrix A` by `truncAuxVec n y`
equals multiplying `auxMatrix A` by `y`. -/
theorem auxMatrix_mulVec_truncAuxVec_of_mixedCoeffMatrix_eq_zero {m n : ℕ} (hm : 2 ≤ m)
    {A : CubicTensor m n ℝ} (hB : mixedCoeffMatrix A = 0)
    (y : Fin (monomialCount m n) → ℝ) :
    auxMatrix A *ᵥ truncAuxVec n y = auxMatrix A *ᵥ y := by
  ext j
  by_cases hj : j.val < n
  · let i : Fin n := ⟨j.val, hj⟩
    have hjeq : j = Fin.castLE (le_monomialCount hm) i := Fin.ext rfl
    rw [hjeq, auxMatrix_mulVec_castLE_of_mixedCoeffMatrix_eq_zero hm hB,
      auxMatrix_mulVec_castLE_of_mixedCoeffMatrix_eq_zero hm hB]
    congr 2
    ext k
    simp [k.isLt]
  · have hjle : n ≤ j.val := Nat.not_lt.mp hj
    rw [auxMatrix_mulVec_of_le A _ hjle, auxMatrix_mulVec_of_le A _ hjle]

/-- For `2 ≤ m`, when `mixedCoeffMatrix A = 0`, the tensor vector contraction `A.vecContract x`
reduces to `majorizationMatrix A *ᵥ (fun k ↦ x k ^ (m - 1))`. -/
theorem vecContract_eq_majorizationMatrix_mulVec_of_mixedCoeffMatrix_eq_zero {m n : ℕ}
    (hm : 2 ≤ m) {A : CubicTensor m n ℝ} (hB : mixedCoeffMatrix A = 0) (x : Fin n → ℝ) :
    A.vecContract x = majorizationMatrix A *ᵥ (fun k ↦ x k ^ (m - 1)) := by
  ext i
  rw [← auxMatrix_mulVec_monomialLift_castLE hm A x i,
    auxMatrix_mulVec_castLE_of_mixedCoeffMatrix_eq_zero hm hB (monomialLift m x) i]
  congr 2
  ext k
  exact monomialLift_castLE hm x k

end Truncation

end CubicTensor

namespace Complementarity

section TruncationLCP

/-- For `2 ≤ m` and `CubicTensor.mixedCoeffMatrix A = 0`, if `y` solves the auxiliary linear
complementarity problem `LCP(CubicTensor.auxMatrix A, CubicTensor.auxVec m q)`, then its
`n`-coordinate truncation `CubicTensor.truncAuxVec n y` also solves
`LCP(CubicTensor.auxMatrix A, CubicTensor.auxVec m q)`. -/
theorem isLCPSolution_auxMatrix_truncAuxVec {m n : ℕ} (hm : 2 ≤ m)
    {A : CubicTensor m n ℝ} (hB : CubicTensor.mixedCoeffMatrix A = 0) {q : Fin n → ℝ}
    {y : Fin (CubicTensor.monomialCount m n) → ℝ}
    (hy : IsLCPSolution (CubicTensor.auxMatrix A) (CubicTensor.auxVec m q) y) :
    IsLCPSolution (CubicTensor.auxMatrix A) (CubicTensor.auxVec m q)
      (CubicTensor.truncAuxVec n y) := by
  rw [isLCPSolution_iff] at hy ⊢
  obtain ⟨hy_nn, hw_nn, hcomp⟩ := hy
  have hmv := CubicTensor.auxMatrix_mulVec_truncAuxVec_of_mixedCoeffMatrix_eq_zero hm hB y
  refine ⟨fun j ↦ ?_, fun j ↦ by rw [hmv]; exact hw_nn j, fun j ↦ ?_⟩
  · simp only [CubicTensor.truncAuxVec_apply]
    split_ifs
    · exact hy_nn j
    · exact le_rfl
  · rw [hmv]
    simp only [CubicTensor.truncAuxVec_apply]
    split_ifs
    · exact hcomp j
    · exact zero_mul _

end TruncationLCP

end Complementarity

namespace CubicTensor

/-! ### Section 3: Five-way ω-uniqueness equivalence for vanishing mixed block -/

section OmegaUniquenessEquivalence

private lemma pow_rpow_inv_natCast {d : ℕ} (hd : d ≠ 0) {r : ℝ} (hr : 0 ≤ r) :
    (r ^ ((d : ℝ)⁻¹)) ^ d = r := by
  have hd_cast : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  rw [← Real.rpow_natCast (r ^ ((d : ℝ)⁻¹)) d, ← Real.rpow_mul hr,
    inv_mul_cancel₀ hd_cast, Real.rpow_one]

private lemma odd_sub_one_of_even {m : ℕ} (hm : 2 ≤ m) (heven : Even m) : Odd (m - 1) := by
  obtain ⟨k, rfl⟩ := heven
  exact ⟨k - 1, by omega⟩

private lemma exists_pow_odd_eq {d : ℕ} (hd : d ≠ 0) (hodd : Odd d) (r : ℝ) :
    ∃ x : ℝ, x ^ d = r := by
  rcases le_total 0 r with hr | hr
  · exact ⟨r ^ ((d : ℝ)⁻¹), pow_rpow_inv_natCast hd hr⟩
  · refine ⟨-((-r) ^ ((d : ℝ)⁻¹)), ?_⟩
    rw [hodd.neg_pow, pow_rpow_inv_natCast hd (neg_nonneg.mpr hr), neg_neg]

private lemma isTCPSolution_of_isLCPSolution_auxMatrix_of_mixedCoeffMatrix_eq_zero {m n : ℕ}
    (hm : 2 ≤ m) {A : CubicTensor m n ℝ} (hB : mixedCoeffMatrix A = 0) {q : Fin n → ℝ}
    {y : Fin (monomialCount m n) → ℝ}
    (hy : Complementarity.IsLCPSolution (auxMatrix A) (auxVec m q) y) :
    ∃ x : Fin n → ℝ, Complementarity.IsTCPSolution A q x ∧
      ∀ i : Fin n, A.vecContract x i = (auxMatrix A *ᵥ y) (Fin.castLE (le_monomialCount hm) i) := by
  let yBar : Fin (monomialCount m n) → ℝ := truncAuxVec n y
  have hyBar : Complementarity.IsLCPSolution (auxMatrix A) (auxVec m q) yBar :=
    Complementarity.isLCPSolution_auxMatrix_truncAuxVec hm hB hy
  rw [Complementarity.isLCPSolution_iff] at hyBar
  obtain ⟨hyBar_nn, hwBar_nn, hcompBar⟩ := hyBar
  have hd : m - 1 ≠ 0 := by omega
  let x : Fin n → ℝ := fun i ↦
    (yBar (Fin.castLE (le_monomialCount hm) i)) ^ (((m - 1 : ℕ) : ℝ)⁻¹)
  have hx_nn : ∀ i : Fin n, 0 ≤ x i := fun i ↦
    Real.rpow_nonneg (hyBar_nn (Fin.castLE (le_monomialCount hm) i)) _
  have hx_pow : ∀ i : Fin n, x i ^ (m - 1) = yBar (Fin.castLE (le_monomialCount hm) i) :=
    fun i ↦ pow_rpow_inv_natCast hd (hyBar_nn (Fin.castLE (le_monomialCount hm) i))
  have hmv_eq : ∀ i : Fin n,
      A.vecContract x i = (auxMatrix A *ᵥ y) (Fin.castLE (le_monomialCount hm) i) := fun i ↦ by
    rw [vecContract_eq_majorizationMatrix_mulVec_of_mixedCoeffMatrix_eq_zero hm hB x,
      show (fun k ↦ x k ^ (m - 1)) = fun k ↦ yBar (Fin.castLE (le_monomialCount hm) k) from
        funext hx_pow,
      ← auxMatrix_mulVec_castLE_of_mixedCoeffMatrix_eq_zero hm hB yBar i,
      auxMatrix_mulVec_truncAuxVec_of_mixedCoeffMatrix_eq_zero hm hB y]
  have hmvBar_eq : ∀ i : Fin n,
      (A.vecContract x + q) i =
        (auxMatrix A *ᵥ yBar + auxVec m q) (Fin.castLE (le_monomialCount hm) i) := fun i ↦ by
    rw [Pi.add_apply, Pi.add_apply, hmv_eq i,
      auxMatrix_mulVec_truncAuxVec_of_mixedCoeffMatrix_eq_zero hm hB y, auxVec_castLE hm]
  refine ⟨x, ?_, hmv_eq⟩
  rw [Complementarity.isTCPSolution_iff]
  refine ⟨hx_nn, fun i ↦ by rw [hmvBar_eq i]; exact hwBar_nn _, fun i ↦ ?_⟩
  have hci := hcompBar (Fin.castLE (le_monomialCount hm) i)
  rw [← hx_pow i, ← hmvBar_eq i] at hci
  rcases mul_eq_zero.mp hci with hpow0 | hw0
  · rw [(pow_eq_zero_iff hd).mp hpow0, zero_mul]
  · rw [hw0, mul_zero]

/-- For `2 ≤ m` and `mixedCoeffMatrix A = 0`, the auxiliary problem `LCP(auxMatrix A, auxVec m q)`
has a `w`-unique solution if and only if `TCP(q, A)` has an `ω`-unique solution. -/
theorem hasWUniqueLCPSolution_auxMatrix_auxVec_iff_hasWUniqueTCPSolution {m n : ℕ}
    (hm : 2 ≤ m) {A : CubicTensor m n ℝ} (hB : mixedCoeffMatrix A = 0) (q : Fin n → ℝ) :
    Complementarity.HasWUniqueLCPSolution (auxMatrix A) (auxVec m q) ↔
      Complementarity.HasWUniqueTCPSolution A q := by
  refine ⟨Complementarity.hasWUniqueTCPSolution_of_hasWUniqueLCPSolution_auxMatrix hm,
    fun hTCP ↦ ?_⟩
  rw [Complementarity.hasWUniqueLCPSolution_iff_mulVec_eq]
  intro y₁ y₂ hy₁ hy₂
  obtain ⟨x₁, hx₁, hmv₁⟩ :=
    isTCPSolution_of_isLCPSolution_auxMatrix_of_mixedCoeffMatrix_eq_zero hm hB hy₁
  obtain ⟨x₂, hx₂, hmv₂⟩ :=
    isTCPSolution_of_isLCPSolution_auxMatrix_of_mixedCoeffMatrix_eq_zero hm hB hy₂
  have hslack :=
    (Complementarity.hasWUniqueTCPSolution_iff_forall_isTCPSolution.mp hTCP) x₁ x₂ hx₁ hx₂
  ext j
  by_cases hj : j.val < n
  · let i : Fin n := ⟨j.val, hj⟩
    have hjeq : j = Fin.castLE (le_monomialCount hm) i := Fin.ext rfl
    have hi := congrFun hslack i
    simp only [Pi.add_apply, add_left_inj] at hi
    rw [hjeq, ← hmv₁ i, ← hmv₂ i, hi]
  · have hjle : n ≤ j.val := Nat.not_lt.mp hj
    rw [auxMatrix_mulVec_of_le A y₁ hjle, auxMatrix_mulVec_of_le A y₂ hjle]

/-- For `2 ≤ m` and `mixedCoeffMatrix A = 0`, `LCP(auxMatrix A, auxVec m q)` has a `w`-unique
solution for every `q : Fin n → ℝ` if and only if `LCP(auxMatrix A, p)` has a `w`-unique solution
for every `p : Fin (monomialCount m n) → ℝ`. -/
theorem forall_hasWUniqueLCPSolution_auxMatrix_auxVec_iff {m n : ℕ} (hm : 2 ≤ m)
    {A : CubicTensor m n ℝ} (hB : mixedCoeffMatrix A = 0) :
    (∀ q : Fin n → ℝ, Complementarity.HasWUniqueLCPSolution (auxMatrix A) (auxVec m q)) ↔
      ∀ p : Fin (monomialCount m n) → ℝ, Complementarity.HasWUniqueLCPSolution (auxMatrix A) p := by
  refine ⟨fun hq p ↦ ?_, fun hp q ↦ hp (auxVec m q)⟩
  rw [Complementarity.hasWUniqueLCPSolution_iff_mulVec_eq]
  intro z₁ z₂ hz₁ hz₂
  let q : Fin n → ℝ := fun i ↦ p (Fin.castLE (le_monomialCount hm) i)
  have htrunc_sol : ∀ {z : Fin (monomialCount m n) → ℝ},
      Complementarity.IsLCPSolution (auxMatrix A) p z →
        Complementarity.IsLCPSolution (auxMatrix A) (auxVec m q) (truncAuxVec n z) := by
    intro z hz
    rw [Complementarity.isLCPSolution_iff] at hz ⊢
    obtain ⟨hz_nn, hw_nn, hcomp⟩ := hz
    have hmv := auxMatrix_mulVec_truncAuxVec_of_mixedCoeffMatrix_eq_zero hm hB z
    refine ⟨fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_⟩
    · simp only [truncAuxVec_apply]
      split_ifs
      · exact hz_nn j
      · exact le_rfl
    · rw [hmv]
      by_cases hj : j.val < n
      · let i : Fin n := ⟨j.val, hj⟩
        have hjeq : j = Fin.castLE (le_monomialCount hm) i := Fin.ext rfl
        rw [hjeq, Pi.add_apply, auxVec_castLE hm]
        exact hw_nn (Fin.castLE (le_monomialCount hm) i)
      · have hjle : n ≤ j.val := Nat.not_lt.mp hj
        rw [Pi.add_apply, auxMatrix_mulVec_of_le A z hjle, auxVec_of_le q hjle, add_zero]
    · rw [hmv]
      by_cases hj : j.val < n
      · let i : Fin n := ⟨j.val, hj⟩
        have hjeq : j = Fin.castLE (le_monomialCount hm) i := Fin.ext rfl
        rw [hjeq, truncAuxVec_apply]
        simp only [Fin.val_castLE, i.isLt, ↓reduceIte, Pi.add_apply, auxVec_castLE hm]
        simpa only [Pi.add_apply] using hcomp (Fin.castLE (le_monomialCount hm) i)
      · simp [truncAuxVec_apply, hj]
  have heq := (Complementarity.hasWUniqueLCPSolution_iff_mulVec_eq.mp (hq q))
    (truncAuxVec n z₁) (truncAuxVec n z₂) (htrunc_sol hz₁) (htrunc_sol hz₂)
  rwa [auxMatrix_mulVec_truncAuxVec_of_mixedCoeffMatrix_eq_zero hm hB z₁,
    auxMatrix_mulVec_truncAuxVec_of_mixedCoeffMatrix_eq_zero hm hB z₂] at heq

private lemma isColAdequate_majorizationMatrix_of_isColAdequate_of_mixedCoeffMatrix_eq_zero
    {m n : ℕ} (hm : 2 ≤ m) (heven : Even m) {A : CubicTensor m n ℝ}
    (hB : mixedCoeffMatrix A = 0) (hA : IsColAdequate A) :
    (majorizationMatrix A).IsColAdequate := by
  have hweak : IsWeakColAdequate A :=
    (isWeakColAdequate_iff_isColAdequate_of_even hm heven A).mpr hA
  have hodd : Odd (m - 1) := odd_sub_one_of_even hm heven
  have hd : m - 1 ≠ 0 := by omega
  rw [Matrix.isColAdequate_iff]
  intro z hz
  have hex : ∀ i : Fin n, ∃ t : ℝ, t ^ (m - 1) = z i :=
    fun i ↦ exists_pow_odd_eq hd hodd (z i)
  choose x hx using hex
  have hvc : A.vecContract x = majorizationMatrix A *ᵥ z := by
    rw [vecContract_eq_majorizationMatrix_mulVec_of_mixedCoeffMatrix_eq_zero hm hB x,
      show (fun k ↦ x k ^ (m - 1)) = z from funext hx]
  have hx_le : ∀ i : Fin n, x i ^ (m - 1) * A.vecContract x i ≤ 0 := fun i ↦ by
    rw [hx i, hvc]
    exact hz i
  rw [← hvc]
  exact hweak x hx_le

/-- Five-way equivalence for an even-order real cubic tensor `A` (`2 ≤ m`, `Even m`) with
vanishing mixed-monomial block `mixedCoeffMatrix A = 0`:
1. `(majorizationMatrix A).IsColAdequate`;
2. `(auxMatrix A).IsColAdequate`;
3. `IsColAdequate A`;
4. `∀ q, Complementarity.HasWUniqueLCPSolution (auxMatrix A) (auxVec m q)`;
5. `∀ q, Complementarity.HasWUniqueTCPSolution A q`. -/
theorem tfae_omegaUniqueness_of_mixedCoeffMatrix_eq_zero {m n : ℕ} (hm : 2 ≤ m) (heven : Even m)
    {A : CubicTensor m n ℝ} (hB : mixedCoeffMatrix A = 0) :
    [(majorizationMatrix A).IsColAdequate,
      (auxMatrix A).IsColAdequate,
      IsColAdequate A,
      ∀ q : Fin n → ℝ, Complementarity.HasWUniqueLCPSolution (auxMatrix A) (auxVec m q),
      ∀ q : Fin n → ℝ, Complementarity.HasWUniqueTCPSolution A q].TFAE := by
  tfae_have 1 ↔ 2 := by rw [isColAdequate_auxMatrix_iff hm A]; simp [hB]
  tfae_have 2 → 3 := isColAdequate_of_isColAdequate_auxMatrix hm heven
  tfae_have 3 → 1 :=
    isColAdequate_majorizationMatrix_of_isColAdequate_of_mixedCoeffMatrix_eq_zero hm heven hB
  tfae_have 2 ↔ 4 :=
    (Matrix.isColAdequate_iff_forall_hasWUniqueLCPSolution (auxMatrix A)).trans
      (forall_hasWUniqueLCPSolution_auxMatrix_auxVec_iff hm hB).symm
  tfae_have 4 ↔ 5 :=
    forall_congr' (hasWUniqueLCPSolution_auxMatrix_auxVec_iff_hasWUniqueTCPSolution hm hB)
  tfae_finish

/-- For an even-order real cubic tensor `A` (`2 ≤ m`, `Even m`) with `mixedCoeffMatrix A = 0`,
`A` is column adequate if and only if `TCP(q, A)` has an `ω`-unique solution for every
`q : Fin n → ℝ`. -/
theorem isColAdequate_iff_forall_hasWUniqueTCPSolution_of_mixedCoeffMatrix_eq_zero
    {m n : ℕ} (hm : 2 ≤ m) (heven : Even m) {A : CubicTensor m n ℝ}
    (hB : mixedCoeffMatrix A = 0) :
    IsColAdequate A ↔ ∀ q : Fin n → ℝ, Complementarity.HasWUniqueTCPSolution A q :=
  (tfae_omegaUniqueness_of_mixedCoeffMatrix_eq_zero hm heven hB).out 3 5

/-- For an even-order real cubic tensor `A` (`2 ≤ m`, `Even m`) with `mixedCoeffMatrix A = 0`,
the majorization matrix `majorizationMatrix A` is column adequate if and only if `TCP(q, A)` has
an `ω`-unique solution for every `q : Fin n → ℝ`. -/
theorem
    isColAdequate_majorizationMatrix_iff_hasWUniqueTCP_of_mixedCoeffMatrix_eq_zero
    {m n : ℕ} (hm : 2 ≤ m) (heven : Even m) {A : CubicTensor m n ℝ}
    (hB : mixedCoeffMatrix A = 0) :
    (majorizationMatrix A).IsColAdequate ↔
      ∀ q : Fin n → ℝ, Complementarity.HasWUniqueTCPSolution A q :=
  (tfae_omegaUniqueness_of_mixedCoeffMatrix_eq_zero hm heven hB).out 1 5

end OmegaUniquenessEquivalence

/-! ### Section 4: Row-diagonal column adequacy and ω-uniqueness characterizations -/

section RowDiagonal

/-- For `2 ≤ m`, every row-diagonal real cubic tensor has vanishing mixed-monomial coefficient
matrix `mixedCoeffMatrix A = 0`. -/
theorem IsRowDiagonal.mixedCoeffMatrix_eq_zero {m n : ℕ} (hm : 2 ≤ m)
    {A : CubicTensor m n ℝ} (hA : IsRowDiagonal A) : mixedCoeffMatrix A = 0 := by
  have hm₀ : 0 < m := Nat.zero_lt_two.trans_le hm
  ext i k
  have hk : n + k.val < monomialCount m n := Nat.add_lt_of_lt_sub' k.isLt
  simp only [mixedCoeffMatrix_apply, hk, ↓reduceDIte, Matrix.zero_apply, coeffMatrix_apply]
  set α : Fin n → ℕ := (mgloBasisEquiv m n ⟨n + k.val, hk⟩).1
  have htwo : HasAtLeastTwoNonzero α :=
    hasAtLeastTwoNonzero_mgloBasisEquiv_of_le hm (Nat.le_add_right n k.val)
  have hcard : 1 < (Finset.univ.filter fun c : Fin n ↦ α c ≠ 0).card := by
    have h2 := (hasAtLeastTwoNonzero_iff α).mp htwo
    omega
  obtain ⟨c₁, c₂, hc₁, hc₂, hc₁₂⟩ := Finset.one_lt_card_iff.mp hcard
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc₁ hc₂
  simp only [monomialCoeff_apply, hm₀, ↓reduceDIte]
  refine Finset.sum_eq_zero fun idx _ ↦ ?_
  split_ifs with hcond
  · have hpos₁ : 0 < ((Finset.univ.erase ⟨0, hm₀⟩).filter fun l ↦ idx l = c₁).card := by
      rw [hcond.2 c₁]
      exact Nat.pos_of_ne_zero hc₁
    have hpos₂ : 0 < ((Finset.univ.erase ⟨0, hm₀⟩).filter fun l ↦ idx l = c₂).card := by
      rw [hcond.2 c₂]
      exact Nat.pos_of_ne_zero hc₂
    obtain ⟨l₁, hl₁⟩ := Finset.card_pos.mp hpos₁
    obtain ⟨l₂, hl₂⟩ := Finset.card_pos.mp hpos₂
    rcases Finset.mem_filter.mp hl₁ with ⟨hl₁_er, hidx₁⟩
    rcases Finset.mem_filter.mp hl₂ with ⟨hl₂_er, hidx₂⟩
    have hl₁_pos : 0 < l₁.val :=
      Nat.pos_of_ne_zero fun hv ↦ (Finset.mem_erase.mp hl₁_er).1 (Fin.ext hv)
    have hl₂_pos : 0 < l₂.val :=
      Nat.pos_of_ne_zero fun hv ↦ (Finset.mem_erase.mp hl₂_er).1 (Fin.ext hv)
    exact (isRowDiagonal_iff A).mp hA idx l₁ l₂ hl₁_pos hl₂_pos
      (by rw [hidx₁, hidx₂]; exact hc₁₂)
  · rfl

/-- An even-order row-diagonal real cubic tensor `A` (`2 ≤ m`, `Even m`) is column adequate if and
only if its majorization matrix `majorizationMatrix A` is column adequate. -/
theorem IsRowDiagonal.isColAdequate_iff_isColAdequate_majorizationMatrix {m n : ℕ}
    (hm : 2 ≤ m) (heven : Even m) {A : CubicTensor m n ℝ} (hA : IsRowDiagonal A) :
    IsColAdequate A ↔ (majorizationMatrix A).IsColAdequate :=
  (tfae_omegaUniqueness_of_mixedCoeffMatrix_eq_zero hm heven (hA.mixedCoeffMatrix_eq_zero hm)).out
    3 1

/-- For any row-diagonal real cubic tensor `A` of order `m ≥ 2` and any `q : Fin n → ℝ`,
`TCP(q, A)` has an `ω`-unique solution if and only if `LCP(majorizationMatrix A, q)` has a
`w`-unique solution. -/
theorem IsRowDiagonal.hasWUniqueTCPSolution_iff_hasWUniqueLCPSolution_majorizationMatrix {m n : ℕ}
    (hm : 2 ≤ m) {A : CubicTensor m n ℝ} (hA : IsRowDiagonal A) (q : Fin n → ℝ) :
    Complementarity.HasWUniqueTCPSolution A q ↔
      Complementarity.HasWUniqueLCPSolution (majorizationMatrix A) q := by
  have hd : m - 1 ≠ 0 := by omega
  rw [Complementarity.hasWUniqueTCPSolution_iff_forall_isTCPSolution,
    Complementarity.hasWUniqueLCPSolution_iff]
  constructor
  · intro hTCP z₁ z₂ hz₁ hz₂
    have hlift : ∀ {z : Fin n → ℝ}, Complementarity.IsLCPSolution (majorizationMatrix A) q z →
        ∃ x : Fin n → ℝ, Complementarity.IsTCPSolution A q x ∧
          A.vecContract x = majorizationMatrix A *ᵥ z := by
      intro z hz
      rw [Complementarity.isLCPSolution_iff] at hz
      obtain ⟨hz_nn, hw_nn, hcomp⟩ := hz
      let x : Fin n → ℝ := fun i ↦ (z i) ^ (((m - 1 : ℕ) : ℝ)⁻¹)
      have hx_nn : ∀ i : Fin n, 0 ≤ x i := fun i ↦ Real.rpow_nonneg (hz_nn i) _
      have hx_pow : ∀ i : Fin n, x i ^ (m - 1) = z i :=
        fun i ↦ pow_rpow_inv_natCast hd (hz_nn i)
      have hvc : A.vecContract x = majorizationMatrix A *ᵥ z := by
        rw [hA.vecContract_eq_mulVec_powVec hm x]
        congr 1
        ext i
        simpa [powVec_apply] using hx_pow i
      refine ⟨x, ?_, hvc⟩
      rw [Complementarity.isTCPSolution_iff, hvc]
      refine ⟨hx_nn, hw_nn, fun i ↦ ?_⟩
      have hci := hcomp i
      rw [← hx_pow i] at hci
      rcases mul_eq_zero.mp hci with hpow0 | hw0
      · rw [(pow_eq_zero_iff hd).mp hpow0, zero_mul]
      · rw [hw0, mul_zero]
    obtain ⟨x₁, hx₁, hvc₁⟩ := hlift hz₁
    obtain ⟨x₂, hx₂, hvc₂⟩ := hlift hz₂
    rw [← hvc₁, ← hvc₂]
    exact hTCP x₁ x₂ hx₁ hx₂
  · intro hLCP x₁ x₂ hx₁ hx₂
    have hpow_sol : ∀ {x : Fin n → ℝ}, Complementarity.IsTCPSolution A q x →
        Complementarity.IsLCPSolution (majorizationMatrix A) q (powVec (m - 1) x) := by
      intro x hx
      rw [Complementarity.isTCPSolution_iff] at hx
      obtain ⟨hx_nn, hw_nn, hcomp⟩ := hx
      rw [Complementarity.isLCPSolution_iff, ← hA.vecContract_eq_mulVec_powVec hm x]
      refine ⟨fun i ↦ pow_nonneg (hx_nn i) _, hw_nn, fun i ↦ ?_⟩
      rw [powVec_apply, show m - 1 = (m - 2) + 1 by omega, pow_succ, mul_assoc, hcomp i, mul_zero]
    have heq := hLCP (powVec (m - 1) x₁) (powVec (m - 1) x₂) (hpow_sol hx₁) (hpow_sol hx₂)
    rwa [← hA.vecContract_eq_mulVec_powVec hm x₁, ← hA.vecContract_eq_mulVec_powVec hm x₂] at heq

/-- Three-way equivalence for an even-order row-diagonal real cubic tensor `A` (`2 ≤ m`,
`Even m`):
1. `(majorizationMatrix A).IsColAdequate`;
2. `IsColAdequate A`;
3. `∀ q, Complementarity.HasWUniqueTCPSolution A q`. -/
theorem IsRowDiagonal.tfae_omegaUniqueness {m n : ℕ} (hm : 2 ≤ m) (heven : Even m)
    {A : CubicTensor m n ℝ} (hA : IsRowDiagonal A) :
    [(majorizationMatrix A).IsColAdequate,
      IsColAdequate A,
      ∀ q : Fin n → ℝ, Complementarity.HasWUniqueTCPSolution A q].TFAE := by
  have htfae :=
    tfae_omegaUniqueness_of_mixedCoeffMatrix_eq_zero hm heven (hA.mixedCoeffMatrix_eq_zero hm)
  tfae_have 1 ↔ 2 := htfae.out 1 3
  tfae_have 2 ↔ 3 := htfae.out 3 5
  tfae_finish

/-- An even-order row-diagonal real cubic tensor `A` (`2 ≤ m`, `Even m`) is column adequate if and
only if `TCP(q, A)` has an `ω`-unique solution for every `q : Fin n → ℝ`. -/
theorem IsRowDiagonal.isColAdequate_iff_forall_hasWUniqueTCPSolution {m n : ℕ}
    (hm : 2 ≤ m) (heven : Even m) {A : CubicTensor m n ℝ} (hA : IsRowDiagonal A) :
    IsColAdequate A ↔ ∀ q : Fin n → ℝ, Complementarity.HasWUniqueTCPSolution A q :=
  (hA.tfae_omegaUniqueness hm heven).out 2 3

/-- For an even-order row-diagonal real cubic tensor `A` (`2 ≤ m`, `Even m`), the majorization
matrix `(majorizationMatrix A)` is column adequate if and only if `TCP(q, A)` has an `ω`-unique
solution for every `q : Fin n → ℝ`. -/
theorem IsRowDiagonal.isColAdequate_majorizationMatrix_iff_forall_hasWUniqueTCPSolution {m n : ℕ}
    (hm : 2 ≤ m) (heven : Even m) {A : CubicTensor m n ℝ} (hA : IsRowDiagonal A) :
    (majorizationMatrix A).IsColAdequate ↔
      ∀ q : Fin n → ℝ, Complementarity.HasWUniqueTCPSolution A q :=
  (hA.tfae_omegaUniqueness hm heven).out 1 3

end RowDiagonal

/-! ### Section 5: Non-degenerate intended-domain witnesses in order 4, dimension 2 -/

section Witnesses

private lemma vec4_eq_iff {α : Type*} (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : α) :
    (![a₁, b₁, c₁, d₁] : Fin 4 → α) = ![a₂, b₂, c₂, d₂] ↔
      a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ ∧ d₁ = d₂ := by
  refine ⟨fun h ↦ ⟨congrFun h 0, congrFun h 1, congrFun h 2, congrFun h 3⟩, ?_⟩
  rintro ⟨rfl, rfl, rfl, rfl⟩
  rfl

/-- Non-row-diagonal order-`4`, dimension-`2` real cubic tensor with entries `a_{0000} = 1`,
`a_{1111} = 1`, `a_{0111} = -1`, `a_{1000} = -1`, `a_{0010} = 3`, `a_{0001} = -2`,
`a_{0100} = -1`, and `0` elsewhere, whose mixed-monomial block vanishes by off-diagonal
cancellation (`3 + (-2) + (-1) = 0`) and whose majorization matrix is `![![1, -1], ![-1, 1]]`. -/
def omegaUniqueNonRowDiagTensor : CubicTensor 4 2 ℝ :=
  fun idx ↦
    if idx = ![0, 0, 0, 0] then 1
    else if idx = ![1, 1, 1, 1] then 1
    else if idx = ![0, 1, 1, 1] then -1
    else if idx = ![1, 0, 0, 0] then -1
    else if idx = ![0, 0, 1, 0] then 3
    else if idx = ![0, 0, 0, 1] then -2
    else if idx = ![0, 1, 0, 0] then -1
    else 0

/-- Definitional expansion of `CubicTensor.omegaUniqueNonRowDiagTensor`. -/
theorem omegaUniqueNonRowDiagTensor_def :
    omegaUniqueNonRowDiagTensor = fun idx ↦
      if idx = ![0, 0, 0, 0] then 1
      else if idx = ![1, 1, 1, 1] then 1
      else if idx = ![0, 1, 1, 1] then -1
      else if idx = ![1, 0, 0, 0] then -1
      else if idx = ![0, 0, 1, 0] then 3
      else if idx = ![0, 0, 0, 1] then -2
      else if idx = ![0, 1, 0, 0] then -1
      else 0 :=
  rfl

@[simp, grind =]
theorem omegaUniqueNonRowDiagTensor_apply (idx : Fin 4 → Fin 2) :
    omegaUniqueNonRowDiagTensor idx =
      if idx = ![0, 0, 0, 0] then 1
      else if idx = ![1, 1, 1, 1] then 1
      else if idx = ![0, 1, 1, 1] then -1
      else if idx = ![1, 0, 0, 0] then -1
      else if idx = ![0, 0, 1, 0] then 3
      else if idx = ![0, 0, 0, 1] then -2
      else if idx = ![0, 1, 0, 0] then -1
      else 0 :=
  rfl

/-- `CubicTensor.omegaUniqueNonRowDiagTensor` is not row diagonal (witnessed by `a_{0010} = 3`). -/
theorem not_isRowDiagonal_omegaUniqueNonRowDiagTensor :
    ¬ IsRowDiagonal omegaUniqueNonRowDiagTensor := by
  rw [isRowDiagonal_iff]
  intro h
  have h0 := h ![0, 0, 1, 0] 1 2 (by decide) (by decide) (by decide)
  simp only [omegaUniqueNonRowDiagTensor_apply, vec4_eq_iff, Fin.isValue] at h0
  norm_num at h0

/-- The majorization matrix of `CubicTensor.omegaUniqueNonRowDiagTensor` is
`Matrix.of ![![1, -1], ![-1, 1]]`. -/
theorem majorizationMatrix_omegaUniqueNonRowDiagTensor :
    majorizationMatrix omegaUniqueNonRowDiagTensor = Matrix.of ![![1, -1], ![-1, 1]] := by
  have heq : ∀ i j : Fin 2,
      (fun k : Fin 4 ↦ if k.val = 0 then i else j) = ![i, j, j, j] := fun i j ↦
    funext fun k ↦ by fin_cases k <;> rfl
  ext i j
  fin_cases i <;> fin_cases j <;>
    (rw [majorizationMatrix_apply, heq]
     simp only [omegaUniqueNonRowDiagTensor_apply, vec4_eq_iff, Fin.isValue]
     norm_num)

private lemma monomialCoeff_omegaUniqueNonRowDiagTensor_mixed (i : Fin 2)
    {α : Fin 2 → ℕ} (hsum : ∑ c : Fin 2, α c = 3) (htwo : HasAtLeastTwoNonzero α) :
    monomialCoeff omegaUniqueNonRowDiagTensor i α = 0 := by
  have hnotp : ¬ IsPurePower α := hasAtLeastTwoNonzero_iff_not_isPurePower.mp htwo
  have hsum2 : α 0 + α 1 = 3 := by rwa [Fin.sum_univ_two] at hsum
  have hne0 : α 0 ≠ 0 := fun h0 ↦ hnotp fun c ↦ by
    rw [Fin.sum_univ_two, hsum2]; fin_cases c <;> simp only [Fin.zero_eta, Fin.mk_one] <;> omega
  have hne1 : α 1 ≠ 0 := fun h1 ↦ hnotp fun c ↦ by
    rw [Fin.sum_univ_two, hsum2]; fin_cases c <;> simp only [Fin.zero_eta, Fin.mk_one] <;> omega
  have hα : α = ![2, 1] ∨ α = ![1, 2] := by
    rcases (by omega : (α 0 = 2 ∧ α 1 = 1) ∨ (α 0 = 1 ∧ α 1 = 2)) with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · exact Or.inl (funext fun c ↦ by fin_cases c <;> assumption)
    · exact Or.inr (funext fun c ↦ by fin_cases c <;> assumption)
  let e : (Fin 2 × Fin 2 × Fin 2 × Fin 2) ≃ (Fin 4 → Fin 2) :=
    { toFun := fun p ↦ ![p.1, p.2.1, p.2.2.1, p.2.2.2]
      invFun := fun idx ↦ (idx 0, idx 1, idx 2, idx 3)
      left_inv := fun ⟨_, _, _, _⟩ ↦ rfl
      right_inv := fun idx ↦ funext fun l ↦ by fin_cases l <;> rfl }
  have hcard3 : ∀ (idx : Fin 4 → Fin 2) (c : Fin 2),
      ((Finset.univ.erase (0 : Fin 4)).filter fun l ↦ idx l = c).card =
        (if idx 1 = c then 1 else 0) + (if idx 2 = c then 1 else 0) +
          (if idx 3 = c then 1 else 0) := by decide
  rw [monomialCoeff_apply]
  simp only [Nat.zero_lt_succ, ↓reduceDIte, show (⟨0, Nat.zero_lt_succ 3⟩ : Fin 4) = 0 from rfl,
    hcard3, ← Equiv.sum_comp e]
  rcases hα with rfl | rfl <;> fin_cases i <;>
    (simp only [Fintype.sum_prod_type, Fin.sum_univ_two, e, Equiv.coe_fn_mk, Fin.forall_fin_two,
       omegaUniqueNonRowDiagTensor_apply, vec4_eq_iff, Fin.isValue]
     norm_num)

/-- The mixed-monomial coefficient matrix of `CubicTensor.omegaUniqueNonRowDiagTensor` vanishes. -/
theorem mixedCoeffMatrix_omegaUniqueNonRowDiagTensor :
    mixedCoeffMatrix omegaUniqueNonRowDiagTensor = 0 := by
  ext i k
  have hk : 2 + k.val < monomialCount 4 2 := Nat.add_lt_of_lt_sub' k.isLt
  simp only [mixedCoeffMatrix_apply, hk, ↓reduceDIte, Matrix.zero_apply, coeffMatrix_apply]
  exact monomialCoeff_omegaUniqueNonRowDiagTensor_mixed i
    (mgloBasisEquiv 4 2 ⟨2 + k.val, hk⟩).2
    (hasAtLeastTwoNonzero_mgloBasisEquiv_of_le (by decide : 2 ≤ 4) (Nat.le_add_right 2 k.val))

/-- `CubicTensor.omegaUniqueNonRowDiagTensor` is not a `P`-tensor (witnessed at `![1, 1]`). -/
theorem not_isPTensor_omegaUniqueNonRowDiagTensor :
    ¬ omegaUniqueNonRowDiagTensor.IsPTensor := by
  rw [isPTensor_iff]
  intro hP
  have hne : (![(1 : ℝ), 1] : Fin 2 → ℝ) ≠ 0 := fun h ↦ by
    have := congrFun h 0; norm_num at this
  obtain ⟨i, hi⟩ := hP ![1, 1] hne
  rw [vecContract_eq_majorizationMatrix_mulVec_of_mixedCoeffMatrix_eq_zero (by decide : 2 ≤ 4)
    mixedCoeffMatrix_omegaUniqueNonRowDiagTensor,
    majorizationMatrix_omegaUniqueNonRowDiagTensor] at hi
  fin_cases i <;> (simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hi; norm_num at hi)

/-- The majorization matrix of `CubicTensor.omegaUniqueNonRowDiagTensor` is column adequate. -/
theorem isColAdequate_majorizationMatrix_omegaUniqueNonRowDiagTensor :
    (majorizationMatrix omegaUniqueNonRowDiagTensor).IsColAdequate := by
  rw [majorizationMatrix_omegaUniqueNonRowDiagTensor, ← Matrix.colAdequateNonPMatrix_def]
  exact Matrix.isColAdequate_colAdequateNonPMatrix

/-- The auxiliary matrix of `CubicTensor.omegaUniqueNonRowDiagTensor` is column adequate. -/
theorem isColAdequate_auxMatrix_omegaUniqueNonRowDiagTensor :
    (auxMatrix omegaUniqueNonRowDiagTensor).IsColAdequate :=
  (isColAdequate_auxMatrix_iff (by decide : 2 ≤ 4) _).mpr
    ⟨isColAdequate_majorizationMatrix_omegaUniqueNonRowDiagTensor,
      mixedCoeffMatrix_omegaUniqueNonRowDiagTensor⟩

/-- `CubicTensor.omegaUniqueNonRowDiagTensor` is a column adequate tensor. -/
theorem isColAdequate_omegaUniqueNonRowDiagTensor :
    IsColAdequate omegaUniqueNonRowDiagTensor :=
  isColAdequate_of_isColAdequate_auxMatrix (by decide : 2 ≤ 4) (by decide : Even 4)
    isColAdequate_auxMatrix_omegaUniqueNonRowDiagTensor

/-- For every `q : Fin 2 → ℝ`, `TCP(q, omegaUniqueNonRowDiagTensor)` has an `ω`-unique solution. -/
theorem hasWUniqueTCPSolution_omegaUniqueNonRowDiagTensor (q : Fin 2 → ℝ) :
    Complementarity.HasWUniqueTCPSolution omegaUniqueNonRowDiagTensor q :=
  (isColAdequate_iff_forall_hasWUniqueTCPSolution_of_mixedCoeffMatrix_eq_zero
    (by decide : 2 ≤ 4) (by decide : Even 4)
    mixedCoeffMatrix_omegaUniqueNonRowDiagTensor).mp
    isColAdequate_omegaUniqueNonRowDiagTensor q

/-- Row-diagonal, non-diagonal order-`4`, dimension-`2` real cubic tensor with entries
`a_{0000} = 1`, `a_{1111} = 1`, `a_{0111} = -1`, `a_{1000} = -1`, and `0` elsewhere. -/
def omegaUniqueRowDiagTensor : CubicTensor 4 2 ℝ :=
  fun idx ↦
    if idx = ![0, 0, 0, 0] then 1
    else if idx = ![1, 1, 1, 1] then 1
    else if idx = ![0, 1, 1, 1] then -1
    else if idx = ![1, 0, 0, 0] then -1
    else 0

/-- Definitional expansion of `CubicTensor.omegaUniqueRowDiagTensor`. -/
theorem omegaUniqueRowDiagTensor_def :
    omegaUniqueRowDiagTensor = fun idx ↦
      if idx = ![0, 0, 0, 0] then 1
      else if idx = ![1, 1, 1, 1] then 1
      else if idx = ![0, 1, 1, 1] then -1
      else if idx = ![1, 0, 0, 0] then -1
      else 0 :=
  rfl

@[simp, grind =]
theorem omegaUniqueRowDiagTensor_apply (idx : Fin 4 → Fin 2) :
    omegaUniqueRowDiagTensor idx =
      if idx = ![0, 0, 0, 0] then 1
      else if idx = ![1, 1, 1, 1] then 1
      else if idx = ![0, 1, 1, 1] then -1
      else if idx = ![1, 0, 0, 0] then -1
      else 0 :=
  rfl

/-- `CubicTensor.omegaUniqueRowDiagTensor` is row diagonal. -/
theorem isRowDiagonal_omegaUniqueRowDiagTensor : IsRowDiagonal omegaUniqueRowDiagTensor := by
  rw [isRowDiagonal_iff]
  intro idx j k hj hk hjk
  have hne : ∀ c : Fin 4 → Fin 2, c 1 = c 2 → c 2 = c 3 → idx ≠ c := fun c h12 h23 heq ↦ by
    have ha := congrFun heq j
    have hb := congrFun heq k
    fin_cases j <;> fin_cases k <;> simp_all
  simp [hne ![0, 0, 0, 0] rfl rfl, hne ![1, 1, 1, 1] rfl rfl,
    hne ![0, 1, 1, 1] rfl rfl, hne ![1, 0, 0, 0] rfl rfl]

/-- `CubicTensor.omegaUniqueRowDiagTensor` is not diagonal (witnessed by `a_{0111} = -1`). -/
theorem not_isDiagonal_omegaUniqueRowDiagTensor : ¬ omegaUniqueRowDiagTensor.IsDiagonal := by
  rw [isDiagonal_iff]
  intro h
  have h0 := h ![0, 1, 1, 1] 0 1 (by decide)
  simp only [omegaUniqueRowDiagTensor_apply, vec4_eq_iff, Fin.isValue] at h0
  norm_num at h0

/-- The majorization matrix of `CubicTensor.omegaUniqueRowDiagTensor` is
`Matrix.of ![![1, -1], ![-1, 1]]`. -/
theorem majorizationMatrix_omegaUniqueRowDiagTensor :
    majorizationMatrix omegaUniqueRowDiagTensor = Matrix.of ![![1, -1], ![-1, 1]] := by
  have heq : ∀ i j : Fin 2,
      (fun k : Fin 4 ↦ if k.val = 0 then i else j) = ![i, j, j, j] := fun i j ↦
    funext fun k ↦ by fin_cases k <;> rfl
  ext i j
  fin_cases i <;> fin_cases j <;>
    (rw [majorizationMatrix_apply, heq]
     simp only [omegaUniqueRowDiagTensor_apply, vec4_eq_iff, Fin.isValue]
     norm_num)

/-- `CubicTensor.omegaUniqueRowDiagTensor` is not a `P`-tensor (witnessed at `![1, 1]`). -/
theorem not_isPTensor_omegaUniqueRowDiagTensor : ¬ omegaUniqueRowDiagTensor.IsPTensor := by
  rw [isPTensor_iff]
  intro hP
  have hne : (![(1 : ℝ), 1] : Fin 2 → ℝ) ≠ 0 := fun h ↦ by
    have := congrFun h 0; norm_num at this
  obtain ⟨i, hi⟩ := hP ![1, 1] hne
  rw [isRowDiagonal_omegaUniqueRowDiagTensor.vecContract_eq_mulVec_powVec (by decide : 2 ≤ 4),
    majorizationMatrix_omegaUniqueRowDiagTensor] at hi
  fin_cases i <;>
    (simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, powVec_apply] at hi; norm_num at hi)

/-- `CubicTensor.omegaUniqueRowDiagTensor` is a column adequate tensor. -/
theorem isColAdequate_omegaUniqueRowDiagTensor : IsColAdequate omegaUniqueRowDiagTensor := by
  rw [isRowDiagonal_omegaUniqueRowDiagTensor.isColAdequate_iff_isColAdequate_majorizationMatrix
    (by decide : 2 ≤ 4) (by decide : Even 4), majorizationMatrix_omegaUniqueRowDiagTensor,
    ← Matrix.colAdequateNonPMatrix_def]
  exact Matrix.isColAdequate_colAdequateNonPMatrix

/-- For every `q : Fin 2 → ℝ`, `TCP(q, omegaUniqueRowDiagTensor)` has an `ω`-unique solution. -/
theorem hasWUniqueTCPSolution_omegaUniqueRowDiagTensor (q : Fin 2 → ℝ) :
    Complementarity.HasWUniqueTCPSolution omegaUniqueRowDiagTensor q :=
  (isRowDiagonal_omegaUniqueRowDiagTensor.isColAdequate_iff_forall_hasWUniqueTCPSolution
    (by decide : 2 ≤ 4) (by decide : Even 4)).mp isColAdequate_omegaUniqueRowDiagTensor q

end Witnesses

end CubicTensor

end arxiv_2203_08582

end Papers
