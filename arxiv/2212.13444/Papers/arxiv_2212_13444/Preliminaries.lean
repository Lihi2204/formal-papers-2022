module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Deb, A. K. Das, "Complementarity Problem
   With Nekrasov $Z$ tensor", arXiv:2212.13444, https://arxiv.org/abs/2212.13444. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.StructuredTensor.HTensor
public import PaperLib.LinearAlgebra.StructuredTensor.Nekrasov
public import PaperLib.Optimization.Complementarity.ErrorBound

/-!
# Preliminaries for Complementarity Problems and Nekrasov Tensors

Formalization of Sections 1 and 2 of R. Deb and A. K. Das, *Complementarity Problem With
Nekrasov $Z$ tensor* (`arXiv:2212.13444`): linear and tensor complementarity problems, $Z$-matrices,
Nekrasov and Nekrasov $Z$-matrices, tensor contractions and Shao's general product, $P$-tensors, row
subtensors, diagonal and quasi-strict diagonal dominance, eigenvalues and spectral radius,
$Z$-tensors, $M$-tensors, comparison tensors, $H$-tensors, Nekrasov tensors, and the foundational
theorems connecting Nekrasov tensors, nonsingular $H$-tensors, $P$-tensors, and TCP solubility.

## Main declarations

* `tcp_eq_iff`, `lcp_eq_iff`, `tcp_ofMatrix_iff_lcp`, `tcpSolutionSet_ofMatrix_eq_lcpSolutionSet`
* Matrix classes: `def2_1_isZMatrix_iff`, `def2_2_nekrasovLambda_zero`,
  `def2_2_nekrasovLambda_apply`, `def2_2_isNekrasovMatrix_iff`, `def2_3_isNekrasovZMatrix_iff`
* Tensor operations and classes: `vecContract_apply_eq`, `homogForm_apply_eq`, `shaoProd_apply_eq`,
  `def2_5_isPTensor_iff`, `def2_6_rowSubtensor_apply`, `def2_7_offDiagRowNormSum_eq`,
  `def2_7_isNormDiagDominant_iff`, `def2_7_isNormStrictlyDiagDominant_iff`,
  `def2_8_isQuasiStrictlyDiagDominant_iff`, `tensorEigenvalue_iff`, `spectralRadius_eq`,
  `def2_9_isZTensor_iff`, `def2_10_isMTensor_iff_pos_s`, `def2_10_isNonsingularMTensor_iff`,
  `def2_11_comparisonTensor_apply_const`, `def2_11_comparisonTensor_apply_ne`,
  `def2_12_isHTensor_iff`, `def2_12_isNonsingularHTensor_iff`, `def2_13_nekrasovLambda_zero`,
  `def2_13_nekrasovLambda_apply`, `def2_13_isNekrasovTensor_iff`
* Theorems 2.1–2.4: `thm2_1_isNonsingularHTensor_iff_isQuasiStrictlyDiagDominant`,
  `thm2_2_isNekrasovTensor_isNonsingularHTensor`, `thm2_3_isNonsingularHTensor_isPTensor`,
  `thm2_4_tcpSolutionSet_nonempty_and_isCompact`
* Erratum counterexamples: `erratum1_literal_formula_unsatisfiable`,
  `erratum1_no_sum_counterexample`

## Source correspondence

* `main.tex` (`arXiv:2212.13444`), Sections 1–2 (lines 212–397):
  - `\label{tensor comp equation}`, Definition 2.4 -> `tcp_eq_iff`
  - `\label{linear comp equation}` -> `lcp_eq_iff`, `tcp_ofMatrix_iff_lcp`,
    `tcpSolutionSet_ofMatrix_eq_lcpSolutionSet` (using `Complementarity.lcpSolutionSet`)
  - Definitions 2.1–2.3 -> `def2_1_isZMatrix_iff`, `def2_2_*`, `def2_3_isNekrasovZMatrix_iff`
  - Definitions 2.5–2.13 -> `def2_5_isPTensor_iff` through `def2_13_isNekrasovTensor_iff`
  - Theorem 2.1 ->
    `thm2_1_isNonsingularHTensor_iff_isQuasiStrictlyDiagDominant`
  - Theorem 2.2 ->
    `thm2_2_isNekrasovTensor_isNonsingularHTensor`
  - Theorem 2.3 ->
    `thm2_3_isNonsingularHTensor_isPTensor`
  - Theorem 2.4 -> `thm2_4_tcpSolutionSet_nonempty_and_isCompact`
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2212_13444

/-! ### Section 1: Tensor and Linear Complementarity Problems -/

section Complementarity

variable {m n : ℕ}

/-- Coordinate and dot-product characterization of `TCP(A, q)` using `CubicTensor.vecContract`. -/
theorem tcp_eq_iff (A : CubicTensor m n ℝ) (q x : Fin n → ℝ) :
    Complementarity.IsTCPSolution A q x ↔
      (∀ i, 0 ≤ x i) ∧ (∀ i, 0 ≤ (A.vecContract x + q) i) ∧
        x ⬝ᵥ (A.vecContract x + q) = 0 := by
  rw [Complementarity.isTCPSolution_iff_dotProduct_eq_zero, CubicTensor.vecContract_eq_tensorMulVec]

/-- Coordinate and dot-product characterization of `LCP(M, q)`. -/
theorem lcp_eq_iff (M : Matrix (Fin n) (Fin n) ℝ) (q u : Fin n → ℝ) :
    Complementarity.IsLCPSolution M q u ↔
      (∀ i, 0 ≤ u i) ∧ (∀ i, 0 ≤ (M *ᵥ u + q) i) ∧ u ⬝ᵥ (M *ᵥ u + q) = 0 :=
  Complementarity.isLCPSolution_iff_dotProduct_eq_zero

/-- For a matrix `M`, `TCP(CubicTensor.ofMatrix M, q)` coincides with `LCP(M, q)`. -/
theorem tcp_ofMatrix_iff_lcp (M : Matrix (Fin n) (Fin n) ℝ) (q u : Fin n → ℝ) :
    Complementarity.IsTCPSolution (CubicTensor.ofMatrix M) q u ↔
      Complementarity.IsLCPSolution M q u := by
  have hEq : CubicTensor.ofMatrix M = Complementarity.tensorOfMatrix M := by
    funext idx; rw [CubicTensor.ofMatrix_apply, Complementarity.tensorOfMatrix_apply]
  rw [hEq, Complementarity.isTCPSolution_tensorOfMatrix_iff_isLCPSolution]

/-- The TCP solution set of `CubicTensor.ofMatrix M` equals
`Complementarity.lcpSolutionSet M q`. -/
theorem tcpSolutionSet_ofMatrix_eq_lcpSolutionSet (M : Matrix (Fin n) (Fin n) ℝ)
    (q : Fin n → ℝ) :
    Complementarity.tcpSolutionSet (CubicTensor.ofMatrix M) q =
      Complementarity.lcpSolutionSet M q := by
  ext u
  rw [Complementarity.mem_tcpSolutionSet, Complementarity.mem_lcpSolutionSet_iff,
    tcp_ofMatrix_iff_lcp]

end Complementarity

/-! ### Section 2: Matrix Preliminaries (Definitions 2.1–2.3) -/

section MatrixDefs

variable {n : ℕ}

/-- Definition 2.1: A real square matrix is a $Z$-matrix iff all off-diagonal entries are
nonpositive. -/
theorem def2_1_isZMatrix_iff (A : Matrix (Fin n) (Fin n) ℝ) :
    A.IsZMatrix ↔ ∀ i j : Fin n, i ≠ j → A i j ≤ 0 :=
  Matrix.isZMatrix_iff

/-- Definition 2.2 (base row): `M.nekrasovLambda 0` equals the off-diagonal row norm sum. -/
theorem def2_2_nekrasovLambda_zero {R : Type*} [Norm R] (hn : 0 < n)
    (M : Matrix (Fin n) (Fin n) R) :
    M.nekrasovLambda ⟨0, hn⟩ = M.offDiagRowSum ⟨0, hn⟩ :=
  Matrix.nekrasovLambda_zero hn M

/-- Definition 2.2 (recursive step): exact formula for `M.nekrasovLambda i`. -/
theorem def2_2_nekrasovLambda_apply {R : Type*} [Norm R] (M : Matrix (Fin n) (Fin n) R)
    (i : Fin n) :
    M.nekrasovLambda i =
      (∑ j : Fin n, if j.val < i.val then
        ‖M i j‖ * (M.nekrasovLambda j / ‖M j j‖) else 0) +
      ∑ j : Fin n, if i.val < j.val then ‖M i j‖ else 0 :=
  Matrix.nekrasovLambda_apply M i

/-- Definition 2.2: A square matrix `M` is a Nekrasov matrix iff `M.nekrasovLambda i < ‖M i i‖`
for every `i : Fin n`. -/
theorem def2_2_isNekrasovMatrix_iff {R : Type*} [Norm R] (M : Matrix (Fin n) (Fin n) R) :
    M.IsNekrasovMatrix ↔ ∀ i : Fin n, M.nekrasovLambda i < ‖M i i‖ :=
  Matrix.isNekrasovMatrix_iff M

/-- Definition 2.3: A real square matrix is a Nekrasov $Z$-matrix iff it is both a Nekrasov
matrix and a $Z$-matrix. -/
theorem def2_3_isNekrasovZMatrix_iff (A : Matrix (Fin n) (Fin n) ℝ) :
    A.IsNekrasovZMatrix ↔ A.IsNekrasovMatrix ∧ A.IsZMatrix :=
  Matrix.isNekrasovZMatrix_iff A

end MatrixDefs

/-! ### Section 3: Tensor Operations and Definitions 2.5–2.13 -/

section TensorDefs

variable {m n : ℕ}

/-- Explicit coordinate formula for `A.vecContract x` when `0 < m`. -/
theorem vecContract_apply_eq {R : Type*} [CommSemiring R] (hm : 0 < m)
    (A : CubicTensor m n R) (x : Fin n → R) (i : Fin n) :
    A.vecContract x i = ∑ α : Fin (m - 1) → Fin n,
      A (Fin.cons i α ∘ Fin.cast (Nat.sub_add_cancel hm).symm) *
        ∏ j : Fin (m - 1), x (α j) := by
  rw [CubicTensor.vecContract_eq_tensorMulVec, Complementarity.tensorMulVec_apply hm]

/-- Explicit scalar formula for `x ⬝ᵥ A.vecContract x = A.homogForm x` when `0 < m`. -/
theorem homogForm_apply_eq {R : Type*} [CommSemiring R] (hm : 0 < m)
    (A : CubicTensor m n R) (x : Fin n → R) :
    x ⬝ᵥ A.vecContract x = A.homogForm x ∧
      A.homogForm x = ∑ idx : Fin m → Fin n, A idx * ∏ j : Fin m, x (idx j) :=
  ⟨CubicTensor.dotProduct_vecContract hm A x, CubicTensor.homogForm_def A x⟩

/-- Entrywise formula for Shao's general tensor product (`p ≥ 2`, `r ≥ 1`). -/
theorem shaoProd_apply_eq {p r : ℕ} {R : Type*} [CommSemiring R] (hp : 2 ≤ p) (hr : 1 ≤ r)
    (U : CubicTensor p n R) (V : CubicTensor r n R)
    (α : Fin ((p - 1) * (r - 1) + 1) → Fin n) :
    Complementarity.shaoProd U V α = ∑ γ : Fin (p - 1) → Fin n,
      U (Fin.cons (α 0) γ ∘ Fin.cast (Nat.sub_add_cancel (by omega : 1 ≤ p)).symm) *
        ∏ j : Fin (p - 1),
          V (Fin.cons (γ j) (fun l : Fin (r - 1) ↦ α (finProdFinEquiv (j, l)).succ) ∘
            Fin.cast (Nat.sub_add_cancel hr).symm) :=
  Complementarity.shaoProd_apply (by omega : 1 ≤ p) hr U V α

/-- Definition 2.5: A real cubic tensor `A` is a $P$-tensor iff every nonzero `x` has some
index `j` with `x j ≠ 0` and `0 < x j * A.vecContract x j`. -/
theorem def2_5_isPTensor_iff (A : CubicTensor m n ℝ) :
    A.IsPTensor ↔
      ∀ x : Fin n → ℝ, x ≠ 0 → ∃ j : Fin n, x j ≠ 0 ∧ 0 < x j * A.vecContract x j := by
  rw [CubicTensor.isPTensor_iff]
  refine forall_congr' fun x ↦ imp_congr_right fun _ ↦ exists_congr fun j ↦ ?_
  constructor
  · intro h
    refine ⟨fun h0 ↦ ?_, h⟩
    rw [h0, zero_mul] at h
    exact lt_irrefl 0 h
  · exact And.right

/-- Definition 2.6: The `i`-th row subtensor `Complementarity.rowSubtensor A i` fixes the first
mode to `i`. -/
theorem def2_6_rowSubtensor_apply {R : Type*} [Zero R] (hm : 1 ≤ m)
    (A : CubicTensor m n R) (i : Fin n) (α : Fin (m - 1) → Fin n) :
    Complementarity.rowSubtensor A i α =
      A (Fin.cons i α ∘ Fin.cast (Nat.sub_add_cancel hm).symm) :=
  Complementarity.rowSubtensor_apply hm A i α

/-- Definition 2.7 (off-diagonal row sum): `A.offDiagRowNormSum i` for `0 < m`. -/
theorem def2_7_offDiagRowNormSum_eq {R : Type*} [Norm R] (hm : 0 < m)
    (A : CubicTensor m n R) (i : Fin n) :
    A.offDiagRowNormSum i = ∑ idx : Fin m → Fin n,
      if idx ⟨0, hm⟩ = i ∧ idx ≠ fun _ ↦ i then ‖A idx‖ else 0 :=
  CubicTensor.offDiagRowNormSum_apply_of_pos hm A i

/-- Definition 2.7 (weak diagonal dominance): `‖A (i, …, i)‖ ≥ R_i(A)` for all `i`. -/
theorem def2_7_isNormDiagDominant_iff {R : Type*} [Norm R] (A : CubicTensor m n R) :
    A.IsNormDiagDominant ↔ ∀ i : Fin n, A.offDiagRowNormSum i ≤ ‖A (fun _ ↦ i)‖ :=
  CubicTensor.isNormDiagDominant_iff A

/-- Definition 2.7 (strict diagonal dominance): `‖A (i, …, i)‖ > R_i(A)` for all `i`. -/
theorem def2_7_isNormStrictlyDiagDominant_iff {R : Type*} [Norm R] (A : CubicTensor m n R) :
    A.IsNormStrictlyDiagDominant ↔ ∀ i : Fin n, A.offDiagRowNormSum i < ‖A (fun _ ↦ i)‖ :=
  CubicTensor.isNormStrictlyDiagDominant_iff A

/-- Definition 2.8: `A` is quasi-strictly diagonally dominant iff there exists a positive
diagonal vector `w` such that `A.scaleTail w` (which equals Shao's product `A · diag(w)`) is
norm strictly diagonally dominant. -/
theorem def2_8_isQuasiStrictlyDiagDominant_iff {𝕜 : Type*} [RCLike 𝕜] (hm : 1 ≤ m)
    (A : CubicTensor m n 𝕜) :
    A.IsQuasiStrictlyDiagDominant ↔
      ∃ w : Fin n → ℝ, (∀ i, 0 < w i) ∧
        (A.scaleTail fun i ↦ (w i : 𝕜)).IsNormStrictlyDiagDominant :=
  CubicTensor.isQuasiStrictlyDiagDominant_iff_exists_scaleTail_rclike hm A

/-- Eigenvalue characterization via `A.toComplex.vecContract x = (fun i ↦ μ * x i ^ (m - 1))`. -/
theorem tensorEigenvalue_iff (A : CubicTensor m n ℝ) (μ : ℂ) :
    Hypermatrix.IsEigenvalue (R := ℂ) (Hypermatrix.toComplex A) μ ↔
      ∃ x : Fin n → ℂ, x ≠ 0 ∧
        CubicTensor.vecContract (Hypermatrix.toComplex A : CubicTensor m n ℂ) x =
          fun i ↦ μ * x i ^ (m - 1) := by
  rw [Hypermatrix.isEigenvalue_iff]
  refine exists_congr fun x ↦ ?_
  rw [Hypermatrix.isEigenvector_iff]
  refine and_congr_right fun _ ↦ ?_
  rw [CubicTensor.vecContract_eq_hypermatrixContract]
  constructor
  · intro heq; funext i
    simpa [Pi.smul_apply, smul_eq_mul, Hypermatrix.powVec_apply] using congrFun heq i
  · intro heq; funext i
    simpa [Pi.smul_apply, smul_eq_mul, Hypermatrix.powVec_apply] using congrFun heq i

/-- Complex spectral radius `ρ(A) = sSup { ‖μ‖ | μ is an eigenvalue of A.toComplex }`. -/
theorem spectralRadius_eq (A : CubicTensor m n ℝ) :
    Hypermatrix.spectralRadius A =
      sSup { t : ℝ | ∃ μ : ℂ,
        Hypermatrix.IsEigenvalue (R := ℂ) (Hypermatrix.toComplex A) μ ∧ t = ‖μ‖ } :=
  Hypermatrix.spectralRadius_def A

/-- Definition 2.9: A cubic tensor is a $Z$-tensor iff all off-diagonal entries are `≤ 0`. -/
theorem def2_9_isZTensor_iff {R : Type*} [Zero R] [LE R] (A : CubicTensor m n R) :
    A.IsZTensor ↔ ∀ (idx : Fin m → Fin n) (j k : Fin m), idx j ≠ idx k → A idx ≤ 0 :=
  CubicTensor.isZTensor_iff A

private lemma isEigenvalue_identity_add_of_toComplex (hm : 1 ≤ m) {B : CubicTensor m n ℝ}
    {μ : ℂ} (hμ : Hypermatrix.IsEigenvalue (R := ℂ)
      (Hypermatrix.toComplex (CubicTensor.identity m n + B)) μ) :
    Hypermatrix.IsEigenvalue (R := ℂ) (Hypermatrix.toComplex B) (μ - 1) := by
  rcases hμ with ⟨z, hz_ne, hz_eq⟩
  refine ⟨z, hz_ne, funext fun i ↦ ?_⟩
  have hi := congrFun hz_eq i
  have hci : Hypermatrix.contract (R := ℂ)
      (Hypermatrix.toComplex (CubicTensor.identity m n + B)) z i =
      z i ^ (m - 1) + Hypermatrix.contract (R := ℂ) (Hypermatrix.toComplex B) z i := by
    have htoC : Hypermatrix.toComplex (CubicTensor.identity m n + B) =
        Hypermatrix.toComplex (CubicTensor.identity m n) + Hypermatrix.toComplex B := by
      funext idx; simp [Hypermatrix.toComplex_apply]
    rw [htoC, ← CubicTensor.vecContract_eq_hypermatrixContract, CubicTensor.vecContract_add,
      Pi.add_apply, CubicTensor.vecContract_eq_hypermatrixContract,
      CubicTensor.vecContract_eq_hypermatrixContract]
    congr 1
    have hId : Hypermatrix.toComplex (CubicTensor.identity m n) =
        (CubicTensor.identity m n : CubicTensor m n ℂ) := by
      funext idx
      rw [Hypermatrix.toComplex_apply, CubicTensor.identity_apply, CubicTensor.identity_apply]
      split_ifs <;> simp
    rw [hId, ← CubicTensor.vecContract_eq_hypermatrixContract, CubicTensor.identity_def,
      CubicTensor.vecContract_diagonal hm, one_mul]
  rw [hci] at hi
  simp only [Pi.smul_apply, smul_eq_mul, Hypermatrix.powVec_apply] at hi ⊢
  calc Hypermatrix.contract (Hypermatrix.toComplex B) z i
      = μ * z i ^ (m - 1) - z i ^ (m - 1) := eq_sub_of_add_eq' hi
    _ = (μ - 1) * z i ^ (m - 1) := by ring

/-- Definition 2.10 ($M$-tensor): When `2 ≤ m`, `Hypermatrix.IsMTensor A` is equivalent to the
`s > 0` characterization `A = s • I - B` with `B ≥ 0` and `ρ(B) ≤ s`. -/
theorem def2_10_isMTensor_iff_pos_s (hm : 2 ≤ m) (A : CubicTensor m n ℝ) :
    Hypermatrix.IsMTensor A ↔ ∃ (s : ℝ) (B : CubicTensor m n ℝ),
      0 < s ∧ Hypermatrix.IsNonneg B ∧ Hypermatrix.spectralRadius B ≤ s ∧
        A = s • CubicTensor.identity m n - B := by
  constructor
  · intro hA
    rw [CubicTensor.isMTensor_iff_exists_nonneg_s] at hA
    rcases hA with ⟨s, B, hs, hB, hρ, hEq⟩
    rcases hs.eq_or_lt with rfl | hs_pos
    · refine ⟨1, CubicTensor.identity m n + B, one_pos, ?_, ?_, ?_⟩
      · intro idx
        rw [Pi.add_apply]
        have hid : 0 ≤ (CubicTensor.identity m n : CubicTensor m n ℝ) idx := by
          rw [CubicTensor.identity_def, CubicTensor.diagonal_apply]
          split_ifs <;> norm_num
        exact add_nonneg hid (hB idx)
      · rw [Hypermatrix.spectralRadius_def]
        refine Real.sSup_le ?_ zero_le_one
        rintro _ ⟨μ, hμ, rfl⟩
        have hμ1 := isEigenvalue_identity_add_of_toComplex (by omega) hμ
        have hle : ‖μ - 1‖ ≤ Hypermatrix.spectralRadius B := by
          rw [Hypermatrix.spectralRadius_def]
          exact le_csSup (Hypermatrix.bddAbove_norm_eigenvalues (by omega) B) ⟨μ - 1, hμ1, rfl⟩
        have hzero : ‖μ - 1‖ = 0 := le_antisymm (hle.trans hρ) (norm_nonneg _)
        have hμeq : μ = 1 := sub_eq_zero.mp (norm_eq_zero.mp hzero)
        simp [hμeq]
      · rw [hEq, zero_smul, one_smul, zero_sub, sub_add_cancel_left]
    · exact ⟨s, B, hs_pos, hB, hρ, hEq⟩
  · rintro ⟨s, B, hs, hB, hρ, hEq⟩
    exact (CubicTensor.isMTensor_iff_exists_nonneg_s A).mpr ⟨s, B, hs.le, hB, hρ, hEq⟩

/-- Definition 2.10 (nonsingular $M$-tensor): `A = s • I - B` with `0 < s`, `B ≥ 0`, `ρ(B) < s`. -/
theorem def2_10_isNonsingularMTensor_iff (A : CubicTensor m n ℝ) :
    Hypermatrix.IsNonsingularMTensor A ↔ ∃ (s : ℝ) (B : CubicTensor m n ℝ),
      0 < s ∧ Hypermatrix.IsNonneg B ∧ Hypermatrix.spectralRadius B < s ∧
        A = s • CubicTensor.identity m n - B :=
  CubicTensor.isNonsingularMTensor_iff_exists_pos_s A

/-- Definition 2.11 (diagonal entries of comparison tensor): `𝒞(A) (i, …, i) = ‖A (i, …, i)‖`. -/
theorem def2_11_comparisonTensor_apply_const {R : Type*} [Norm R] (A : CubicTensor m n R)
    (i : Fin n) : A.comparisonTensor (fun _ ↦ i) = ‖A (fun _ ↦ i)‖ :=
  CubicTensor.comparisonTensor_apply_const A i

/-- Definition 2.11 (off-diagonal entries of comparison tensor): `𝒞(A) idx = -‖A idx‖`. -/
theorem def2_11_comparisonTensor_apply_ne {R : Type*} [Norm R] (A : CubicTensor m n R)
    {idx : Fin m → Fin n} {j k : Fin m} (hjk : idx j ≠ idx k) :
    A.comparisonTensor idx = -‖A idx‖ :=
  CubicTensor.comparisonTensor_apply_of_ne A hjk

/-- Definition 2.12 ($H$-tensor): `A` is an $H$-tensor iff `A.comparisonTensor` is an
$M$-tensor. -/
theorem def2_12_isHTensor_iff {R : Type*} [Norm R] (A : CubicTensor m n R) :
    A.IsHTensor ↔ Hypermatrix.IsMTensor A.comparisonTensor :=
  CubicTensor.isHTensor_iff A

/-- Definition 2.12 (nonsingular $H$-tensor): `A` is a nonsingular $H$-tensor iff
`A.comparisonTensor` is a nonsingular $M$-tensor. -/
theorem def2_12_isNonsingularHTensor_iff {R : Type*} [Norm R] (A : CubicTensor m n R) :
    A.IsNonsingularHTensor ↔ Hypermatrix.IsNonsingularMTensor A.comparisonTensor :=
  CubicTensor.isNonsingularHTensor_iff A

/-- Definition 2.13 (first row functional): `A.nekrasovLambda 0 = A.offDiagRowNormSum 0` for
`2 ≤ m` and `0 < n`. -/
theorem def2_13_nekrasovLambda_zero {R : Type*} [Norm R] (hm : 2 ≤ m) (hn : 0 < n)
    (A : CubicTensor m n R) :
    A.nekrasovLambda ⟨0, hn⟩ = A.offDiagRowNormSum ⟨0, hn⟩ :=
  CubicTensor.nekrasovLambda_zero hm hn A

/-- Definition 2.13 (recursive row functional): `A.nekrasovLambda i` for `0 < m`. -/
theorem def2_13_nekrasovLambda_apply {R : Type*} [Norm R] (hm : 0 < m)
    (A : CubicTensor m n R) (i : Fin n) :
    A.nekrasovLambda i = ∑ idx : Fin m → Fin n,
      if idx ⟨0, hm⟩ = i ∧ idx ≠ fun _ ↦ i then
        if ∀ s ∈ Finset.univ.erase (⟨0, hm⟩ : Fin m), (idx s).val < i.val then
          ‖A idx‖ * ∏ s ∈ Finset.univ.erase (⟨0, hm⟩ : Fin m),
            (A.nekrasovLambda (idx s) /
              ‖A (fun _ ↦ idx s)‖) ^ ((1 : ℝ) / ((m : ℝ) - 1))
        else ‖A idx‖
      else 0 :=
  CubicTensor.nekrasovLambda_apply hm A i

/-- Definition 2.13: `A` is a Nekrasov tensor iff `A.nekrasovLambda i < ‖A (fun _ ↦ i)‖` for all
`i : Fin n`. -/
theorem def2_13_isNekrasovTensor_iff {R : Type*} [Norm R] (A : CubicTensor m n R) :
    A.IsNekrasovTensor ↔ ∀ i : Fin n, A.nekrasovLambda i < ‖A (fun _ ↦ i)‖ :=
  CubicTensor.isNekrasovTensor_iff A

end TensorDefs

/-! ### Section 4: Theorems 2.1–2.4 -/

section MainPrelimTheorems

variable {m n : ℕ}

/-- Theorem 2.1: A cubic tensor of order `2 ≤ m` is a nonsingular $H$-tensor if and only if it is
quasi-strictly diagonally dominant. -/
theorem thm2_1_isNonsingularHTensor_iff_isQuasiStrictlyDiagDominant {R : Type*}
    [SeminormedAddCommGroup R] (hm : 2 ≤ m) (A : CubicTensor m n R) :
    A.IsNonsingularHTensor ↔ A.IsQuasiStrictlyDiagDominant :=
  CubicTensor.isNonsingularHTensor_iff_isQuasiStrictlyDiagDominant hm A

/-- Theorem 2.2: Every Nekrasov tensor of order `2 ≤ m` is a nonsingular $H$-tensor. -/
theorem thm2_2_isNekrasovTensor_isNonsingularHTensor {R : Type*} [SeminormedAddCommGroup R]
    (hm : 2 ≤ m) {A : CubicTensor m n R} (hA : A.IsNekrasovTensor) :
    A.IsNonsingularHTensor :=
  hA.isNonsingularHTensor hm

/-- Theorem 2.3: Every even-order (`2 ≤ m`) nonsingular $H$-tensor with strictly positive diagonal
entries is a $P$-tensor. -/
theorem thm2_3_isNonsingularHTensor_isPTensor (he : Even m) (hm : 2 ≤ m)
    {A : CubicTensor m n ℝ} (hA : A.IsNonsingularHTensor) (hdiag : ∀ i, 0 < A (fun _ ↦ i)) :
    A.IsPTensor :=
  hA.isPTensor he hm hdiag

/-- Theorem 2.4: For any $P$-tensor `A` of order `2 ≤ m` and vector `q`, `tcpSolutionSet A q` is
nonempty and compact. -/
theorem thm2_4_tcpSolutionSet_nonempty_and_isCompact (hm : 2 ≤ m)
    {A : CubicTensor m n ℝ} (hA : A.IsPTensor) (q : Fin n → ℝ) :
    (Complementarity.tcpSolutionSet A q).Nonempty ∧
      IsCompact (Complementarity.tcpSolutionSet A q) :=
  hA.nonempty_and_isCompact_tcpSolutionSet hm q

end MainPrelimTheorems

/-! ### Section 5: Formalized Erratum Counterexamples for Definition 2.8 -/

section Errata

/-- Erratum 1(a): The literal displayed inequality in Definition 2.8 (`main.tex`, line 338)
without excluding `(i_2, …, i_m) = (i, …, i)` is unsatisfiable for every positive-order tensor
`T : CubicTensor m n ℂ` (`0 < n`) and weight `w : Fin n → ℝ`. -/
theorem erratum1_literal_formula_unsatisfiable {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (T : CubicTensor m n ℂ) (w : Fin n → ℝ) :
    ¬ ∀ i (idx : Fin m → Fin n), idx ⟨0, hm⟩ = i →
      ‖T idx‖ * ∏ k ∈ Finset.univ.erase ⟨0, hm⟩, w (idx k) <
        ‖T (fun _ ↦ i)‖ * w i ^ (m - 1) := by
  intro h
  let i0 : Fin n := ⟨0, hn⟩
  have h0 := h i0 (fun _ ↦ i0) rfl
  simp only [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    Fintype.card_fin] at h0
  exact lt_irrefl _ h0

/-- Erratum 1(b): Even with `w > 0` and `(i_2, …, i_m) ≠ (i, …, i)` restored, omitting the
summation in Definition 2.8 admits the symmetric `3 × 3` real Z-matrix
`[[1, -0.6, -0.6], [-0.6, 1, -0.6], [-0.6, -0.6, 1]]`, which satisfies the pointwise
off-diagonal inequality with `w = (1, 1, 1)` yet is neither quasi-strictly diagonally dominant nor
a nonsingular $H$-tensor. -/
theorem erratum1_no_sum_counterexample :
    ∃ (M : CubicTensor 2 3 ℝ) (w : Fin 3 → ℝ),
      (∀ i, 0 < w i) ∧
      (∀ i (idx : Fin 2 → Fin 3), idx 0 = i → idx ≠ (fun _ ↦ i) →
        ‖M idx‖ * w (idx 1) < ‖M (fun _ ↦ i)‖ * w i) ∧
      ¬ M.IsQuasiStrictlyDiagDominant ∧
      ¬ M.IsNonsingularHTensor := by
  let A : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i j ↦ if i = j then 1 else (-3 / 5 : ℝ)
  let M : CubicTensor 2 3 ℝ := CubicTensor.ofMatrix A
  let w : Fin 3 → ℝ := fun _ ↦ 1
  have hnotQ : ¬ M.IsQuasiStrictlyDiagDominant := by
    intro hq
    rw [CubicTensor.isQuasiStrictlyDiagDominant_iff_of_pos (by decide : 0 < 2)] at hq
    rcases hq with ⟨v, hv_pos, hv_dom⟩
    obtain ⟨i₀, -, hi₀⟩ := Finset.exists_min_image Finset.univ v Finset.univ_nonempty
    have hrow := hv_dom i₀
    have hdiag : ‖M (fun _ ↦ i₀)‖ * v i₀ ^ (2 - 1) = v i₀ := by
      have hconst : (fun _ : Fin 2 ↦ i₀) = ![i₀, i₀] :=
        funext fun k ↦ by fin_cases k <;> rfl
      rw [hconst]
      simp [M, A, CubicTensor.ofMatrix_apply]
    have hoff_eq :
        (∑ idx : Fin 2 → Fin 3,
          if idx ⟨0, by decide⟩ = i₀ ∧ idx ≠ fun _ ↦ i₀ then
            ‖M idx‖ * ∏ k ∈ Finset.univ.erase ⟨0, by decide⟩, v (idx k)
          else 0) =
        ∑ j : Fin 3, if j ≠ i₀ then (3 / 5 : ℝ) * v j else 0 := by
      let e : (Fin 2 → Fin 3) ≃ Fin 3 × Fin 3 :=
        { toFun := fun idx ↦ (idx 0, idx 1)
          invFun := fun p ↦ ![p.1, p.2]
          left_inv := fun idx ↦ funext fun k ↦ by fin_cases k <;> rfl
          right_inv := fun _ ↦ rfl }
      rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type, Finset.sum_eq_single i₀]
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        have herase : Finset.univ.erase (⟨0, by decide⟩ : Fin 2) = {1} := by decide
        have hcond : ((![i₀, j] : Fin 2 → Fin 3) ⟨0, by decide⟩ = i₀ ∧
            ![i₀, j] ≠ fun _ ↦ i₀) ↔ j ≠ i₀ := by
          constructor
          · rintro ⟨_, hne⟩ hj; apply hne; funext k; fin_cases k <;> simp [hj]
          · intro hj; refine ⟨rfl, fun h ↦ hj ?_⟩; simpa using congrFun h 1
        change (if (![i₀, j] : Fin 2 → Fin 3) ⟨0, by decide⟩ = i₀ ∧ ![i₀, j] ≠ fun _ ↦ i₀ then
            ‖M ![i₀, j]‖ *
              ∏ k ∈ Finset.univ.erase (⟨0, by decide⟩ : Fin 2), v ((![i₀, j] : Fin 2 → Fin 3) k)
          else 0) = _
        simp only [hcond]
        split_ifs with hj
        · rw [herase, Finset.prod_singleton]
          simp [M, A, CubicTensor.ofMatrix_apply, hj.symm]
        · rfl
      · intro a _ ha
        exact Finset.sum_eq_zero fun b _ ↦ by
          have ha0 : (e.symm (a, b)) ⟨0, by decide⟩ ≠ i₀ := ha
          exact ite_eq_right_iff.mpr fun h ↦ absurd h.1 ha0
      · intro h; exact absurd (Finset.mem_univ i₀) h
    have hlow : (6 / 5 : ℝ) * v i₀ ≤ ∑ j : Fin 3, if j ≠ i₀ then (3 / 5 : ℝ) * v j else 0 := by
      have hmin : ∑ j : Fin 3, (if j ≠ i₀ then (3 / 5 : ℝ) * v i₀ else 0) ≤
          ∑ j : Fin 3, (if j ≠ i₀ then (3 / 5 : ℝ) * v j else 0) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        split_ifs with hj
        · exact mul_le_mul_of_nonneg_left (hi₀ j (Finset.mem_univ j)) (by norm_num)
        · exact le_rfl
      have hcard :
          ∑ j : Fin 3, (if j ≠ i₀ then (3 / 5 : ℝ) * v i₀ else 0) = (6 / 5 : ℝ) * v i₀ := by
        fin_cases i₀ <;> simp [Fin.sum_univ_three] <;> ring
      linarith
    rw [hoff_eq, hdiag] at hrow
    linarith [hv_pos i₀]
  exact ⟨M, w, fun _ ↦ one_pos, by
    intro i idx hi0 hne
    have hi1 : idx 1 ≠ i := fun h1 ↦ hne (funext fun k ↦ by fin_cases k <;> simp [hi0, h1])
    have hidx_eq : idx = ![i, idx 1] := funext fun k ↦ by fin_cases k <;> simp [hi0]
    have hconst : (fun _ : Fin 2 ↦ i) = ![i, i] := funext fun k ↦ by fin_cases k <;> rfl
    rw [hidx_eq, hconst]
    simp only [M, CubicTensor.ofMatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one, A,
      Matrix.of_apply, ↓reduceIte, hi1.symm, Real.norm_eq_abs, w, mul_one]
    norm_num, hnotQ, fun hH ↦ hnotQ
      ((CubicTensor.isNonsingularHTensor_iff_isQuasiStrictlyDiagDominant (by decide) M).mp hH)⟩

end Errata

end Papers.arxiv_2212_13444
