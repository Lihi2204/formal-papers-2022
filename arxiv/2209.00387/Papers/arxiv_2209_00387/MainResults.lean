module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Deb, A. K. Das, "More on semipositive
   tensor and tensor complementarity problem", arXiv:2209.00387,
   https://arxiv.org/abs/2209.00387. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Papers.arxiv_2209_00387.Preliminaries

/-!
# Main Results on Semipositive and Strictly Semipositive Tensors

Complete formalization of Section 3 (*Main results*) of `arXiv:2209.00387` (*More on semipositive
tensor and tensor complementarity problem*, by R. Deb and A. K. Das), proved in Lean with standard
axioms on top of `Papers.«arxiv-2209.00387».Preliminaries`.

## Main declarations

- **Non-strict semipositive witness**: `example31Tensor`, `tensorMulVec_example31Tensor`,
  `isSemipositiveTensor_example31Tensor`, `not_isStrictlySemipositiveTensor_example31Tensor`.
- **Positive and nonnegative diagonal scaling**: `IsPosDiagMatrix`, `IsNonnegDiagMatrix`,
  `isSemipositiveTensor_iff_matMulTensor_of_isPosDiagMatrix`,
  `isStrictlySemipositiveTensor_iff_matMulTensor_of_isPosDiagMatrix`,
  `isSemipositiveTensor_iff_matMulTensor_diagonal`,
  `isStrictlySemipositiveTensor_iff_matMulTensor_diagonal`,
  `isSemipositiveTensor_iff_shaoProd_of_isPosDiagMatrix`,
  `isStrictlySemipositiveTensor_iff_shaoProd_of_isPosDiagMatrix`,
  `IsSemipositiveTensor.matMulTensor_of_isNonnegDiagMatrix`,
  `IsSemipositiveTensor.matMulTensor_diagonal`.
- **Singular nonnegative diagonal counterexamples**: `example32Tensor`, `example32Diag1`,
  `example32Diag2`, `example32TensorB`, `example32TensorC`, `tensorMulVec_example32Tensor`,
  `not_isSemipositiveTensor_example32Tensor`, `isSemipositiveTensor_example32TensorB`,
  `isSemipositiveTensor_example32TensorC`,
  `exists_nonnegDiag_matMulTensor_isSemipositive_not_isSemipositive`.
- **Permutation conjugation & nonnegative perturbations**: `IsPermMatrix`, `perm_conj_inv`,
  `isSemipositiveTensor_iff_perm_conj`, `isStrictlySemipositiveTensor_iff_perm_conj`,
  `isSemipositiveTensor_iff_permMatrix_conj`, `isStrictlySemipositiveTensor_iff_permMatrix_conj`,
  `IsSemipositiveTensor.add_of_isNonneg`, `IsStrictlySemipositiveTensor.add_of_isNonneg`.
- **Diagonal, identity, and `[0, I]` characterizations**:
  `IsDiagonalTensor.tensorMulVec_apply`, `not_exists_isDiagonalTensor_and_isPosTensor`,
  `isSemipositiveTensor_iff_forall_posDiagonal_no_pos_nullVector`,
  `isStrictlySemipositiveTensor_iff_forall_nonnegDiagonal_no_pos_nullVector`,
  `isSemipositiveTensor_iff_forall_pos_add_smul_idTensor`, `MemUnitDiagInterval`,
  `isStrictlySemipositiveTensor_iff_forall_memUnitDiagInterval_no_nonneg_nullVector`,
  `isStrictlySemipositiveTensor_iff_forall_memUnitDiagInterval_no_nonneg_nullVector_of_even`.
- **Row-diagonal majorization & non-row-diagonal witness**:
  `IsRowDiagonal.isSemipositiveTensor_iff_isSemimonotone_majorizationMatrix`,
  `IsRowDiagonal.isStrictlySemipositiveTensor_iff_isStrictlySemimonotone_majorizationMatrix`,
  `IsRowDiagonal.isSemipositiveTensor_iff_isSemimonotone_majorizationMatrix_of_even`,
`IsRowDiagonal.isStrictlySemipositiveTensor_iff_isStrictlySemimonotone_majorizationMatrix_of_even`,
  `example33Tensor`, `tensorMulVec_example33Tensor`, `isSemipositiveTensor_example33Tensor`,
  `not_isRowDiagonal_example33Tensor`, `exists_even_isSemipositiveTensor_not_isRowDiagonal`, plus
  joint intended-domain non-vacuity witnesses (`witnessPosDiag`, `witnessPermMatrix`,
  `witnessRowDiagTensor4`, `witnessCyclicTensor4`).

## Source correspondence

- `main.tex` (`arXiv:2209.00387`, Section 3, lines 369–526):
  - Definition 3.1 (lines 373–375): `IsSemipositiveTensor`, `IsStrictlySemipositiveTensor`
    (exported via `Papers.«arxiv-2209.00387».Preliminaries`).
  - Example 3.1 (lines 378–382): `example31Tensor`, `tensorMulVec_example31Tensor`,
    `isSemipositiveTensor_example31Tensor`, `not_isStrictlySemipositiveTensor_example31Tensor`.
  - Theorem 3.1 & Corollary 3.1 (lines 384–395): `IsPosDiagMatrix`, `IsNonnegDiagMatrix`,
    `isSemipositiveTensor_iff_matMulTensor_of_isPosDiagMatrix`,
    `isStrictlySemipositiveTensor_iff_matMulTensor_of_isPosDiagMatrix`,
    `IsSemipositiveTensor.matMulTensor_of_isNonnegDiagMatrix`.
  - Remark 3.1 & Example 3.2 (lines 397–415): `example32Tensor`, `example32Diag1`, `example32Diag2`,
    `example32TensorB`, `example32TensorC`,
    `exists_nonnegDiag_matMulTensor_isSemipositive_not_isSemipositive`.
  - Theorems 3.2 & 3.3 (lines 417–435): `IsPermMatrix`, `isSemipositiveTensor_iff_perm_conj`,
    `isStrictlySemipositiveTensor_iff_perm_conj`, `IsSemipositiveTensor.add_of_isNonneg`,
    `IsStrictlySemipositiveTensor.add_of_isNonneg`.
  - Theorems 3.4, 3.5 & 3.6 (lines 445–497):
    `isSemipositiveTensor_iff_forall_posDiagonal_no_pos_nullVector`,
    `isStrictlySemipositiveTensor_iff_forall_nonnegDiagonal_no_pos_nullVector`,
    `isSemipositiveTensor_iff_forall_pos_add_smul_idTensor`, `MemUnitDiagInterval`,
    `isStrictlySemipositiveTensor_iff_forall_memUnitDiagInterval_no_nonneg_nullVector` (`_of_even`).
  - Theorem 3.7 & Example 3.3 (lines 503–520):
    `IsRowDiagonal.isSemipositiveTensor_iff_isSemimonotone_majorizationMatrix`,
    `IsRowDiagonal.isStrictlySemipositiveTensor_iff_isStrictlySemimonotone_majorizationMatrix`
    (`_of_even`), `example33Tensor`, `isSemipositiveTensor_example33Tensor`,
    `not_isRowDiagonal_example33Tensor`, `exists_even_isSemipositiveTensor_not_isRowDiagonal`.
-/

@[expose] public section

namespace Papers.arxiv_2209_00387

open Matrix

/-! ### Helper lemmas for finite index case splits and order-4 contractions -/

private lemma exists_pos_coord_of_nonneg_ne_zero {ι : Type*} {u : ι → ℝ} (hu : ∀ i, 0 ≤ u i)
    (hne : u ≠ 0) : ∃ i : ι, 0 < u i := by
  by_contra hall
  push Not at hall
  exact hne (funext fun i ↦ le_antisymm (hall i) (hu i))

private lemma fin2_eq (x : Fin 2) : x = 0 ∨ x = 1 := by
  rcases x with ⟨_ | _ | _, h⟩
  · exact Or.inl rfl
  · exact Or.inr rfl
  · omega

private lemma fin3_eq (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  rcases x with ⟨_ | _ | _ | _, h⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)
  · omega

private lemma tensorMulVec_order4_apply {ι : Type*} [Fintype ι] (M : (Fin 4 → ι) → ℝ)
    (u : ι → ℝ) (i : ι) :
    Complementarity.tensorMulVec M u i =
      ∑ a : ι, ∑ b : ι, ∑ c : ι, M ![i, a, b, c] * (u a * u b * u c) := by
  rw [Complementarity.tensorMulVec_apply (by decide : 1 ≤ 4)]
  let e : (ι × ι × ι) ≃ (Fin 3 → ι) :=
    { toFun := fun p ↦ ![p.1, p.2.1, p.2.2]
      invFun := fun α ↦ (α 0, α 1, α 2)
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun α ↦ funext fun j ↦ by fin_cases j <;> rfl }
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
  have hidx : (Fin.cons i (e (a, b, c)) ∘
      Fin.cast (Nat.sub_add_cancel (by decide : 1 ≤ 4)).symm) = ![i, a, b, c] :=
    funext fun j ↦ by fin_cases j <;> rfl
  have hprod : (∏ j : Fin 3, u (e (a, b, c) j)) = u a * u b * u c := by
    rw [Fin.prod_univ_three]
    rfl
  rw [hidx, hprod]

/-! ### Example 3.1: Non-strict semipositive tensor in `T_{4,3}` (lines 378–382) -/

section Example31

/-- Order-`4`, dimension-`3` real tensor with `11` nonzero entries exhibiting a non-diagonal,
non-strictly semipositive tensor. -/
def example31Tensor (α : Fin 4 → Fin 3) : ℝ :=
  match α 0, α 1, α 2, α 3 with
  | 0, 1, 0, 0 => 1 | 0, 1, 2, 2 => 2 | 0, 2, 1, 2 => -1 | 0, 1, 1, 2 => -3
  | 0, 1, 2, 1 => 4 | 1, 1, 0, 0 => 1 | 1, 1, 1, 2 => -3 | 1, 2, 1, 1 => 5
  | 2, 1, 2, 1 => -1 | 2, 2, 1, 1 => -3 | 2, 2, 0, 2 => -2 | _, _, _, _ => 0
theorem example31Tensor_def :
    example31Tensor = fun α : Fin 4 → Fin 3 ↦
      match α 0, α 1, α 2, α 3 with
      | 0, 1, 0, 0 => 1 | 0, 1, 2, 2 => 2 | 0, 2, 1, 2 => -1 | 0, 1, 1, 2 => -3
      | 0, 1, 2, 1 => 4 | 1, 1, 0, 0 => 1 | 1, 1, 1, 2 => -3 | 1, 2, 1, 1 => 5
      | 2, 1, 2, 1 => -1 | 2, 2, 1, 1 => -3 | 2, 2, 0, 2 => -2 | _, _, _, _ => 0 := rfl

/-- Explicit multi-index lookup characterization of `example31Tensor`. -/
theorem example31Tensor_eq_ite (α : Fin 4 → Fin 3) :
    example31Tensor α =
      if α = ![0, 1, 0, 0] then 1
      else if α = ![0, 1, 2, 2] then 2
      else if α = ![0, 2, 1, 2] then -1
      else if α = ![0, 1, 1, 2] then -3
      else if α = ![0, 1, 2, 1] then 4
      else if α = ![1, 1, 0, 0] then 1
      else if α = ![1, 1, 1, 2] then -3
      else if α = ![1, 2, 1, 1] then 5
      else if α = ![2, 1, 2, 1] then -1
      else if α = ![2, 2, 1, 1] then -3
      else if α = ![2, 2, 0, 2] then -2
      else 0 := by
  have hα : α = ![α 0, α 1, α 2, α 3] := funext fun j ↦ by fin_cases j <;> rfl
  rw [hα]
  rcases fin3_eq (α 0) with h0 | h0 | h0 <;> rcases fin3_eq (α 1) with h1 | h1 | h1 <;>
    rcases fin3_eq (α 2) with h2 | h2 | h2 <;> rcases fin3_eq (α 3) with h3 | h3 | h3 <;>
    · rw [h0, h1, h2, h3]
      simp [example31Tensor]

private lemma example31Tensor_vec (a b c d : Fin 3) :
    example31Tensor ![a, b, c, d] =
      match a, b, c, d with
      | 0, 1, 0, 0 => 1 | 0, 1, 2, 2 => 2 | 0, 2, 1, 2 => -1 | 0, 1, 1, 2 => -3
      | 0, 1, 2, 1 => 4 | 1, 1, 0, 0 => 1 | 1, 1, 1, 2 => -3 | 1, 2, 1, 1 => 5
      | 2, 1, 2, 1 => -1 | 2, 2, 1, 1 => -3 | 2, 2, 0, 2 => -2 | _, _, _, _ => 0 := rfl

/-- Cubic vector contraction formula for `example31Tensor` on `Fin 3 → ℝ`. -/
theorem tensorMulVec_example31Tensor (u : Fin 3 → ℝ) :
    Complementarity.tensorMulVec example31Tensor u =
      ![u 0 ^ 2 * u 1 + u 1 * u 2 ^ 2 + u 1 ^ 2 * u 2,
        u 0 ^ 2 * u 1 + 2 * u 1 ^ 2 * u 2,
        -2 * u 0 * u 2 ^ 2 - 4 * u 1 ^ 2 * u 2] := by
  have h0 : Complementarity.tensorMulVec example31Tensor u 0 =
      u 0 ^ 2 * u 1 + u 1 * u 2 ^ 2 + u 1 ^ 2 * u 2 := by
    rw [tensorMulVec_order4_apply]; simp only [Fin.sum_univ_three, example31Tensor_vec]; ring
  have h1 : Complementarity.tensorMulVec example31Tensor u 1 =
      u 0 ^ 2 * u 1 + 2 * u 1 ^ 2 * u 2 := by
    rw [tensorMulVec_order4_apply]; simp only [Fin.sum_univ_three, example31Tensor_vec]; ring
  have h2 : Complementarity.tensorMulVec example31Tensor u 2 =
      -2 * u 0 * u 2 ^ 2 - 4 * u 1 ^ 2 * u 2 := by
    rw [tensorMulVec_order4_apply]; simp only [Fin.sum_univ_three, example31Tensor_vec]; ring
  ext i; rcases fin3_eq i with rfl | rfl | rfl; exacts [h0, h1, h2]

/-- `example31Tensor` is a semipositive tensor. -/
theorem isSemipositiveTensor_example31Tensor : IsSemipositiveTensor example31Tensor := by
  rw [isSemipositiveTensor_iff]
  intro u hu hne
  rw [tensorMulVec_example31Tensor]
  by_cases h1 : 0 < u 1
  · refine ⟨1, h1, ?_⟩
    dsimp
    positivity [hu 0, hu 1, hu 2]
  · have hu1 : u 1 = 0 := le_antisymm (le_of_not_gt h1) (hu 1)
    by_cases h0 : 0 < u 0
    · exact ⟨0, h0, by simp [hu1]⟩
    · have hu0 : u 0 = 0 := le_antisymm (le_of_not_gt h0) (hu 0)
      obtain ⟨l, hl⟩ := exists_pos_coord_of_nonneg_ne_zero hu hne
      have hl2 : l = 2 := by fin_cases l <;> simp_all
      subst hl2
      exact ⟨2, hl, by simp [hu0, hu1]⟩

/-- `example31Tensor` is not strictly semipositive, witnessed at `![0, 0, 1]`. -/
theorem not_isStrictlySemipositiveTensor_example31Tensor :
    ¬ IsStrictlySemipositiveTensor example31Tensor := by
  rw [isStrictlySemipositiveTensor_iff]
  intro h
  have hne : (![0, 0, 1] : Fin 3 → ℝ) ≠ 0 := fun h0 ↦ by
    have h2 := congrFun h0 2
    norm_num at h2
  obtain ⟨l, hl_pos, hMl⟩ := h ![0, 0, 1] (fun i ↦ by fin_cases i <;> norm_num) hne
  rw [tensorMulVec_example31Tensor] at hMl
  fin_cases l <;> simp_all

end Example31

/-! ### Positive and nonnegative diagonal matrix scaling (Theorem 3.1, Corollary 3.1) -/

section DiagonalMatrixScaling

/-- A real square matrix `D` is a positive diagonal matrix if it is diagonal and has strictly
positive diagonal entries. -/
def IsPosDiagMatrix {ι : Type*} (D : Matrix ι ι ℝ) : Prop :=
  D.IsDiag ∧ ∀ i : ι, 0 < D i i

theorem isPosDiagMatrix_def {ι : Type*} (D : Matrix ι ι ℝ) :
    IsPosDiagMatrix D = (D.IsDiag ∧ ∀ i : ι, 0 < D i i) := rfl

@[simp, grind =] theorem isPosDiagMatrix_iff {ι : Type*} {D : Matrix ι ι ℝ} :
    IsPosDiagMatrix D ↔ D.IsDiag ∧ ∀ i : ι, 0 < D i i := Iff.rfl

/-- `Matrix.diagonal d` is a positive diagonal matrix iff `0 < d i` for all `i`. -/
theorem isPosDiagMatrix_diagonal {ι : Type*} [DecidableEq ι] {d : ι → ℝ} :
    IsPosDiagMatrix (Matrix.diagonal d) ↔ ∀ i : ι, 0 < d i := by
  simp [isPosDiagMatrix_iff, Matrix.isDiag_diagonal]

/-- `D` is a positive diagonal matrix iff `D = Matrix.diagonal d` for a strictly positive vector
`d`. -/
theorem isPosDiagMatrix_iff_exists_diagonal {ι : Type*} [DecidableEq ι] {D : Matrix ι ι ℝ} :
    IsPosDiagMatrix D ↔ ∃ d : ι → ℝ, (∀ i, 0 < d i) ∧ D = Matrix.diagonal d := by
  refine ⟨fun ⟨hdiag, hpos⟩ ↦ ⟨Matrix.diag D, hpos, hdiag.diagonal_diag.symm⟩, ?_⟩
  rintro ⟨d, hd, rfl⟩
  exact isPosDiagMatrix_diagonal.mpr hd

/-- A real square matrix `D` is a nonnegative diagonal matrix if it is diagonal and has nonnegative
diagonal entries. -/
def IsNonnegDiagMatrix {ι : Type*} (D : Matrix ι ι ℝ) : Prop :=
  D.IsDiag ∧ ∀ i : ι, 0 ≤ D i i

theorem isNonnegDiagMatrix_def {ι : Type*} (D : Matrix ι ι ℝ) :
    IsNonnegDiagMatrix D = (D.IsDiag ∧ ∀ i : ι, 0 ≤ D i i) := rfl

@[simp, grind =] theorem isNonnegDiagMatrix_iff {ι : Type*} {D : Matrix ι ι ℝ} :
    IsNonnegDiagMatrix D ↔ D.IsDiag ∧ ∀ i : ι, 0 ≤ D i i := Iff.rfl

/-- Every positive diagonal matrix is a nonnegative diagonal matrix. -/
theorem IsPosDiagMatrix.isNonnegDiagMatrix {ι : Type*} {D : Matrix ι ι ℝ}
    (hD : IsPosDiagMatrix D) : IsNonnegDiagMatrix D :=
  ⟨hD.1, fun i ↦ (hD.2 i).le⟩

/-- `Matrix.diagonal d` is a nonnegative diagonal matrix iff `0 ≤ d i` for all `i`. -/
theorem isNonnegDiagMatrix_diagonal {ι : Type*} [DecidableEq ι] {d : ι → ℝ} :
    IsNonnegDiagMatrix (Matrix.diagonal d) ↔ ∀ i : ι, 0 ≤ d i := by
  simp [isNonnegDiagMatrix_iff, Matrix.isDiag_diagonal]

/-- `D` is a nonnegative diagonal matrix iff `D = Matrix.diagonal d` for a nonnegative vector `d`.
-/
theorem isNonnegDiagMatrix_iff_exists_diagonal {ι : Type*} [DecidableEq ι] {D : Matrix ι ι ℝ} :
    IsNonnegDiagMatrix D ↔ ∃ d : ι → ℝ, (∀ i, 0 ≤ d i) ∧ D = Matrix.diagonal d := by
  refine ⟨fun ⟨hdiag, hnn⟩ ↦ ⟨Matrix.diag D, hnn, hdiag.diagonal_diag.symm⟩, ?_⟩
  rintro ⟨d, hd, rfl⟩
  exact isNonnegDiagMatrix_diagonal.mpr hd

private lemma mulVec_apply_of_isDiag {ι : Type*} [Fintype ι] {D : Matrix ι ι ℝ}
    (hD : D.IsDiag) (v : ι → ℝ) (i : ι) : (D *ᵥ v) i = D i i * v i := by
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single i]
  · intro j _ hj
    rw [hD hj.symm, zero_mul]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

private lemma tensorMulVec_matMulTensor_of_isDiag {r : ℕ} {ι : Type*} [Fintype ι]
    {D : Matrix ι ι ℝ} (hD : D.IsDiag) (M : (Fin r → ι) → ℝ) (u : ι → ℝ) (i : ι) :
    Complementarity.tensorMulVec (matMulTensor D M) u i =
      D i i * Complementarity.tensorMulVec M u i := by
  by_cases hr : 1 ≤ r
  · rw [tensorMulVec_matMulTensor hr, mulVec_apply_of_isDiag hD]
  · obtain rfl : r = 0 := by omega
    simp

/-- Left multiplication by a positive diagonal matrix preserves and reflects semipositivity of a
real tensor. -/
theorem isSemipositiveTensor_iff_matMulTensor_of_isPosDiagMatrix {r : ℕ} {ι : Type*} [Fintype ι]
    {M : (Fin r → ι) → ℝ} {D : Matrix ι ι ℝ} (hD : IsPosDiagMatrix D) :
    IsSemipositiveTensor M ↔ IsSemipositiveTensor (matMulTensor D M) := by
  rw [isSemipositiveTensor_iff, isSemipositiveTensor_iff]
  refine ⟨fun hM u hu hne ↦ ?_, fun hDM u hu hne ↦ ?_⟩
  · obtain ⟨l, hul, hMl⟩ := hM u hu hne
    refine ⟨l, hul, ?_⟩
    rw [tensorMulVec_matMulTensor_of_isDiag hD.1]
    exact mul_nonneg (hD.2 l).le hMl
  · obtain ⟨l, hul, hDMl⟩ := hDM u hu hne
    rw [tensorMulVec_matMulTensor_of_isDiag hD.1] at hDMl
    exact ⟨l, hul, nonneg_of_mul_nonneg_right hDMl (hD.2 l)⟩

/-- Left multiplication by a positive diagonal matrix preserves and reflects strict semipositivity
of a real tensor. -/
theorem isStrictlySemipositiveTensor_iff_matMulTensor_of_isPosDiagMatrix {r : ℕ} {ι : Type*}
    [Fintype ι] {M : (Fin r → ι) → ℝ} {D : Matrix ι ι ℝ} (hD : IsPosDiagMatrix D) :
    IsStrictlySemipositiveTensor M ↔ IsStrictlySemipositiveTensor (matMulTensor D M) := by
  rw [isStrictlySemipositiveTensor_iff, isStrictlySemipositiveTensor_iff]
  refine ⟨fun hM u hu hne ↦ ?_, fun hDM u hu hne ↦ ?_⟩
  · obtain ⟨l, hul, hMl⟩ := hM u hu hne
    refine ⟨l, hul, ?_⟩
    rw [tensorMulVec_matMulTensor_of_isDiag hD.1]
    exact mul_pos (hD.2 l) hMl
  · obtain ⟨l, hul, hDMl⟩ := hDM u hu hne
    rw [tensorMulVec_matMulTensor_of_isDiag hD.1] at hDMl
    exact ⟨l, hul, pos_of_mul_pos_right hDMl (hD.2 l).le⟩

/-- `Matrix.diagonal d` specialization of positive diagonal scaling invariance for semipositive
tensors. -/
theorem isSemipositiveTensor_iff_matMulTensor_diagonal {r : ℕ} {ι : Type*} [Fintype ι]
    [DecidableEq ι] {M : (Fin r → ι) → ℝ} {d : ι → ℝ} (hd : ∀ i, 0 < d i) :
    IsSemipositiveTensor M ↔ IsSemipositiveTensor (matMulTensor (Matrix.diagonal d) M) :=
  isSemipositiveTensor_iff_matMulTensor_of_isPosDiagMatrix (isPosDiagMatrix_diagonal.mpr hd)

/-- `Matrix.diagonal d` specialization of positive diagonal scaling invariance for strictly
semipositive tensors. -/
theorem isStrictlySemipositiveTensor_iff_matMulTensor_diagonal {r : ℕ} {ι : Type*} [Fintype ι]
    [DecidableEq ι] {M : (Fin r → ι) → ℝ} {d : ι → ℝ} (hd : ∀ i, 0 < d i) :
    IsStrictlySemipositiveTensor M ↔
      IsStrictlySemipositiveTensor (matMulTensor (Matrix.diagonal d) M) :=
  isStrictlySemipositiveTensor_iff_matMulTensor_of_isPosDiagMatrix
    (isPosDiagMatrix_diagonal.mpr hd)

private lemma tensorMulVec_castOrder {r₁ r₂ : ℕ} {ι : Type*} [Fintype ι] (h : r₁ = r₂)
    (A : (Fin r₁ → ι) → ℝ) (u : ι → ℝ) :
    Complementarity.tensorMulVec (Hypermatrix.castOrder h A) u =
      Complementarity.tensorMulVec A u := by
  rw [tensorMulVec_eq_contract, tensorMulVec_eq_contract, Hypermatrix.contract_castOrder]

/-- Direct `Complementarity.shaoProd` form of positive diagonal scaling invariance for semipositive
tensors of order `1 ≤ r`. -/
theorem isSemipositiveTensor_iff_shaoProd_of_isPosDiagMatrix {r : ℕ} {ι : Type*} [Fintype ι]
    (hr : 1 ≤ r) {M : (Fin r → ι) → ℝ} {D : Matrix ι ι ℝ} (hD : IsPosDiagMatrix D) :
    IsSemipositiveTensor M ↔
      IsSemipositiveTensor (Complementarity.shaoProd (Complementarity.tensorOfMatrix D) M) := by
  rw [isSemipositiveTensor_iff_matMulTensor_of_isPosDiagMatrix hD, shaoProd_tensorOfMatrix_left hr,
    isSemipositiveTensor_iff, isSemipositiveTensor_iff]
  simp_rw [tensorMulVec_castOrder]

/-- Direct `Complementarity.shaoProd` form of positive diagonal scaling invariance for strictly
semipositive tensors of order `1 ≤ r`. -/
theorem isStrictlySemipositiveTensor_iff_shaoProd_of_isPosDiagMatrix {r : ℕ} {ι : Type*}
    [Fintype ι] (hr : 1 ≤ r) {M : (Fin r → ι) → ℝ} {D : Matrix ι ι ℝ} (hD : IsPosDiagMatrix D) :
    IsStrictlySemipositiveTensor M ↔
      IsStrictlySemipositiveTensor
        (Complementarity.shaoProd (Complementarity.tensorOfMatrix D) M) := by
  rw [isStrictlySemipositiveTensor_iff_matMulTensor_of_isPosDiagMatrix hD,
    shaoProd_tensorOfMatrix_left hr, isStrictlySemipositiveTensor_iff,
    isStrictlySemipositiveTensor_iff]
  simp_rw [tensorMulVec_castOrder]

/-- Left multiplication of a semipositive tensor by a nonnegative diagonal matrix yields a
semipositive tensor. -/
theorem IsSemipositiveTensor.matMulTensor_of_isNonnegDiagMatrix {r : ℕ} {ι : Type*} [Fintype ι]
    {M : (Fin r → ι) → ℝ} (hM : IsSemipositiveTensor M) {D : Matrix ι ι ℝ}
    (hD : IsNonnegDiagMatrix D) : IsSemipositiveTensor (matMulTensor D M) := by
  rw [isSemipositiveTensor_iff] at hM ⊢
  intro u hu hne
  obtain ⟨l, hul, hMl⟩ := hM u hu hne
  refine ⟨l, hul, ?_⟩
  rw [tensorMulVec_matMulTensor_of_isDiag hD.1]
  exact mul_nonneg (hD.2 l) hMl

/-- `Matrix.diagonal d` specialization of nonnegative diagonal scaling of a semipositive tensor. -/
theorem IsSemipositiveTensor.matMulTensor_diagonal {r : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : (Fin r → ι) → ℝ} (hM : IsSemipositiveTensor M) {d : ι → ℝ} (hd : ∀ i, 0 ≤ d i) :
    IsSemipositiveTensor (matMulTensor (Matrix.diagonal d) M) :=
  hM.matMulTensor_of_isNonnegDiagMatrix (isNonnegDiagMatrix_diagonal.mpr hd)

end DiagonalMatrixScaling

/-! ### Remark 3.1 & Example 3.2: Failure of converse for nonnegative diagonal scaling -/

section Example32

/-- Order-`4`, dimension-`2` real tensor that is not semipositive, yet becomes semipositive after
left multiplication by singular nonnegative diagonal matrices. -/
def example32Tensor (α : Fin 4 → Fin 2) : ℝ :=
  match α 0, α 1, α 2, α 3 with
  | 0, 0, 0, 0 => 1 | 0, 0, 1, 0 => -1 | 0, 0, 0, 1 => -3 | 0, 1, 1, 1 => -1
  | 0, 1, 0, 0 => 1 | 1, 0, 1, 0 => -3 | 1, 1, 1, 1 => 2 | _, _, _, _ => 0
theorem example32Tensor_def :
    example32Tensor = fun α : Fin 4 → Fin 2 ↦
      match α 0, α 1, α 2, α 3 with
      | 0, 0, 0, 0 => 1 | 0, 0, 1, 0 => -1 | 0, 0, 0, 1 => -3 | 0, 1, 1, 1 => -1
      | 0, 1, 0, 0 => 1 | 1, 0, 1, 0 => -3 | 1, 1, 1, 1 => 2 | _, _, _, _ => 0 := rfl

/-- Singular nonnegative diagonal `2 × 2` matrix `diag(0, 3)`. -/
def example32Diag1 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 0], ![0, 3]]

/-- Singular nonnegative diagonal `2 × 2` matrix `diag(2, 0)`. -/
def example32Diag2 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 0], ![0, 0]]

/-- Scaled tensor `D₁ M` obtained from `example32Diag1` and `example32Tensor`. -/
def example32TensorB : (Fin 4 → Fin 2) → ℝ := matMulTensor example32Diag1 example32Tensor

/-- Scaled tensor `D₂ M` obtained from `example32Diag2` and `example32Tensor`. -/
def example32TensorC : (Fin 4 → Fin 2) → ℝ := matMulTensor example32Diag2 example32Tensor

private lemma example32Tensor_vec (a b c d : Fin 2) :
    example32Tensor ![a, b, c, d] =
      match a, b, c, d with
      | 0, 0, 0, 0 => 1 | 0, 0, 1, 0 => -1 | 0, 0, 0, 1 => -3 | 0, 1, 1, 1 => -1
      | 0, 1, 0, 0 => 1 | 1, 0, 1, 0 => -3 | 1, 1, 1, 1 => 2 | _, _, _, _ => 0 := rfl

/-- Cubic contraction formula for `example32Tensor` on `Fin 2 → ℝ`. -/
theorem tensorMulVec_example32Tensor (u : Fin 2 → ℝ) :
    Complementarity.tensorMulVec example32Tensor u =
      ![u 0 ^ 3 - 3 * u 0 ^ 2 * u 1 - u 1 ^ 3,
        -3 * u 0 ^ 2 * u 1 + 2 * u 1 ^ 3] := by
  have h0 : Complementarity.tensorMulVec example32Tensor u 0 =
      u 0 ^ 3 - 3 * u 0 ^ 2 * u 1 - u 1 ^ 3 := by
    rw [tensorMulVec_order4_apply]; simp only [Fin.sum_univ_two, example32Tensor_vec]; ring
  have h1 : Complementarity.tensorMulVec example32Tensor u 1 =
      -3 * u 0 ^ 2 * u 1 + 2 * u 1 ^ 3 := by
    rw [tensorMulVec_order4_apply]; simp only [Fin.sum_univ_two, example32Tensor_vec]; ring
  ext i; rcases fin2_eq i with rfl | rfl; exacts [h0, h1]

/-- Evaluating `tensorMulVec example32Tensor` at `![1, 1]` yields `![-3, -1]`. -/
theorem tensorMulVec_example32Tensor_ones :
    Complementarity.tensorMulVec example32Tensor ![1, 1] = ![-3, -1] := by
  rw [tensorMulVec_example32Tensor]
  ext i
  fin_cases i <;> norm_num

/-- `example32Tensor` is not a semipositive tensor. -/
theorem not_isSemipositiveTensor_example32Tensor : ¬ IsSemipositiveTensor example32Tensor := by
  rw [isSemipositiveTensor_iff]
  intro h
  have hne : (![1, 1] : Fin 2 → ℝ) ≠ 0 := fun h0 ↦ by
    have h1 := congrFun h0 0
    norm_num at h1
  obtain ⟨l, _, hMl⟩ := h ![1, 1] (fun i ↦ by fin_cases i <;> norm_num) hne
  rw [tensorMulVec_example32Tensor_ones] at hMl
  fin_cases l <;> norm_num at hMl

/-- `example32Diag1` is a nonnegative diagonal matrix. -/
theorem isNonnegDiagMatrix_example32Diag1 : IsNonnegDiagMatrix example32Diag1 := by
  rw [isNonnegDiagMatrix_iff]
  refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp_all [example32Diag1]
  · fin_cases i <;> norm_num [example32Diag1]

/-- `example32Diag2` is a nonnegative diagonal matrix. -/
theorem isNonnegDiagMatrix_example32Diag2 : IsNonnegDiagMatrix example32Diag2 := by
  rw [isNonnegDiagMatrix_iff]
  refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp_all [example32Diag2]
  · fin_cases i <;> norm_num [example32Diag2]

/-- Entrywise characterization of `example32TensorB = matMulTensor example32Diag1 example32Tensor`:
`![1, 0, 1, 0] ↦ -9`, `![1, 1, 1, 1] ↦ 6`, and `0` elsewhere. -/
theorem example32TensorB_apply (α : Fin 4 → Fin 2) :
    example32TensorB α =
      match α 0, α 1, α 2, α 3 with
      | 1, 0, 1, 0 => -9
      | 1, 1, 1, 1 => 6
      | _, _, _, _ => 0 := by
  have hα : α = ![α 0, α 1, α 2, α 3] := funext fun j ↦ by fin_cases j <;> rfl
  rw [hα]
  rcases fin2_eq (α 0) with h0 | h0 <;> rcases fin2_eq (α 1) with h1 | h1 <;>
    rcases fin2_eq (α 2) with h2 | h2 <;> rcases fin2_eq (α 3) with h3 | h3 <;>
    · rw [h0, h1, h2, h3, example32TensorB, matMulTensor_apply (by decide : 1 ≤ 4),
        Fin.sum_univ_two]
      norm_num [example32Diag1, example32Tensor, Function.update]

/-- Cubic contraction formula for `example32TensorB` on `Fin 2 → ℝ`. -/
theorem tensorMulVec_example32TensorB (u : Fin 2 → ℝ) :
    Complementarity.tensorMulVec example32TensorB u =
      ![0, -9 * u 0 ^ 2 * u 1 + 6 * u 1 ^ 3] := by
  rw [example32TensorB, tensorMulVec_matMulTensor (by decide : 1 ≤ 4),
    tensorMulVec_example32Tensor]
  ext i
  fin_cases i
  · simp [example32Diag1, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · simp [example32Diag1, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring

/-- `example32TensorB` is a semipositive tensor. -/
theorem isSemipositiveTensor_example32TensorB : IsSemipositiveTensor example32TensorB := by
  rw [isSemipositiveTensor_iff]
  intro u hu hne
  rw [tensorMulVec_example32TensorB]
  by_cases h0 : 0 < u 0
  · exact ⟨0, h0, by simp⟩
  · have hu0 : u 0 = 0 := le_antisymm (le_of_not_gt h0) (hu 0)
    obtain ⟨l, hl⟩ := exists_pos_coord_of_nonneg_ne_zero hu hne
    have hl1 : l = 1 := by fin_cases l <;> simp_all
    subst hl1
    refine ⟨1, hl, ?_⟩
    simp [hu0]
    linarith [pow_nonneg (hu 1) 3]

/-- Entrywise characterization of `example32TensorC = matMulTensor example32Diag2 example32Tensor`:
`![0, 0, 0, 0] ↦ 2`, `![0, 0, 1, 0] ↦ -2`, `![0, 0, 0, 1] ↦ -6`, `![0, 1, 1, 1] ↦ -2`,
`![0, 1, 0, 0] ↦ 2`, and `0` elsewhere. -/
theorem example32TensorC_apply (α : Fin 4 → Fin 2) :
    example32TensorC α =
      match α 0, α 1, α 2, α 3 with
      | 0, 0, 0, 0 => 2
      | 0, 0, 1, 0 => -2
      | 0, 0, 0, 1 => -6
      | 0, 1, 1, 1 => -2
      | 0, 1, 0, 0 => 2
      | _, _, _, _ => 0 := by
  have hα : α = ![α 0, α 1, α 2, α 3] := funext fun j ↦ by fin_cases j <;> rfl
  rw [hα]
  rcases fin2_eq (α 0) with h0 | h0 <;> rcases fin2_eq (α 1) with h1 | h1 <;>
    rcases fin2_eq (α 2) with h2 | h2 <;> rcases fin2_eq (α 3) with h3 | h3 <;>
    · rw [h0, h1, h2, h3, example32TensorC, matMulTensor_apply (by decide : 1 ≤ 4),
        Fin.sum_univ_two]
      norm_num [example32Diag2, example32Tensor, Function.update]

/-- Cubic contraction formula for `example32TensorC` on `Fin 2 → ℝ`. -/
theorem tensorMulVec_example32TensorC (u : Fin 2 → ℝ) :
    Complementarity.tensorMulVec example32TensorC u =
      ![2 * u 0 ^ 3 - 6 * u 0 ^ 2 * u 1 - 2 * u 1 ^ 3, 0] := by
  rw [example32TensorC, tensorMulVec_matMulTensor (by decide : 1 ≤ 4),
    tensorMulVec_example32Tensor]
  ext i
  fin_cases i
  · simp [example32Diag2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring
  · simp [example32Diag2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- `example32TensorC` is a semipositive tensor. -/
theorem isSemipositiveTensor_example32TensorC : IsSemipositiveTensor example32TensorC := by
  rw [isSemipositiveTensor_iff]
  intro u hu hne
  rw [tensorMulVec_example32TensorC]
  by_cases h1 : 0 < u 1
  · exact ⟨1, h1, by simp⟩
  · have hu1 : u 1 = 0 := le_antisymm (le_of_not_gt h1) (hu 1)
    obtain ⟨l, hl⟩ := exists_pos_coord_of_nonneg_ne_zero hu hne
    have hl0 : l = 0 := by fin_cases l <;> simp_all
    subst hl0
    refine ⟨0, hl, ?_⟩
    simp [hu1]
    linarith [pow_nonneg (hu 0) 3]

/-- A real tensor `M` need not be semipositive even when `matMulTensor D M` is semipositive for a
nonnegative diagonal matrix `D`. -/
theorem exists_nonnegDiag_matMulTensor_isSemipositive_not_isSemipositive :
    ∃ (M : (Fin 4 → Fin 2) → ℝ) (D : Matrix (Fin 2) (Fin 2) ℝ),
      IsNonnegDiagMatrix D ∧ IsSemipositiveTensor (matMulTensor D M) ∧
        ¬ IsSemipositiveTensor M :=
  ⟨example32Tensor, example32Diag1, isNonnegDiagMatrix_example32Diag1,
    isSemipositiveTensor_example32TensorB, not_isSemipositiveTensor_example32Tensor⟩

end Example32

/-! ### Permutation matrix conjugation invariance (Theorem 3.2) -/

section PermutationConjugation

/-- A real square matrix `P` is a permutation matrix if `P = σ.permMatrix ℝ` for some permutation
`σ : Equiv.Perm ι`. -/
def IsPermMatrix {ι : Type*} [DecidableEq ι] (P : Matrix ι ι ℝ) : Prop :=
  ∃ σ : Equiv.Perm ι, P = σ.permMatrix ℝ

theorem isPermMatrix_def {ι : Type*} [DecidableEq ι] (P : Matrix ι ι ℝ) :
    IsPermMatrix P = ∃ σ : Equiv.Perm ι, P = σ.permMatrix ℝ := rfl

@[simp, grind =] theorem isPermMatrix_iff {ι : Type*} [DecidableEq ι] {P : Matrix ι ι ℝ} :
    IsPermMatrix P ↔ ∃ σ : Equiv.Perm ι, P = σ.permMatrix ℝ := Iff.rfl

/-- Every `σ.permMatrix ℝ` satisfies `IsPermMatrix`. -/
theorem isPermMatrix_permMatrix {ι : Type*} [DecidableEq ι] (σ : Equiv.Perm ι) :
    IsPermMatrix (σ.permMatrix ℝ) := ⟨σ, rfl⟩

/-- The transpose of a permutation matrix is a permutation matrix. -/
theorem IsPermMatrix.transpose {ι : Type*} [DecidableEq ι] {P : Matrix ι ι ℝ}
    (hP : IsPermMatrix P) : IsPermMatrix Pᵀ := by
  rcases hP with ⟨σ, rfl⟩
  exact ⟨σ⁻¹, Matrix.transpose_permMatrix σ⟩

/-- Vector-action characterization of `IsPermMatrix`: `P` is a permutation matrix iff there exists a
permutation `σ` such that `(P *ᵥ v) k = v (σ k)` for every vector `v`. -/
theorem isPermMatrix_iff_exists_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℝ} :
    IsPermMatrix P ↔ ∃ σ : Equiv.Perm ι, ∀ v : ι → ℝ, P *ᵥ v = v ∘ σ := by
  refine ⟨?_, ?_⟩
  · rintro ⟨σ, rfl⟩
    exact ⟨σ, fun v ↦ Matrix.permMatrix_mulVec σ⟩
  · rintro ⟨σ, hmul⟩
    refine ⟨σ, ext fun i j ↦ ?_⟩
    have hij := congrFun (hmul (Pi.single j 1)) i
    have hσ := congrFun (Matrix.permMatrix_mulVec σ (v := Pi.single j (1 : ℝ))) i
    simpa [Matrix.mulVec_single_one] using hij.trans hσ.symm

/-- Inverse conjugation law `Pᵀ (P M Pᵀ) P = M` for any permutation matrix `P` and order `1 ≤ r`.
-/
theorem perm_conj_inv {r : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (hr : 1 ≤ r)
    {P : Matrix ι ι ℝ} (hP : IsPermMatrix P) (M : (Fin r → ι) → ℝ) :
    tensorMulMat (matMulTensor Pᵀ (tensorMulMat (matMulTensor P M) Pᵀ)) P = M := by
  rcases hP with ⟨σ, rfl⟩
  have hinv : (σ.permMatrix ℝ)ᵀ * σ.permMatrix ℝ = 1 := by
    rw [Matrix.transpose_permMatrix, ← Matrix.permMatrix_mul, mul_inv_cancel,
      Matrix.permMatrix_one]
  rw [tensorMulMat_matMulTensor, tensorMulMat_mul, hinv, tensorMulMat_one hr, ← matMulTensor_mul,
    hinv, matMulTensor_one hr]

private lemma tensorMulVec_permMatrix_conj {r : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : Equiv.Perm ι) (M : (Fin r → ι) → ℝ) (u : ι → ℝ) :
    Complementarity.tensorMulVec
        (tensorMulMat (matMulTensor (σ.permMatrix ℝ) M) (σ.permMatrix ℝ)ᵀ) u =
      Complementarity.tensorMulVec M (u ∘ σ.symm) ∘ σ := by
  by_cases hr : 1 ≤ r
  · rw [tensorMulVec_tensorMulMat hr, tensorMulVec_matMulTensor hr, Matrix.transpose_permMatrix,
      Matrix.permMatrix_mulVec, Matrix.permMatrix_mulVec]
    rfl
  · obtain rfl : r = 0 := by omega
    ext k
    simp

/-- Conjugating a real tensor by `σ.permMatrix ℝ` preserves and reflects semipositivity. -/
theorem isSemipositiveTensor_iff_permMatrix_conj {r : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : Equiv.Perm ι) {M : (Fin r → ι) → ℝ} :
    IsSemipositiveTensor M ↔
      IsSemipositiveTensor
        (tensorMulMat (matMulTensor (σ.permMatrix ℝ) M) (σ.permMatrix ℝ)ᵀ) := by
  rw [isSemipositiveTensor_iff, isSemipositiveTensor_iff]
  refine ⟨fun hM u hu hne ↦ ?_, fun hPM v hv hne ↦ ?_⟩
  · have hv_nn : ∀ i, 0 ≤ (u ∘ σ.symm) i := fun i ↦ hu (σ.symm i)
    have hv_ne : u ∘ σ.symm ≠ 0 := fun h0 ↦
      hne (funext fun k ↦ by simpa using congrFun h0 (σ k))
    obtain ⟨l, hvl, hMl⟩ := hM (u ∘ σ.symm) hv_nn hv_ne
    refine ⟨σ.symm l, hvl, ?_⟩
    rw [tensorMulVec_permMatrix_conj]
    simpa using hMl
  · have hu_nn : ∀ i, 0 ≤ (v ∘ σ) i := fun i ↦ hv (σ i)
    have hu_ne : v ∘ σ ≠ 0 := fun h0 ↦
      hne (funext fun k ↦ by simpa using congrFun h0 (σ.symm k))
    obtain ⟨k, huk, hPMk⟩ := hPM (v ∘ σ) hu_nn hu_ne
    rw [tensorMulVec_permMatrix_conj] at hPMk
    have hcomp : (v ∘ σ) ∘ σ.symm = v := funext fun i ↦ by simp
    rw [hcomp] at hPMk
    exact ⟨σ k, huk, hPMk⟩

/-- Conjugating a real tensor by `σ.permMatrix ℝ` preserves and reflects strict semipositivity. -/
theorem isStrictlySemipositiveTensor_iff_permMatrix_conj {r : ℕ} {ι : Type*} [Fintype ι]
    [DecidableEq ι] (σ : Equiv.Perm ι) {M : (Fin r → ι) → ℝ} :
    IsStrictlySemipositiveTensor M ↔
      IsStrictlySemipositiveTensor
        (tensorMulMat (matMulTensor (σ.permMatrix ℝ) M) (σ.permMatrix ℝ)ᵀ) := by
  rw [isStrictlySemipositiveTensor_iff, isStrictlySemipositiveTensor_iff]
  refine ⟨fun hM u hu hne ↦ ?_, fun hPM v hv hne ↦ ?_⟩
  · have hv_nn : ∀ i, 0 ≤ (u ∘ σ.symm) i := fun i ↦ hu (σ.symm i)
    have hv_ne : u ∘ σ.symm ≠ 0 := fun h0 ↦
      hne (funext fun k ↦ by simpa using congrFun h0 (σ k))
    obtain ⟨l, hvl, hMl⟩ := hM (u ∘ σ.symm) hv_nn hv_ne
    refine ⟨σ.symm l, hvl, ?_⟩
    rw [tensorMulVec_permMatrix_conj]
    simpa using hMl
  · have hu_nn : ∀ i, 0 ≤ (v ∘ σ) i := fun i ↦ hv (σ i)
    have hu_ne : v ∘ σ ≠ 0 := fun h0 ↦
      hne (funext fun k ↦ by simpa using congrFun h0 (σ.symm k))
    obtain ⟨k, huk, hPMk⟩ := hPM (v ∘ σ) hu_nn hu_ne
    rw [tensorMulVec_permMatrix_conj] at hPMk
    have hcomp : (v ∘ σ) ∘ σ.symm = v := funext fun i ↦ by simp
    rw [hcomp] at hPMk
    exact ⟨σ k, huk, hPMk⟩

/-- Conjugation by any permutation matrix `P` preserves and reflects semipositivity of a real
tensor. -/
theorem isSemipositiveTensor_iff_perm_conj {r : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℝ} (hP : IsPermMatrix P) {M : (Fin r → ι) → ℝ} :
    IsSemipositiveTensor M ↔ IsSemipositiveTensor (tensorMulMat (matMulTensor P M) Pᵀ) := by
  rcases hP with ⟨σ, rfl⟩
  exact isSemipositiveTensor_iff_permMatrix_conj σ

/-- Conjugation by any permutation matrix `P` preserves and reflects strict semipositivity of a
real tensor. -/
theorem isStrictlySemipositiveTensor_iff_perm_conj {r : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℝ} (hP : IsPermMatrix P) {M : (Fin r → ι) → ℝ} :
    IsStrictlySemipositiveTensor M ↔
      IsStrictlySemipositiveTensor (tensorMulMat (matMulTensor P M) Pᵀ) := by
  rcases hP with ⟨σ, rfl⟩
  exact isStrictlySemipositiveTensor_iff_permMatrix_conj σ

end PermutationConjugation

/-! ### Entrywise nonnegative perturbations (Theorem 3.3) -/

section NonnegativePerturbation

private lemma tensorMulVec_nonneg_of_isNonneg {r : ℕ} {ι : Type*} [Fintype ι]
    {N : (Fin r → ι) → ℝ} (hN : Hypermatrix.IsNonneg N) {u : ι → ℝ} (hu : ∀ i, 0 ≤ u i)
    (l : ι) : 0 ≤ Complementarity.tensorMulVec N u l := by
  by_cases hr : 1 ≤ r
  · rw [Complementarity.tensorMulVec_apply hr]
    exact Finset.sum_nonneg fun α _ ↦
      mul_nonneg ((Hypermatrix.isNonneg_iff N).mp hN _)
        (Finset.prod_nonneg fun j _ ↦ hu (α j))
  · obtain rfl : r = 0 := by omega
    simp

/-- Adding an entrywise nonnegative tensor `N` to a semipositive tensor `M` yields a semipositive
tensor. -/
theorem IsSemipositiveTensor.add_of_isNonneg {r : ℕ} {ι : Type*} [Fintype ι]
    {M N : (Fin r → ι) → ℝ} (hM : IsSemipositiveTensor M) (hN : Hypermatrix.IsNonneg N) :
    IsSemipositiveTensor (M + N) := by
  rw [isSemipositiveTensor_iff] at hM ⊢
  intro u hu hne
  obtain ⟨l, hul, hMl⟩ := hM u hu hne
  refine ⟨l, hul, ?_⟩
  rw [Complementarity.tensorMulVec_add_left, Pi.add_apply]
  exact add_nonneg hMl (tensorMulVec_nonneg_of_isNonneg hN hu l)

/-- Adding an entrywise nonnegative tensor `N` to a strictly semipositive tensor `M` yields a
strictly semipositive tensor. -/
theorem IsStrictlySemipositiveTensor.add_of_isNonneg {r : ℕ} {ι : Type*} [Fintype ι]
    {M N : (Fin r → ι) → ℝ} (hM : IsStrictlySemipositiveTensor M) (hN : Hypermatrix.IsNonneg N) :
    IsStrictlySemipositiveTensor (M + N) := by
  rw [isStrictlySemipositiveTensor_iff] at hM ⊢
  intro u hu hne
  obtain ⟨l, hul, hMl⟩ := hM u hu hne
  refine ⟨l, hul, ?_⟩
  rw [Complementarity.tensorMulVec_add_left, Pi.add_apply]
  exact add_pos_of_pos_of_nonneg hMl (tensorMulVec_nonneg_of_isNonneg hN hu l)

end NonnegativePerturbation

/-! ### Positive null vectors of diagonal perturbations (Theorem 3.4) -/

section PositiveNullVectorCharacterization

/-- Contracting a diagonal tensor `D` of order `1 ≤ r` against `u` multiplies each main-diagonal
entry `D (fun _ ↦ i)` by `u i ^ (r - 1)`. -/
theorem IsDiagonalTensor.tensorMulVec_apply {r : ℕ} {ι : Type*} [Fintype ι] (hr : 1 ≤ r)
    {D : (Fin r → ι) → ℝ} (hD : IsDiagonalTensor D) (u : ι → ℝ) (i : ι) :
    Complementarity.tensorMulVec D u i = D (fun _ ↦ i) * u i ^ (r - 1) := by
  classical
  rw [Complementarity.tensorMulVec_apply hr, Finset.sum_eq_single (fun _ : Fin (r - 1) ↦ i)]
  · have hconst :
        (Fin.cons i (fun _ : Fin (r - 1) ↦ i) ∘ Fin.cast (Nat.sub_add_cancel hr).symm) =
          fun _ : Fin r ↦ i := by
      funext j
      simp only [Function.comp_apply]
      cases Fin.cast (Nat.sub_add_cancel hr).symm j using Fin.cases <;> rfl
    rw [hconst]
    simp
  · intro α _ hne
    obtain ⟨k, hk⟩ := Function.ne_iff.mp hne
    let j₀ : Fin r := Fin.cast (Nat.sub_add_cancel hr) 0
    let j₁ : Fin r := Fin.cast (Nat.sub_add_cancel hr) k.succ
    have hzero : D (Fin.cons i α ∘ Fin.cast (Nat.sub_add_cancel hr).symm) = 0 := by
      refine isDiagonalTensor_iff.mp hD _ ⟨j₁, j₀, ?_⟩
      simpa [j₀, j₁, Function.comp_apply] using hk
    rw [hzero, zero_mul]
  · intro hi
    exact absurd (Finset.mem_univ _) hi

/-- In dimension at least `2` (`Nontrivial ι`) and order `2 ≤ r`, no diagonal tensor is entrywise
strictly positive on off-diagonal multi-indices (`IsPosTensor`), confirming that `D > O` for
diagonal tensors means strictly positive diagonal entries (`IsPosDiagonalTensor`). -/
theorem not_exists_isDiagonalTensor_and_isPosTensor {r : ℕ} {ι : Type*} [Nontrivial ι]
    (hr : 2 ≤ r) : ¬ ∃ D : (Fin r → ι) → ℝ, IsDiagonalTensor D ∧ IsPosTensor D := by
  classical
  rintro ⟨D, hdiag, hpos⟩
  obtain ⟨i, j, hij⟩ := exists_pair_ne ι
  let α : Fin r → ι := Function.update (fun _ : Fin r ↦ i) ⟨0, by omega⟩ j
  have hzero : D α = 0 := by
    refine isDiagonalTensor_iff.mp hdiag α ⟨⟨0, by omega⟩, ⟨1, hr⟩, ?_⟩
    simp [α, hij.symm]
  linarith [isPosTensor_iff.mp hpos α]

private lemma extendByZero_posSupport_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {u : ι → ℝ}
    (hu_nn : ∀ i, 0 ≤ u i) :
    let J : Finset ι := Finset.univ.filter fun i ↦ 0 < u i
    extendByZero J (fun k : J ↦ u k) = u := by
  intro J; funext i; rw [extendByZero_apply]; split_ifs with hi
  · rfl
  · exact (le_antisymm (le_of_not_gt fun hp ↦
      hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hp⟩)) (hu_nn i)).symm

/-- Assuming every proper principal subtensor of `M` is semipositive (`1 ≤ r`), `M` is semipositive
iff `M + D` admits no entrywise strictly positive null vector for any positive diagonal tensor `D`.
-/
theorem isSemipositiveTensor_iff_forall_posDiagonal_no_pos_nullVector {r : ℕ} {ι : Type*}
    [Fintype ι] [Nonempty ι] (hr : 1 ≤ r) {M : (Fin r → ι) → ℝ}
    (hprop : ∀ J : Finset ι, J ≠ Finset.univ → IsSemipositiveTensor (principalSubtensor M J)) :
    IsSemipositiveTensor M ↔
      ∀ D : (Fin r → ι) → ℝ, IsPosDiagonalTensor D →
        ¬ ∃ u : ι → ℝ, (∀ i, 0 < u i) ∧ IsNullVector (M + D) u := by
  refine ⟨fun hM D hD ⟨u, hu_pos, hnull⟩ ↦ ?_, fun hno ↦ ?_⟩
  · let i₀ : ι := Classical.arbitrary ι
    have hu_ne : u ≠ 0 := fun h0 ↦ (hu_pos i₀).ne' (congrFun h0 i₀)
    obtain ⟨l, hul, hMl⟩ := isSemipositiveTensor_iff.mp hM u (fun i ↦ (hu_pos i).le) hu_ne
    have hsum : Complementarity.tensorMulVec M u l + Complementarity.tensorMulVec D u l = 0 := by
      simpa [Complementarity.tensorMulVec_add_left] using congrFun (isNullVector_iff.mp hnull) l
    rcases isPosDiagonalTensor_iff.mp hD with ⟨hD_diag, hD_pos⟩
    rw [hD_diag.tensorMulVec_apply hr] at hsum
    linarith [mul_pos (hD_pos l) (pow_pos hul (r - 1))]
  · by_contra hnot; rw [isSemipositiveTensor_iff] at hnot; push Not at hnot
    obtain ⟨u, hu_nn, hu_ne, hu_neg⟩ := hnot
    classical
    have hu_pos : ∀ i : ι, 0 < u i := fun i₀ ↦ by
      by_contra hi₀
      let J : Finset ι := Finset.univ.filter fun i ↦ 0 < u i
      have hJ : J ≠ Finset.univ := fun heq ↦ by
        have hm : i₀ ∈ J := by rw [heq]; exact Finset.mem_univ i₀
        exact hi₀ (Finset.mem_filter.mp hm).2
      have hext : extendByZero J (fun k : J ↦ u k) = u := extendByZero_posSupport_eq hu_nn
      have huJ_ne : (fun k : J ↦ u k) ≠ 0 := fun h0 ↦ hu_ne (hext ▸ extendByZero_eq_zero_iff.mpr h0)
      obtain ⟨k, _, hMk⟩ := isSemipositiveTensor_iff.mp (hprop J hJ) _ (fun k ↦ hu_nn k) huJ_ne
      rw [← tensorMulVec_extendByZero M J _ k, hext] at hMk
      linarith [hu_neg k (Finset.mem_filter.mp k.2).2]
    let d : ι → ℝ := fun i ↦ -Complementarity.tensorMulVec M u i / u i ^ (r - 1)
    let D : (Fin r → ι) → ℝ := Hypermatrix.diagonalTensor r d
    have hD_pos : IsPosDiagonalTensor D :=
      (isPosDiagonalTensor_iff_exists_diagonalTensor hr).mpr
        ⟨d, fun i ↦ div_pos (neg_pos.mpr (hu_neg i (hu_pos i))) (pow_pos (hu_pos i) (r - 1)), rfl⟩
    have hnull : IsNullVector (M + D) u := by
      rw [isNullVector_iff]; ext i
      rw [Complementarity.tensorMulVec_add_left, Pi.add_apply, Pi.zero_apply,
        (isDiagonalTensor_diagonalTensor r d).tensorMulVec_apply hr,
        Hypermatrix.diagonalTensor_const (by omega : 0 < r)]
      simp only [d, div_mul_cancel₀ _ (pow_pos (hu_pos i) (r - 1)).ne', add_neg_cancel]
    exact hno D hD_pos ⟨u, hu_pos, hnull⟩

/-- Assuming every proper principal subtensor of `M` is strictly semipositive (`1 ≤ r`), `M` is
strictly semipositive iff `M + D` admits no entrywise strictly positive null vector for any
entrywise nonnegative diagonal tensor `D`. -/
theorem isStrictlySemipositiveTensor_iff_forall_nonnegDiagonal_no_pos_nullVector {r : ℕ}
    {ι : Type*} [Fintype ι] [Nonempty ι] (hr : 1 ≤ r) {M : (Fin r → ι) → ℝ}
    (hprop : ∀ J : Finset ι, J ≠ Finset.univ →
      IsStrictlySemipositiveTensor (principalSubtensor M J)) :
    IsStrictlySemipositiveTensor M ↔
      ∀ D : (Fin r → ι) → ℝ, IsDiagonalTensor D → Hypermatrix.IsNonneg D →
        ¬ ∃ u : ι → ℝ, (∀ i, 0 < u i) ∧ IsNullVector (M + D) u := by
  refine ⟨fun hM D hD_diag hD_nn ⟨u, hu_pos, hnull⟩ ↦ ?_, fun hno ↦ ?_⟩
  · let i₀ : ι := Classical.arbitrary ι
    have hu_ne : u ≠ 0 := fun h0 ↦ (hu_pos i₀).ne' (congrFun h0 i₀)
    obtain ⟨l, hul, hMl⟩ :=
      isStrictlySemipositiveTensor_iff.mp hM u (fun i ↦ (hu_pos i).le) hu_ne
    have hsum : Complementarity.tensorMulVec M u l + Complementarity.tensorMulVec D u l = 0 := by
      simpa [Complementarity.tensorMulVec_add_left] using congrFun (isNullVector_iff.mp hnull) l
    rw [hD_diag.tensorMulVec_apply hr] at hsum
    linarith [mul_nonneg ((Hypermatrix.isNonneg_iff D).mp hD_nn (fun _ ↦ l))
      (pow_nonneg hul.le (r - 1))]
  · by_contra hnot; rw [isStrictlySemipositiveTensor_iff] at hnot; push Not at hnot
    obtain ⟨u, hu_nn, hu_ne, hu_le⟩ := hnot
    classical
    have hu_pos : ∀ i : ι, 0 < u i := fun i₀ ↦ by
      by_contra hi₀
      let J : Finset ι := Finset.univ.filter fun i ↦ 0 < u i
      have hJ : J ≠ Finset.univ := fun heq ↦ by
        have hm : i₀ ∈ J := by rw [heq]; exact Finset.mem_univ i₀
        exact hi₀ (Finset.mem_filter.mp hm).2
      have hext : extendByZero J (fun k : J ↦ u k) = u := extendByZero_posSupport_eq hu_nn
      have huJ_ne : (fun k : J ↦ u k) ≠ 0 := fun h0 ↦ hu_ne (hext ▸ extendByZero_eq_zero_iff.mpr h0)
      obtain ⟨k, _, hMk⟩ :=
        isStrictlySemipositiveTensor_iff.mp (hprop J hJ) _ (fun k ↦ hu_nn k) huJ_ne
      rw [← tensorMulVec_extendByZero M J _ k, hext] at hMk
      linarith [hu_le k (Finset.mem_filter.mp k.2).2]
    let d : ι → ℝ := fun i ↦ -Complementarity.tensorMulVec M u i / u i ^ (r - 1)
    let D : (Fin r → ι) → ℝ := Hypermatrix.diagonalTensor r d
    have hd_nn : ∀ i : ι, 0 ≤ d i := fun i ↦
      div_nonneg (neg_nonneg.mpr (hu_le i (hu_pos i))) (pow_nonneg (hu_pos i).le (r - 1))
    have hnull : IsNullVector (M + D) u := by
      rw [isNullVector_iff]; ext i
      rw [Complementarity.tensorMulVec_add_left, Pi.add_apply, Pi.zero_apply,
        (isDiagonalTensor_diagonalTensor r d).tensorMulVec_apply hr,
        Hypermatrix.diagonalTensor_const (by omega : 0 < r)]
      simp only [d, div_mul_cancel₀ _ (pow_pos (hu_pos i) (r - 1)).ne', add_neg_cancel]
    exact hno D (isDiagonalTensor_diagonalTensor r d)
      (Hypermatrix.isNonneg_diagonalTensor r hd_nn) ⟨u, hu_pos, hnull⟩

end PositiveNullVectorCharacterization

/-! ### Identity perturbation characterization of semipositivity (Theorem 3.5) -/

section IdentityPerturbation

/-- For `1 ≤ r`, a real tensor `M` is semipositive iff `M + δ • Complementarity.idTensor r ι` is
strictly semipositive for every `0 < δ`. -/
theorem isSemipositiveTensor_iff_forall_pos_add_smul_idTensor {r : ℕ} {ι : Type*} [Fintype ι]
    [DecidableEq ι] (hr : 1 ≤ r) {M : (Fin r → ι) → ℝ} :
    IsSemipositiveTensor M ↔
      ∀ δ : ℝ, 0 < δ → IsStrictlySemipositiveTensor (M + δ • Complementarity.idTensor r ι) := by
  refine ⟨fun hM δ hδ ↦ ?_, fun hpert ↦ ?_⟩
  · rw [isStrictlySemipositiveTensor_iff]
    intro u hu hne
    obtain ⟨l, hul, hMl⟩ := isSemipositiveTensor_iff.mp hM u hu hne
    refine ⟨l, hul, ?_⟩
    rw [Complementarity.tensorMulVec_add_left, Pi.add_apply,
      Complementarity.tensorMulVec_smul_left, Pi.smul_apply, smul_eq_mul,
      Complementarity.tensorMulVec_idTensor hr]
    exact add_pos_of_nonneg_of_pos hMl (mul_pos hδ (pow_pos hul (r - 1)))
  · by_contra hnot
    rw [isSemipositiveTensor_iff] at hnot
    push Not at hnot
    obtain ⟨u, hu_nn, hu_ne, hu_neg⟩ := hnot
    let S : Finset ι := Finset.univ.filter fun l ↦ 0 < u l
    obtain ⟨i₀, hi₀⟩ := exists_pos_coord_of_nonneg_ne_zero hu_nn hu_ne
    have hS : S.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀⟩⟩
    let f : ι → ℝ := fun l ↦ -Complementarity.tensorMulVec M u l / (2 * u l ^ (r - 1))
    let δ : ℝ := S.inf' hS f
    have hδ_pos : 0 < δ := by
      rw [Finset.lt_inf'_iff hS]
      intro l hl
      have hul : 0 < u l := (Finset.mem_filter.mp hl).2
      exact div_pos (neg_pos.mpr (hu_neg l hul)) (mul_pos zero_lt_two (pow_pos hul (r - 1)))
    obtain ⟨l, hul, hMl⟩ :=
      isStrictlySemipositiveTensor_iff.mp (hpert δ hδ_pos) u hu_nn hu_ne
    rw [Complementarity.tensorMulVec_add_left, Pi.add_apply,
      Complementarity.tensorMulVec_smul_left, Pi.smul_apply, smul_eq_mul,
      Complementarity.tensorMulVec_idTensor hr] at hMl
    have hlS : l ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ l, hul⟩
    have hδ_le : δ ≤ f l := Finset.inf'_le f hlS
    have hpow_pos : 0 < u l ^ (r - 1) := pow_pos hul (r - 1)
    have hmul_le : δ * u l ^ (r - 1) ≤ -Complementarity.tensorMulVec M u l / 2 := by
      have hstep := mul_le_mul_of_nonneg_right hδ_le hpow_pos.le
      have hsimp : f l * u l ^ (r - 1) = -Complementarity.tensorMulVec M u l / 2 := by
        change (-Complementarity.tensorMulVec M u l / (2 * u l ^ (r - 1))) * u l ^ (r - 1) = _
        have hne_pow : u l ^ (r - 1) ≠ 0 := hpow_pos.ne'
        field_simp [hne_pow]
      rwa [hsimp] at hstep
    linarith [hu_neg l hul]

end IdentityPerturbation

/-! ### Unit diagonal interval `[0, I]` null-vector characterization (Theorem 3.6) -/

section UnitDiagInterval

/-- Membership in the unit diagonal matrix interval `[0, I]`: `G` is a diagonal matrix whose
diagonal entries lie in `Set.Icc 0 1`. -/
def MemUnitDiagInterval {ι : Type*} (G : Matrix ι ι ℝ) : Prop :=
  G.IsDiag ∧ ∀ i : ι, G i i ∈ Set.Icc (0 : ℝ) 1

theorem memUnitDiagInterval_def {ι : Type*} (G : Matrix ι ι ℝ) :
    MemUnitDiagInterval G = (G.IsDiag ∧ ∀ i : ι, G i i ∈ Set.Icc (0 : ℝ) 1) := rfl

@[simp, grind =] theorem memUnitDiagInterval_iff {ι : Type*} {G : Matrix ι ι ℝ} :
    MemUnitDiagInterval G ↔ G.IsDiag ∧ ∀ i : ι, G i i ∈ Set.Icc (0 : ℝ) 1 := Iff.rfl

/-- The zero matrix belongs to `[0, I]`. -/
theorem memUnitDiagInterval_zero {ι : Type*} :
    MemUnitDiagInterval (0 : Matrix ι ι ℝ) :=
  ⟨Matrix.isDiag_zero, fun _ ↦ ⟨le_rfl, zero_le_one⟩⟩

/-- The identity matrix belongs to `[0, I]`. -/
theorem memUnitDiagInterval_one {ι : Type*} [DecidableEq ι] :
    MemUnitDiagInterval (1 : Matrix ι ι ℝ) :=
  ⟨Matrix.isDiag_one, fun i ↦ by simp⟩

/-- `[0, I]` is closed under `G ↦ 1 - G`. -/
theorem MemUnitDiagInterval.one_sub {ι : Type*} [DecidableEq ι] {G : Matrix ι ι ℝ}
    (hG : MemUnitDiagInterval G) : MemUnitDiagInterval (1 - G) := by
  refine ⟨Matrix.isDiag_one.sub hG.1, fun i ↦ ?_⟩
  rcases hG.2 i with ⟨h0, h1⟩
  simp only [Matrix.sub_apply, Matrix.one_apply_eq, Set.mem_Icc]
  exact ⟨by linarith, by linarith⟩

/-- `Matrix.diagonal g` lies in `[0, I]` iff every coordinate `g i` lies in `Set.Icc 0 1`. -/
theorem memUnitDiagInterval_diagonal {ι : Type*} [DecidableEq ι] {g : ι → ℝ} :
    MemUnitDiagInterval (Matrix.diagonal g) ↔ ∀ i : ι, g i ∈ Set.Icc (0 : ℝ) 1 := by
  simp [memUnitDiagInterval_iff, Matrix.isDiag_diagonal]

/-- `G` lies in `[0, I]` iff `G = Matrix.diagonal g` for some `g : ι → ℝ` with values in `[0, 1]`.
-/
theorem memUnitDiagInterval_iff_exists_diagonal {ι : Type*} [DecidableEq ι] {G : Matrix ι ι ℝ} :
    MemUnitDiagInterval G ↔
      ∃ g : ι → ℝ, (∀ i, g i ∈ Set.Icc (0 : ℝ) 1) ∧ G = Matrix.diagonal g := by
  refine ⟨fun ⟨hdiag, hmem⟩ ↦ ⟨Matrix.diag G, hmem, hdiag.diagonal_diag.symm⟩, ?_⟩
  rintro ⟨g, hg, rfl⟩
  exact memUnitDiagInterval_diagonal.mpr hg

/-- For `2 ≤ r`, a real tensor `M` is strictly semipositive iff for every diagonal matrix
`G ∈ [0, I]`, the convex-combination tensor `G I + (I - G) M` has no nonzero nonnegative null
vector. -/
theorem isStrictlySemipositiveTensor_iff_forall_memUnitDiagInterval_no_nonneg_nullVector
    {r : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (hr : 2 ≤ r) {M : (Fin r → ι) → ℝ} :
    IsStrictlySemipositiveTensor M ↔
      ∀ G : Matrix ι ι ℝ, MemUnitDiagInterval G →
        ¬ ∃ u : ι → ℝ, (∀ i, 0 ≤ u i) ∧ u ≠ 0 ∧
          IsNullVector (matMulTensor G (Complementarity.idTensor r ι) +
            matMulTensor (1 - G) M) u := by
  have hr1 : 1 ≤ r := by omega
  refine ⟨fun hM G hG ⟨u, hu_nn, hu_ne, hnull⟩ ↦ ?_, fun hno ↦ ?_⟩
  · obtain ⟨l, hul, hMl⟩ := isStrictlySemipositiveTensor_iff.mp hM u hu_nn hu_ne
    have h0 := congrFun (isNullVector_iff.mp hnull) l
    rw [Complementarity.tensorMulVec_add_left, Pi.add_apply, Pi.zero_apply,
      tensorMulVec_matMulTensor hr1, tensorMulVec_matMulTensor hr1,
      mulVec_apply_of_isDiag hG.1, mulVec_apply_of_isDiag (Matrix.isDiag_one.sub hG.1),
      Complementarity.tensorMulVec_idTensor hr1, Matrix.sub_apply, Matrix.one_apply_eq] at h0
    rcases hG.2 l with ⟨hG0, hG1⟩
    have hpow : 0 < u l ^ (r - 1) := pow_pos hul (r - 1)
    by_cases hhalf : G l l ≤ 1 / 2 <;> nlinarith
  · by_contra hnot
    rw [isStrictlySemipositiveTensor_iff] at hnot
    push Not at hnot
    obtain ⟨u, hu_nn, hu_ne, hu_le⟩ := hnot
    let v : ι → ℝ := Complementarity.tensorMulVec M u
    let g : ι → ℝ := fun i ↦ if 0 < u i then (-v i) / (u i ^ (r - 1) - v i) else 1
    have hg_mem : ∀ i : ι, g i ∈ Set.Icc (0 : ℝ) 1 := fun i ↦ by
      simp only [g, Set.mem_Icc]
      split_ifs with hui
      · have hvi : v i ≤ 0 := hu_le i hui
        have hpow : 0 < u i ^ (r - 1) := pow_pos hui (r - 1)
        exact ⟨div_nonneg (by linarith) (by linarith),
          div_le_one_of_le₀ (by linarith) (by linarith)⟩
      · exact ⟨zero_le_one, le_rfl⟩
    let G : Matrix ι ι ℝ := Matrix.diagonal g
    have hG : MemUnitDiagInterval G := memUnitDiagInterval_diagonal.mpr hg_mem
    have hnull :
        IsNullVector (matMulTensor G (Complementarity.idTensor r ι) +
          matMulTensor (1 - G) M) u := by
      rw [isNullVector_iff]
      ext i
      rw [Complementarity.tensorMulVec_add_left, Pi.add_apply, Pi.zero_apply,
        tensorMulVec_matMulTensor hr1, tensorMulVec_matMulTensor hr1,
        mulVec_apply_of_isDiag hG.1, mulVec_apply_of_isDiag (Matrix.isDiag_one.sub hG.1),
        Complementarity.tensorMulVec_idTensor hr1, Matrix.sub_apply, Matrix.one_apply_eq]
      change Matrix.diagonal g i i * u i ^ (r - 1) + (1 - Matrix.diagonal g i i) * v i = 0
      rw [Matrix.diagonal_apply_eq]
      simp only [g]
      split_ifs with hui
      · have hvi : v i ≤ 0 := hu_le i hui
        have hpow : 0 < u i ^ (r - 1) := pow_pos hui (r - 1)
        have hden : u i ^ (r - 1) - v i ≠ 0 := by linarith
        field_simp [hden]
        ring
      · have hui0 : u i = 0 := le_antisymm (le_of_not_gt hui) (hu_nn i)
        rw [hui0, zero_pow (by omega : r - 1 ≠ 0)]
        ring
    exact hno G hG ⟨u, hu_nn, hu_ne, hnull⟩

/-- Positive even-order specialization (`r ≠ 0`, `Even r`) of the `[0, I]` null-vector
characterization of strictly semipositive tensors. -/
theorem isStrictlySemipositiveTensor_iff_forall_memUnitDiagInterval_no_nonneg_nullVector_of_even
    {r : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (hr : r ≠ 0) (he : Even r)
    {M : (Fin r → ι) → ℝ} :
    IsStrictlySemipositiveTensor M ↔
      ∀ G : Matrix ι ι ℝ, MemUnitDiagInterval G →
        ¬ ∃ u : ι → ℝ, (∀ i, 0 ≤ u i) ∧ u ≠ 0 ∧
          IsNullVector (matMulTensor G (Complementarity.idTensor r ι) +
            matMulTensor (1 - G) M) u := by
  have hr2 : 2 ≤ r := by
    obtain ⟨k, rfl⟩ := he
    omega
  exact isStrictlySemipositiveTensor_iff_forall_memUnitDiagInterval_no_nonneg_nullVector hr2

end UnitDiagInterval

/-! ### Row-diagonal tensors and semimonotone majorization matrices (Theorem 3.7) -/

section RowDiagonalMajorization

/-- For `2 ≤ r`, a row-diagonal real tensor `M` is semipositive iff its majorization matrix
`Hypermatrix.majorizationMatrix M` is semimonotone. -/
theorem IsRowDiagonal.isSemipositiveTensor_iff_isSemimonotone_majorizationMatrix {r : ℕ}
    {ι : Type*} [Fintype ι] (hr : 2 ≤ r) {M : (Fin r → ι) → ℝ} (hM : IsRowDiagonal M) :
    IsSemipositiveTensor M ↔ IsSemimonotone (Hypermatrix.majorizationMatrix M) := by
  have hk : r - 1 ≠ 0 := by omega
  have hp : (1 / ((r - 1 : ℕ) : ℝ)) ≠ 0 := one_div_ne_zero (Nat.cast_ne_zero.mpr hk)
  rw [isSemipositiveTensor_iff, isSemimonotone_iff]
  refine ⟨fun hsemi z hz_nn hz_ne ↦ ?_, fun hmon x hx_nn hx_ne ↦ ?_⟩
  · let u : ι → ℝ := rpowVec z (1 / ((r - 1 : ℕ) : ℝ))
    have hu_nn : ∀ i, 0 ≤ u i := rpowVec_nonneg hz_nn _
    have hu_ne : u ≠ 0 := fun h0 ↦ hz_ne ((rpowVec_eq_zero_iff_of_nonneg hz_nn hp).mp h0)
    obtain ⟨l, hul, hMl⟩ := hsemi u hu_nn hu_ne
    rw [hM.tensorMulVec_eq hr u, powVec_rpowVec_one_div hz_nn hk] at hMl
    exact ⟨l, (rpowVec_pos_iff_of_nonneg hz_nn hp l).mp hul, hMl⟩
  · let y : ι → ℝ := Hypermatrix.powVec (r - 1) x
    have hy_nn : ∀ i, 0 ≤ y i := fun i ↦ pow_nonneg (hx_nn i) (r - 1)
    obtain ⟨i₀, hi₀⟩ := exists_pos_coord_of_nonneg_ne_zero hx_nn hx_ne
    have hy_ne : y ≠ 0 := fun h0 ↦ (pow_pos hi₀ (r - 1)).ne' (congrFun h0 i₀)
    obtain ⟨t, hyt, hMt⟩ := hmon y hy_nn hy_ne
    have hxt : 0 < x t := by
      refine lt_of_le_of_ne (hx_nn t) fun h0 ↦ ?_
      change 0 < x t ^ (r - 1) at hyt
      rw [← h0, zero_pow hk] at hyt
      exact lt_irrefl 0 hyt
    rw [← hM.tensorMulVec_eq hr x] at hMt
    exact ⟨t, hxt, hMt⟩

/-- For `2 ≤ r`, a row-diagonal real tensor `M` is strictly semipositive iff its majorization matrix
`Hypermatrix.majorizationMatrix M` is strictly semimonotone. -/
theorem IsRowDiagonal.isStrictlySemipositiveTensor_iff_isStrictlySemimonotone_majorizationMatrix
    {r : ℕ} {ι : Type*} [Fintype ι] (hr : 2 ≤ r) {M : (Fin r → ι) → ℝ} (hM : IsRowDiagonal M) :
    IsStrictlySemipositiveTensor M ↔
      IsStrictlySemimonotone (Hypermatrix.majorizationMatrix M) := by
  have hk : r - 1 ≠ 0 := by omega
  have hp : (1 / ((r - 1 : ℕ) : ℝ)) ≠ 0 := one_div_ne_zero (Nat.cast_ne_zero.mpr hk)
  rw [isStrictlySemipositiveTensor_iff, isStrictlySemimonotone_iff]
  refine ⟨fun hsemi z hz_nn hz_ne ↦ ?_, fun hmon x hx_nn hx_ne ↦ ?_⟩
  · let u : ι → ℝ := rpowVec z (1 / ((r - 1 : ℕ) : ℝ))
    have hu_nn : ∀ i, 0 ≤ u i := rpowVec_nonneg hz_nn _
    have hu_ne : u ≠ 0 := fun h0 ↦ hz_ne ((rpowVec_eq_zero_iff_of_nonneg hz_nn hp).mp h0)
    obtain ⟨l, hul, hMl⟩ := hsemi u hu_nn hu_ne
    rw [hM.tensorMulVec_eq hr u, powVec_rpowVec_one_div hz_nn hk] at hMl
    exact ⟨l, (rpowVec_pos_iff_of_nonneg hz_nn hp l).mp hul, hMl⟩
  · let y : ι → ℝ := Hypermatrix.powVec (r - 1) x
    have hy_nn : ∀ i, 0 ≤ y i := fun i ↦ pow_nonneg (hx_nn i) (r - 1)
    obtain ⟨i₀, hi₀⟩ := exists_pos_coord_of_nonneg_ne_zero hx_nn hx_ne
    have hy_ne : y ≠ 0 := fun h0 ↦ (pow_pos hi₀ (r - 1)).ne' (congrFun h0 i₀)
    obtain ⟨t, hyt, hMt⟩ := hmon y hy_nn hy_ne
    have hxt : 0 < x t := by
      refine lt_of_le_of_ne (hx_nn t) fun h0 ↦ ?_
      change 0 < x t ^ (r - 1) at hyt
      rw [← h0, zero_pow hk] at hyt
      exact lt_irrefl 0 hyt
    rw [← hM.tensorMulVec_eq hr x] at hMt
    exact ⟨t, hxt, hMt⟩

/-- Positive even-order specialization (`r ≠ 0`, `Even r`) relating semipositivity of a row-diagonal
tensor to semimonotonicity of its majorization matrix. -/
theorem
    IsRowDiagonal.isSemipositiveTensor_iff_isSemimonotone_majorizationMatrix_of_even
    {r : ℕ} {ι : Type*} [Fintype ι] (hr : r ≠ 0) (he : Even r) {M : (Fin r → ι) → ℝ}
    (hM : IsRowDiagonal M) :
    IsSemipositiveTensor M ↔ IsSemimonotone (Hypermatrix.majorizationMatrix M) := by
  have hr2 : 2 ≤ r := by
    obtain ⟨k, rfl⟩ := he
    omega
  exact hM.isSemipositiveTensor_iff_isSemimonotone_majorizationMatrix hr2

/-- Positive even-order specialization (`r ≠ 0`, `Even r`) relating strict semipositivity of a
row-diagonal tensor to strict semimonotonicity of its majorization matrix. -/
theorem
  IsRowDiagonal.isStrictlySemipositiveTensor_iff_isStrictlySemimonotone_majorizationMatrix_of_even
    {r : ℕ} {ι : Type*} [Fintype ι] (hr : r ≠ 0) (he : Even r) {M : (Fin r → ι) → ℝ}
    (hM : IsRowDiagonal M) :
    IsStrictlySemipositiveTensor M ↔
      IsStrictlySemimonotone (Hypermatrix.majorizationMatrix M) := by
  have hr2 : 2 ≤ r := by
    obtain ⟨k, rfl⟩ := he
    omega
  exact hM.isStrictlySemipositiveTensor_iff_isStrictlySemimonotone_majorizationMatrix hr2

end RowDiagonalMajorization

/-! ### Example 3.3: Even-order semipositive tensor not row-diagonal (lines 517–520) -/

section Example33

/-- Order-`4`, dimension-`3` real tensor with `8` nonzero entries that is semipositive of even order
yet not row-diagonal. -/
def example33Tensor (α : Fin 4 → Fin 3) : ℝ :=
  match α 0, α 1, α 2, α 3 with
  | 0, 0, 1, 1 => 2 | 0, 0, 2, 0 => 2 | 1, 1, 0, 0 => 1 | 1, 0, 0, 1 => -4
  | 1, 2, 1, 1 => -1 | 2, 1, 2, 1 => -1 | 2, 2, 1, 1 => 1 | 2, 2, 0, 2 => 3
  | _, _, _, _ => 0
theorem example33Tensor_def :
    example33Tensor = fun α : Fin 4 → Fin 3 ↦
      match α 0, α 1, α 2, α 3 with
      | 0, 0, 1, 1 => 2 | 0, 0, 2, 0 => 2 | 1, 1, 0, 0 => 1 | 1, 0, 0, 1 => -4
      | 1, 2, 1, 1 => -1 | 2, 1, 2, 1 => -1 | 2, 2, 1, 1 => 1 | 2, 2, 0, 2 => 3
      | _, _, _, _ => 0 := rfl

private lemma example33Tensor_vec (a b c d : Fin 3) :
    example33Tensor ![a, b, c, d] =
      match a, b, c, d with
      | 0, 0, 1, 1 => 2 | 0, 0, 2, 0 => 2 | 1, 1, 0, 0 => 1 | 1, 0, 0, 1 => -4
      | 1, 2, 1, 1 => -1 | 2, 1, 2, 1 => -1 | 2, 2, 1, 1 => 1 | 2, 2, 0, 2 => 3
      | _, _, _, _ => 0 := rfl

/-- Cubic contraction formula for `example33Tensor` on `Fin 3 → ℝ`. -/
theorem tensorMulVec_example33Tensor (u : Fin 3 → ℝ) :
    Complementarity.tensorMulVec example33Tensor u =
      ![2 * u 0 * u 1 ^ 2 + 2 * u 0 ^ 2 * u 2,
        -3 * u 0 ^ 2 * u 1 - u 1 ^ 2 * u 2,
        3 * u 0 * u 2 ^ 2] := by
  have h0 : Complementarity.tensorMulVec example33Tensor u 0 =
      2 * u 0 * u 1 ^ 2 + 2 * u 0 ^ 2 * u 2 := by
    rw [tensorMulVec_order4_apply]; simp only [Fin.sum_univ_three, example33Tensor_vec]; ring
  have h1 : Complementarity.tensorMulVec example33Tensor u 1 =
      -3 * u 0 ^ 2 * u 1 - u 1 ^ 2 * u 2 := by
    rw [tensorMulVec_order4_apply]; simp only [Fin.sum_univ_three, example33Tensor_vec]; ring
  have h2 : Complementarity.tensorMulVec example33Tensor u 2 = 3 * u 0 * u 2 ^ 2 := by
    rw [tensorMulVec_order4_apply]; simp only [Fin.sum_univ_three, example33Tensor_vec]; ring
  ext i; rcases fin3_eq i with rfl | rfl | rfl; exacts [h0, h1, h2]

/-- `example33Tensor` is a semipositive tensor. -/
theorem isSemipositiveTensor_example33Tensor : IsSemipositiveTensor example33Tensor := by
  rw [isSemipositiveTensor_iff]
  intro u hu hne
  rw [tensorMulVec_example33Tensor]
  by_cases h0 : 0 < u 0
  · refine ⟨0, h0, ?_⟩
    dsimp
    positivity [hu 0, hu 1, hu 2]
  · have hu0 : u 0 = 0 := le_antisymm (le_of_not_gt h0) (hu 0)
    by_cases h2 : 0 < u 2
    · exact ⟨2, h2, by simp [hu0]⟩
    · have hu2 : u 2 = 0 := le_antisymm (le_of_not_gt h2) (hu 2)
      obtain ⟨l, hl⟩ := exists_pos_coord_of_nonneg_ne_zero hu hne
      have hl1 : l = 1 := by fin_cases l <;> simp_all
      subst hl1
      exact ⟨1, hl, by simp [hu0, hu2]⟩

/-- `example33Tensor` is not row-diagonal, witnessed at row `0` and off-diagonal tail multi-index
`![0, 1, 1]`. -/
theorem not_isRowDiagonal_example33Tensor : ¬ IsRowDiagonal example33Tensor := by
  rw [isRowDiagonal_iff]
  intro hrow
  have h0 := isDiagonalTensor_iff.mp (hrow 0) ![0, 1, 1] ⟨0, 1, by decide⟩
  rw [Complementarity.rowSubtensor_apply (by decide : 1 ≤ 4)] at h0
  have hval : (Fin.cons (0 : Fin 3) ![0, 1, 1] ∘
      Fin.cast (Nat.sub_add_cancel (by decide : 1 ≤ 4)).symm) = ![0, 0, 1, 1] :=
    funext fun j ↦ by fin_cases j <;> rfl
  rw [hval] at h0
  norm_num [example33Tensor] at h0

/-- Existence of an even-order (`r = 4`, `n = 3`) semipositive tensor that is not row-diagonal. -/
theorem exists_even_isSemipositiveTensor_not_isRowDiagonal :
    ∃ M : (Fin 4 → Fin 3) → ℝ, IsSemipositiveTensor M ∧ ¬ IsRowDiagonal M :=
  ⟨example33Tensor, isSemipositiveTensor_example33Tensor, not_isRowDiagonal_example33Tensor⟩

end Example33

/-! ### Joint intended-domain non-vacuity witnesses -/

section NonVacuityWitnesses

/-- Non-scalar positive diagonal `3 × 3` matrix `diag(2, 3, 5)`. -/
def witnessPosDiag : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![2, 3, 5]

/-- Non-involutive `3`-cycle permutation `(0 1 2)` on `Fin 3`. -/
def witnessCyclePerm : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2

/-- Permutation matrix on `Fin 3` associated with the `3`-cycle `witnessCyclePerm`. -/
def witnessPermMatrix : Matrix (Fin 3) (Fin 3) ℝ := witnessCyclePerm.permMatrix ℝ

/-- Upper-triangular `3 × 3` matrix with negative off-diagonal entries that is strictly
semimonotone. -/
def witnessUpperMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![2, -1, 0], ![0, 2, -1], ![0, 0, 2]]

/-- Order-`4`, dimension-`3` row-diagonal tensor with negative off-diagonal entries induced by
`witnessUpperMatrix`. -/
def witnessRowDiagTensor4 : (Fin 4 → Fin 3) → ℝ :=
  matMulTensor witnessUpperMatrix (Complementarity.idTensor 4 (Fin 3))

/-- Cyclic `3 × 3` matrix `[[1, -2, 0], [0, 1, -2], [-2, 0, 1]]` lifting to an order-`4`,
dimension-`3` row-diagonal negative witness for the positive-null-vector criterion. -/
def witnessCyclicMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![1, -2, 0], ![0, 1, -2], ![-2, 0, 1]]

/-- Order-`4`, dimension-`3` cyclic row-diagonal tensor `witnessCyclicMatrix * I` whose proper
principal subtensors are strictly semipositive while `witnessCyclicTensor4 + idTensor 4 (Fin 3)`
has positive null vector `![1, 1, 1]`. -/
def witnessCyclicTensor4 : (Fin 4 → Fin 3) → ℝ :=
  matMulTensor witnessCyclicMatrix (Complementarity.idTensor 4 (Fin 3))

/-- `witnessPermMatrix` is a non-involutive permutation matrix (`P * P ≠ 1`). -/
theorem isPermMatrix_and_not_involutive_witnessPermMatrix :
    IsPermMatrix witnessPermMatrix ∧ witnessPermMatrix * witnessPermMatrix ≠ 1 := by
  refine ⟨isPermMatrix_permMatrix witnessCyclePerm, fun hsq ↦ ?_⟩
  have hvec := congrFun (congrArg (· *ᵥ (![1, 0, 0] : Fin 3 → ℝ)) hsq) 0
  rw [witnessPermMatrix, ← Matrix.permMatrix_mul, Matrix.permMatrix_mulVec,
    Matrix.one_mulVec] at hvec
  change (![1, 0, 0] : Fin 3 → ℝ) ((witnessCyclePerm * witnessCyclePerm) 0) =
    (![1, 0, 0] : Fin 3 → ℝ) 0 at hvec
  have hcyc : (witnessCyclePerm * witnessCyclePerm) 0 = 2 := by decide
  rw [hcyc] at hvec
  norm_num at hvec

/-- Joint verification of positive diagonal scaling, `3`-cycle permutation conjugation, nonnegative
perturbation, and identity perturbation on `example31Tensor` (`r = 4, n = 3`). -/
theorem nonvacuity_scaling_perm_perturbation_example31Tensor :
    IsPosDiagMatrix witnessPosDiag ∧
      IsSemipositiveTensor (matMulTensor witnessPosDiag example31Tensor) ∧
      ¬ IsStrictlySemipositiveTensor (matMulTensor witnessPosDiag example31Tensor) ∧
      IsSemipositiveTensor
        (tensorMulMat (matMulTensor witnessPermMatrix example31Tensor) witnessPermMatrixᵀ) ∧
      IsSemipositiveTensor (example31Tensor + Hypermatrix.allOnesTensor 4 (Fin 3)) ∧
      IsStrictlySemipositiveTensor
        (example31Tensor + (1 / 2 : ℝ) • Complementarity.idTensor 4 (Fin 3)) := by
  have hD : IsPosDiagMatrix witnessPosDiag := by
    rw [witnessPosDiag, isPosDiagMatrix_diagonal]
    intro i
    fin_cases i <;> norm_num
  have hall_nn : Hypermatrix.IsNonneg (Hypermatrix.allOnesTensor 4 (Fin 3) :
      (Fin 4 → Fin 3) → ℝ) := fun _ ↦ zero_le_one
  exact ⟨hD,
    (isSemipositiveTensor_iff_matMulTensor_of_isPosDiagMatrix hD).mp
      isSemipositiveTensor_example31Tensor,
    fun hstrict ↦ not_isStrictlySemipositiveTensor_example31Tensor
      ((isStrictlySemipositiveTensor_iff_matMulTensor_of_isPosDiagMatrix hD).mpr hstrict),
    (isSemipositiveTensor_iff_perm_conj (isPermMatrix_permMatrix witnessCyclePerm)).mp
      isSemipositiveTensor_example31Tensor,
    isSemipositiveTensor_example31Tensor.add_of_isNonneg hall_nn,
    (isSemipositiveTensor_iff_forall_pos_add_smul_idTensor (by decide : 1 ≤ 4)).mp
      isSemipositiveTensor_example31Tensor (1 / 2) (by norm_num)⟩

/-- Joint verification of both sides of the positive-null-vector characterization: on the positive
witness `example31Tensor` (`r = 4, n = 3`), every proper principal subtensor is semipositive and no
`example31Tensor + D` (`IsPosDiagonalTensor D`) admits a positive null vector; on the negative
witnesses `cyclicCounterexampleTensor` (`r = 2, n = 3`) and `witnessCyclicTensor4` (`r = 4, n = 3`),
`cyclicCounterexampleTensor` has strictly semipositive proper principal subtensors yet admits a
positive diagonal perturbation with a positive null vector, and
`witnessCyclicTensor4 + idTensor 4 (Fin 3)` explicitly has positive null vector `![1, 1, 1]`. -/
theorem nonvacuity_posDiagonal_nullVector_characterization :
    (¬ IsDiagonalTensor example31Tensor ∧
      (∀ J : Finset (Fin 3), J ≠ Finset.univ →
        IsSemipositiveTensor (principalSubtensor example31Tensor J)) ∧
      ∀ D : (Fin 4 → Fin 3) → ℝ, IsPosDiagonalTensor D →
        ¬ ∃ u : Fin 3 → ℝ, (∀ i, 0 < u i) ∧ IsNullVector (example31Tensor + D) u) ∧
    ((∀ J : Finset (Fin 3), J ≠ Finset.univ →
        IsStrictlySemipositiveTensor (principalSubtensor cyclicCounterexampleTensor J)) ∧
      (∃ D : (Fin 2 → Fin 3) → ℝ, IsPosDiagonalTensor D ∧
        ∃ u : Fin 3 → ℝ, (∀ i, 0 < u i) ∧ IsNullVector (cyclicCounterexampleTensor + D) u) ∧
      IsPosDiagonalTensor (Complementarity.idTensor 4 (Fin 3)) ∧
      IsNullVector (witnessCyclicTensor4 + Complementarity.idTensor 4 (Fin 3)) ![1, 1, 1]) := by
  have hnot_diag : ¬ IsDiagonalTensor example31Tensor := by
    intro hd
    have h0 := isDiagonalTensor_iff.mp hd ![0, 1, 0, 0] ⟨0, 1, by decide⟩
    norm_num [example31Tensor] at h0
  have hprop31 : ∀ J : Finset (Fin 3), J ≠ Finset.univ →
      IsSemipositiveTensor (principalSubtensor example31Tensor J) :=
    fun J _ ↦ isSemipositiveTensor_example31Tensor.principalSubtensor J
  have hprop_cyc : ∀ J : Finset (Fin 3), J ≠ Finset.univ →
      IsSemipositiveTensor (principalSubtensor cyclicCounterexampleTensor J) :=
    fun _ hJ ↦ (isStrictlySemipositiveTensor_principalSubtensor_cyclicCounterexampleTensor
      hJ).isSemipositiveTensor
  have hex_cyc : ∃ D : (Fin 2 → Fin 3) → ℝ, IsPosDiagonalTensor D ∧
      ∃ u : Fin 3 → ℝ, (∀ i, 0 < u i) ∧ IsNullVector (cyclicCounterexampleTensor + D) u := by
    by_contra hno
    push Not at hno
    exact not_isSemipositiveTensor_cyclicCounterexampleTensor
      ((isSemipositiveTensor_iff_forall_posDiagonal_no_pos_nullVector (by decide : 1 ≤ 2)
        hprop_cyc).mpr fun D hD ⟨u, hu, hn⟩ ↦ hno D hD u hu hn)
  have hid4 : IsPosDiagonalTensor (Complementarity.idTensor 4 (Fin 3)) := by
    rw [isPosDiagonalTensor_iff]
    refine ⟨isDiagonalTensor_idTensor 4 (Fin 3), fun i ↦ ?_⟩
    rw [Complementarity.idTensor_apply_of_pos (by decide : 0 < 4)]
    simp
  have hnull4 :
      IsNullVector (witnessCyclicTensor4 + Complementarity.idTensor 4 (Fin 3)) ![1, 1, 1] := by
    rw [isNullVector_iff]
    ext i
    rw [Complementarity.tensorMulVec_add_left, Pi.add_apply, Pi.zero_apply,
      witnessCyclicTensor4, tensorMulVec_matMulTensor (by decide : 1 ≤ 4)]
    have hid_ones : Complementarity.tensorMulVec (Complementarity.idTensor 4 (Fin 3))
        ![1, 1, 1] = ![1, 1, 1] := by
      ext j
      rw [Complementarity.tensorMulVec_idTensor (by decide : 1 ≤ 4)]
      fin_cases j <;> norm_num
    rw [hid_ones]
    fin_cases i <;>
      · simp [witnessCyclicMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
        norm_num
  exact ⟨⟨hnot_diag, hprop31,
      (isSemipositiveTensor_iff_forall_posDiagonal_no_pos_nullVector (by decide : 1 ≤ 4)
        hprop31).mp isSemipositiveTensor_example31Tensor⟩,
    ⟨fun _ hJ ↦ isStrictlySemipositiveTensor_principalSubtensor_cyclicCounterexampleTensor hJ,
      hex_cyc, hid4, hnull4⟩⟩

private lemma majorizationMatrix_witnessRowDiagTensor4 :
    Hypermatrix.majorizationMatrix witnessRowDiagTensor4 = witnessUpperMatrix := by
  ext i j
  rw [Hypermatrix.majorizationMatrix_apply, witnessRowDiagTensor4,
    matMulTensor_idTensor_apply (by decide : 2 ≤ 4)]
  have hall : ∀ a b : Fin 4, (a : ℕ) ≠ 0 → (b : ℕ) ≠ 0 →
      Hypermatrix.majorizationIdx 4 i j a = Hypermatrix.majorizationIdx 4 i j b := by
    intro a b ha hb
    simp [Hypermatrix.majorizationIdx_apply, ha, hb]
  rw [ite_eq_left hall]
  simp [Hypermatrix.majorizationIdx_apply]

private lemma isStrictlySemimonotone_witnessUpperMatrix :
    IsStrictlySemimonotone witnessUpperMatrix := by
  rw [isStrictlySemimonotone_iff]
  intro z hz hne
  by_cases h2 : 0 < z 2
  · refine ⟨2, h2, ?_⟩
    simp [witnessUpperMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    linarith
  · have hz2 : z 2 = 0 := le_antisymm (le_of_not_gt h2) (hz 2)
    by_cases h1 : 0 < z 1
    · refine ⟨1, h1, ?_⟩
      simp [witnessUpperMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hz2]
      linarith
    · have hz1 : z 1 = 0 := le_antisymm (le_of_not_gt h1) (hz 1)
      obtain ⟨k, hk⟩ := exists_pos_coord_of_nonneg_ne_zero hz hne
      have hk0 : k = 0 := by fin_cases k <;> simp_all
      subst hk0
      refine ⟨0, hk, ?_⟩
      simp [witnessUpperMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hz1, hz2]
      linarith

/-- Joint verification on the order-`4`, dimension-`3` row-diagonal tensor `witnessRowDiagTensor4`
with negative off-diagonal entry `-1`: it is row-diagonal, non-diagonal, strictly semipositive, has
strictly semimonotone majorization matrix `witnessUpperMatrix`, and admits no nonzero nonnegative
null vector across the entire `[0, I]` homotopy family. -/
theorem nonvacuity_rowDiagonal_and_unitDiagInterval_witnessRowDiagTensor4 :
    IsRowDiagonal witnessRowDiagTensor4 ∧
      ¬ IsDiagonalTensor witnessRowDiagTensor4 ∧
      witnessRowDiagTensor4 ![0, 1, 1, 1] = -1 ∧
      IsStrictlySemimonotone (Hypermatrix.majorizationMatrix witnessRowDiagTensor4) ∧
      IsStrictlySemipositiveTensor witnessRowDiagTensor4 ∧
      ∀ G : Matrix (Fin 3) (Fin 3) ℝ, MemUnitDiagInterval G →
        ¬ ∃ u : Fin 3 → ℝ, (∀ i, 0 ≤ u i) ∧ u ≠ 0 ∧
          IsNullVector (matMulTensor G (Complementarity.idTensor 4 (Fin 3)) +
            matMulTensor (1 - G) witnessRowDiagTensor4) u := by
  have hrow : IsRowDiagonal witnessRowDiagTensor4 := by
    rw [isRowDiagonal_iff_eq_matMulTensor_idTensor (by decide : 2 ≤ 4),
      majorizationMatrix_witnessRowDiagTensor4]
    rfl
  have hval : witnessRowDiagTensor4 ![0, 1, 1, 1] = -1 := by
    rw [witnessRowDiagTensor4, matMulTensor_idTensor_apply (by decide : 2 ≤ 4)]
    have hall : ∀ a b : Fin 4, (a : ℕ) ≠ 0 → (b : ℕ) ≠ 0 →
        (![0, 1, 1, 1] : Fin 4 → Fin 3) a = (![0, 1, 1, 1] : Fin 4 → Fin 3) b := by
      intro a b ha hb
      fin_cases a <;> fin_cases b <;> simp_all
    rw [ite_eq_left hall]
    norm_num [witnessUpperMatrix]
  have hnot_diag : ¬ IsDiagonalTensor witnessRowDiagTensor4 := by
    intro hd
    have h0 := isDiagonalTensor_iff.mp hd ![0, 1, 1, 1] ⟨0, 1, by decide⟩
    linarith [hval]
  have hmon : IsStrictlySemimonotone (Hypermatrix.majorizationMatrix witnessRowDiagTensor4) := by
    rw [majorizationMatrix_witnessRowDiagTensor4]
    exact isStrictlySemimonotone_witnessUpperMatrix
  have hstrict : IsStrictlySemipositiveTensor witnessRowDiagTensor4 :=
    (hrow.isStrictlySemipositiveTensor_iff_isStrictlySemimonotone_majorizationMatrix
      (by decide : 2 ≤ 4)).mpr hmon
  have hunit :=
    (isStrictlySemipositiveTensor_iff_forall_memUnitDiagInterval_no_nonneg_nullVector_of_even
      (by decide : 4 ≠ 0) (by decide : Even 4)).mp hstrict
  exact ⟨hrow, hnot_diag, hval, hmon, hstrict, hunit⟩

end NonVacuityWitnesses

end Papers.arxiv_2209_00387
