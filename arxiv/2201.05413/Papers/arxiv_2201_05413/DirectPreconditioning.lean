module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonella Galizia,
   Simone Cammarasana, Andrea Clematis, and Giuseppe Patanè,
   "Evaluating Accuracy and Efficiency of HPC Solvers for Sparse Linear Systems
   with Applications to PDEs", arXiv:2201.05413 (v1),
   https://arxiv.org/abs/2201.05413v1. Original paper copyright (c) 2022
   Antonella Galizia, Simone Cammarasana, Andrea Clematis, and Giuseppe Patanè,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (Section 5 of CC BY 4.0, see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors or licensors is implied. See
   README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.BiLanczos
public import PaperLib.NumericalAnalysis.LinearAlgebra.Preconditioning
public import PaperLib.NumericalAnalysis.LinearAlgebra.Sparsity.Subspaces

import Mathlib.Tactic.FinCases

/-!
# Direct LU Solvers, Fill-In Reordering, and Block-Jacobi Right Preconditioning

Formalization under standard Lean axioms of the sparse direct-solver and preconditioned Krylov
foundations from Sections 2.1, 3.1 (Table 2), and 3.2 of Galizia, Cammarasana, Clematis, and
Patanè, *Evaluating Accuracy and Efficiency of HPC Solvers for Sparse Linear Systems with
Applications to PDEs* (`arXiv:2201.05413v1`, `HPC-PDE-PAPER.tex`).

## Main declarations

- **LU Decomposition, Substitution, and SuperLU Pipeline**: `IsLUFactorization`, `forwardSubst`,
  `backwardSubst`, `luDirectSolve`, `colPermSolve`, `IsLUFactorization.isUnit`,
  `IsLUFactorization.existsUnique_triangular_solve`, `mulVec_forwardSubst`,
  `mulVec_eq_iff_eq_forwardSubst`, `mulVec_backwardSubst`, `mulVec_eq_iff_eq_backwardSubst`,
  `IsLUFactorization.mulVec_luDirectSolve`, `IsLUFactorization.mulVec_eq_iff_eq_luDirectSolve`,
  `forwardSubst_sum_supportPattern`, `backwardSubst_sum_supportPattern`,
  `IsLUFactorization.colPermSolve_eq_iff`, `nnz_submatrix_id_perm`.
- **Fill-In Pattern, Symbolic Support, and Reordering Minimization**: `luFillInPattern`,
  `luFillInCount`, `luFillInPattern_subset_diagSparsity_of_isNoFillILU`,
  `luFillInPattern_eq_empty_of_isNoFillILU`, `luFillInCount_eq_zero_of_isNoFillILU`,
  `supportPattern_mul_subset`, `starHubFirstMatrix`, `starHubFirstL`, `starHubFirstU`,
  `hubToLastPerm`, `starHubLastL`, `starHubLastU`, `posDef_starHubFirstMatrix`,
  `nnz_starHubFirstMatrix`, `isLUFactorization_starHubFirst`, `starHubFirst_quadratic_fillIn`,
  `isLUFactorization_starHubLast`, `starHubLast_zero_fillIn`.
- **Block-Jacobi Right Preconditioning and BiCGSTAB Polynomial Action**: `blockJacobiPrecond`,
  `supportPattern_blockJacobiPrecond`, `supportPattern_blockJacobiPrecond_subset`,
  `nnz_blockJacobiPrecond_le`, `nnz_blockJacobiPrecond_eq_iff`, `isSymm_blockJacobiPrecond`,
  `posDef_blockJacobiPrecond`, `isUnit_blockJacobiPrecond`,
  `inv_blockJacobiPrecond_mem_sparsitySubmodule`, `rightPrecond_blockJacobi_eq_iff`,
  `linearResidual_rightPrecond_blockJacobi`, `rightPrecond_bicgstab_poly_residual`,
  `mul_inv_blockJacobiPrecond_eq_one`, `l2CondNumber_rightPrecond_blockDiag`, `finFourTwoBlocks`,
  `coupledMultiscaleMatrix`, `coupledMultiscaleMatrix_posDef`,
  `coupledMultiscaleMatrix_not_blockDiag`, `l2CondNumber_coupledMultiscaleMatrix_blockJacobi_lt`.

## Source correspondence

- Section 2.1 (`HPC-PDE-PAPER.tex:94-97`) and Section 3.1 (`HPC-PDE-PAPER.tex:191-202` and
  Table 2, `HPC-PDE-PAPER.tex:203-212`): LU decomposition, forward/backward substitution, 5-step
  SuperLU pipeline with column permutation, symbolic fill-in pattern, and fill-in minimization via
  graph reordering (`starHubFirstMatrix` vs `hubToLastPerm`).
- Section 2.1 (`HPC-PDE-PAPER.tex:98-106`) and Section 3.2 (`HPC-PDE-PAPER.tex:243`): Block-Jacobi
  right preconditioning, sparsity preservation, BiCGSTAB residual polynomial action, and
  conditioning improvement $\kappa_2(A M^{-1}) < \kappa_2(A)$.
-/

public section

namespace Papers.arxiv_2201_05413

open Matrix Polynomial

/-! ### 1. LU Decomposition, Forward/Backward Substitution, and 5-Step Direct Solver Pipeline -/

section LUFactorization
variable {I R : Type*}

/-- A pair `(L, U)` is an LU factorization of `A : Matrix I I R` if `L` is lower-triangular,
`U` is upper-triangular, and `L * U = A`. -/
def IsLUFactorization [Preorder I] [Fintype I] [Semiring R] (L U A : Matrix I I R) : Prop :=
  L ∈ Matrix.sparsitySubmodule R (Matrix.lowerTriangularSparsity I) ∧
    U ∈ Matrix.sparsitySubmodule R (Matrix.upperTriangularSparsity I) ∧ L * U = A

theorem isLUFactorization_def [Preorder I] [Fintype I] [Semiring R] (L U A : Matrix I I R) :
    IsLUFactorization L U A ↔
      L ∈ Matrix.sparsitySubmodule R (Matrix.lowerTriangularSparsity I) ∧
        U ∈ Matrix.sparsitySubmodule R (Matrix.upperTriangularSparsity I) ∧ L * U = A := by
  exact Iff.rfl

@[simp, grind =] theorem isLUFactorization_iff [Preorder I] [Fintype I] [Semiring R]
    {L U A : Matrix I I R} :
    IsLUFactorization L U A ↔
      L ∈ Matrix.sparsitySubmodule R (Matrix.lowerTriangularSparsity I) ∧
        U ∈ Matrix.sparsitySubmodule R (Matrix.upperTriangularSparsity I) ∧ L * U = A := by
  exact Iff.rfl

section FieldLU
variable {𝕜 : Type*} [Field 𝕜] [Fintype I] [LinearOrder I]

/-- Invertibility of LU factors and coefficient matrix when diagonal pivots are nonzero. -/
theorem IsLUFactorization.isUnit {L U A : Matrix I I 𝕜} (hLU : IsLUFactorization L U A)
    (hLdiag : ∀ i, L i i ≠ 0) (hUdiag : ∀ i, U i i ≠ 0) : IsUnit L ∧ IsUnit U ∧ IsUnit A := by
  have hL := (Matrix.isUnit_iff_forall_diag_ne_zero_of_mem_lowerTriangular hLU.1).mpr hLdiag
  have hU := (Matrix.isUnit_iff_forall_diag_ne_zero_of_mem_upperTriangular hLU.2.1).mpr hUdiag
  exact ⟨hL, hU, hLU.2.2 ▸ hL.mul hU⟩

/-- Existence and uniqueness of the two-stage triangular solve `L *ᵥ y = b ∧ U *ᵥ u = y` and
equivalence with `A *ᵥ u = b`. -/
theorem IsLUFactorization.existsUnique_triangular_solve {L U A : Matrix I I 𝕜}
    (hLU : IsLUFactorization L U A) (hLdiag : ∀ i, L i i ≠ 0) (hUdiag : ∀ i, U i i ≠ 0)
    (b : I → 𝕜) :
    (∃! p : (I → 𝕜) × (I → 𝕜), L *ᵥ p.1 = b ∧ U *ᵥ p.2 = p.1) ∧
      (∀ u : I → 𝕜, A *ᵥ u = b ↔ L *ᵥ (U *ᵥ u) = b) := by
  obtain ⟨hL, hU, -⟩ := hLU.isUnit hLdiag hUdiag
  have hdetL := L.isUnit_iff_isUnit_det.mp hL; have hdetU := U.isUnit_iff_isUnit_det.mp hU
  refine ⟨⟨(L⁻¹ *ᵥ b, U⁻¹ *ᵥ (L⁻¹ *ᵥ b)),
    ⟨by rw [mulVec_mulVec, mul_nonsing_inv L hdetL, one_mulVec],
     by rw [mulVec_mulVec, mul_nonsing_inv U hdetU, one_mulVec]⟩, ?_⟩,
    fun u ↦ by rw [← hLU.2.2, mulVec_mulVec]⟩
  rintro ⟨y, u⟩ ⟨hy, hu⟩; dsimp only at hy hu
  have hy_eq : y = L⁻¹ *ᵥ b := by rw [← hy, mulVec_mulVec, nonsing_inv_mul L hdetL, one_mulVec]
  exact Prod.ext hy_eq (by rw [← hy_eq, ← hu, mulVec_mulVec, nonsing_inv_mul U hdetU, one_mulVec])

end FieldLU

section Substitution

/-- Constructive forward substitution solving `L *ᵥ y = b` for lower-triangular `L`. -/
def forwardSubst {𝕜 : Type*} [Field 𝕜] {n : ℕ} (L : Matrix (Fin n) (Fin n) 𝕜)
    (b : Fin n → 𝕜) : Fin n → 𝕜 :=
  fun i ↦ (b i - ∑ j ∈ (Finset.univ.filter (fun j : Fin n ↦ j < i)).attach,
    L i j.1 * forwardSubst L b j.1) / L i i
termination_by i => i.1
decreasing_by exact Fin.lt_def.mp (Finset.mem_filter.mp j.2).2

theorem forwardSubst_def {𝕜 : Type*} [Field 𝕜] {n : ℕ} (L : Matrix (Fin n) (Fin n) 𝕜)
    (b : Fin n → 𝕜) (i : Fin n) :
    forwardSubst L b i =
      (b i - ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j < i), L i j * forwardSubst L b j) /
        L i i := by
  conv_lhs => rw [forwardSubst]
  rw [Finset.sum_attach _ (fun j ↦ L i j * forwardSubst L b j)]

theorem forwardSubst_apply {𝕜 : Type*} [Field 𝕜] {n : ℕ} (L : Matrix (Fin n) (Fin n) 𝕜)
    (b : Fin n → 𝕜) (i : Fin n) :
    forwardSubst L b i =
      (b i - ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j < i), L i j * forwardSubst L b j) /
        L i i := forwardSubst_def L b i

@[simp, grind =] theorem forwardSubst_zero_right {𝕜 : Type*} [Field 𝕜] {n : ℕ}
    (L : Matrix (Fin n) (Fin n) 𝕜) : forwardSubst L 0 = 0 := by
  ext ⟨k, hk⟩; induction k using Nat.strong_induction_on with
  | ind k ih =>
    rw [forwardSubst_apply, Pi.zero_apply]
    have hsum : ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j < ⟨k, hk⟩),
        L ⟨k, hk⟩ j * forwardSubst L 0 j = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        have h0 : forwardSubst L 0 j = 0 := ih j.1 (Fin.lt_def.mp (Finset.mem_filter.mp hj).2) j.2
        rw [h0, mul_zero]
    rw [hsum, sub_zero, zero_div]

/-- Constructive backward substitution solving `U *ᵥ u = y` for upper-triangular `U`. -/
def backwardSubst {𝕜 : Type*} [Field 𝕜] {n : ℕ} (U : Matrix (Fin n) (Fin n) 𝕜)
    (y : Fin n → 𝕜) (i : Fin n) : 𝕜 :=
  (y i - ∑ j ∈ (Finset.univ.filter (fun j : Fin n ↦ i < j)).attach,
    U i j.1 * backwardSubst U y j.1) / U i i
termination_by n - 1 - i.1
decreasing_by
  have hij : i.1 < j.1.1 := Fin.lt_def.mp (Finset.mem_filter.mp j.2).2
  have : j.1.1 < n := j.1.isLt
  omega

theorem backwardSubst_def {𝕜 : Type*} [Field 𝕜] {n : ℕ} (U : Matrix (Fin n) (Fin n) 𝕜)
    (y : Fin n → 𝕜) (i : Fin n) :
    backwardSubst U y i =
      (y i - ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j), U i j * backwardSubst U y j) /
        U i i := by
  conv_lhs => rw [backwardSubst]
  rw [Finset.sum_attach _ (fun j ↦ U i j * backwardSubst U y j)]

theorem backwardSubst_apply {𝕜 : Type*} [Field 𝕜] {n : ℕ} (U : Matrix (Fin n) (Fin n) 𝕜)
    (y : Fin n → 𝕜) (i : Fin n) :
    backwardSubst U y i =
      (y i - ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j), U i j * backwardSubst U y j) /
        U i i := backwardSubst_def U y i

@[simp, grind =] theorem backwardSubst_zero_right {𝕜 : Type*} [Field 𝕜] {n : ℕ}
    (U : Matrix (Fin n) (Fin n) 𝕜) : backwardSubst U 0 = 0 := by
  ext i
  suffices h : ∀ m (hm : m < n) (j : Fin n), n - 1 - j.1 = m → backwardSubst U 0 j = 0 from
    h (n - 1 - i.1) (by omega) i rfl
  intro m; induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm j hjm; rw [backwardSubst_apply, Pi.zero_apply]
    have hsum : ∑ l ∈ Finset.univ.filter (fun l : Fin n ↦ j < l),
        U j l * backwardSubst U 0 l = 0 :=
      Finset.sum_eq_zero fun l hl ↦ by
        have hjl : j.1 < l.1 := Fin.lt_def.mp (Finset.mem_filter.mp hl).2
        have hln : l.1 < n := l.isLt
        rw [ih (n - 1 - l.1) (by omega) (by omega) l rfl, mul_zero]
    rw [hsum, sub_zero, zero_div]

/-- Two-stage LU direct solver `u = backwardSubst U (forwardSubst L b)`. -/
def luDirectSolve {𝕜 : Type*} [Field 𝕜] {n : ℕ} (L U : Matrix (Fin n) (Fin n) 𝕜)
    (b : Fin n → 𝕜) : Fin n → 𝕜 := backwardSubst U (forwardSubst L b)

theorem luDirectSolve_def {𝕜 : Type*} [Field 𝕜] {n : ℕ} (L U : Matrix (Fin n) (Fin n) 𝕜)
    (b : Fin n → 𝕜) : luDirectSolve L U b = backwardSubst U (forwardSubst L b) := by rfl

@[simp, grind =] theorem luDirectSolve_apply {𝕜 : Type*} [Field 𝕜] {n : ℕ}
    (L U : Matrix (Fin n) (Fin n) 𝕜) (b : Fin n → 𝕜) (i : Fin n) :
    luDirectSolve L U b i = backwardSubst U (forwardSubst L b) i := by rfl

/-- Column-permuted 5-step SuperLU pipeline solver `(luDirectSolve L U b) ∘ σ.symm`. -/
def colPermSolve {𝕜 : Type*} [Field 𝕜] {n : ℕ} (σ : Equiv.Perm (Fin n))
    (L U : Matrix (Fin n) (Fin n) 𝕜) (b : Fin n → 𝕜) : Fin n → 𝕜 :=
  (luDirectSolve L U b) ∘ σ.symm

theorem colPermSolve_def {𝕜 : Type*} [Field 𝕜] {n : ℕ} (σ : Equiv.Perm (Fin n))
    (L U : Matrix (Fin n) (Fin n) 𝕜) (b : Fin n → 𝕜) :
    colPermSolve σ L U b = (luDirectSolve L U b) ∘ σ.symm := by rfl

@[simp, grind =] theorem colPermSolve_apply {𝕜 : Type*} [Field 𝕜] {n : ℕ}
    (σ : Equiv.Perm (Fin n)) (L U : Matrix (Fin n) (Fin n) 𝕜) (b : Fin n → 𝕜) (i : Fin n) :
    colPermSolve σ L U b i = backwardSubst U (forwardSubst L b) (σ.symm i) := by rfl

variable {𝕜 : Type*} [Field 𝕜]

private lemma sum_fin_trichotomy {n : ℕ} (f : Fin n → 𝕜) (i : Fin n) :
    (∑ j : Fin n, f j) = (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j < i), f j) + f i +
      (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j), f j) := by
  have huniv : (Finset.univ : Finset (Fin n)) =
      insert i (Finset.univ.filter (fun j : Fin n ↦ j < i)) ∪
        Finset.univ.filter (fun j : Fin n ↦ i < j) := by
    ext j; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_insert, Finset.mem_filter,
      true_and, true_iff]
    exact (lt_trichotomy j i).elim (Or.inl ∘ Or.inr)
      fun h ↦ h.elim (Or.inl ∘ Or.inl) Or.inr
  have hdisj : Disjoint (insert i (Finset.univ.filter (fun j : Fin n ↦ j < i)))
      (Finset.univ.filter (fun j : Fin n ↦ i < j)) :=
    Finset.disjoint_left.mpr fun j hj1 hj2 ↦ by
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2
      exact hj1.elim (fun h ↦ lt_irrefl _ (h ▸ hj2)) fun h ↦ lt_asymm h hj2
  calc (∑ j : Fin n, f j)
      = ∑ j ∈ insert i (Finset.univ.filter (fun j : Fin n ↦ j < i)) ∪
          Finset.univ.filter (fun j : Fin n ↦ i < j), f j := by rw [← huniv]
    _ = (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j < i), f j) + f i +
          (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j), f j) := by
        rw [Finset.sum_union hdisj, Finset.sum_insert (by simp), add_comm (f i)]

/-- Correctness of forward substitution: `L *ᵥ forwardSubst L b = b` for lower-triangular `L`
with nonzero diagonal entries. -/
theorem mulVec_forwardSubst {n : ℕ} {L : Matrix (Fin n) (Fin n) 𝕜}
    (hL : ∀ i j, i < j → L i j = 0) (hLdiag : ∀ i, L i i ≠ 0) (b : Fin n → 𝕜) :
    L *ᵥ forwardSubst L b = b := by
  ext i; rw [mulVec, dotProduct, sum_fin_trichotomy _ i]
  have hzero : ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j),
      L i j * forwardSubst L b j = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by rw [hL i j (Finset.mem_filter.mp hj).2, zero_mul]
  rw [hzero, add_zero, forwardSubst_apply, mul_div_cancel₀ _ (hLdiag i), add_sub_cancel]

/-- Uniqueness characterization of forward substitution: `L *ᵥ y = b ↔ y = forwardSubst L b`. -/
theorem mulVec_eq_iff_eq_forwardSubst {n : ℕ} {L : Matrix (Fin n) (Fin n) 𝕜}
    (hL : ∀ i j, i < j → L i j = 0) (hLdiag : ∀ i, L i i ≠ 0) (b y : Fin n → 𝕜) :
    L *ᵥ y = b ↔ y = forwardSubst L b := by
  refine ⟨fun hy ↦ ?_, fun h ↦ h ▸ mulVec_forwardSubst hL hLdiag b⟩
  have hunit := (Matrix.isUnit_iff_forall_diag_ne_zero_of_mem_lowerTriangular
    (Matrix.mem_sparsitySubmodule_lowerTriangular_iff.mpr fun i j hij ↦ hL i j hij)).mpr hLdiag
  exact mulVec_injective_of_isUnit hunit (hy.trans (mulVec_forwardSubst hL hLdiag b).symm)

/-- Correctness of backward substitution: `U *ᵥ backwardSubst U y = y` for upper-triangular `U`
with nonzero diagonal entries. -/
theorem mulVec_backwardSubst {n : ℕ} {U : Matrix (Fin n) (Fin n) 𝕜}
    (hU : ∀ i j, j < i → U i j = 0) (hUdiag : ∀ i, U i i ≠ 0) (y : Fin n → 𝕜) :
    U *ᵥ backwardSubst U y = y := by
  ext i; rw [mulVec, dotProduct, sum_fin_trichotomy _ i]
  have hzero : ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j < i),
      U i j * backwardSubst U y j = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by rw [hU i j (Finset.mem_filter.mp hj).2, zero_mul]
  rw [hzero, zero_add, add_comm, backwardSubst_apply, mul_div_cancel₀ _ (hUdiag i), add_sub_cancel]

/-- Uniqueness characterization of backward substitution: `U *ᵥ u = y ↔ u = backwardSubst U y`. -/
theorem mulVec_eq_iff_eq_backwardSubst {n : ℕ} {U : Matrix (Fin n) (Fin n) 𝕜}
    (hU : ∀ i j, j < i → U i j = 0) (hUdiag : ∀ i, U i i ≠ 0) (y u : Fin n → 𝕜) :
    U *ᵥ u = y ↔ u = backwardSubst U y := by
  refine ⟨fun hu ↦ ?_, fun h ↦ h ▸ mulVec_backwardSubst hU hUdiag y⟩
  have hunit := (Matrix.isUnit_iff_forall_diag_ne_zero_of_mem_upperTriangular
    (Matrix.mem_sparsitySubmodule_upperTriangular_iff.mpr fun i j hji ↦ hU i j hji)).mpr hUdiag
  exact mulVec_injective_of_isUnit hunit (hu.trans (mulVec_backwardSubst hU hUdiag y).symm)

/-- Combined LU direct solver correctness: `A *ᵥ luDirectSolve L U b = b`. -/
theorem IsLUFactorization.mulVec_luDirectSolve {n : ℕ} {L U A : Matrix (Fin n) (Fin n) 𝕜}
    (hLU : IsLUFactorization L U A) (hLdiag : ∀ i, L i i ≠ 0) (hUdiag : ∀ i, U i i ≠ 0)
    (b : Fin n → 𝕜) : A *ᵥ luDirectSolve L U b = b := by
  rw [← hLU.2.2, ← mulVec_mulVec, luDirectSolve_def,
    mulVec_backwardSubst (Matrix.mem_sparsitySubmodule_upperTriangular_iff.mp hLU.2.1) hUdiag,
    mulVec_forwardSubst (Matrix.mem_sparsitySubmodule_lowerTriangular_iff.mp hLU.1) hLdiag]

/-- Uniqueness characterization of `luDirectSolve`: `A *ᵥ u = b ↔ u = luDirectSolve L U b`. -/
theorem IsLUFactorization.mulVec_eq_iff_eq_luDirectSolve {n : ℕ} {L U A : Matrix (Fin n) (Fin n) 𝕜}
    (hLU : IsLUFactorization L U A) (hLdiag : ∀ i, L i i ≠ 0) (hUdiag : ∀ i, U i i ≠ 0)
    (b u : Fin n → 𝕜) : A *ᵥ u = b ↔ u = luDirectSolve L U b :=
  ⟨fun hu ↦ mulVec_injective_of_isUnit (hLU.isUnit hLdiag hUdiag).2.2
    (hu.trans (hLU.mulVec_luDirectSolve hLdiag hUdiag b).symm),
   fun h ↦ h ▸ hLU.mulVec_luDirectSolve hLdiag hUdiag b⟩

/-- Sparse row evaluation in forward substitution restricts off-diagonal summation to
`{j | (i, j) ∈ L.supportPattern ∧ j < i}`. -/
theorem forwardSubst_sum_supportPattern {n : ℕ} (L : Matrix (Fin n) (Fin n) 𝕜) (b : Fin n → 𝕜)
    (i : Fin n) [DecidablePred (fun j : Fin n ↦ (i, j) ∈ L.supportPattern ∧ j < i)] :
    (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j < i), L i j * forwardSubst L b j) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ (i, j) ∈ L.supportPattern ∧ j < i),
        L i j * forwardSubst L b j := by
  refine (Finset.sum_subset (fun j hj ↦ Finset.mem_filter.mpr
    ⟨Finset.mem_univ j, (Finset.mem_filter.mp hj).2.2⟩) fun j hj hnot ↦ ?_).symm
  have hzero : L i j = 0 := by
    by_contra hne; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ j,
      Matrix.mem_supportPattern_iff.mpr hne, (Finset.mem_filter.mp hj).2⟩)
  rw [hzero, zero_mul]

/-- Sparse row evaluation in backward substitution restricts off-diagonal summation to
`{j | (i, j) ∈ U.supportPattern ∧ i < j}`. -/
theorem backwardSubst_sum_supportPattern {n : ℕ} (U : Matrix (Fin n) (Fin n) 𝕜) (y : Fin n → 𝕜)
    (i : Fin n) [DecidablePred (fun j : Fin n ↦ (i, j) ∈ U.supportPattern ∧ i < j)] :
    (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j), U i j * backwardSubst U y j) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ (i, j) ∈ U.supportPattern ∧ i < j),
        U i j * backwardSubst U y j := by
  refine (Finset.sum_subset (fun j hj ↦ Finset.mem_filter.mpr
    ⟨Finset.mem_univ j, (Finset.mem_filter.mp hj).2.2⟩) fun j hj hnot ↦ ?_).symm
  have hzero : U i j = 0 := by
    by_contra hne; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ j,
      Matrix.mem_supportPattern_iff.mpr hne, (Finset.mem_filter.mp hj).2⟩)
  rw [hzero, zero_mul]

/-- Column-permutation SuperLU solve correctness: for `σ : Equiv.Perm (Fin n)` and
`IsLUFactorization L U (A.submatrix id σ)` with nonzero pivots,
`A *ᵥ u = b ↔ u = colPermSolve σ L U b`. -/
theorem IsLUFactorization.colPermSolve_eq_iff {n : ℕ} {σ : Equiv.Perm (Fin n)}
    {L U A : Matrix (Fin n) (Fin n) 𝕜} (hLU : IsLUFactorization L U (A.submatrix id σ))
    (hLdiag : ∀ i, L i i ≠ 0) (hUdiag : ∀ i, U i i ≠ 0) (b u : Fin n → 𝕜) :
    A *ᵥ u = b ↔ u = colPermSolve σ L U b := by
  have hsub : A.submatrix id σ *ᵥ (u ∘ σ) = A *ᵥ u := by
    have h1 := Matrix.submatrix_mulVec_equiv A (u ∘ σ) id σ
    have hcomp : (u ∘ σ) ∘ σ.symm = u := funext fun k ↦ by simp
    exact h1.trans (by rw [hcomp]; rfl)
  rw [← hsub, hLU.mulVec_eq_iff_eq_luDirectSolve hLdiag hUdiag b (u ∘ σ)]
  exact ⟨fun h ↦ funext fun i ↦ by simpa [colPermSolve_def] using congr_fun h (σ.symm i),
    fun h ↦ funext fun i ↦ by rw [h, Function.comp_apply, colPermSolve_def, Function.comp_apply,
      σ.symm_apply_apply]⟩

end Substitution

/-- Column permutations preserve the nonzero count `Matrix.nnz`. -/
@[simp, grind =] theorem nnz_submatrix_id_perm {I R : Type*} [Zero R] (A : Matrix I I R)
    (σ : Equiv.Perm I) : (A.submatrix id σ).nnz = A.nnz := by
  rw [Matrix.nnz_def, Matrix.nnz_def]
  have himg : (A.submatrix id σ).supportPattern = (Prod.map id σ.symm) '' A.supportPattern := by
    ext ⟨i, j⟩; simp only [Matrix.mem_supportPattern_iff, Matrix.submatrix_apply, id_eq,
      Set.mem_image, Prod.exists, Prod.map_apply]
    refine ⟨fun h ↦ ⟨i, σ j, h, by ext <;> simp⟩, fun ⟨a, b, hab, heq⟩ ↦ ?_⟩
    obtain ⟨rfl, hb⟩ := Prod.ext_iff.mp heq
    have hbj : b = σ j := σ.symm.injective (by simpa using hb)
    simpa [hbj] using hab
  rw [himg, Set.ncard_image_of_injective _ (Function.injective_id.prodMap σ.symm.injective)]

end LUFactorization

/-! ### 2. Fill-In Pattern, Symbolic Support, and Reordering Minimization -/

section FillIn
variable {I R : Type*}

/-- The LU fill-in sparsity pattern `(L.supportPattern ∪ U.supportPattern) \ A.supportPattern`. -/
def luFillInPattern [Zero R] (L U A : Matrix I I R) : Set (I × I) :=
  (L.supportPattern ∪ U.supportPattern) \ A.supportPattern

theorem luFillInPattern_def [Zero R] (L U A : Matrix I I R) :
    luFillInPattern L U A = (L.supportPattern ∪ U.supportPattern) \ A.supportPattern := by rfl

@[simp, grind =] theorem mem_luFillInPattern_iff [Zero R] {L U A : Matrix I I R} {p : I × I} :
    p ∈ luFillInPattern L U A ↔ (L p.1 p.2 ≠ 0 ∨ U p.1 p.2 ≠ 0) ∧ A p.1 p.2 = 0 := by
  simp only [luFillInPattern_def, Set.mem_sdiff, Set.mem_union, Matrix.mem_supportPattern_iff,
    not_not]

/-- The number of LU fill-in entries where `L` or `U` is nonzero while `A` vanishes. -/
def luFillInCount [Fintype I] [Zero R] [DecidableEq R] (L U A : Matrix I I R) : ℕ :=
  ((Finset.univ : Finset (I × I)).filter
    fun p ↦ (L p.1 p.2 ≠ 0 ∨ U p.1 p.2 ≠ 0) ∧ A p.1 p.2 = 0).card

theorem luFillInCount_def [Fintype I] [Zero R] [DecidableEq R] (L U A : Matrix I I R) :
    luFillInCount L U A = ((Finset.univ : Finset (I × I)).filter
      fun p ↦ (L p.1 p.2 ≠ 0 ∨ U p.1 p.2 ≠ 0) ∧ A p.1 p.2 = 0).card := by rfl

@[simp, grind =] theorem luFillInCount_eq_ncard [Fintype I] [Zero R] [DecidableEq R]
    (L U A : Matrix I I R) : luFillInCount L U A = (luFillInPattern L U A).ncard := by
  rw [luFillInCount_def, ← Set.ncard_coe_finset]; congr 1; ext p; simp [mem_luFillInPattern_iff]

/-- Any `ILU(0)` factorization introduces zero off-diagonal fill-in: every entry of
`luFillInPattern L U A` lies on `diagSparsity I`. -/
theorem luFillInPattern_subset_diagSparsity_of_isNoFillILU [LinearOrder I] [Fintype I]
    [CommRing R] {A L U : Matrix I I R} (h : A.IsNoFillILU L U) :
    luFillInPattern L U A ⊆ Matrix.diagSparsity I := by
  rcases (Matrix.isNoFillILU_iff).mp h with ⟨hLtri, hUtri, -, hL0, hU0, -⟩
  rintro ⟨i, j⟩ hp; rw [mem_luFillInPattern_iff] at hp; rw [Matrix.mem_diagSparsity_iff]
  by_contra hij; rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact hp.1.elim (fun hL ↦ hL (hLtri hlt)) fun hU ↦ hU (hU0 i j hlt.le hp.2)
  · exact hp.1.elim (fun hL ↦ hL (hL0 i j hgt hp.2)) fun hU ↦ hU (hUtri hgt)

/-- Every `ILU(0)` factorization of a matrix with nonzero diagonal has empty `luFillInPattern`. -/
theorem luFillInPattern_eq_empty_of_isNoFillILU [LinearOrder I] [Fintype I] [CommRing R]
    {A L U : Matrix I I R} (h : A.IsNoFillILU L U) (hdiag : ∀ i : I, A i i ≠ 0) :
    luFillInPattern L U A = ∅ := by
  ext ⟨i, j⟩; simp only [Set.mem_empty_iff_false, iff_false]; intro hp
  have hij : i = j := luFillInPattern_subset_diagSparsity_of_isNoFillILU h hp
  subst hij; exact hdiag i (mem_luFillInPattern_iff.mp hp).2

/-- Every `ILU(0)` factorization of a matrix with nonzero diagonal has `luFillInCount = 0`. -/
theorem luFillInCount_eq_zero_of_isNoFillILU [LinearOrder I] [Fintype I] [CommRing R]
    [DecidableEq R] {A L U : Matrix I I R} (h : A.IsNoFillILU L U) (hdiag : ∀ i : I, A i i ≠ 0) :
    luFillInCount L U A = 0 := by
  rw [luFillInCount_eq_ncard, luFillInPattern_eq_empty_of_isNoFillILU h hdiag, Set.ncard_empty]

/-- Symbolic support inclusion for matrix multiplication. -/
theorem supportPattern_mul_subset [Fintype I] [NonUnitalNonAssocSemiring R]
    (L U : Matrix I I R) :
    (L * U).supportPattern ⊆
      {p | ∃ k, (p.1, k) ∈ L.supportPattern ∧ (k, p.2) ∈ U.supportPattern} := by
  rintro ⟨i, j⟩ hij; rw [Matrix.mem_supportPattern_iff, Matrix.mul_apply] at hij
  by_contra hnone; apply hij; refine Finset.sum_eq_zero fun k _ ↦ ?_
  by_cases hL : L i k = 0
  · rw [hL, zero_mul]
  · have hU : U k j = 0 := by
      by_contra hne
      exact hnone ⟨k, Matrix.mem_supportPattern_iff.mpr hL, Matrix.mem_supportPattern_iff.mpr hne⟩
    rw [hU, mul_zero]

end FillIn

section StarGraphReordering

/-- Symmetric positive-definite `(m + 2) × (m + 2)` star-graph matrix ordered with hub first. -/
def starHubFirstMatrix (m : ℕ) : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ :=
  Matrix.of fun i j ↦
    if i = j then (if i = 0 then (m : ℝ) + 2 else 2) else if i = 0 ∨ j = 0 then -1 else 0

theorem starHubFirstMatrix_def (m : ℕ) :
    starHubFirstMatrix m = Matrix.of fun i j ↦
      if i = j then (if i = 0 then (m : ℝ) + 2 else 2) else if i = 0 ∨ j = 0 then -1 else 0 := by
  rfl

@[simp, grind =] theorem starHubFirstMatrix_apply (m : ℕ) (i j : Fin (m + 2)) :
    starHubFirstMatrix m i j =
      if i = j then (if i = 0 then (m : ℝ) + 2 else 2) else if i = 0 ∨ j = 0 then -1 else 0 := by
  rfl

/-- Explicit unit-lower-triangular factor `L` of `starHubFirstMatrix m` (hub-first ordering). -/
noncomputable def starHubFirstL (m : ℕ) : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ :=
  Matrix.of fun i j ↦
    if i = j then 1 else if j = 0 then -1 / ((m : ℝ) + 2)
    else if j < i then -1 / (2 * (m : ℝ) + 4 - (j.1 : ℝ)) else 0

theorem starHubFirstL_def (m : ℕ) :
    starHubFirstL m = Matrix.of fun i j ↦
      if i = j then 1 else if j = 0 then -1 / ((m : ℝ) + 2)
      else if j < i then -1 / (2 * (m : ℝ) + 4 - (j.1 : ℝ)) else 0 := by rfl

@[simp, grind =] theorem starHubFirstL_apply (m : ℕ) (i j : Fin (m + 2)) :
    starHubFirstL m i j =
      if i = j then 1 else if j = 0 then -1 / ((m : ℝ) + 2)
      else if j < i then -1 / (2 * (m : ℝ) + 4 - (j.1 : ℝ)) else 0 := by rfl

/-- Explicit upper-triangular factor `U` of `starHubFirstMatrix m` (hub-first ordering). -/
noncomputable def starHubFirstU (m : ℕ) : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ :=
  Matrix.of fun i j ↦
    if i = j then (if i = 0 then (m : ℝ) + 2
      else 2 * (2 * (m : ℝ) + 4 - (i.1 : ℝ)) / (2 * (m : ℝ) + 5 - (i.1 : ℝ)))
    else if i = 0 then -1 else if i < j then -2 / (2 * (m : ℝ) + 5 - (i.1 : ℝ)) else 0

theorem starHubFirstU_def (m : ℕ) :
    starHubFirstU m = Matrix.of fun i j ↦
      if i = j then (if i = 0 then (m : ℝ) + 2
        else 2 * (2 * (m : ℝ) + 4 - (i.1 : ℝ)) / (2 * (m : ℝ) + 5 - (i.1 : ℝ)))
      else if i = 0 then -1 else if i < j then -2 / (2 * (m : ℝ) + 5 - (i.1 : ℝ)) else 0 := by rfl

@[simp, grind =] theorem starHubFirstU_apply (m : ℕ) (i j : Fin (m + 2)) :
    starHubFirstU m i j =
      if i = j then (if i = 0 then (m : ℝ) + 2
        else 2 * (2 * (m : ℝ) + 4 - (i.1 : ℝ)) / (2 * (m : ℝ) + 5 - (i.1 : ℝ)))
      else if i = 0 then -1 else if i < j then -2 / (2 * (m : ℝ) + 5 - (i.1 : ℝ)) else 0 := by rfl

/-- Graph-reordering permutation swapping hub `0` to `Fin.last (m + 1)`. -/
def hubToLastPerm (m : ℕ) : Equiv.Perm (Fin (m + 2)) := Equiv.swap 0 (Fin.last (m + 1))

theorem hubToLastPerm_def (m : ℕ) : hubToLastPerm m = Equiv.swap 0 (Fin.last (m + 1)) := by rfl

@[simp, grind =] theorem hubToLastPerm_apply (m : ℕ) (i : Fin (m + 2)) :
    hubToLastPerm m i = Equiv.swap 0 (Fin.last (m + 1)) i := by rfl

/-- Explicit unit-lower-triangular factor `L` after hub-last reordering. -/
noncomputable def starHubLastL (m : ℕ) : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ :=
  Matrix.of fun i j ↦ if i = j then 1 else if i = Fin.last (m + 1) then (-1 : ℝ) / 2 else 0

theorem starHubLastL_def (m : ℕ) :
    starHubLastL m = Matrix.of fun i j ↦
      if i = j then 1 else if i = Fin.last (m + 1) then (-1 : ℝ) / 2 else 0 := by rfl

@[simp, grind =] theorem starHubLastL_apply (m : ℕ) (i j : Fin (m + 2)) :
    starHubLastL m i j =
      if i = j then 1 else if i = Fin.last (m + 1) then (-1 : ℝ) / 2 else 0 := by rfl

/-- Explicit upper-triangular factor `U` after hub-last reordering. -/
noncomputable def starHubLastU (m : ℕ) : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ :=
  Matrix.of fun i j ↦
    if i = j then (if i = Fin.last (m + 1) then ((m : ℝ) + 3) / 2 else 2)
    else if j = Fin.last (m + 1) then -1 else 0

theorem starHubLastU_def (m : ℕ) :
    starHubLastU m = Matrix.of fun i j ↦
      if i = j then (if i = Fin.last (m + 1) then ((m : ℝ) + 3) / 2 else 2)
      else if j = Fin.last (m + 1) then -1 else 0 := by rfl

@[simp, grind =] theorem starHubLastU_apply (m : ℕ) (i j : Fin (m + 2)) :
    starHubLastU m i j =
      if i = j then (if i = Fin.last (m + 1) then ((m : ℝ) + 3) / 2 else 2)
      else if j = Fin.last (m + 1) then -1 else 0 := by rfl

/-- The star/arrowhead matrix `starHubFirstMatrix m` is symmetric positive definite. -/
theorem posDef_starHubFirstMatrix (m : ℕ) : (starHubFirstMatrix m).PosDef := by
  have hher : (starHubFirstMatrix m).IsHermitian := Matrix.isHermitian_iff_isSymm.mpr <| by
    ext i j; simp only [transpose_apply, starHubFirstMatrix_apply]
    by_cases hij : i = j <;> [subst hij; skip] <;> simp [*, Ne.symm, or_comm]
  refine hher.posDef_of_isStrictlyRowDiagDominant (fun i ↦ ?_) fun i ↦ ?_
  · by_cases hi : i = 0 <;> simp only [starHubFirstMatrix_apply, ↓reduceIte, hi,
      RCLike.re_to_real] <;> positivity
  · rw [Matrix.offDiagRowSum_def]
    by_cases hi : i = 0
    · subst hi
      have hcongr : ∑ j ∈ Finset.univ.erase (0 : Fin (m + 2)), ‖starHubFirstMatrix m 0 j‖ =
          ∑ _j ∈ Finset.univ.erase (0 : Fin (m + 2)), (1 : ℝ) :=
        Finset.sum_congr rfl fun j hj ↦ by simp [(Finset.ne_of_mem_erase hj).symm]
      have hcard : (Finset.univ.erase (0 : Fin (m + 2))).card = m + 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; omega
      rw [hcongr, Finset.sum_const, hcard, nsmul_eq_mul]
      simp only [starHubFirstMatrix_apply, ↓reduceIte, Real.norm_eq_abs,
        abs_of_pos (by positivity : (0 : ℝ) < (m : ℝ) + 2)]; push_cast; linarith
    · have hsum : ∑ j ∈ Finset.univ.erase i, ‖starHubFirstMatrix m i j‖ = 1 := by
        rw [Finset.sum_eq_single 0]
        · simp [hi]
        · intro j hj hj0; simp [(Finset.ne_of_mem_erase hj).symm, hi, hj0]
        · intro h0; exact absurd (Finset.mem_erase.mpr ⟨Ne.symm hi, Finset.mem_univ 0⟩) h0
      rw [hsum]; simp [hi]

/-- Linear nonzero count `(starHubFirstMatrix m).nnz = 3 * m + 4`. -/
theorem nnz_starHubFirstMatrix (m : ℕ) : (starHubFirstMatrix m).nnz = 3 * m + 4 := by
  rw [Matrix.nnz_def]
  let S0 : Set (Fin (m + 2) × Fin (m + 2)) := Set.range fun i : Fin (m + 2) ↦ (i, i)
  let S1 : Set (Fin (m + 2) × Fin (m + 2)) := Set.range fun i : Fin (m + 1) ↦ (0, i.succ)
  let S2 : Set (Fin (m + 2) × Fin (m + 2)) := Set.range fun i : Fin (m + 1) ↦ (i.succ, 0)
  have hpat : (starHubFirstMatrix m).supportPattern = S0 ∪ (S1 ∪ S2) := by
    ext ⟨i, j⟩; simp only [Matrix.mem_supportPattern_iff, starHubFirstMatrix_apply, Set.mem_union,
      Set.mem_range, S0, S1, S2]
    refine ⟨fun hne ↦ ?_, ?_⟩
    · by_cases hij : i = j
      · exact Or.inl ⟨i, hij ▸ rfl⟩
      · have hor : i = 0 ∨ j = 0 := by by_contra hnot; simp [hij, hnot] at hne
        rcases hor with rfl | rfl
        · obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.mpr (Ne.symm hij); exact Or.inr (Or.inl ⟨k, rfl⟩)
        · obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.mpr hij; exact Or.inr (Or.inr ⟨k, rfl⟩)
    · rintro (⟨k, hk⟩ | ⟨k, hk⟩ | ⟨k, hk⟩) <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj hk
      · by_cases hk0 : k = 0
        · rw [ite_eq_left rfl, ite_eq_left hk0]; positivity
        · rw [ite_eq_left rfl, ite_eq_right hk0]; norm_num
      · simp [Fin.succ_ne_zero, (Fin.succ_ne_zero k).symm]
      · simp [Fin.succ_ne_zero]
  have hd12 : Disjoint S1 S2 := Set.disjoint_iff.mpr fun ⟨_, _⟩ ⟨⟨_, hi⟩, ⟨j, hj⟩⟩ ↦
    Fin.succ_ne_zero j ((Prod.mk.inj hj).1.trans (Prod.mk.inj hi).1.symm)
  have hd0 : Disjoint S0 (S1 ∪ S2) := Set.disjoint_iff.mpr fun ⟨_, _⟩ ⟨⟨_, hi⟩, h12⟩ ↦
    h12.elim (fun ⟨j, hj⟩ ↦ Fin.succ_ne_zero j ((Prod.mk.inj hj).2.trans
      ((Prod.mk.inj hi).2.symm.trans ((Prod.mk.inj hi).1.trans (Prod.mk.inj hj).1.symm))))
      fun ⟨j, hj⟩ ↦ Fin.succ_ne_zero j ((Prod.mk.inj hj).1.trans
      ((Prod.mk.inj hi).1.symm.trans ((Prod.mk.inj hi).2.trans (Prod.mk.inj hj).2.symm)))
  rw [hpat, Set.ncard_union_eq hd0 (Set.toFinite S0) (Set.toFinite (S1 ∪ S2)),
    Set.ncard_union_eq hd12 (Set.toFinite S1) (Set.toFinite S2),
    Set.ncard_range_of_injective (fun _ _ h ↦ (Prod.mk.inj h).1),
    Set.ncard_range_of_injective (fun _ _ h ↦ Fin.succ_injective _ (Prod.mk.inj h).2),
    Set.ncard_range_of_injective (fun _ _ h ↦ Fin.succ_injective _ (Prod.mk.inj h).1)]
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin]; omega

private lemma sum_starHubFirst_telescope (m : ℕ) :
    ∀ t : ℕ, 1 ≤ t → t ≤ m + 1 →
      ((1 : ℝ) / ((m : ℝ) + 2) +
        ∑ k ∈ Finset.Ico 1 t,
          (2 : ℝ) / ((2 * (m : ℝ) + 4 - (k : ℝ)) * (2 * (m : ℝ) + 5 - (k : ℝ)))) =
        (2 : ℝ) / (2 * (m : ℝ) + 5 - (t : ℝ))
  | 0, ht0, _ => absurd ht0 (by omega)
  | 1, _, _ => by
      simp only [Finset.Ico_self, Finset.sum_empty, add_zero, Nat.cast_one]
      rw [div_eq_div_iff (by positivity) (by linarith)]; ring
  | t + 2, _, ht => by
      rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ t + 1), ← add_assoc,
        sum_starHubFirst_telescope m (t + 1) (by omega) (by omega)]
      have ht_le : (t : ℝ) + 2 ≤ (m : ℝ) + 1 := by exact_mod_cast ht
      set a : ℝ := 2 * (m : ℝ) + 4 - ((t + 1 : ℕ) : ℝ)
      have ha : a ≠ 0 := by simp only [a]; push_cast; linarith
      have ha1 : a + 1 ≠ 0 := by simp only [a]; push_cast; linarith
      have hprod : a * (a + 1) ≠ 0 := mul_ne_zero ha ha1
      rw [show 2 * (m : ℝ) + 5 - ((t + 1 : ℕ) : ℝ) = a + 1 by simp only [a]; ring,
        show 2 * (m : ℝ) + 5 - ((t + 2 : ℕ) : ℝ) = a by simp only [a]; push_cast; ring,
        div_add_div _ _ ha1 hprod, div_eq_div_iff (mul_ne_zero ha1 hprod) ha]; ring

/-- Verification that `(starHubFirstL m, starHubFirstU m)` is a valid LU factorization of
`starHubFirstMatrix m`. -/
theorem isLUFactorization_starHubFirst (m : ℕ) :
    IsLUFactorization (starHubFirstL m) (starHubFirstU m) (starHubFirstMatrix m) := by
  have hL_lt : ∀ i k : Fin (m + 2), i < k → starHubFirstL m i k = 0 := fun i k hik ↦ by
    have hk0 : k ≠ 0 := by rintro rfl; exact (Fin.zero_le i).not_gt hik
    simp [starHubFirstL_apply, hik.ne, hk0, hik.not_gt]
  have hU_lt : ∀ k j : Fin (m + 2), j < k → starHubFirstU m k j = 0 := fun k j hjk ↦ by
    have hk0 : k ≠ 0 := by rintro rfl; exact (Fin.zero_le j).not_gt hjk
    simp [starHubFirstU_apply, hjk.ne', hk0, hjk.not_gt]
  refine ⟨Matrix.mem_sparsitySubmodule_lowerTriangular_iff.mpr fun i j hij ↦ hL_lt i j hij,
    Matrix.mem_sparsitySubmodule_upperTriangular_iff.mpr fun i j hji ↦ hU_lt i j hji, ?_⟩
  ext i j; rw [Matrix.mul_apply, starHubFirstMatrix_apply]
  have hsum_min : (∑ k : Fin (m + 2), starHubFirstL m i k * starHubFirstU m k j) =
      ∑ k ∈ Finset.univ.filter (fun k : Fin (m + 2) ↦ k ≤ min i j),
        starHubFirstL m i k * starHubFirstU m k j := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ ?_).symm
    rw [Finset.mem_filter, not_and, not_le] at hk
    have hlt : min i j < k := hk (Finset.mem_univ k)
    rcases le_total i j with hij | hji
    · rw [min_eq_left hij] at hlt; rw [hL_lt i k hlt, zero_mul]
    · rw [min_eq_right hji] at hlt; rw [hU_lt k j hlt, mul_zero]
  rw [hsum_min]
  by_cases hi0 : i = 0
  · subst hi0
    rw [show Finset.univ.filter (fun k : Fin (m + 2) ↦ k ≤ min 0 j) = {0} by ext k; simp,
      Finset.sum_singleton]
    by_cases hj0 : j = 0 <;> [subst hj0; skip] <;> simp [*, Ne.symm]
  · by_cases hj0 : j = 0
    · subst hj0
      rw [show Finset.univ.filter (fun k : Fin (m + 2) ↦ k ≤ min i 0) = {0} by ext k; simp,
        Finset.sum_singleton]
      have hne : ((m : ℝ) + 2) ≠ 0 := by positivity
      simp [hi0]; field_simp
    · let t : ℕ := min i.1 j.1
      have ht_ge1 : 1 ≤ t := Nat.le_min.mpr
        ⟨Nat.succ_le_of_lt (Fin.pos_of_ne_zero hi0), Nat.succ_le_of_lt (Fin.pos_of_ne_zero hj0)⟩
      have ht_le : t ≤ m + 1 := (min_le_left _ _).trans (Nat.le_of_lt_succ i.isLt)
      have ht_lt : t < m + 2 := by omega
      have hsum_range : (∑ k ∈ Finset.univ.filter (fun k : Fin (m + 2) ↦ k ≤ min i j),
          starHubFirstL m i k * starHubFirstU m k j) =
          ∑ r ∈ Finset.range (t + 1),
            if hr : r < m + 2 then starHubFirstL m i ⟨r, hr⟩ * starHubFirstU m ⟨r, hr⟩ j
            else 0 := by
        refine Finset.sum_nbij (fun k : Fin (m + 2) ↦ k.1) (fun k hk ↦ ?_)
          (fun _ _ _ _ h ↦ Fin.ext h) (fun r hr ↦ ?_) fun k _ ↦ by simp [k.isLt]
        · have hk' := (Finset.mem_filter.mp hk).2
          exact Finset.mem_range.mpr (Nat.lt_succ_of_le (le_min
            (Fin.le_def.mp (hk'.trans (min_le_left _ _)))
            (Fin.le_def.mp (hk'.trans (min_le_right _ _)))))
        · have hr_le : r ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
          refine ⟨⟨r, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
          simp only [le_min_iff, Fin.le_def]
          exact ⟨hr_le.trans (min_le_left _ _), hr_le.trans (min_le_right _ _)⟩
      rw [hsum_range, Finset.sum_range_succ, Finset.range_eq_Ico,
        Finset.sum_eq_sum_Ico_succ_bot ht_ge1]
      have h0_val : (if h : 0 < m + 2 then
          starHubFirstL m i ⟨0, h⟩ * starHubFirstU m ⟨0, h⟩ j else 0) =
          (1 : ℝ) / ((m : ℝ) + 2) := by
        rw [dite_eq_left (by omega), show (⟨0, by omega⟩ : Fin (m + 2)) = 0 from Fin.ext rfl]
        simp [hi0, Ne.symm hj0]; ring
      have hterm_ico : (∑ k ∈ Finset.Ico 1 t,
          if hk : k < m + 2 then starHubFirstL m i ⟨k, hk⟩ * starHubFirstU m ⟨k, hk⟩ j
          else 0) =
          ∑ k ∈ Finset.Ico 1 t,
            (2 : ℝ) / ((2 * (m : ℝ) + 4 - (k : ℝ)) * (2 * (m : ℝ) + 5 - (k : ℝ))) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
        have hkt : k < t := (Finset.mem_Ico.mp hk).2
        have hk_lt_m : k < m + 2 := by omega
        rw [dite_eq_left hk_lt_m]
        have hk_lt_i : (⟨k, hk_lt_m⟩ : Fin (m + 2)) < i :=
          Fin.lt_def.mpr (hkt.trans_le (min_le_left _ _))
        have hk_lt_j : (⟨k, hk_lt_m⟩ : Fin (m + 2)) < j :=
          Fin.lt_def.mpr (hkt.trans_le (min_le_right _ _))
        have hk0 : (⟨k, hk_lt_m⟩ : Fin (m + 2)) ≠ 0 := fun h ↦ by
          have hval : k = 0 := congr_arg Fin.val h; omega
        simp only [starHubFirstL_apply, starHubFirstU_apply, hk_lt_i.ne', hk0, ↓reduceIte,
          hk_lt_i, hk_lt_j, hk_lt_j.ne]
        have hk_le_m : (k : ℝ) ≤ m + 1 := by exact_mod_cast Nat.le_of_lt_succ hk_lt_m
        have hd1 : 2 * (m : ℝ) + 4 - (k : ℝ) ≠ 0 := by linarith
        have hd2 : 2 * (m : ℝ) + 5 - (k : ℝ) ≠ 0 := by linarith
        field_simp
      rw [h0_val, dite_eq_left ht_lt, hterm_ico, sum_starHubFirst_telescope m t ht_ge1 ht_le]
      rcases lt_trichotomy i j with hij | rfl | hji
      · have ht_eq : t = i.1 := min_eq_left hij.le
        rw [show (⟨t, ht_lt⟩ : Fin (m + 2)) = i from Fin.ext ht_eq]
        simp [hij.ne, hi0, hj0, hij, ht_eq]; ring
      · have ht_eq : t = i.1 := min_self i.1
        rw [show (⟨t, ht_lt⟩ : Fin (m + 2)) = i from Fin.ext ht_eq]
        have hi_le : (i.1 : ℝ) ≤ m + 1 := by exact_mod_cast Nat.le_of_lt_succ i.isLt
        have h_denom : 2 * (m : ℝ) + 5 - (i.1 : ℝ) ≠ 0 := by linarith
        simp [hi0, ht_eq]; field_simp; ring
      · have ht_eq : t = j.1 := min_eq_right hji.le
        rw [show (⟨t, ht_lt⟩ : Fin (m + 2)) = j from Fin.ext ht_eq]
        have hj_le : (j.1 : ℝ) ≤ m + 1 := by exact_mod_cast Nat.le_of_lt_succ j.isLt
        have h_denom1 : 2 * (m : ℝ) + 4 - (j.1 : ℝ) ≠ 0 := by linarith
        have h_denom2 : 2 * (m : ℝ) + 5 - (j.1 : ℝ) ≠ 0 := by linarith
        simp [hji.ne', hi0, hj0, hji, ht_eq]; field_simp; ring

/-- Hub-first ordering suffers quadratic `Θ(m²)` fill-in: every distinct leaf pair
`(i.succ, j.succ)` lies in `luFillInPattern`, giving `m * (m + 1) ≤ luFillInCount`. -/
theorem starHubFirst_quadratic_fillIn (m : ℕ) :
    (∀ i j : Fin (m + 1), i ≠ j →
      (i.succ, j.succ) ∈
        luFillInPattern (starHubFirstL m) (starHubFirstU m) (starHubFirstMatrix m)) ∧
      m * (m + 1) ≤
        luFillInCount (starHubFirstL m) (starHubFirstU m) (starHubFirstMatrix m) := by
  have hmem : ∀ i j : Fin (m + 1), i ≠ j →
      (i.succ, j.succ) ∈
        luFillInPattern (starHubFirstL m) (starHubFirstU m) (starHubFirstMatrix m) := by
    intro i j hij; rw [mem_luFillInPattern_iff]
    refine ⟨?_, by simp [hij, Fin.succ_ne_zero]⟩
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · right; have hslt := Fin.succ_lt_succ_iff.mpr hlt
      have hi_le : (i.succ.1 : ℝ) ≤ m + 1 := by exact_mod_cast Nat.le_of_lt_succ i.succ.isLt
      simp only [starHubFirstU_apply, hslt.ne, Fin.succ_ne_zero, hslt, ↓reduceIte]
      exact div_ne_zero (by norm_num) (by linarith)
    · left; have hsgt := Fin.succ_lt_succ_iff.mpr hgt
      have hj_le : (j.succ.1 : ℝ) ≤ m + 1 := by exact_mod_cast Nat.le_of_lt_succ j.succ.isLt
      simp only [starHubFirstL_apply, hsgt.ne', Fin.succ_ne_zero, hsgt, ↓reduceIte]
      exact div_ne_zero (by norm_num) (by linarith)
  refine ⟨hmem, ?_⟩
  let S : Finset (Fin (m + 2) × Fin (m + 2)) :=
    (Finset.univ.filter fun p : Fin (m + 1) × Fin (m + 1) ↦ p.1 ≠ p.2).image
      fun p ↦ (p.1.succ, p.2.succ)
  have hS_sub : S ⊆ (Finset.univ : Finset (Fin (m + 2) × Fin (m + 2))).filter
      fun p ↦ (starHubFirstL m p.1 p.2 ≠ 0 ∨ starHubFirstU m p.1 p.2 ≠ 0) ∧
        starHubFirstMatrix m p.1 p.2 = 0 := fun q hq ↦ by
    rcases Finset.mem_image.mp hq with ⟨⟨i, j⟩, hij, rfl⟩
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, mem_luFillInPattern_iff.mp (hmem i j (Finset.mem_filter.mp hij).2)⟩
  have hS_card : S.card = m * (m + 1) := by
    rw [Finset.card_image_of_injective _ (fun ⟨_, _⟩ ⟨_, _⟩ h ↦
      Prod.ext (Fin.succ_injective _ (Prod.mk.inj h).1) (Fin.succ_injective _ (Prod.mk.inj h).2))]
    have hcompl : (Finset.univ.filter fun p : Fin (m + 1) × Fin (m + 1) ↦ p.1 ≠ p.2).card +
        (Finset.univ.filter fun p : Fin (m + 1) × Fin (m + 1) ↦ p.1 = p.2).card =
        (m + 1) * (m + 1) := by
      have hadd := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin (m + 1) × Fin (m + 1)))) (p := fun p ↦ p.1 = p.2)
      change _ + (Finset.univ.filter fun p : Fin (m + 1) × Fin (m + 1) ↦ p.1 = p.2).card = _
      rw [add_comm]; exact hadd.trans (by simp)
    have hdiag : (Finset.univ.filter fun p : Fin (m + 1) × Fin (m + 1) ↦ p.1 = p.2).card =
        m + 1 := by
      rw [show Finset.univ.filter (fun p : Fin (m + 1) × Fin (m + 1) ↦ p.1 = p.2) =
          Finset.univ.image (fun i : Fin (m + 1) ↦ (i, i)) by ext ⟨a, b⟩; simp [eq_comm],
        Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1),
        Finset.card_univ, Fintype.card_fin]
    have hmul : (m + 1) * (m + 1) = m * (m + 1) + (m + 1) := by ring
    omega
  rw [luFillInCount_def, ← hS_card]; exact Finset.card_le_card hS_sub

/-- Under `hubToLastPerm m`, the reordered star matrix has explicit arrowhead form with hub last. -/
private lemma starHubFirstMatrix_submatrix_hubToLastPerm (m : ℕ) (i j : Fin (m + 2)) :
    (starHubFirstMatrix m).submatrix (hubToLastPerm m) (hubToLastPerm m) i j =
      if i = j then (if i = Fin.last (m + 1) then (m : ℝ) + 2 else 2)
      else if i = Fin.last (m + 1) ∨ j = Fin.last (m + 1) then -1 else 0 := by
  let p : Equiv.Perm (Fin (m + 2)) := hubToLastPerm m
  have hp0 : ∀ x : Fin (m + 2), p x = 0 ↔ x = Fin.last (m + 1) := fun x ↦ by
    simp only [p, hubToLastPerm_apply]; rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_left]
  have hp_eq : ∀ x y : Fin (m + 2), (p x = p y) ↔ (x = y) := fun x y ↦ p.injective.eq_iff
  rw [Matrix.submatrix_apply, starHubFirstMatrix_apply]
  change (if p i = p j then if p i = 0 then (m : ℝ) + 2 else 2
    else if p i = 0 ∨ p j = 0 then -1 else 0) = _
  simp only [hp_eq, hp0]

/-- Verification that `(starHubLastL m, starHubLastU m)` is a valid LU factorization of the
symmetrically reordered matrix
`(starHubFirstMatrix m).submatrix (hubToLastPerm m) (hubToLastPerm m)`. -/
theorem isLUFactorization_starHubLast (m : ℕ) :
    IsLUFactorization (starHubLastL m) (starHubLastU m)
      ((starHubFirstMatrix m).submatrix (hubToLastPerm m) (hubToLastPerm m)) := by
  refine ⟨Matrix.mem_sparsitySubmodule_lowerTriangular_iff.mpr fun i j hij ↦ by
      change i < j at hij
      simp [starHubLastL_apply, hij.ne, Fin.ne_of_lt (lt_of_lt_of_le hij (Fin.le_last j))],
    Matrix.mem_sparsitySubmodule_upperTriangular_iff.mpr fun i j hji ↦ by
      change j < i at hji
      simp [starHubLastU_apply, hji.ne', Fin.ne_of_lt (lt_of_lt_of_le hji (Fin.le_last i))], ?_⟩
  ext i j; rw [Matrix.mul_apply, starHubFirstMatrix_submatrix_hubToLastPerm]
  by_cases hi : i = Fin.last (m + 1)
  · subst hi
    by_cases hj : j = Fin.last (m + 1)
    · subst hj
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (Fin.last (m + 1)))]
      have hrest : ∑ k ∈ Finset.univ.erase (Fin.last (m + 1)),
          starHubLastL m (Fin.last (m + 1)) k * starHubLastU m k (Fin.last (m + 1)) =
          ∑ _k ∈ Finset.univ.erase (Fin.last (m + 1)), (1 : ℝ) / 2 :=
        Finset.sum_congr rfl fun k hk ↦ by
          have hkne := Finset.ne_of_mem_erase hk; simp [hkne, hkne.symm]; ring
      have hcard : (Finset.univ.erase (Fin.last (m + 1) : Fin (m + 2))).card = m + 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; omega
      rw [hrest, Finset.sum_const, hcard, nsmul_eq_mul]; simp; ring
    · rw [Finset.sum_eq_single j]
      · simp [hj, Ne.symm hj]
      · intro k _ hkj
        by_cases hk_last : k = Fin.last (m + 1) <;> [subst hk_last; skip] <;> simp [*, Ne.symm]
      · intro hju; exact absurd (Finset.mem_univ j) hju
  · rw [Finset.sum_eq_single i]
    · by_cases hj : j = Fin.last (m + 1) <;> [subst hj; by_cases hij : i = j <;> [subst hij; skip]]
        <;> simp [*, Ne.symm]
    · intro k _ hki; simp [hi, hki.symm]
    · intro hiu; exact absurd (Finset.mem_univ i) hiu

/-- Reordering the hub to the last position (`hubToLastPerm m`) achieves exact zero fill-in. -/
theorem starHubLast_zero_fillIn (m : ℕ) :
    luFillInPattern (starHubLastL m) (starHubLastU m)
        ((starHubFirstMatrix m).submatrix (hubToLastPerm m) (hubToLastPerm m)) = ∅ ∧
      luFillInCount (starHubLastL m) (starHubLastU m)
        ((starHubFirstMatrix m).submatrix (hubToLastPerm m) (hubToLastPerm m)) = 0 := by
  have hpat : luFillInPattern (starHubLastL m) (starHubLastU m)
      ((starHubFirstMatrix m).submatrix (hubToLastPerm m) (hubToLastPerm m)) = ∅ := by
    ext ⟨i, j⟩
    simp only [mem_luFillInPattern_iff, starHubFirstMatrix_submatrix_hubToLastPerm,
      Set.mem_empty_iff_false, iff_false]
    rintro ⟨hLU, hA0⟩
    by_cases hij : i = j
    · subst hij
      by_cases hi : i = Fin.last (m + 1)
      · simp [hi] at hA0; linarith
      · simp [hi] at hA0
    · rcases hLU with hL | hU
      · by_cases hi : i = Fin.last (m + 1)
        · subst hi; simp [hij] at hA0
        · simp [hij, hi] at hL
      · by_cases hj : j = Fin.last (m + 1)
        · subst hj; simp [hij] at hA0
        · simp [hij, hj] at hU
  exact ⟨hpat, by rw [luFillInCount_eq_ncard, hpat, Set.ncard_empty]⟩

end StarGraphReordering

/-! ### 3. Right Preconditioning, BiCGSTAB Polynomial Action, and Block-Jacobi Preconditioner -/

section BlockJacobi
variable {I β R : Type*}

/-- The Block-Jacobi preconditioner
`blockJacobiPrecond p A := A.sparsityProj (Matrix.blockDiagSparsity p)`, retaining the diagonal
blocks induced by partition `p : I → β`. -/
def blockJacobiPrecond [Zero R] [DecidableEq β] (p : I → β) (A : Matrix I I R) : Matrix I I R :=
  let _ : DecidablePred (· ∈ Matrix.blockDiagSparsity p) :=
    fun x ↦ inferInstanceAs (Decidable (p x.1 = p x.2))
  A.sparsityProj (Matrix.blockDiagSparsity p)

theorem blockJacobiPrecond_def [Zero R] [DecidableEq β] (p : I → β) (A : Matrix I I R) :
    blockJacobiPrecond p A =
      @Matrix.sparsityProj I I R _ (Matrix.blockDiagSparsity p)
        (fun x ↦ inferInstanceAs (Decidable (p x.1 = p x.2))) A := by rfl

@[simp, grind =] theorem blockJacobiPrecond_apply [Zero R] [DecidableEq β] (p : I → β)
    (A : Matrix I I R) (i j : I) :
    blockJacobiPrecond p A i j = if p i = p j then A i j else 0 := by rfl

/-- Sparsity pattern of `blockJacobiPrecond p A`: exact intersection with `blockDiagSparsity p`. -/
theorem supportPattern_blockJacobiPrecond [Zero R] [DecidableEq β] (p : I → β)
    (A : Matrix I I R) :
    (blockJacobiPrecond p A).supportPattern = A.supportPattern ∩ Matrix.blockDiagSparsity p := by
  ext ⟨i, j⟩
  simp only [Matrix.mem_supportPattern_iff, blockJacobiPrecond_apply, Set.mem_inter_iff,
    Matrix.mem_blockDiagSparsity_iff]
  split_ifs with h
  · exact ⟨fun hA ↦ ⟨hA, h⟩, fun hA ↦ hA.1⟩
  · exact ⟨fun h0 ↦ absurd rfl h0, fun hA ↦ absurd hA.2 h⟩

/-- The support of `blockJacobiPrecond p A` is always contained in the support of `A`. -/
theorem supportPattern_blockJacobiPrecond_subset [Zero R] [DecidableEq β] (p : I → β)
    (A : Matrix I I R) : (blockJacobiPrecond p A).supportPattern ⊆ A.supportPattern := by
  rw [supportPattern_blockJacobiPrecond]; exact Set.inter_subset_left

/-- Block-Jacobi preconditioning never increases nonzero density:
`nnz (blockJacobiPrecond p A) ≤ nnz A`. -/
theorem nnz_blockJacobiPrecond_le [Finite I] [Zero R] [DecidableEq β] (p : I → β)
    (A : Matrix I I R) : (blockJacobiPrecond p A).nnz ≤ A.nnz := by
  rw [Matrix.nnz_def, Matrix.nnz_def]
  exact Set.ncard_le_ncard (supportPattern_blockJacobiPrecond_subset p A) (Set.toFinite _)

/-- Equality in `nnz (blockJacobiPrecond p A) = nnz A` holds iff `A` is already block-diagonal
for `p`. -/
theorem nnz_blockJacobiPrecond_eq_iff [Finite I] [Zero R] [DecidableEq β] (p : I → β)
    (A : Matrix I I R) :
    (blockJacobiPrecond p A).nnz = A.nnz ↔ A.supportPattern ⊆ Matrix.blockDiagSparsity p := by
  rw [Matrix.nnz_def, Matrix.nnz_def, supportPattern_blockJacobiPrecond]
  refine ⟨fun heq ↦ ?_, fun hsub ↦ by rw [Set.inter_eq_left.mpr hsub]⟩
  rw [← Set.eq_of_subset_of_ncard_le Set.inter_subset_left heq.ge (Set.toFinite _)]
  exact Set.inter_subset_right

/-- Block-Jacobi preconditioning preserves symmetry. -/
theorem isSymm_blockJacobiPrecond [Zero R] [DecidableEq β] (p : I → β) {A : Matrix I I R}
    (hA : A.IsSymm) : (blockJacobiPrecond p A).IsSymm := by
  ext i j; rw [transpose_apply, blockJacobiPrecond_apply, blockJacobiPrecond_apply]
  by_cases hij : p i = p j
  · rw [ite_eq_left hij.symm, ite_eq_left hij, hA.apply]
  · rw [ite_eq_right (Ne.symm hij), ite_eq_right hij]

section RealPosDefBlockJacobi
variable [DecidableEq β]

/-- Positive definiteness preservation under Block-Jacobi preconditioning: if `A : Matrix I I ℝ`
is positive definite, then `blockJacobiPrecond p A` is positive definite. -/
theorem posDef_blockJacobiPrecond [Finite I] (p : I → β) {A : Matrix I I ℝ} (hA : A.PosDef) :
    (blockJacobiPrecond p A).PosDef := by
  have _ : Fintype I := Fintype.ofFinite I
  have hsymm := isSymm_blockJacobiPrecond p (Matrix.isHermitian_iff_isSymm.mp hA.isHermitian)
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_iff_isSymm.mpr hsymm)
    fun x hx ↦ ?_
  let B : Finset β := Finset.univ.image p
  let xb : β → (I → ℝ) := fun c i ↦ if p i = c then x i else 0
  have hquad_eq : star x ⬝ᵥ (blockJacobiPrecond p A *ᵥ x) =
      ∑ c ∈ B, star (xb c) ⬝ᵥ (A *ᵥ xb c) := by
    simp only [dotProduct, mulVec, star_trivial]
    have hswap : (∑ c ∈ B, ∑ i : I, xb c i * ∑ j : I, A i j * xb c j) =
        ∑ i : I, ∑ j : I, ∑ c ∈ B, xb c i * (A i j * xb c j) := by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [Finset.sum_comm]
    rw [hswap]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_eq_single (p i)]
    · by_cases hij : p i = p j <;> simp [xb, hij, Ne.symm]
    · intro c _ hcp; simp [xb, hcp.symm]
    · intro hnot; exact absurd (Finset.mem_image_of_mem p (Finset.mem_univ i)) hnot
  rw [hquad_eq]
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
  have hxb_ne : xb (p i₀) ≠ 0 := fun h0 ↦ hi₀ <| by simpa [xb] using congr_fun h0 i₀
  exact Finset.sum_pos' (fun c _ ↦ hA.posSemidef.dotProduct_mulVec_nonneg (xb c))
    ⟨p i₀, Finset.mem_image_of_mem p (Finset.mem_univ i₀), hA.dotProduct_mulVec_pos hxb_ne⟩

/-- Invertibility of `blockJacobiPrecond p A` when `A : Matrix I I ℝ` is positive definite. -/
theorem isUnit_blockJacobiPrecond [Fintype I] [DecidableEq I] (p : I → β) {A : Matrix I I ℝ}
    (hA : A.PosDef) : IsUnit (blockJacobiPrecond p A) :=
  (posDef_blockJacobiPrecond p hA).isUnit

/-- The inverse `(blockJacobiPrecond p A)⁻¹` preserves block-diagonal sparsity. -/
theorem inv_blockJacobiPrecond_mem_sparsitySubmodule [Fintype I] [DecidableEq I] (p : I → β)
    {A : Matrix I I ℝ} (hA : A.PosDef) :
    (blockJacobiPrecond p A)⁻¹ ∈ Matrix.sparsitySubmodule ℝ (Matrix.blockDiagSparsity p) := by
  let M : Matrix I I ℝ := blockJacobiPrecond p A
  have hM_pd : M.PosDef := posDef_blockJacobiPrecond p hA
  have hM_det : IsUnit M.det := M.isUnit_iff_isUnit_det.mp hM_pd.isUnit
  rw [Matrix.mem_sparsitySubmodule_iff]; intro i j hij
  have hij' : p i ≠ p j := by simpa [Matrix.mem_blockDiagSparsity_iff] using hij
  let y : I → ℝ := M⁻¹.col j
  let yDiff : I → ℝ := fun k ↦ if p k = p j then 0 else y k
  have hy_sol : M *ᵥ y = Pi.single j 1 := by
    ext k; simp only [y, ← Matrix.col_mul_eq_mulVec_col, Matrix.mul_nonsing_inv M hM_det,
      Matrix.col_apply, Matrix.one_apply, Pi.single_apply, eq_comm]
  have hM_yDiff : M *ᵥ yDiff = 0 := by
    ext k; rw [Pi.zero_apply]
    by_cases hkj : p k = p j
    · rw [mulVec, dotProduct]; refine Finset.sum_eq_zero fun r _ ↦ ?_
      by_cases hr : p r = p j
      · simp [yDiff, hr]
      · simp [M, blockJacobiPrecond_apply, hkj, Ne.symm hr]
    · have hy_k : (M *ᵥ y) k = 0 := by rw [hy_sol, Pi.single_eq_of_ne]; rintro rfl; exact hkj rfl
      have heq : (M *ᵥ yDiff) k = (M *ᵥ y) k := by
        rw [mulVec, dotProduct, mulVec, dotProduct]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        by_cases hr : p r = p j
        · rw [show M k r = 0 by simp [M, blockJacobiPrecond_apply, hr, hkj], zero_mul, zero_mul]
        · simp [yDiff, hr]
      rw [heq, hy_k]
  simpa [yDiff, y, hij'] using
    congr_fun (hM_pd.mulVec_injective (hM_yDiff.trans (mulVec_zero M).symm)) i

end RealPosDefBlockJacobi

section RightPreconditioningAndBiCGSTAB
open scoped Matrix.Norms.L2Operator
variable {I β : Type*} [Fintype I] [DecidableEq I] [DecidableEq β]

/-- Exact solution equivalence for the right-preconditioned Block-Jacobi system
`(A * (blockJacobiPrecond p A)⁻¹) *ᵥ y = b` with `u = (blockJacobiPrecond p A)⁻¹ *ᵥ y`. -/
theorem rightPrecond_blockJacobi_eq_iff (p : I → β) {A : Matrix I I ℝ} (hA : A.PosDef)
    (b x : I → ℝ) :
    let M := blockJacobiPrecond p A
    (A * M⁻¹) *ᵥ (M *ᵥ x) = b ↔ A *ᵥ x = b :=
  Matrix.rightPrecond_mulVec_mul_eq_iff (isUnit_blockJacobiPrecond p hA) b x

/-- Exact Euclidean residual equality for the right-preconditioned Block-Jacobi system. -/
theorem linearResidual_rightPrecond_blockJacobi (p : I → β) (A : Matrix I I ℝ)
    (b y : EuclideanSpace ℝ I) :
    (A * (blockJacobiPrecond p A)⁻¹).linearResidual b y =
      A.linearResidual b ((blockJacobiPrecond p A)⁻¹.toEuclideanLin y) :=
  Matrix.linearResidual_rightPrecond A (blockJacobiPrecond p A) b y

/-- Right-preconditioned Krylov / BiCGSTAB residual polynomial action: for
`p_bicg ∈ residualPolySet ℝ k₁` and stabilizing factor `stabilizingPoly ω`, the product lies in
`residualPolySet ℝ (k₁ + ω.length)` and evaluates on `(A * M⁻¹).toEuclideanLin` as the true
Euclidean residual `A.linearResidual b (M⁻¹.toEuclideanLin ((aeval (A * M⁻¹).toEuclideanLin s) b))`
for some `s ∈ degreeLT ℝ (k₁ + ω.length)`. -/
theorem rightPrecond_bicgstab_poly_residual {k₁ : ℕ} {p_bicg : ℝ[X]}
    (hp : p_bicg ∈ Polynomial.residualPolySet ℝ k₁) (ω : List ℝ)
    (A M : Matrix I I ℝ) (b : EuclideanSpace ℝ I) :
    p_bicg * Polynomial.stabilizingPoly ω ∈ Polynomial.residualPolySet ℝ (k₁ + ω.length) ∧
      ∃ s ∈ Polynomial.degreeLT ℝ (k₁ + ω.length),
        (aeval (A * M⁻¹).toEuclideanLin (p_bicg * Polynomial.stabilizingPoly ω)) b =
          A.linearResidual b (M⁻¹.toEuclideanLin ((aeval (A * M⁻¹).toEuclideanLin s) b)) := by
  have hmem := Polynomial.residualPolySet_mul hp (Polynomial.stabilizingPoly_mem_residualPolySet ω)
  obtain ⟨s, hs, hq_eq⟩ := Polynomial.mem_residualPolySet_iff_exists_degreeLT.mp hmem
  refine ⟨hmem, s, hs, ?_⟩
  have hae : aeval (A * M⁻¹).toEuclideanLin (1 - X * s) =
      1 - (A * M⁻¹).toEuclideanLin * aeval (A * M⁻¹).toEuclideanLin s := by
    rw [map_sub, map_one, map_mul, aeval_X]
  rw [hq_eq, hae, LinearMap.sub_apply, one_apply_eq_self, mul_apply_eq_comp,
    ← Matrix.linearResidual_def, Matrix.linearResidual_rightPrecond]

/-- For a block-diagonal matrix `A.supportPattern ⊆ blockDiagSparsity p` that is positive definite,
`A * (blockJacobiPrecond p A)⁻¹ = 1`. -/
theorem mul_inv_blockJacobiPrecond_eq_one (p : I → β) {A : Matrix I I ℝ} (hA : A.PosDef)
    (hdiag : A.supportPattern ⊆ Matrix.blockDiagSparsity p) :
    A * (blockJacobiPrecond p A)⁻¹ = 1 := by
  let _ : DecidablePred (· ∈ Matrix.blockDiagSparsity p) :=
    fun x ↦ inferInstanceAs (Decidable (p x.1 = p x.2))
  have hM : blockJacobiPrecond p A = A := by
    rw [blockJacobiPrecond_def]
    exact (Matrix.sparsityProj_eq_self_iff).mpr
      (Matrix.mem_sparsitySubmodule_iff_supportPattern_subset.mpr hdiag)
  rw [hM, Matrix.mul_nonsing_inv A (A.isUnit_iff_isUnit_det.mp hA.isUnit)]

/-- Any block-diagonal SPD matrix achieves unit condition number `κ₂(A M⁻¹) = 1` under
Block-Jacobi right preconditioning. -/
theorem l2CondNumber_rightPrecond_blockDiag [Nonempty I] (p : I → β) {A : Matrix I I ℝ}
    (hA : A.PosDef) (hdiag : A.supportPattern ⊆ Matrix.blockDiagSparsity p) :
    Matrix.l2CondNumber (A * (blockJacobiPrecond p A)⁻¹) = 1 := by
  rw [mul_inv_blockJacobiPrecond_eq_one p hA hdiag, Matrix.l2CondNumber_one]

end RightPreconditioningAndBiCGSTAB

section CoupledMultiscaleExample

/-- Two-block partition of `Fin 4` separating `{0, 1}` from `{2, 3}`. -/
def finFourTwoBlocks (i : Fin 4) : Bool := i.val < 2

theorem finFourTwoBlocks_def (i : Fin 4) : finFourTwoBlocks i = decide (i.val < 2) := by rfl

@[simp, grind =] theorem finFourTwoBlocks_apply (i : Fin 4) :
    finFourTwoBlocks i = decide (i.val < 2) := by rfl

/-- Genuinely coupled `4 × 4` symmetric positive-definite multiscale matrix with intra-block
blocks `[[10, -8], [-8, 10]]` and inter-block coupling `-I_2`. -/
def coupledMultiscaleMatrix : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    if i = j then 10
    else if (i.val < 2 ∧ j.val < 2) ∨ (2 ≤ i.val ∧ 2 ≤ j.val) then -8
    else if (i.val + 2 = j.val) ∨ (j.val + 2 = i.val) then -1 else 0

theorem coupledMultiscaleMatrix_def :
    coupledMultiscaleMatrix = Matrix.of fun i j ↦
      if i = j then (10 : ℝ)
      else if (i.val < 2 ∧ j.val < 2) ∨ (2 ≤ i.val ∧ 2 ≤ j.val) then -8
      else if (i.val + 2 = j.val) ∨ (j.val + 2 = i.val) then -1 else 0 := by rfl

@[simp, grind =] theorem coupledMultiscaleMatrix_apply (i j : Fin 4) :
    coupledMultiscaleMatrix i j =
      if i = j then (10 : ℝ)
      else if (i.val < 2 ∧ j.val < 2) ∨ (2 ≤ i.val ∧ 2 ≤ j.val) then -8
      else if (i.val + 2 = j.val) ∨ (j.val + 2 = i.val) then -1 else 0 := by rfl

/-- `coupledMultiscaleMatrix` is symmetric positive definite. -/
theorem coupledMultiscaleMatrix_posDef : coupledMultiscaleMatrix.PosDef := by
  have hher : coupledMultiscaleMatrix.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr <| by
    ext i j; fin_cases i <;> fin_cases j <;> simp [coupledMultiscaleMatrix_apply]
  refine hher.posDef_of_isStrictlyRowDiagDominant (fun i ↦ ?_) fun i ↦ ?_
  · fin_cases i <;> simp [coupledMultiscaleMatrix_apply]
  · rw [Matrix.offDiagRowSum_def]
    fin_cases i <;> simp [Fin.sum_univ_four, coupledMultiscaleMatrix_apply] <;> norm_num

/-- `coupledMultiscaleMatrix` is not block-diagonal under `finFourTwoBlocks`. -/
theorem coupledMultiscaleMatrix_not_blockDiag :
    ¬ coupledMultiscaleMatrix.supportPattern ⊆ Matrix.blockDiagSparsity finFourTwoBlocks := by
  intro hsub
  have hblk := hsub (show ((0 : Fin 4), (2 : Fin 4)) ∈ coupledMultiscaleMatrix.supportPattern by
    simp [Matrix.mem_supportPattern_iff, coupledMultiscaleMatrix_apply])
  simp [Matrix.mem_blockDiagSparsity_iff, finFourTwoBlocks_apply] at hblk

open scoped Matrix.Norms.L2Operator in
private lemma l2CondNumber_diagonal_fin4 {d : Fin 4 → ℝ} (hd : ∀ i, 0 < d i)
    {dmin dmax : ℝ} (hmin_le : ∀ i, dmin ≤ d i) (hmin_mem : ∃ i, d i = dmin)
    (hle_max : ∀ i, d i ≤ dmax) (hmax_mem : ∃ i, d i = dmax) :
    Matrix.l2CondNumber (Matrix.diagonal d) = dmax / dmin := by
  obtain ⟨i_min, hi_min⟩ := hmin_mem
  obtain ⟨i_max, hi_max⟩ := hmax_mem
  have hdmin_pos : 0 < dmin := hi_min ▸ hd i_min
  have hdmax_pos : 0 < dmax := hdmin_pos.trans_le (hi_min ▸ hle_max i_min)
  have hinv : (Matrix.diagonal d)⁻¹ = Matrix.diagonal (fun i ↦ (d i)⁻¹) :=
    Matrix.inv_eq_right_inv <| by
      rw [Matrix.diagonal_mul_diagonal]
      rw [show (fun i : Fin 4 ↦ d i * (d i)⁻¹) = 1 from funext fun i ↦ mul_inv_cancel₀ (hd i).ne']
      rfl
  have hnorm : ‖Matrix.diagonal d‖ = dmax := by
    rw [Matrix.l2_opNorm_diagonal]
    refine le_antisymm ((pi_norm_le_iff_of_nonneg hdmax_pos.le).mpr fun i ↦ ?_) ?_
    · rw [Real.norm_of_nonneg (hd i).le]; exact hle_max i
    · simpa [hi_max, Real.norm_of_nonneg hdmax_pos.le] using norm_le_pi_norm d i_max
  have hnorm_inv : ‖(Matrix.diagonal d)⁻¹‖ = dmin⁻¹ := by
    rw [hinv, Matrix.l2_opNorm_diagonal]
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (inv_nonneg.mpr hdmin_pos.le)).mpr fun i ↦ ?_) ?_
    · change ‖(d i)⁻¹‖ ≤ dmin⁻¹
      rw [Real.norm_of_nonneg (inv_nonneg.mpr (hd i).le)]; exact inv_anti₀ hdmin_pos (hmin_le i)
    · simpa [hi_min, Real.norm_of_nonneg (inv_nonneg.mpr hdmin_pos.le)] using
        norm_le_pi_norm (fun i ↦ (d i)⁻¹) i_min
  rw [Matrix.l2CondNumber_def, hnorm, hnorm_inv, div_eq_mul_inv]

/-- Exact conditioning improvement for `coupledMultiscaleMatrix` under Block-Jacobi right
preconditioning: `κ₂(A M⁻¹) = 3 < 19 = κ₂(A)`. -/
theorem l2CondNumber_coupledMultiscaleMatrix_blockJacobi_lt :
    Matrix.l2CondNumber
        (coupledMultiscaleMatrix *
          (blockJacobiPrecond finFourTwoBlocks coupledMultiscaleMatrix)⁻¹) <
      Matrix.l2CondNumber coupledMultiscaleMatrix := by
  let H : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j ↦
    if ((i.val / 2) * (j.val / 2) + (i.val % 2) * (j.val % 2)) % 2 = 0 then (1 / 2 : ℝ)
    else -(1 / 2 : ℝ)
  have hH_symm : H.IsSymm := by
    ext i j; simp only [transpose_apply, H, Matrix.of_apply]
    rw [show (j.val / 2) * (i.val / 2) + (j.val % 2) * (i.val % 2) =
        (i.val / 2) * (j.val / 2) + (i.val % 2) * (j.val % 2) by ring]
  have hH_orth : H * H = 1 := by
    ext i j; rw [Matrix.mul_apply, Fin.sum_univ_four]
    fin_cases i <;> fin_cases j <;> simp [H] <;> norm_num
  have hH_unitary : H ∈ Matrix.unitaryGroup (Fin 4) ℝ := by
    rw [Matrix.mem_unitaryGroup_iff]
    change H * Hᴴ = 1; rw [(Matrix.isHermitian_iff_isSymm.mpr hH_symm).eq, hH_orth]
  let dA : Fin 4 → ℝ := ![1, 17, 3, 19]
  let dAM : Fin 4 → ℝ := ![1 / 2, 17 / 18, 3 / 2, 19 / 18]
  have hA_diag : coupledMultiscaleMatrix = H * Matrix.diagonal dA * H := by
    have hmul : H * Matrix.diagonal dA = coupledMultiscaleMatrix * H := by
      ext i j; rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_four]
      fin_cases i <;> fin_cases j <;> simp [H, dA, coupledMultiscaleMatrix_apply] <;> norm_num
    calc coupledMultiscaleMatrix
        = (coupledMultiscaleMatrix * H) * H := by rw [Matrix.mul_assoc, hH_orth, Matrix.mul_one]
      _ = H * Matrix.diagonal dA * H := by rw [hmul]
  let M : Matrix (Fin 4) (Fin 4) ℝ := blockJacobiPrecond finFourTwoBlocks coupledMultiscaleMatrix
  let Minv : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j ↦
    if i = j then (10 : ℝ) / 36
    else if (i.val < 2 ∧ j.val < 2) ∨ (2 ≤ i.val ∧ 2 ≤ j.val) then (8 : ℝ) / 36 else 0
  have hMinv_eq : M⁻¹ = Minv := Matrix.inv_eq_right_inv <| by
    ext i j; rw [Matrix.mul_apply, Fin.sum_univ_four]
    fin_cases i <;> fin_cases j <;>
      simp [M, Minv, blockJacobiPrecond_apply, finFourTwoBlocks_apply,
        coupledMultiscaleMatrix_apply] <;> norm_num
  have hAM_diag : coupledMultiscaleMatrix * M⁻¹ = H * Matrix.diagonal dAM * H := by
    rw [hMinv_eq]
    have hmul : H * Matrix.diagonal dAM = coupledMultiscaleMatrix * (Minv * H) := by
      have hMH : ∀ r s : Fin 4, (Minv * H) r s = ((if s.val % 2 = 0 then (1 / 2 : ℝ) else
          (1 / 18 : ℝ)) * H r s) := fun r s ↦ by
        rw [Matrix.mul_apply, Fin.sum_univ_four]
        fin_cases r <;> fin_cases s <;> simp [Minv, H] <;> norm_num
      ext i j; rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_four]
      simp_rw [hMH]
      fin_cases i <;> fin_cases j <;> simp [H, dAM, coupledMultiscaleMatrix_apply] <;> norm_num
    calc coupledMultiscaleMatrix * Minv
        = (coupledMultiscaleMatrix * (Minv * H)) * H := by
          rw [Matrix.mul_assoc _ _ H, Matrix.mul_assoc Minv H H, hH_orth, Matrix.mul_one]
      _ = H * Matrix.diagonal dAM * H := by rw [hmul]
  have hcond_A : Matrix.l2CondNumber coupledMultiscaleMatrix = 19 := by
    rw [hA_diag, Matrix.l2CondNumber_unitary_mul_mul _ hH_unitary hH_unitary]
    have hval := l2CondNumber_diagonal_fin4 (d := dA)
      (fun i ↦ by fin_cases i <;> norm_num [dA]) (dmin := 1) (dmax := 19)
      (fun i ↦ by fin_cases i <;> norm_num [dA]) ⟨0, by norm_num [dA]⟩
      (fun i ↦ by fin_cases i <;> norm_num [dA]) ⟨3, by norm_num [dA]⟩
    linarith
  have hcond_AM : Matrix.l2CondNumber (coupledMultiscaleMatrix * M⁻¹) = 3 := by
    rw [hAM_diag, Matrix.l2CondNumber_unitary_mul_mul _ hH_unitary hH_unitary]
    have hval := l2CondNumber_diagonal_fin4 (d := dAM)
      (fun i ↦ by fin_cases i <;> norm_num [dAM]) (dmin := 1 / 2) (dmax := 3 / 2)
      (fun i ↦ by fin_cases i <;> norm_num [dAM]) ⟨0, by norm_num [dAM]⟩
      (fun i ↦ by fin_cases i <;> norm_num [dAM]) ⟨2, by norm_num [dAM]⟩
    linarith
  change Matrix.l2CondNumber (coupledMultiscaleMatrix * M⁻¹) <
    Matrix.l2CondNumber coupledMultiscaleMatrix
  rw [hcond_AM, hcond_A]; norm_num

end CoupledMultiscaleExample

end BlockJacobi

end Papers.arxiv_2201_05413
