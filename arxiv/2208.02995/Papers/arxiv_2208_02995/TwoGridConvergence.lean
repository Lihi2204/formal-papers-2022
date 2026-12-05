module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlo Janna, Andrea Franceschini,
   Jacob B. Schroder, and Luke Olson, "Parallel Energy-Minimization Prolongation for Algebraic
   Multigrid", arXiv:2208.02995, https://arxiv.org/abs/2208.02995 (SIAM J. Sci. Comput.,
   2023-09-26, DOI: https://doi.org/10.1137/22m1513794). Original paper copyright (c) 2022-2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_02995.ClassicalAMG
public import Papers.arxiv_2208_02995.ConstrainedMinimization

/-!
# Arbitrary C-F Partitions, Two-Grid Error Propagation, and Unconstrained Trace Optimality

Companion module to `Papers.«arxiv-2208.02995».ClassicalAMG` and
`Papers.«arxiv-2208.02995».ConstrainedMinimization` completing Section 2 (`AMG_General.tex:13-86`)
and Section 3.0 (`EMIN.tex:122-149`) of `arXiv:2208.02995`:

1. **Arbitrary `Finset V` C-F partition (`AMG_General.tex:13-25`, `\eqref{CFspl}`)**:
   given any finite unknown index set `V` and coarse subset `C_set : Finset V`, constructs the
   F-first, C-second reindexing equivalence
   `cfOrderingEquiv C_set : {v : V // v ∉ C_set} ⊕ {v : V // v ∈ C_set} ≃ V` and proves that
   reindexing any `A : Matrix V V R` yields `cfBlockMatrix` of its F-F, F-C, C-F, and C-C
   submatrices (`submatrix_cfOrderingEquiv_eq_cfBlockMatrix`).
2. **Operator-norm Falgout–Vassilevski specialization (`AMG_General.tex:60-62`, Footnote 1)**:
   specializes `falgoutVassilevski_twoGrid_ideal_optimal_scalar` to the exact operator-norm
   metric `X = ‖A.toEuclideanLin.toContinuousLinearMap‖ • 1`
   (`falgoutVassilevski_twoGrid_ideal_optimal_opNorm`).
3. **Two-grid symmetrized error-propagation optimality (`AMG_General.tex:74-86`, `\eqref{popt}`)**:
   defines the symmetrized smoother `symmRelaxationMat A M = M * (M + Mᵀ - A)⁻¹ * Mᵀ` and the
   coarse-grid error operator `twoGridCoarseError A P = 1 - P (Pᵀ A P)⁻¹ Pᵀ A`, and proves
   that `span P = range(v_0, ..., v_{n_c - 1})` achieves the exact two-grid approximation
   constant `1 / μ_{n_c}` (`twoGridErrorOp_optimal_le`) while no `n_c`-column prolongation can
   beat `1 / μ_{n_c}` (`exists_twoGridErrorOp_ge`).
4. **Unconstrained columnwise & trace `IsLeast` equivalences (`EMIN.tex:122-149`)**:
   proves that minimizing `((prolongationMat W)ᵀ * A * prolongationMat W).trace` over
   `W ∈ sparsitySubmodule ℝ pat` is equivalent to minimizing each column energy `p_cᵀ A p_c`
   independently (`isLeast_unconstrained_energyTrace_iff`), and that each column minimum holds iff
   `localEnergyBlock A_ff pat c *ᵥ w_c = -A_fc(·, c)` (`isLeast_colEnergy_iff`).
5. **Non-vacuity witness**: `twoGridConvergence_fin_two_witness` exercising arbitrary subset C-F
   reindexing on `Fin 4` with `C_set = {0, 3}`, `‖A.toEuclideanLin.toContinuousLinearMap‖ • 1`,
   `symmRelaxationMat`, and unconstrained trace minimization.

## Main declarations

- `Papers.«arxiv-2208.02995».cfOrderingEquiv` (with `_def`, `_apply_inl`, `_apply_inr`),
  `Papers.«arxiv-2208.02995».cfBlockMatrixOfSubset` (with `_def`),
  `Papers.«arxiv-2208.02995».submatrix_cfOrderingEquiv_eq_cfBlockMatrix`,
  `Papers.«arxiv-2208.02995».posDef_cfBlockMatrixOfSubset_iff`,
  `Papers.«arxiv-2208.02995».posDef_cfBlockMatrixOfSubset`.
- `Papers.«arxiv-2208.02995».falgoutVassilevski_twoGrid_ideal_optimal_opNorm`.
- `Papers.«arxiv-2208.02995».symmRelaxationMat` (with `_def`, `_diagonal_eq`),
  `Papers.«arxiv-2208.02995».twoGridCoarseError` (with `_def`),
  `Papers.«arxiv-2208.02995».twoGridErrorOp_optimal_le`,
  `Papers.«arxiv-2208.02995».exists_twoGridErrorOp_ge`.
- `Papers.«arxiv-2208.02995».colEnergy_eq`,
  `Papers.«arxiv-2208.02995».isLeast_colEnergy_iff`,
  `Papers.«arxiv-2208.02995».energyTrace_decompose_cols`,
  `Papers.«arxiv-2208.02995».isLeast_unconstrained_energyTrace_iff`.
- `Papers.«arxiv-2208.02995».twoGridConvergence_fin_two_witness`.
-/

@[expose] public section

namespace Papers.arxiv_2208_02995

open Matrix
open scoped InnerProductSpace

/-! ### 1. Arbitrary `Finset V` C-F Partition Bridge (`\eqref{CFspl}`) -/

section ArbitraryCFPartition

variable {V R : Type*}

/-- Canonical F-first, C-second reindexing equivalence partitioning an arbitrary index type `V`
by a coarse subset `C_set : Finset V` into fine points `{v : V // v ∉ C_set}` and coarse points
`{v : V // v ∈ C_set}`. -/
def cfOrderingEquiv [DecidableEq V] (C_set : Finset V) :
    {v : V // v ∉ C_set} ⊕ {v : V // v ∈ C_set} ≃ V where
  toFun := Sum.elim Subtype.val Subtype.val
  invFun v := if hv : v ∈ C_set then Sum.inr ⟨v, hv⟩ else Sum.inl ⟨v, hv⟩
  left_inv x := by
    rcases x with ⟨v, hv⟩ | ⟨v, hv⟩
    · simp [hv]
    · simp [hv]
  right_inv v := by
    by_cases hv : v ∈ C_set <;> simp [hv]

theorem cfOrderingEquiv_def [DecidableEq V] (C_set : Finset V) :
    cfOrderingEquiv C_set =
      { toFun := Sum.elim Subtype.val Subtype.val
        invFun := fun v ↦ if hv : v ∈ C_set then Sum.inr ⟨v, hv⟩ else Sum.inl ⟨v, hv⟩
        left_inv := fun x ↦ by rcases x with ⟨v, hv⟩ | ⟨v, hv⟩ <;> simp [hv]
        right_inv := fun v ↦ by by_cases hv : v ∈ C_set <;> simp [hv] } := rfl

@[simp, grind =] theorem cfOrderingEquiv_apply_inl [DecidableEq V] (C_set : Finset V)
    (f : {v : V // v ∉ C_set}) :
    cfOrderingEquiv C_set (Sum.inl f) = f.1 := rfl

@[simp, grind =] theorem cfOrderingEquiv_apply_inr [DecidableEq V] (C_set : Finset V)
    (c : {v : V // v ∈ C_set}) :
    cfOrderingEquiv C_set (Sum.inr c) = c.1 := rfl

/-- C-F block matrix induced by `A : Matrix V V R` and coarse point subset `C_set : Finset V`. -/
def cfBlockMatrixOfSubset (A : Matrix V V R) (C_set : Finset V) :
    Matrix ({v : V // v ∉ C_set} ⊕ {v : V // v ∈ C_set})
      ({v : V // v ∉ C_set} ⊕ {v : V // v ∈ C_set}) R :=
  cfBlockMatrix
    (A.submatrix Subtype.val Subtype.val)
    (A.submatrix Subtype.val Subtype.val)
    (A.submatrix Subtype.val Subtype.val)

theorem cfBlockMatrixOfSubset_def (A : Matrix V V R) (C_set : Finset V) :
    cfBlockMatrixOfSubset A C_set =
      cfBlockMatrix
        (A.submatrix Subtype.val Subtype.val)
        (A.submatrix Subtype.val Subtype.val)
        (A.submatrix Subtype.val Subtype.val) := rfl

/-- Reindexing a symmetric matrix `A : Matrix V V R` by `cfOrderingEquiv C_set` yields
`cfBlockMatrixOfSubset A C_set` (`\eqref{CFspl}`). -/
theorem submatrix_cfOrderingEquiv_eq_cfBlockMatrix [DecidableEq V] {A : Matrix V V R}
    (hA : A.IsSymm) (C_set : Finset V) :
    A.submatrix (cfOrderingEquiv C_set) (cfOrderingEquiv C_set) =
      cfBlockMatrixOfSubset A C_set := by
  ext (f | c) (f' | c')
  · simp [cfBlockMatrixOfSubset_def]
  · simp [cfBlockMatrixOfSubset_def]
  · simp only [Matrix.submatrix_apply, cfOrderingEquiv_apply_inr, cfOrderingEquiv_apply_inl,
      cfBlockMatrixOfSubset_def, cfBlockMatrix_apply₂₁]
    exact hA.apply f'.1 c.1
  · simp [cfBlockMatrixOfSubset_def]

/-- Positive definiteness of `cfBlockMatrixOfSubset A C_set` is equivalent to `A.PosDef` for a
symmetric matrix `A : Matrix V V ℝ`. -/
theorem posDef_cfBlockMatrixOfSubset_iff {A : Matrix V V ℝ} (hA : A.IsSymm) (C_set : Finset V) :
    (cfBlockMatrixOfSubset A C_set).PosDef ↔ A.PosDef := by
  classical
  rw [← submatrix_cfOrderingEquiv_eq_cfBlockMatrix hA C_set]
  exact ⟨fun h ↦ by simpa [Matrix.submatrix_submatrix] using
      Matrix.PosDef.submatrix h (cfOrderingEquiv C_set).symm.injective,
    fun h ↦ Matrix.PosDef.submatrix h (cfOrderingEquiv C_set).injective⟩

/-- If `A : Matrix V V ℝ` is positive definite, then `cfBlockMatrixOfSubset A C_set` is positive
definite. -/
theorem posDef_cfBlockMatrixOfSubset {A : Matrix V V ℝ} (hA : A.PosDef) (C_set : Finset V) :
    (cfBlockMatrixOfSubset A C_set).PosDef :=
  (posDef_cfBlockMatrixOfSubset_iff hA.isHermitian.isSymm C_set).mpr hA

end ArbitraryCFPartition

/-! ### 2. Operator-Norm Falgout–Vassilevski Specialization (`AMG_General.tex:60-62`) -/

section FalgoutVassilevskiOpNorm

variable {F C : Type*} [Fintype F] [Fintype C] [DecidableEq F] [DecidableEq C]

/-- Operator-norm specialization (`X = ‖A.toEuclideanLin.toContinuousLinearMap‖ • 1`, Footnote 1 of
`AMG_General.tex`) of `falgoutVassilevski_twoGrid_ideal_optimal`: `P_id` minimizes the two-grid
approximation constant with respect to `X = ‖A.toEuclideanLin.toContinuousLinearMap‖ • 1` among
all prolongations `P = [W; I]`. -/
theorem falgoutVassilevski_twoGrid_ideal_optimal_opNorm {A_ff : Matrix F F ℝ}
    {A_fc : Matrix F C ℝ} {A_cc : Matrix C C ℝ} (hA : (cfBlockMatrix A_ff A_fc A_cc).PosDef)
    {κ : ℝ} (hκ : 0 ≤ κ) :
    let A := cfBlockMatrix A_ff A_fc A_cc
    let X : Matrix (F ⊕ C) (F ⊕ C) ℝ := ‖A.toEuclideanLin.toContinuousLinearMap‖ • 1
    X.PosSemidef ∧
    ((∀ v : F ⊕ C → ℝ,
        ((1 - idealProlongationFC A_ff A_fc * coarseRestriction F C ℝ) *ᵥ v) ⬝ᵥ
          (X *ᵥ ((1 - idealProlongationFC A_ff A_fc * coarseRestriction F C ℝ) *ᵥ v)) ≤
          κ * (v ⬝ᵥ (A *ᵥ v))) ↔
      ∀ δ : F → ℝ, ‖A.toEuclideanLin.toContinuousLinearMap‖ * (δ ⬝ᵥ δ) ≤
        κ * (δ ⬝ᵥ (A_ff *ᵥ δ))) ∧
    (∀ W : Matrix F C ℝ,
      (∀ v : F ⊕ C → ℝ,
        ((1 - prolongation W * coarseRestriction F C ℝ) *ᵥ v) ⬝ᵥ
          (X *ᵥ ((1 - prolongation W * coarseRestriction F C ℝ) *ᵥ v)) ≤
          κ * (v ⬝ᵥ (A *ᵥ v))) →
      ∀ v : F ⊕ C → ℝ,
        ((1 - idealProlongationFC A_ff A_fc * coarseRestriction F C ℝ) *ᵥ v) ⬝ᵥ
          (X *ᵥ ((1 - idealProlongationFC A_ff A_fc * coarseRestriction F C ℝ) *ᵥ v)) ≤
          κ * (v ⬝ᵥ (A *ᵥ v))) :=
  falgoutVassilevski_twoGrid_ideal_optimal_scalar hA (norm_nonneg _) hκ

end FalgoutVassilevskiOpNorm

/-! ### 3. Two-Grid Error Operator Optimality (`\eqref{popt}`, Brannick et al. / Xu–Zikatanov) -/

section TwoGridErrorOperator

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Symmetrized relaxation matrix `M * (M + Mᵀ - A)⁻¹ * Mᵀ` associated with a (possibly
nonsymmetric) convergent smoother `M` and SPD matrix `A` (reducing to `M * (2 • M - A)⁻¹ * M` when
`M` is symmetric, or when `M = diagonal A.diag` for Jacobi). -/
noncomputable def symmRelaxationMat (A M : Matrix I I ℝ) : Matrix I I ℝ :=
  M * (M + Mᵀ - A)⁻¹ * Mᵀ

theorem symmRelaxationMat_def (A M : Matrix I I ℝ) :
    symmRelaxationMat A M = M * (M + Mᵀ - A)⁻¹ * Mᵀ := rfl

/-- For Jacobi relaxation `M = diagonal A.diag`, `symmRelaxationMat A M` simplifies to
`M * (2 • M - A)⁻¹ * M`. -/
theorem symmRelaxationMat_diagonal_eq (A : Matrix I I ℝ) :
    let M := Matrix.diagonal A.diag
    symmRelaxationMat A M = M * (2 • M - A)⁻¹ * M := by
  intro M
  rw [symmRelaxationMat_def, Matrix.diagonal_transpose, two_smul]

/-- Coarse-grid error propagation operator `E_c(P) = 1 - P (Pᵀ A P)⁻¹ Pᵀ A`. -/
noncomputable def twoGridCoarseError {C : Type*} [Fintype C] [DecidableEq C]
    (A : Matrix I I ℝ) (P : Matrix I C ℝ) : Matrix I I ℝ :=
  Matrix.amgErrorPropagation Pᵀ A P

theorem twoGridCoarseError_def {C : Type*} [Fintype C] [DecidableEq C]
    (A : Matrix I I ℝ) (P : Matrix I C ℝ) :
    twoGridCoarseError A P = 1 - P * (Pᵀ * A * P)⁻¹ * Pᵀ * A := by
  rw [twoGridCoarseError, Matrix.amgErrorPropagation_def, Matrix.amgCoarseCorrection_def,
    Matrix.amgCoarseMatrix_def]

/-- **Optimal two-grid error-operator bound (`\eqref{popt}`)**: when
`span P = range(v_0, ..., v_{n_c - 1})` for the lowest `n_c` generalized eigenmodes of
`A x = λ M_tilde x`, `twoGridCoarseError A P = 1 - P (Pᵀ A P)⁻¹ Pᵀ A` satisfies the sharp two-grid
energy bound `‖twoGridCoarseError A P *ᵥ x‖_{M_tilde}^2 ≤ (1 / μ_{n_c}) * ‖x‖_A^2`. -/
theorem twoGridErrorOp_optimal_le {C : Type*} [Fintype C] [DecidableEq C]
    {M_tilde A : Matrix I I ℝ} (hM : M_tilde.PosDef) (hA : A.PosDef)
    (hlt : Fintype.card C < Fintype.card I) (P : Matrix I C ℝ)
    (hrange : LinearMap.range P.mulVecLin =
      Submodule.span ℝ {v : I → ℝ | ∃ k : Fin (Fintype.card I),
        (k : ℕ) < Fintype.card C ∧ v = genEigenvector hM hA k}) :
    Function.Injective P.mulVec ∧
      ∀ x : I → ℝ,
        (twoGridCoarseError A P *ᵥ x) ⬝ᵥ (M_tilde *ᵥ (twoGridCoarseError A P *ᵥ x)) ≤
          (genEigenvalue hM hA ⟨Fintype.card C, hlt⟩)⁻¹ * (x ⬝ᵥ (A *ᵥ x)) :=
  twoGrid_approx_le_of_range_eq hM hA hlt P hrange

/-- **Minimax optimality converse (`\eqref{popt}`)**: for any `P : Matrix I C ℝ` with
`Fintype.card C < Fintype.card I`, there exists `e ≠ 0` whose best `M_tilde`-norm approximation
error from `range P` (and `twoGridCoarseError A P *ᵥ e` when `P.mulVec` is injective) is at least
`(1 / μ_{n_c}) * (e ⬝ᵥ (A *ᵥ e))`. -/
theorem exists_twoGridErrorOp_ge {C : Type*} [Fintype C] [DecidableEq C]
    {M_tilde A : Matrix I I ℝ} (hM : M_tilde.PosDef) (hA : A.PosDef)
    (hlt : Fintype.card C < Fintype.card I) (P : Matrix I C ℝ) :
    (∃ e : I → ℝ, e ≠ 0 ∧ ∀ u : C → ℝ,
      (genEigenvalue hM hA ⟨Fintype.card C, hlt⟩)⁻¹ * (e ⬝ᵥ (A *ᵥ e)) ≤
        (e - P *ᵥ u) ⬝ᵥ (M_tilde *ᵥ (e - P *ᵥ u))) ∧
    (Function.Injective P.mulVec →
      ∃ e : I → ℝ, e ≠ 0 ∧
        (genEigenvalue hM hA ⟨Fintype.card C, hlt⟩)⁻¹ * (e ⬝ᵥ (A *ᵥ e)) ≤
          (twoGridCoarseError A P *ᵥ e) ⬝ᵥ (M_tilde *ᵥ (twoGridCoarseError A P *ᵥ e))) :=
  exists_twoGrid_approx_ge hM hA hlt P

end TwoGridErrorOperator

/-! ### 4. Unconstrained Columnwise and Trace `IsLeast` Equivalences -/

section UnconstrainedColumnMinimization

variable {F C : Type*} [Fintype F] [Fintype C] [DecidableEq F] [DecidableEq C]

private lemma sum_subtype_eq_sum_univ {α : Type*} [Fintype α] {p : α → Prop}
    [DecidablePred p] (f : α → ℝ) (hf : ∀ a : α, ¬ p a → f a = 0) :
    (∑ a : {a : α // p a}, f a.1) = ∑ a : α, f a := by
  have h := Fintype.sum_subtype_add_sum_subtype p f
  have hzero : (∑ a : {a : α // ¬ p a}, f a.1) = 0 :=
    Finset.sum_eq_zero fun a _ ↦ hf a.1 a.2
  linarith

private lemma quad_pythagorean {α : Type*} [Fintype α] {K : Matrix α α ℝ} (hK : K.PosDef)
    (f wStar w : α → ℝ) (hwStar : K *ᵥ wStar = f) :
    w ⬝ᵥ (K *ᵥ w) - 2 * (f ⬝ᵥ w) =
      (wStar ⬝ᵥ (K *ᵥ wStar) - 2 * (f ⬝ᵥ wStar)) +
        (w - wStar) ⬝ᵥ (K *ᵥ (w - wStar)) := by
  have hK_symm : Kᵀ = K := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hK.isHermitian.eq
  have hsym : wStar ⬝ᵥ (K *ᵥ (w - wStar)) = (w - wStar) ⬝ᵥ (K *ᵥ wStar) := by
    rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, hK_symm, dotProduct_comm]
  have hw_eq : w = wStar + (w - wStar) := (add_sub_cancel wStar w).symm
  conv_lhs => rw [hw_eq]
  rw [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_add,
    hsym, hwStar, dotProduct_comm f wStar, dotProduct_comm f (w - wStar)]
  ring

/-- **Columnwise energy quadratic identity (`\eqref{mincol}`)**: for any column `c : C` and vector
`w_c : {i : F // (i, c) ∈ pat} → ℝ`, expanding `W` by `0` off `pat` gives
`p_cᵀ A p_c = w_cᵀ A(I_c, I_c) w_c + 2 * A_fc(I_c, c)ᵀ w_c + A_cc c c`. -/
theorem colEnergy_eq (A_ff : Matrix F F ℝ) (A_fc : Matrix F C ℝ) (A_cc : Matrix C C ℝ)
    (pat : Finset (F × C)) (c : C) (w_c : {i : F // (i, c) ∈ pat} → ℝ) :
    let p_c : F ⊕ C → ℝ := Sum.elim
      (fun i ↦ if h : (i, c) ∈ pat then w_c ⟨i, h⟩ else 0)
      (Pi.single c 1)
    p_c ⬝ᵥ (Matrix.fromBlocks A_ff A_fc A_fcᵀ A_cc *ᵥ p_c) =
      w_c ⬝ᵥ (localEnergyBlock A_ff pat c *ᵥ w_c) -
        2 * ((-fun i : {i : F // (i, c) ∈ pat} ↦ A_fc i.1 c) ⬝ᵥ w_c) + A_cc c c := by
  intro p_c
  let u : F → ℝ := fun i ↦ if h : (i, c) ∈ pat then w_c ⟨i, h⟩ else 0
  have hu_mem : ∀ i : {i : F // (i, c) ∈ pat}, u i.1 = w_c i := fun i ↦ by simp [u, i.2]
  have hu_off : ∀ i : F, (i, c) ∉ pat → u i = 0 := fun i hi ↦ by simp [u, hi]
  have h1 : u ⬝ᵥ (A_ff *ᵥ u) = w_c ⬝ᵥ (localEnergyBlock A_ff pat c *ᵥ w_c) := by
    symm
    simp only [dotProduct, Matrix.mulVec, localEnergyBlock_apply]
    calc
      ∑ i : {i : F // (i, c) ∈ pat},
          w_c i * ∑ j : {j : F // (j, c) ∈ pat}, A_ff i.1 j.1 * w_c j
          = ∑ i : {i : F // (i, c) ∈ pat}, u i.1 *
              ∑ j : {j : F // (j, c) ∈ pat}, A_ff i.1 j.1 * u j.1 :=
            Finset.sum_congr rfl fun i _ ↦ by
              rw [hu_mem i]
              congr 1
              exact Finset.sum_congr rfl fun j _ ↦ by rw [hu_mem j]
      _ = ∑ i : {i : F // (i, c) ∈ pat}, u i.1 * ∑ j : F, A_ff i.1 j * u j :=
            Finset.sum_congr rfl fun i _ ↦ by
              congr 1
              exact sum_subtype_eq_sum_univ (fun j ↦ A_ff i.1 j * u j) fun j hj ↦ by
                rw [hu_off j hj, mul_zero]
      _ = ∑ i : F, u i * ∑ j : F, A_ff i j * u j :=
            sum_subtype_eq_sum_univ (fun i ↦ u i * ∑ j : F, A_ff i j * u j) fun i hi ↦ by
              rw [hu_off i hi, zero_mul]
  have h2 : u ⬝ᵥ (A_fc *ᵥ Pi.single c (1 : ℝ)) =
      -((-fun i : {i : F // (i, c) ∈ pat} ↦ A_fc i.1 c) ⬝ᵥ w_c) := by
    have hl : u ⬝ᵥ (A_fc *ᵥ Pi.single c (1 : ℝ)) = ∑ i : F, u i * A_fc i c := by
      simp only [dotProduct, Matrix.mulVec_single, MulOpposite.op_one, one_smul,
        Matrix.col_apply]
    rw [hl]
    simp only [dotProduct, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, neg_neg]
    symm
    calc
      ∑ i : {i : F // (i, c) ∈ pat}, A_fc i.1 c * w_c i
          = ∑ i : {i : F // (i, c) ∈ pat}, u i.1 * A_fc i.1 c :=
            Finset.sum_congr rfl fun i _ ↦ by rw [hu_mem i, mul_comm]
      _ = ∑ i : F, u i * A_fc i c :=
            sum_subtype_eq_sum_univ (fun i ↦ u i * A_fc i c) fun i hi ↦ by
              rw [hu_off i hi, zero_mul]
  have h3 : Pi.single c (1 : ℝ) ⬝ᵥ (A_fcᵀ *ᵥ u) =
      -((-fun i : {i : F // (i, c) ∈ pat} ↦ A_fc i.1 c) ⬝ᵥ w_c) := by
    have hcomm : Pi.single c (1 : ℝ) ⬝ᵥ (A_fcᵀ *ᵥ u) =
        u ⬝ᵥ (A_fc *ᵥ Pi.single c (1 : ℝ)) := by
      rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose,
        dotProduct_comm]
    rw [hcomm, h2]
  have h4 : Pi.single c (1 : ℝ) ⬝ᵥ (A_cc *ᵥ Pi.single c (1 : ℝ)) = A_cc c c := by
    simp
  have hblock : p_c ⬝ᵥ (Matrix.fromBlocks A_ff A_fc A_fcᵀ A_cc *ᵥ p_c) =
      (u ⬝ᵥ (A_ff *ᵥ u) + u ⬝ᵥ (A_fc *ᵥ Pi.single c (1 : ℝ))) +
      (Pi.single c (1 : ℝ) ⬝ᵥ (A_fcᵀ *ᵥ u) +
        Pi.single c (1 : ℝ) ⬝ᵥ (A_cc *ᵥ Pi.single c (1 : ℝ))) := by
    simp only [p_c, u, Matrix.fromBlocks_mulVec, Matrix.dotProduct_block, Sum.elim_comp_inl,
      Sum.elim_comp_inr, dotProduct_add]
  rw [hblock, h1, h2, h3, h4]
  ring

/-- **Columnwise energy `IsLeast` equivalence (`\eqref{mincol}` ↔ `\eqref{minblk}`)**: when
`A_ff.PosDef`, `w_c` minimizes the column energy `p_cᵀ A p_c` over all vectors supported in
`colSupport pat c` if and only if `localEnergyBlock A_ff pat c *ᵥ w_c = -A_fc(I_c, c)`. -/
theorem isLeast_colEnergy_iff {A_ff : Matrix F F ℝ} (hff : A_ff.PosDef)
    (A_fc : Matrix F C ℝ) (A_cc : Matrix C C ℝ) (pat : Finset (F × C)) (c : C)
    (w_c : {i : F // (i, c) ∈ pat} → ℝ) :
    let colEnergy : ({i : F // (i, c) ∈ pat} → ℝ) → ℝ := fun w' ↦
      let p' : F ⊕ C → ℝ := Sum.elim (fun i ↦ if h : (i, c) ∈ pat then w' ⟨i, h⟩ else 0)
        (Pi.single c 1)
      p' ⬝ᵥ (Matrix.fromBlocks A_ff A_fc A_fcᵀ A_cc *ᵥ p')
    IsLeast (Set.range colEnergy) (colEnergy w_c) ↔
      localEnergyBlock A_ff pat c *ᵥ w_c = -fun i : {i : F // (i, c) ∈ pat} ↦ A_fc i.1 c := by
  intro colEnergy
  let K_c := localEnergyBlock A_ff pat c
  let f_c : {i : F // (i, c) ∈ pat} → ℝ := -fun i : {i : F // (i, c) ∈ pat} ↦ A_fc i.1 c
  have hKc : K_c.PosDef := hff.submatrix Subtype.val_injective
  constructor
  · rintro ⟨_, hmin⟩
    obtain ⟨wStar, hwStar⟩ : ∃ wStar, K_c *ᵥ wStar = f_c :=
      ⟨K_c⁻¹ *ᵥ f_c, by rw [Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hKc.isUnit),
        Matrix.one_mulVec]⟩
    have hle := hmin ⟨wStar, rfl⟩
    dsimp only [colEnergy] at hle
    rw [colEnergy_eq A_ff A_fc A_cc pat c w_c, colEnergy_eq A_ff A_fc A_cc pat c wStar,
      quad_pythagorean hKc f_c wStar w_c hwStar] at hle
    have hnonneg : 0 ≤ (w_c - wStar) ⬝ᵥ (K_c *ᵥ (w_c - wStar)) := by
      simpa using hKc.posSemidef.dotProduct_mulVec_nonneg (w_c - wStar)
    have hzero : (w_c - wStar) ⬝ᵥ (K_c *ᵥ (w_c - wStar)) = 0 := by linarith
    have hw_eq : w_c = wStar := by
      by_contra hne
      have hpos : 0 < (w_c - wStar) ⬝ᵥ (K_c *ᵥ (w_c - wStar)) := by
        simpa using hKc.dotProduct_mulVec_pos (sub_ne_zero.mpr hne)
      exact hpos.ne' hzero
    exact hw_eq ▸ hwStar
  · intro hsol
    refine ⟨⟨w_c, rfl⟩, ?_⟩
    rintro _ ⟨w', rfl⟩
    dsimp only [colEnergy]
    rw [colEnergy_eq A_ff A_fc A_cc pat c w_c, colEnergy_eq A_ff A_fc A_cc pat c w',
      quad_pythagorean hKc f_c w_c w' hsol]
    have hnonneg : 0 ≤ (w' - w_c) ⬝ᵥ (K_c *ᵥ (w' - w_c)) := by
      simpa using hKc.posSemidef.dotProduct_mulVec_nonneg (w' - w_c)
    linarith

/-- **Trace-to-column decomposition (`\eqref{trace}` = `\sum_{c \in C} p_c^T A p_c`)**: for any
`W ∈ Matrix.sparsitySubmodule ℝ (pat : Set (F × C))`,
`((prolongationMat W)ᵀ * A * prolongationMat W).trace = ∑ c : C, colEnergy c (fun i ↦ W i.1 c)`. -/
theorem energyTrace_decompose_cols (A_ff : Matrix F F ℝ) (A_fc : Matrix F C ℝ)
    (A_cc : Matrix C C ℝ) {pat : Finset (F × C)} {W : Matrix F C ℝ}
    (hW : W ∈ Matrix.sparsitySubmodule ℝ (pat : Set (F × C))) :
    ((prolongationMat W)ᵀ * Matrix.fromBlocks A_ff A_fc A_fcᵀ A_cc *
        prolongationMat W).trace =
      ∑ c : C,
        (let p_c : F ⊕ C → ℝ := Sum.elim
          (fun i ↦ if (i, c) ∈ pat then W i c else 0) (Pi.single c 1)
         p_c ⬝ᵥ (Matrix.fromBlocks A_ff A_fc A_fcᵀ A_cc *ᵥ p_c)) := by
  rw [energy_trace_eq A_ff A_fc A_cc hW]
  have hcol_eq : ∀ c : C,
      (let p_c : F ⊕ C → ℝ := Sum.elim
        (fun i ↦ if (i, c) ∈ pat then W i c else 0) (Pi.single c 1)
       p_c ⬝ᵥ (Matrix.fromBlocks A_ff A_fc A_fcᵀ A_cc *ᵥ p_c)) =
      (fun i : {i : F // (i, c) ∈ pat} ↦ W i.1 c) ⬝ᵥ
        (localEnergyBlock A_ff pat c *ᵥ fun i : {i : F // (i, c) ∈ pat} ↦ W i.1 c) -
        2 * ((-fun i : {i : F // (i, c) ∈ pat} ↦ A_fc i.1 c) ⬝ᵥ
          fun i : {i : F // (i, c) ∈ pat} ↦ W i.1 c) + A_cc c c := by
    intro c
    exact colEnergy_eq A_ff A_fc A_cc pat c (fun i : {i : F // (i, c) ∈ pat} ↦ W i.1 c)
  simp_rw [hcol_eq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have h1 : vecOfWeight pat W ⬝ᵥ (energyMatrix A_ff pat *ᵥ vecOfWeight pat W) =
      ∑ c : C, (fun i : {i : F // (i, c) ∈ pat} ↦ W i.1 c) ⬝ᵥ
        (localEnergyBlock A_ff pat c *ᵥ fun i : {i : F // (i, c) ∈ pat} ↦ W i.1 c) := by
    rw [dotProduct]
    have hterm : (∑ e : PatternIdx pat,
          vecOfWeight pat W e * (energyMatrix A_ff pat *ᵥ vecOfWeight pat W) e) =
        ∑ e : PatternIdx pat,
          W e.1.1 e.1.2 * (localEnergyBlock A_ff pat e.1.2 *ᵥ
            fun j : {j : F // (j, e.1.2) ∈ pat} ↦ W j.1 e.1.2) ⟨e.1.1, e.2⟩ :=
      Finset.sum_congr rfl fun e _ ↦ by
        rw [vecOfWeight_apply, energyMatrix_mulVec_apply]
    rw [hterm, Fintype.sum_equiv (colPartitionEquiv pat)
      (fun e : PatternIdx pat ↦ W e.1.1 e.1.2 *
        (localEnergyBlock A_ff pat e.1.2 *ᵥ
          fun j : {j : F // (j, e.1.2) ∈ pat} ↦ W j.1 e.1.2) ⟨e.1.1, e.2⟩)
      (fun p : Σ c : C, {i : F // (i, c) ∈ pat} ↦ W p.2.1 p.1 *
        (localEnergyBlock A_ff pat p.1 *ᵥ
          fun j : {j : F // (j, p.1) ∈ pat} ↦ W j.1 p.1) p.2)
      (fun _ ↦ rfl), Fintype.sum_sigma]
    rfl
  have h2 : energyRhs A_fc pat ⬝ᵥ vecOfWeight pat W =
      ∑ c : C, (-fun i : {i : F // (i, c) ∈ pat} ↦ A_fc i.1 c) ⬝ᵥ
        (fun i : {i : F // (i, c) ∈ pat} ↦ W i.1 c) := by
    rw [dotProduct, Fintype.sum_equiv (colPartitionEquiv pat)
      (fun e : PatternIdx pat ↦ energyRhs A_fc pat e * vecOfWeight pat W e)
      (fun p : Σ c : C, {i : F // (i, c) ∈ pat} ↦
        (-A_fc p.2.1 p.1) * W p.2.1 p.1)
      (fun _ ↦ rfl), Fintype.sum_sigma]
    rfl
  have h3 : A_cc.trace = ∑ c : C, A_cc c c := rfl
  rw [h1, h2, h3]

/-- **Unconstrained trace-to-block-diagonal equivalence
(`\eqref{trace}` ↔ `\eqref{minblk}` ↔ `\eqref{11blk}`)**:
when `A_ff.PosDef` and `W ∈ Matrix.sparsitySubmodule ℝ (pat : Set (F × C))`, the following are
equivalent:
1. `W` minimizes `((prolongationMat W')ᵀ * A * prolongationMat W').trace` over
   `W' ∈ Matrix.sparsitySubmodule ℝ (pat : Set (F × C))`;
2. every column `c : C` satisfies `localEnergyBlock A_ff pat c *ᵥ w_c = -A_fc(I_c, c)`;
3. `energyMatrix A_ff pat *ᵥ vecOfWeight pat W = energyRhs A_fc pat`. -/
theorem isLeast_unconstrained_energyTrace_iff {A_ff : Matrix F F ℝ} (hff : A_ff.PosDef)
    (A_fc : Matrix F C ℝ) (A_cc : Matrix C C ℝ) (pat : Finset (F × C))
    {W : Matrix F C ℝ} (hW : W ∈ Matrix.sparsitySubmodule ℝ (pat : Set (F × C))) :
    let A := Matrix.fromBlocks A_ff A_fc A_fcᵀ A_cc
    let energyTrace : Matrix F C ℝ → ℝ :=
      fun W' ↦ ((prolongationMat W')ᵀ * A * prolongationMat W').trace
    let patSet : Set (Matrix F C ℝ) := Matrix.sparsitySubmodule ℝ (pat : Set (F × C))
    List.TFAE [
      IsLeast (energyTrace '' patSet) (energyTrace W),
      ∀ c : C, localEnergyBlock A_ff pat c *ᵥ (fun i : {i : F // (i, c) ∈ pat} ↦ W i.1 c) =
        -fun i : {i : F // (i, c) ∈ pat} ↦ A_fc i.1 c,
      energyMatrix A_ff pat *ᵥ vecOfWeight pat W = energyRhs A_fc pat
    ] := by
  intro A energyTrace patSet
  have h23 : (∀ c : C, localEnergyBlock A_ff pat c *ᵥ
        (fun i : {i : F // (i, c) ∈ pat} ↦ W i.1 c) =
        -fun i : {i : F // (i, c) ∈ pat} ↦ A_fc i.1 c) ↔
      energyMatrix A_ff pat *ᵥ vecOfWeight pat W = energyRhs A_fc pat :=
    (energyMatrix_mulVec_eq_energyRhs_iff A_ff A_fc pat W).symm
  have h12 : IsLeast (energyTrace '' patSet) (energyTrace W) ↔
      ∀ c : C, localEnergyBlock A_ff pat c *ᵥ
        (fun i : {i : F // (i, c) ∈ pat} ↦ W i.1 c) =
        -fun i : {i : F // (i, c) ∈ pat} ↦ A_fc i.1 c := by
    let K := energyMatrix A_ff pat
    let f := energyRhs A_fc pat
    have hK : K.PosDef := posDef_energyMatrix hff pat
    rw [h23]
    constructor
    · rintro ⟨_, hmin⟩
      obtain ⟨wStar, hwStar⟩ : ∃ wStar, K *ᵥ wStar = f :=
        ⟨K⁻¹ *ᵥ f, by rw [Matrix.mulVec_mulVec,
          Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hK.isUnit),
          Matrix.one_mulVec]⟩
      let WStar := weightOfVec pat wStar
      have hWStar_mem : WStar ∈ patSet := weightOfVec_mem_sparsitySubmodule pat wStar
      have hWStar_vec : vecOfWeight pat WStar = wStar := vecOfWeight_weightOfVec pat wStar
      have hle := hmin ⟨WStar, hWStar_mem, rfl⟩
      dsimp only [energyTrace, A] at hle
      rw [energy_trace_eq A_ff A_fc A_cc hW, energy_trace_eq A_ff A_fc A_cc hWStar_mem,
        hWStar_vec, quad_pythagorean hK f wStar (vecOfWeight pat W) hwStar] at hle
      have hnonneg : 0 ≤ (vecOfWeight pat W - wStar) ⬝ᵥ
          (K *ᵥ (vecOfWeight pat W - wStar)) := by
        simpa using hK.posSemidef.dotProduct_mulVec_nonneg (vecOfWeight pat W - wStar)
      have hzero : (vecOfWeight pat W - wStar) ⬝ᵥ
          (K *ᵥ (vecOfWeight pat W - wStar)) = 0 := by linarith
      have hw_eq : vecOfWeight pat W = wStar := by
        by_contra hne
        have hpos : 0 < (vecOfWeight pat W - wStar) ⬝ᵥ
            (K *ᵥ (vecOfWeight pat W - wStar)) := by
          simpa using hK.dotProduct_mulVec_pos (sub_ne_zero.mpr hne)
        exact hpos.ne' hzero
      exact hw_eq ▸ hwStar
    · intro hsol
      refine ⟨⟨W, hW, rfl⟩, ?_⟩
      rintro _ ⟨W', hW', rfl⟩
      dsimp only [energyTrace, A]
      rw [energy_trace_eq A_ff A_fc A_cc hW, energy_trace_eq A_ff A_fc A_cc hW',
        quad_pythagorean hK f (vecOfWeight pat W) (vecOfWeight pat W') hsol]
      have hnonneg : 0 ≤ (vecOfWeight pat W' - vecOfWeight pat W) ⬝ᵥ
          (K *ᵥ (vecOfWeight pat W' - vecOfWeight pat W)) := by
        simpa using hK.posSemidef.dotProduct_mulVec_nonneg (vecOfWeight pat W' - vecOfWeight pat W)
      linarith
  tfae_have 1 ↔ 2 := h12
  tfae_have 2 ↔ 3 := h23
  tfae_finish

end UnconstrainedColumnMinimization

/-! ### 5. Non-Vacuity Witness -/

section Witness

/-- Concrete non-vacuity witness on `Fin 4` with coarse subset `C_set = {0, 3}` exercising
`cfOrderingEquiv`, `cfBlockMatrixOfSubset`, `falgoutVassilevski_twoGrid_ideal_optimal_opNorm`,
`symmRelaxationMat`, and unconstrained trace/column `IsLeast` optimality. -/
theorem twoGridConvergence_fin_two_witness :
    let C_set : Finset (Fin 4) := {0, 3}
    let A : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of
      ![![2, -1, 0, 0], ![-1, 2, -1, 0], ![0, -1, 2, -1], ![0, 0, -1, 2]]
    let A_cf := cfBlockMatrixOfSubset A C_set
    let A_ff := A_cf.toBlocks₁₁
    let A_fc := A_cf.toBlocks₁₂
    let WStar : Matrix {v : Fin 4 // v ∉ C_set} {v : Fin 4 // v ∈ C_set} ℝ :=
      idealWeight A_ff A_fc
    let pat : Finset ({v : Fin 4 // v ∉ C_set} × {v : Fin 4 // v ∈ C_set}) := Finset.univ
    A.PosDef ∧ A_cf.PosDef ∧
      A.submatrix (cfOrderingEquiv C_set) (cfOrderingEquiv C_set) = A_cf ∧
      (‖A_cf.toEuclideanLin.toContinuousLinearMap‖ •
        (1 : Matrix ({v : Fin 4 // v ∉ C_set} ⊕ {v : Fin 4 // v ∈ C_set})
          ({v : Fin 4 // v ∉ C_set} ⊕ {v : Fin 4 // v ∈ C_set}) ℝ)).PosSemidef ∧
      symmRelaxationMat A (Matrix.diagonal A.diag) =
        Matrix.diagonal A.diag * (2 • Matrix.diagonal A.diag - A)⁻¹ * Matrix.diagonal A.diag ∧
      (∀ c : {v : Fin 4 // v ∈ C_set},
        localEnergyBlock A_ff pat c *ᵥ
          (fun i : {i : {v : Fin 4 // v ∉ C_set} // (i, c) ∈ pat} ↦ WStar i.1 c) =
          -fun i : {i : {v : Fin 4 // v ∉ C_set} // (i, c) ∈ pat} ↦ A_fc i.1 c) ∧
      IsLeast
        ((fun W' ↦ ((prolongationMat W')ᵀ * A_cf * prolongationMat W').trace) ''
          (Matrix.sparsitySubmodule ℝ
            (pat : Set ({v : Fin 4 // v ∉ C_set} × {v : Fin 4 // v ∈ C_set})) : Set _))
        (((prolongationMat WStar)ᵀ * A_cf * prolongationMat WStar).trace) := by
  intro C_set A A_cf A_ff A_fc WStar pat
  let A_cc := A_cf.toBlocks₂₂
  have hSymm : A.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  have hA : A.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hSymm fun x hx ↦ ?_
    have hq : star x ⬝ᵥ (A *ᵥ x) =
        (x 0) ^ 2 + (x 0 - x 1) ^ 2 + (x 1 - x 2) ^ 2 + (x 2 - x 3) ^ 2 + (x 3) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_four, star_trivial, A, Matrix.of_apply]
      norm_num; ring
    rw [hq]
    refine lt_of_le_of_ne (by positivity) fun h0 ↦ hx ?_
    have h0' : x 0 = 0 := by nlinarith [sq_nonneg (x 0)]
    have h1' : x 1 = 0 := by nlinarith [sq_nonneg (x 0 - x 1)]
    have h2' : x 2 = 0 := by nlinarith [sq_nonneg (x 1 - x 2)]
    have h3' : x 3 = 0 := by nlinarith [sq_nonneg (x 2 - x 3)]
    exact funext fun i ↦ by fin_cases i <;> assumption
  have hAcf : A_cf.PosDef := (posDef_cfBlockMatrixOfSubset_iff hSymm C_set).mpr hA
  have hAff : A_ff.PosDef := posDef_ff_of_cfBlockMatrix hAcf
  have hopNorm : (‖A_cf.toEuclideanLin.toContinuousLinearMap‖ •
      (1 : Matrix ({v : Fin 4 // v ∉ C_set} ⊕ {v : Fin 4 // v ∈ C_set})
        ({v : Fin 4 // v ∉ C_set} ⊕ {v : Fin 4 // v ∈ C_set}) ℝ)).PosSemidef :=
    (falgoutVassilevski_twoGrid_ideal_optimal_opNorm hAcf zero_le_one).1
  have hcol : ∀ c : {v : Fin 4 // v ∈ C_set},
      localEnergyBlock A_ff pat c *ᵥ
        (fun i : {i : {v : Fin 4 // v ∉ C_set} // (i, c) ∈ pat} ↦ WStar i.1 c) =
        -fun i : {i : {v : Fin 4 // v ∉ C_set} // (i, c) ∈ pat} ↦ A_fc i.1 c := by
    intro c
    ext ⟨i, _⟩
    have hmul : A_ff * WStar = -A_fc := by
      dsimp only [WStar]
      rw [idealWeight_def, Matrix.mul_neg, ← Matrix.mul_assoc,
        Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hAff.isUnit), Matrix.one_mul]
    have hij := congrFun (congrFun hmul i) c
    simp only [Matrix.mul_apply, Matrix.neg_apply] at hij
    simp only [Matrix.mulVec, dotProduct, localEnergyBlock_apply, Pi.neg_apply]
    rw [← hij]
    exact (Fintype.sum_equiv (Equiv.subtypeUnivEquiv fun x ↦ Finset.mem_univ (x, c))
      (fun x ↦ A_ff i x.1 * WStar x.1 c) (fun x ↦ A_ff i x * WStar x c)
      (fun _ ↦ rfl))
  have hW_mem : WStar ∈ Matrix.sparsitySubmodule ℝ
      (pat : Set ({v : Fin 4 // v ∉ C_set} × {v : Fin 4 // v ∈ C_set})) := by
    intro i c hc; exact False.elim (hc (Finset.mem_coe.mpr (Finset.mem_univ _)))
  have htfae := isLeast_unconstrained_energyTrace_iff hAff A_fc A_cc pat hW_mem
  have hleast : IsLeast
      ((fun W' ↦ ((prolongationMat W')ᵀ * A_cf * prolongationMat W').trace) ''
        (Matrix.sparsitySubmodule ℝ
          (pat : Set ({v : Fin 4 // v ∉ C_set} × {v : Fin 4 // v ∈ C_set})) : Set _))
      (((prolongationMat WStar)ᵀ * A_cf * prolongationMat WStar).trace) := by
    have hcf_eq : A_cf = Matrix.fromBlocks A_ff A_fc A_fcᵀ A_cc := rfl
    rw [hcf_eq]
    exact (htfae.out 1 2).mpr hcol
  exact ⟨hA, hAcf, submatrix_cfOrderingEquiv_eq_cfBlockMatrix hSymm C_set, hopNorm,
    symmRelaxationMat_diagonal_eq A, hcol, hleast⟩

end Witness

end Papers.arxiv_2208_02995
