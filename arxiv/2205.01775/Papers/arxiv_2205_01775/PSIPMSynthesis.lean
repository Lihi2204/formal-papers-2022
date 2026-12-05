module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefano Cipolla, Jacek Gondzio, "Proximal
   stabilized Interior Point Methods for quadratic programming and low-frequency-updates
   preconditioning techniques", arXiv:2205.01775v1, https://arxiv.org/abs/2205.01775. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_01775.FurtherSchur
public import Papers.arxiv_2205_01775.NaturalResiduals
public import Papers.arxiv_2205_01775.PrimalDualIPM
public import Papers.arxiv_2205_01775.PrimalDualIPMConvergence
public import Papers.arxiv_2205_01775.SlackPreconditioning

import TauCeti.Analysis.Matrix.Spectrum

/-!
# PS-IPM End-to-End Synthesis, Slack Formulation Equivalence, and Schur Bridges

Cross-section synthesis connecting all algorithmic and spectral components of Cipolla and Gondzio
(`arXiv:2205.01775v1`) under standard Lean axioms:

1. **General $2 \times 2$ block Schur reduction** (`fromBlocks_mulVec_iff_schur_solve`,
   `isUnit_fromBlocks_iff_isUnit_schur`), formalizing `\eqref{eq:block_solution}`.
2. **Slack QP variable-replication embedding and KKT equivalence** (`nonnegQPMatrixH`,
   `nonnegQPVecG`, `nonnegQPMatrixA`, `nonnegQPVecB`, `slackQPMatrixH`, `slackQPVecG`,
   `slackQPMatrixA`, `slackQPVecB`, `posSemidef_slackQPMatrixH_iff`,
   `qpObjective_slackQP_eq_nonnegQP`, `slackQP_kkt_iff_nonnegQP_kkt`,
   `nonempty_zeroSet_slackQP_iff`), formalizing `\eqref{eq:QP_problem_slack}`.
3. **Explicit 4-block slack natural residuals** (`slackNaturalResidual`,
   `slackRegNaturalResidual`, `naturalResidual_slackQP_eq`, `regNaturalResidual_slackQP_eq`),
   connecting the explicit block formulas (`Reg_Aug_IPM.tex`, lines 1036–1053) to
   `naturalResidual` and `regNaturalResidual`.
4. **Further Schur complement bridges** (`separationSchurMatrix_zero_schur_eq_furtherSchurL1`,
   `stdNewtonMatrix_zero_schur_eq_furtherSchurL2`, `separationSchurMatrix_zero_mulVec_iff`,
   `stdNewtonMatrix_zero_mulVec_iff`), linking $S(\Theta)$ and $\mathcal{N}_C(\Theta)$ at $H = 0$
   to $L_1(\Theta)$ and $L_2(\Theta)$ in `\eqref{eq:Schur_further}`.
5. **Matrix-level eigenvalue clustering limit and complex-spectrum reality** (`schurDiagMatrix`,
   `schurDiagMatrix_eq_inv`, `minEigenvalue_diagonal_eq_inf'`, `maxEigenvalue_diagonal_eq_sup'`,
   `tendsto_schurDiagMatrix_minMaxEigenvalue`,
   `tendsto_schurDiagMatrix_minMaxEigenvalue_of_scaling`,
   `precondSchurMatrix_complex_eigenvalue_im_eq_zero`), formalizing `\eqref{eq:cluster_limit}` and
   confirming that all complex eigenvalues of $S(\Theta)^{-1} S(\widehat{\Theta})$ are real.
6. **Algorithm 2 to Algorithm 3 inner-to-outer stopping bridge**
   (`norm_regNaturalResidual_le_of_ipm_iter`, `tendsto_regNaturalResidual_zero_of_ipm`,
   `exists_inner_ipm_iter_satisfying_stopping_condition`,
   `exists_regIPM_iter_satisfying_stopping_condition`,
   `exists_regIPM_trajectory_satisfying_stopping_condition`), proving unconditional inner IPM
   trajectory existence and finite termination at `\eqref{eq:stopping_condition}` whenever the
   outer iterate is not yet optimal.
7. **End-to-end rank-deficient convex QP witness** (`rankDeficient_psIPM_joint_witness`),
   jointly instantiating the primal-dual saddle zero set, regularized IPM Newton solvability,
   central-path neighborhood, inner-trajectory stopping guarantee, slack Schur invertibility,
   preconditioned eigenvalue multiplicity, and strict spectral damping on a rank-deficient QP.

## Source correspondence

- `Reg_Aug_IPM.tex`, Section 3.1 (`\label{alg:PS-MF-IPM}`, `\eqref{eq:stopping_condition}`,
  lines 658–701): `norm_regNaturalResidual_le_of_ipm_iter`,
  `tendsto_regNaturalResidual_zero_of_ipm`,
  `exists_inner_ipm_iter_satisfying_stopping_condition`,
  `exists_regIPM_iter_satisfying_stopping_condition`,
  `exists_regIPM_trajectory_satisfying_stopping_condition`.
- `Reg_Aug_IPM.tex`, Section 5 (`\eqref{eq:QP_problem_slack}`, lines 949–1053):
  `slackQPMatrixH`, `slackQPVecG`, `slackQPMatrixA`, `slackQPVecB`,
  `slackQP_kkt_iff_nonnegQP_kkt`, `slackNaturalResidual`, `slackRegNaturalResidual`,
  `naturalResidual_slackQP_eq`, `regNaturalResidual_slackQP_eq`.
- `Reg_Aug_IPM.tex`, Section 5.1 (`\eqref{eq:block_solution}`, `\eqref{eq:cluster_limit}`,
  `\label{lem:clustering_eig}`, lines 1104–1279): `fromBlocks_mulVec_iff_schur_solve`,
  `tendsto_schurDiagMatrix_minMaxEigenvalue`,
  `tendsto_schurDiagMatrix_minMaxEigenvalue_of_scaling`,
  `precondSchurMatrix_complex_eigenvalue_im_eq_zero`.
- `Reg_Aug_IPM.tex`, Section 5.1.1 (`\eqref{eq:Schur_further}`, lines 1283–1292):
  `separationSchurMatrix_zero_schur_eq_furtherSchurL1`,
  `stdNewtonMatrix_zero_schur_eq_furtherSchurL2`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2205_01775

open Filter Matrix Set Topology
open scoped InnerProductSpace Matrix.Norms.L2Operator

/-! ### 1. General $2 \times 2$ Block Schur Complement Reduction -/

section BlockSchurSolve

/-- General $2 \times 2$ block linear system reduction via the Schur complement
$G_{22} - G_{21} G_{11}^{-1} G_{12}$ when $G_{11}$ is invertible. -/
theorem fromBlocks_mulVec_iff_schur_solve {n₁ n₂ : Type*}
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂]
    {G₁₁ : Matrix n₁ n₁ ℝ} (hG₁₁ : IsUnit G₁₁)
    (G₁₂ : Matrix n₁ n₂ ℝ) (G₂₁ : Matrix n₂ n₁ ℝ) (G₂₂ : Matrix n₂ n₂ ℝ)
    (x bₓ : n₁ → ℝ) (y bᵧ : n₂ → ℝ) :
    Matrix.fromBlocks G₁₁ G₁₂ G₂₁ G₂₂ *ᵥ Sum.elim x y = Sum.elim bₓ bᵧ ↔
      (G₂₂ - G₂₁ * G₁₁⁻¹ * G₁₂) *ᵥ y = bᵧ - G₂₁ *ᵥ (G₁₁⁻¹ *ᵥ bₓ) ∧
        x = G₁₁⁻¹ *ᵥ (bₓ - G₁₂ *ᵥ y) := by
  have hdet : IsUnit G₁₁.det := (Matrix.isUnit_iff_isUnit_det G₁₁).mp hG₁₁
  rw [Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr]
  have helim : ∀ u₁ v₁ : n₁ → ℝ, ∀ u₂ v₂ : n₂ → ℝ,
      Sum.elim u₁ u₂ = Sum.elim v₁ v₂ ↔ u₁ = v₁ ∧ u₂ = v₂ := fun u₁ v₁ u₂ v₂ ↦
    ⟨fun h ↦ ⟨funext fun i ↦ congr_fun h (Sum.inl i), funext fun j ↦ congr_fun h (Sum.inr j)⟩,
     by rintro ⟨rfl, rfl⟩; rfl⟩
  rw [helim]
  have hx_iff : G₁₁ *ᵥ x + G₁₂ *ᵥ y = bₓ ↔ x = G₁₁⁻¹ *ᵥ (bₓ - G₁₂ *ᵥ y) := by
    rw [← eq_sub_iff_add_eq]
    exact ⟨fun h ↦ by rw [← h, mulVec_mulVec, nonsing_inv_mul _ hdet, one_mulVec],
      fun h ↦ by rw [h, mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]⟩
  rw [hx_iff, and_comm]
  refine and_congr_left fun hx ↦ ?_
  have hterm : G₂₁ *ᵥ (G₁₁⁻¹ *ᵥ (bₓ - G₁₂ *ᵥ y)) =
      G₂₁ *ᵥ (G₁₁⁻¹ *ᵥ bₓ) - (G₂₁ * G₁₁⁻¹ * G₁₂) *ᵥ y := by
    rw [mulVec_sub, mulVec_sub, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec]
  rw [hx, hterm, sub_mulVec]
  constructor <;> intro h <;> ext j <;> have hj := congr_fun h j <;>
    simp only [Pi.add_apply, Pi.sub_apply] at hj ⊢ <;> linarith

/-- Invertibility of a $2 \times 2$ block matrix with invertible $(1, 1)$ block is equivalent to
invertibility of its Schur complement $G_{22} - G_{21} G_{11}^{-1} G_{12}$. -/
theorem isUnit_fromBlocks_iff_isUnit_schur {n₁ n₂ : Type*}
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    {G₁₁ : Matrix n₁ n₁ ℝ} (hG₁₁ : IsUnit G₁₁)
    (G₁₂ : Matrix n₁ n₂ ℝ) (G₂₁ : Matrix n₂ n₁ ℝ) (G₂₂ : Matrix n₂ n₂ ℝ) :
    IsUnit (Matrix.fromBlocks G₁₁ G₁₂ G₂₁ G₂₂) ↔ IsUnit (G₂₂ - G₂₁ * G₁₁⁻¹ * G₁₂) := by
  let _ := hG₁₁.invertible
  rw [Matrix.isUnit_fromBlocks_iff_of_invertible₁₁, Matrix.invOf_eq_nonsing_inv]

end BlockSchurSolve

/-! ### 2. Slack QP Formulation and Equivalence with Nonnegative QP -/

section SlackQPEmbedding

/-- Hessian matrix of the all-nonnegative QP (`dFree = 0, dPos = d₁`) embedded into
`PrimalSpace 0 d₁`. -/
def nonnegQPMatrixH {d₁ : ℕ} (H : Matrix (Fin d₁) (Fin d₁) ℝ) :
    Matrix (Fin 0 ⊕ Fin d₁) (Fin 0 ⊕ Fin d₁) ℝ := Matrix.fromBlocks 0 0 0 H

theorem nonnegQPMatrixH_def {d₁ : ℕ} (H : Matrix (Fin d₁) (Fin d₁) ℝ) :
    nonnegQPMatrixH H = Matrix.fromBlocks 0 0 0 H := by rfl

/-- Linear objective vector of the all-nonnegative QP (`dFree = 0, dPos = d₁`). -/
def nonnegQPVecG {d₁ : ℕ} (g : Fin d₁ → ℝ) : PrimalSpace 0 d₁ :=
  WithLp.toLp 2 (Sum.elim Fin.elim0 g)

theorem nonnegQPVecG_def {d₁ : ℕ} (g : Fin d₁ → ℝ) :
    nonnegQPVecG g = WithLp.toLp 2 (Sum.elim Fin.elim0 g) := by rfl

/-- Equality constraint matrix of the all-nonnegative QP (`dFree = 0, dPos = d₁, m = m₁`). -/
def nonnegQPMatrixA {d₁ m₁ : ℕ} (A : Matrix (Fin m₁) (Fin d₁) ℝ) :
    Matrix (Fin m₁) (Fin 0 ⊕ Fin d₁) ℝ := Matrix.fromCols 0 A

theorem nonnegQPMatrixA_def {d₁ m₁ : ℕ} (A : Matrix (Fin m₁) (Fin d₁) ℝ) :
    nonnegQPMatrixA A = Matrix.fromCols 0 A := by rfl

/-- Right-hand side vector of the all-nonnegative QP (`m = m₁`). -/
def nonnegQPVecB {m₁ : ℕ} (b : Fin m₁ → ℝ) : DualSpace m₁ := WithLp.toLp 2 b

theorem nonnegQPVecB_def {m₁ : ℕ} (b : Fin m₁ → ℝ) :
    nonnegQPVecB b = WithLp.toLp 2 b := by rfl

/-- Block-diagonal Hessian $\mathrm{blockdiag}(H, 0)$ of the variable-replicated slack QP with
`dFree = d₁` free variables $\mathbf{x}$ and `dPos = d₁` nonnegative slack variables
$\mathbf{z}$. -/
def slackQPMatrixH {d₁ : ℕ} (H : Matrix (Fin d₁) (Fin d₁) ℝ) :
    Matrix (Fin d₁ ⊕ Fin d₁) (Fin d₁ ⊕ Fin d₁) ℝ := Matrix.fromBlocks H 0 0 0

theorem slackQPMatrixH_def {d₁ : ℕ} (H : Matrix (Fin d₁) (Fin d₁) ℝ) :
    slackQPMatrixH H = Matrix.fromBlocks H 0 0 0 := by rfl

/-- Linear objective vector $[\mathbf{g}; 0]$ of the variable-replicated slack QP. -/
def slackQPVecG {d₁ : ℕ} (g : Fin d₁ → ℝ) : PrimalSpace d₁ d₁ := WithLp.toLp 2 (Sum.elim g 0)

theorem slackQPVecG_def {d₁ : ℕ} (g : Fin d₁ → ℝ) :
    slackQPVecG g = WithLp.toLp 2 (Sum.elim g 0) := by rfl

/-- Equality constraint matrix $\begin{bmatrix} A & 0 \\ I & -I \end{bmatrix}$ of the slack QP,
indexed on `Fin (m₁ + d₁)` via `finSumFinEquiv`. -/
def slackQPMatrixA {d₁ m₁ : ℕ} (A : Matrix (Fin m₁) (Fin d₁) ℝ) :
    Matrix (Fin (m₁ + d₁)) (Fin d₁ ⊕ Fin d₁) ℝ :=
  Matrix.reindex finSumFinEquiv (Equiv.refl _) (Matrix.fromBlocks A 0 1 (-1))

theorem slackQPMatrixA_def {d₁ m₁ : ℕ} (A : Matrix (Fin m₁) (Fin d₁) ℝ) :
    slackQPMatrixA A =
      Matrix.reindex finSumFinEquiv (Equiv.refl _) (Matrix.fromBlocks A 0 1 (-1)) := by rfl

/-- Right-hand side vector $[\mathbf{b}; 0]$ of the variable-replicated slack QP. -/
def slackQPVecB (d₁ : ℕ) {m₁ : ℕ} (b : Fin m₁ → ℝ) : DualSpace (m₁ + d₁) :=
  WithLp.toLp 2 (Sum.elim b 0 ∘ finSumFinEquiv.symm)

theorem slackQPVecB_def (d₁ : ℕ) {m₁ : ℕ} (b : Fin m₁ → ℝ) :
    slackQPVecB d₁ b = WithLp.toLp 2 (Sum.elim b 0 ∘ finSumFinEquiv.symm) := by rfl

/-- Positive semidefiniteness of `nonnegQPMatrixH H` is equivalent to `H.PosSemidef`. -/
theorem posSemidef_nonnegQPMatrixH_iff {d₁ : ℕ} (H : Matrix (Fin d₁) (Fin d₁) ℝ) :
    (nonnegQPMatrixH H).PosSemidef ↔ H.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec, Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · intro ⟨hHerm, hquad⟩
    refine ⟨by ext i j; simpa [nonnegQPMatrixH_def] using
      congr_fun (congr_fun hHerm.eq (Sum.inr i)) (Sum.inr j), fun v ↦ ?_⟩
    simpa [nonnegQPMatrixH_def, Matrix.fromBlocks_mulVec, dotProduct, Fintype.sum_sum_type] using
      hquad (Sum.elim Fin.elim0 v)
  · intro ⟨hHerm, hquad⟩
    refine ⟨?_, fun v ↦ ?_⟩
    · ext (i | i) (j | j)
      · exact i.elim0
      · exact i.elim0
      · exact j.elim0
      · simpa [nonnegQPMatrixH_def] using congr_fun (congr_fun hHerm.eq i) j
    · have hv : v = Sum.elim Fin.elim0 (v ∘ Sum.inr) := by
        ext (i | i)
        · exact i.elim0
        · rfl
      rw [hv]; simpa [nonnegQPMatrixH_def, Matrix.fromBlocks_mulVec, dotProduct,
        Fintype.sum_sum_type] using hquad (v ∘ Sum.inr)

/-- Positive semidefiniteness of `slackQPMatrixH H` is equivalent to `H.PosSemidef`. -/
theorem posSemidef_slackQPMatrixH_iff {d₁ : ℕ} (H : Matrix (Fin d₁) (Fin d₁) ℝ) :
    (slackQPMatrixH H).PosSemidef ↔ H.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec, Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · intro ⟨hHerm, hquad⟩
    refine ⟨by ext i j; simpa [slackQPMatrixH_def] using
      congr_fun (congr_fun hHerm.eq (Sum.inl i)) (Sum.inl j), fun v ↦ ?_⟩
    simpa [slackQPMatrixH_def, Matrix.fromBlocks_mulVec, dotProduct, Fintype.sum_sum_type] using
      hquad (Sum.elim v 0)
  · intro ⟨hHerm, hquad⟩
    refine ⟨?_, fun v ↦ ?_⟩
    · ext (i | i) (j | j)
      · simpa [slackQPMatrixH_def] using congr_fun (congr_fun hHerm.eq i) j
      · simp [slackQPMatrixH_def]
      · simp [slackQPMatrixH_def]
      · simp [slackQPMatrixH_def]
    · have hv : v = Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr) := by ext (i | i) <;> rfl
      rw [hv]; simpa [slackQPMatrixH_def, Matrix.fromBlocks_mulVec, dotProduct,
        Fintype.sum_sum_type] using hquad (v ∘ Sum.inl)

/-- Objective agreement between the slack QP at $(\mathbf{x}, \mathbf{z})$ and the original
nonnegative QP at $\mathbf{x}$. -/
theorem qpObjective_slackQP_eq_nonnegQP {d₁ : ℕ}
    (H : Matrix (Fin d₁) (Fin d₁) ℝ) (g x z : Fin d₁ → ℝ) :
    qpObjective (slackQPMatrixH H) (slackQPVecG g) (WithLp.toLp 2 (Sum.elim x z)) =
      qpObjective (nonnegQPMatrixH H) (nonnegQPVecG g) (WithLp.toLp 2 (Sum.elim Fin.elim0 x)) := by
  simp [slackQPMatrixH_def, slackQPVecG_def, nonnegQPMatrixH_def,
    nonnegQPVecG_def, PiLp.inner_apply, Matrix.toLpLin_apply, Matrix.fromBlocks_mulVec,
    Fintype.sum_sum_type]

private lemma slackQPMatrixA_mulVec {d₁ m₁ : ℕ} (A : Matrix (Fin m₁) (Fin d₁) ℝ)
    (x z : Fin d₁ → ℝ) :
    slackQPMatrixA A *ᵥ Sum.elim x z =
      Sum.elim (A *ᵥ x) (x - z) ∘ finSumFinEquiv.symm := by
  ext k; obtain ⟨j | i, rfl⟩ := finSumFinEquiv.surjective k
  · simp [slackQPMatrixA_def, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  · simp [slackQPMatrixA_def, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply,
      sub_eq_add_neg]

private lemma slackQPMatrixA_transpose_mulVec {d₁ m₁ : ℕ} (A : Matrix (Fin m₁) (Fin d₁) ℝ)
    (y₁ : Fin m₁ → ℝ) (y₂ : Fin d₁ → ℝ) :
    (slackQPMatrixA A)ᵀ *ᵥ (Sum.elim y₁ y₂ ∘ finSumFinEquiv.symm) =
      Sum.elim (Aᵀ *ᵥ y₁ + y₂) (-y₂) := by
  have hsum : ∀ f : Fin (m₁ + d₁) → ℝ, ∑ k : Fin (m₁ + d₁), f k =
      (∑ j : Fin m₁, f (finSumFinEquiv (Sum.inl j))) +
        ∑ i : Fin d₁, f (finSumFinEquiv (Sum.inr i)) := fun f ↦ by
    rw [← finSumFinEquiv.sum_comp f, Fintype.sum_sum_type]
  ext (i | i)
  · simp only [Matrix.mulVec, dotProduct, hsum, Matrix.transpose_apply, slackQPMatrixA_def,
      Matrix.reindex_apply, Matrix.submatrix_apply, finSumFinEquiv.symm_apply_apply,
      Equiv.refl_symm, Equiv.refl_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁,
      Matrix.one_apply, Function.comp_apply, Sum.elim_inl, Sum.elim_inr, ite_mul, one_mul,
      zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.add_apply]
  · simp only [Matrix.mulVec, dotProduct, hsum, Matrix.transpose_apply, slackQPMatrixA_def,
      Matrix.reindex_apply, Matrix.submatrix_apply, finSumFinEquiv.symm_apply_apply,
      Equiv.refl_symm, Equiv.refl_apply, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂,
      Matrix.zero_apply, Matrix.neg_apply, Matrix.one_apply, Function.comp_apply, Sum.elim_inl,
      Sum.elim_inr, zero_mul, Finset.sum_const_zero, zero_add, ite_mul, neg_mul, one_mul,
      Finset.sum_neg_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.neg_apply]

/-- Exact KKT equivalence between the variable-replicated slack QP and the original
all-nonnegative QP: `(x, z, y₁, y₂, s)` is KKT for the slack QP if and only if `z = x`,
`y₂ = s`, and `(x, y₁, s)` is KKT for the original nonnegative QP. -/
theorem slackQP_kkt_iff_nonnegQP_kkt {d₁ m₁ : ℕ}
    (H : Matrix (Fin d₁) (Fin d₁) ℝ) (g : Fin d₁ → ℝ)
    (A : Matrix (Fin m₁) (Fin d₁) ℝ) (b : Fin m₁ → ℝ)
    (x z : Fin d₁ → ℝ) (y₁ : Fin m₁ → ℝ) (y₂ s : Fin d₁ → ℝ) :
    IsQPPrimalDualKKT (slackQPMatrixH H) (slackQPVecG g) (slackQPMatrixA A) (slackQPVecB d₁ b)
        (WithLp.toLp 2 (Sum.elim x z))
        (WithLp.toLp 2 (Sum.elim y₁ y₂ ∘ finSumFinEquiv.symm)) s ↔
      z = x ∧ y₂ = s ∧
        IsQPPrimalDualKKT (nonnegQPMatrixH H) (nonnegQPVecG g)
          (nonnegQPMatrixA A) (nonnegQPVecB b)
          (WithLp.toLp 2 (Sum.elim Fin.elim0 x)) (WithLp.toLp 2 y₁) s := by
  rw [isQPPrimalDualKKT_iff, isQPPrimalDualKKT_iff]
  simp only [WithLp.ofLp_toLp, slackQPMatrixA_mulVec, slackQPMatrixA_transpose_mulVec,
    slackQPMatrixH_def, slackQPVecG_def, slackQPVecB_def, nonnegQPMatrixH_def, nonnegQPVecG_def,
    nonnegQPMatrixA_def, nonnegQPVecB_def, Matrix.fromBlocks_mulVec, Sum.elim_comp_inl,
    Sum.elim_comp_inr, Matrix.zero_mulVec, add_zero, zero_add]
  have hp_eq : (Sum.elim (A *ᵥ x) (x - z) ∘ finSumFinEquiv.symm =
      Sum.elim b (0 : Fin d₁ → ℝ) ∘ finSumFinEquiv.symm) ↔ A *ᵥ x = b ∧ z = x := by
    refine ⟨fun h ↦ ?_, by rintro ⟨hAx, rfl⟩; rw [hAx, sub_self]⟩
    have h' : Sum.elim (A *ᵥ x) (x - z) = Sum.elim b (0 : Fin d₁ → ℝ) := by
      ext w; simpa using congr_fun h (finSumFinEquiv w)
    exact ⟨funext fun j ↦ congr_fun h' (Sum.inl j),
      (sub_eq_zero.mp (funext fun i ↦ congr_fun h' (Sum.inr i))).symm⟩
  have hp_orig : Matrix.fromCols (0 : Matrix (Fin m₁) (Fin 0) ℝ) A *ᵥ Sum.elim Fin.elim0 x =
      A *ᵥ x := by ext j; simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  have hd_slack : (Sum.elim (H *ᵥ x) (0 : Fin d₁ → ℝ) + Sum.elim g 0 -
      Sum.elim (Aᵀ *ᵥ y₁ + y₂) (-y₂) - Sum.elim (0 : Fin d₁ → ℝ) s = 0) ↔
      H *ᵥ x + g - Aᵀ *ᵥ y₁ - s = 0 ∧ y₂ = s := by
    constructor
    · intro h
      have hy₂ : y₂ = s := by
        ext i; have hi := congr_fun h (Sum.inr i); simp at hi; linarith
      refine ⟨by ext i; have hi := congr_fun h (Sum.inl i); have hyi := congr_fun hy₂ i
                 simp at hi ⊢; linarith, hy₂⟩
    · rintro ⟨hstat, rfl⟩; ext (i | i)
      · have hi := congr_fun hstat i; simp at hi ⊢; linarith
      · simp
  have hd_orig : (Sum.elim (0 : Fin 0 → ℝ) (H *ᵥ x) + Sum.elim Fin.elim0 g -
      (Matrix.fromCols (0 : Matrix (Fin m₁) (Fin 0) ℝ) A)ᵀ *ᵥ y₁ -
      Sum.elim (0 : Fin 0 → ℝ) s = 0) ↔ H *ᵥ x + g - Aᵀ *ᵥ y₁ - s = 0 := by
    constructor
    · intro h; ext i; simpa [Matrix.mulVec, dotProduct] using congr_fun h (Sum.inr i)
    · intro h; ext (i | i)
      · exact i.elim0
      · simpa [Matrix.mulVec, dotProduct] using congr_fun h i
  rw [hp_eq, hp_orig, hd_slack, hd_orig]
  exact ⟨fun ⟨⟨hAx, rfl⟩, hnn, ⟨hstat, rfl⟩, hs_nn, hcomp⟩ ↦
    ⟨rfl, rfl, hAx, hnn, hstat, hs_nn, hcomp⟩,
    fun ⟨rfl, rfl, hAx, hnn, hstat, hs_nn, hcomp⟩ ↦
      ⟨⟨hAx, rfl⟩, hnn, ⟨hstat, rfl⟩, hs_nn, hcomp⟩⟩

/-- Nonemptiness of the primal-dual saddle zero set is preserved under the variable-replicated
slack reformulation. -/
theorem nonempty_zeroSet_slackQP_iff {d₁ m₁ : ℕ}
    (H : Matrix (Fin d₁) (Fin d₁) ℝ) (g : Fin d₁ → ℝ)
    (A : Matrix (Fin m₁) (Fin d₁) ℝ) (b : Fin m₁ → ℝ) :
    (MonotoneOperator.zeroSet
        (saddleOperator (slackQPMatrixH H) (slackQPVecG g)
          (slackQPMatrixA A) (slackQPVecB d₁ b))).Nonempty ↔
      (MonotoneOperator.zeroSet
        (saddleOperator (nonnegQPMatrixH H) (nonnegQPVecG g)
          (nonnegQPMatrixA A) (nonnegQPVecB b))).Nonempty := by
  constructor
  · rintro ⟨w, hw⟩
    obtain ⟨s, hs⟩ := (mem_zeroSet_saddleOperator_iff_exists_kkt _ _ _ _ w).mp hw
    let x : Fin d₁ → ℝ := w.ofLp.1.ofLp ∘ Sum.inl
    let z : Fin d₁ → ℝ := w.ofLp.1.ofLp ∘ Sum.inr
    let y₁ : Fin m₁ → ℝ := fun j ↦ w.ofLp.2.ofLp (finSumFinEquiv (Sum.inl j))
    let y₂ : Fin d₁ → ℝ := fun i ↦ w.ofLp.2.ofLp (finSumFinEquiv (Sum.inr i))
    have hw1 : w.ofLp.1 = WithLp.toLp 2 (Sum.elim x z) := by
      apply PiLp.ext; rintro (i | i) <;> rfl
    have hw2 : w.ofLp.2 = WithLp.toLp 2 (Sum.elim y₁ y₂ ∘ finSumFinEquiv.symm) := by
      apply PiLp.ext; intro k
      obtain ⟨j | i, rfl⟩ := finSumFinEquiv.surjective k <;> simp [y₁, y₂]
    rw [hw1, hw2, slackQP_kkt_iff_nonnegQP_kkt] at hs
    exact ⟨WithLp.toLp 2 (WithLp.toLp 2 (Sum.elim Fin.elim0 x), WithLp.toLp 2 y₁),
      (mem_zeroSet_saddleOperator_iff_exists_kkt _ _ _ _ _).mpr ⟨s, hs.2.2⟩⟩
  · rintro ⟨w, hw⟩
    obtain ⟨s, hs⟩ := (mem_zeroSet_saddleOperator_iff_exists_kkt _ _ _ _ w).mp hw
    let x : Fin d₁ → ℝ := w.ofLp.1.ofLp ∘ Sum.inr
    let y₁ : Fin m₁ → ℝ := w.ofLp.2.ofLp
    have hw1 : w.ofLp.1 = WithLp.toLp 2 (Sum.elim Fin.elim0 x) := by
      apply PiLp.ext; rintro (i | i)
      · exact i.elim0
      · rfl
    have hw2 : w.ofLp.2 = WithLp.toLp 2 y₁ := rfl
    rw [hw1, hw2] at hs
    exact ⟨WithLp.toLp 2
      (WithLp.toLp 2 (Sum.elim x x), WithLp.toLp 2 (Sum.elim y₁ s ∘ finSumFinEquiv.symm)),
      (mem_zeroSet_saddleOperator_iff_exists_kkt _ _ _ _ _).mpr
        ⟨s, (slackQP_kkt_iff_nonnegQP_kkt H g A b x x y₁ s s).mpr ⟨rfl, rfl, hs⟩⟩⟩

end SlackQPEmbedding

/-! ### 3. Explicit 4-Block Slack Natural Residuals -/

section SlackNaturalResiduals

/-- Explicit 4-block unregularized natural residual $r(\mathbf{x}, \mathbf{z}, \mathbf{y})$ for the
variable-replicated slack QP. -/
def slackNaturalResidual {d₁ m₁ : ℕ}
    (H : Matrix (Fin d₁) (Fin d₁) ℝ) (g : Fin d₁ → ℝ)
    (A : Matrix (Fin m₁) (Fin d₁) ℝ) (b : Fin m₁ → ℝ)
    (x z : Fin d₁ → ℝ) (y₁ : Fin m₁ → ℝ) (y₂ : Fin d₁ → ℝ) :
    PrimalDualSpace d₁ d₁ (m₁ + d₁) :=
  WithLp.toLp 2
    (WithLp.toLp 2
      (Sum.elim (H *ᵥ x + g - (Aᵀ *ᵥ y₁ + y₂)) (fun i ↦ z i - max 0 (z i - y₂ i))),
     WithLp.toLp 2 (Sum.elim (A *ᵥ x - b) (x - z) ∘ finSumFinEquiv.symm))

theorem slackNaturalResidual_def {d₁ m₁ : ℕ} (H : Matrix (Fin d₁) (Fin d₁) ℝ) (g : Fin d₁ → ℝ)
    (A : Matrix (Fin m₁) (Fin d₁) ℝ) (b : Fin m₁ → ℝ) (x z : Fin d₁ → ℝ)
    (y₁ : Fin m₁ → ℝ) (y₂ : Fin d₁ → ℝ) :
    slackNaturalResidual H g A b x z y₁ y₂ = WithLp.toLp 2
      (WithLp.toLp 2 (Sum.elim (H *ᵥ x + g - (Aᵀ *ᵥ y₁ + y₂)) (fun i ↦ z i - max 0 (z i - y₂ i))),
       WithLp.toLp 2 (Sum.elim (A *ᵥ x - b) (x - z) ∘ finSumFinEquiv.symm)) := by rfl

/-- Explicit 4-block regularized natural residual $r_k(\mathbf{x}, \mathbf{z}, \mathbf{y})$ for the
variable-replicated slack QP. -/
def slackRegNaturalResidual {d₁ m₁ : ℕ}
    (H : Matrix (Fin d₁) (Fin d₁) ℝ) (g : Fin d₁ → ℝ)
    (A : Matrix (Fin m₁) (Fin d₁) ℝ) (b : Fin m₁ → ℝ) (ρ δ : ℝ)
    (xₖ zₖ : Fin d₁ → ℝ) (y₁ₖ : Fin m₁ → ℝ) (y₂ₖ : Fin d₁ → ℝ)
    (x z : Fin d₁ → ℝ) (y₁ : Fin m₁ → ℝ) (y₂ : Fin d₁ → ℝ) :
    PrimalDualSpace d₁ d₁ (m₁ + d₁) :=
  WithLp.toLp 2
    (WithLp.toLp 2
      (Sum.elim (H *ᵥ x + g - (Aᵀ *ᵥ y₁ + y₂) + ρ • (x - xₖ))
        (fun i ↦ z i - max 0 (z i - (ρ * (z i - zₖ i) + y₂ i)))),
     WithLp.toLp 2
       (Sum.elim (A *ᵥ x - b + δ • (y₁ - y₁ₖ)) (x - z + δ • (y₂ - y₂ₖ)) ∘ finSumFinEquiv.symm))

theorem slackRegNaturalResidual_def {d₁ m₁ : ℕ} (H : Matrix (Fin d₁) (Fin d₁) ℝ) (g : Fin d₁ → ℝ)
    (A : Matrix (Fin m₁) (Fin d₁) ℝ) (b : Fin m₁ → ℝ) (ρ δ : ℝ) (xₖ zₖ : Fin d₁ → ℝ)
    (y₁ₖ : Fin m₁ → ℝ) (y₂ₖ x z : Fin d₁ → ℝ) (y₁ : Fin m₁ → ℝ) (y₂ : Fin d₁ → ℝ) :
    slackRegNaturalResidual H g A b ρ δ xₖ zₖ y₁ₖ y₂ₖ x z y₁ y₂ = WithLp.toLp 2
      (WithLp.toLp 2 (Sum.elim (H *ᵥ x + g - (Aᵀ *ᵥ y₁ + y₂) + ρ • (x - xₖ))
        (fun i ↦ z i - max 0 (z i - (ρ * (z i - zₖ i) + y₂ i)))),
       WithLp.toLp 2 (Sum.elim (A *ᵥ x - b + δ • (y₁ - y₁ₖ))
         (x - z + δ • (y₂ - y₂ₖ)) ∘ finSumFinEquiv.symm)) := by rfl

private lemma slackQP_toEuclideanLin_eqs {d₁ m₁ : ℕ}
    (H : Matrix (Fin d₁) (Fin d₁) ℝ) (A : Matrix (Fin m₁) (Fin d₁) ℝ)
    (x z : Fin d₁ → ℝ) (y₁ : Fin m₁ → ℝ) (y₂ : Fin d₁ → ℝ) :
    (slackQPMatrixH H).toEuclideanLin (WithLp.toLp 2 (Sum.elim x z)) =
      WithLp.toLp 2 (Sum.elim (H *ᵥ x) 0) ∧
    (slackQPMatrixA A)ᵀ.toEuclideanLin
      (WithLp.toLp 2 (Sum.elim y₁ y₂ ∘ finSumFinEquiv.symm)) =
      WithLp.toLp 2 (Sum.elim (Aᵀ *ᵥ y₁ + y₂) (-y₂)) ∧
    (slackQPMatrixA A).toEuclideanLin (WithLp.toLp 2 (Sum.elim x z)) =
      WithLp.toLp 2 (Sum.elim (A *ᵥ x) (x - z) ∘ finSumFinEquiv.symm) :=
  ⟨by apply PiLp.ext; rintro (i | i) <;>
        simp [slackQPMatrixH_def, Matrix.toLpLin_apply, Matrix.fromBlocks_mulVec],
   by rw [Matrix.toLpLin_apply]
      exact congrArg (WithLp.toLp 2) (slackQPMatrixA_transpose_mulVec A y₁ y₂),
   by rw [Matrix.toLpLin_apply]; exact congrArg (WithLp.toLp 2) (slackQPMatrixA_mulVec A x z)⟩

/-- Exact agreement between `naturalResidual` on the slack QP data and the explicit 4-block
formula `slackNaturalResidual`. -/
theorem naturalResidual_slackQP_eq {d₁ m₁ : ℕ}
    (H : Matrix (Fin d₁) (Fin d₁) ℝ) (g : Fin d₁ → ℝ)
    (A : Matrix (Fin m₁) (Fin d₁) ℝ) (b : Fin m₁ → ℝ)
    (x z : Fin d₁ → ℝ) (y₁ : Fin m₁ → ℝ) (y₂ : Fin d₁ → ℝ) :
    naturalResidual (slackQPMatrixH H) (slackQPVecG g) (slackQPMatrixA A) (slackQPVecB d₁ b)
        (WithLp.toLp 2
          (WithLp.toLp 2 (Sum.elim x z),
           WithLp.toLp 2 (Sum.elim y₁ y₂ ∘ finSumFinEquiv.symm))) =
      slackNaturalResidual H g A b x z y₁ y₂ := by
  obtain ⟨h1, h2, h3⟩ := slackQP_toEuclideanLin_eqs H A x z y₁ y₂
  apply WithLp.ofLp_injective 2; apply Prod.ext
  · apply PiLp.ext; rintro (i | i)
    · simp only [naturalResidual_apply, saddleAffineMap_apply, WithLp.ofLp_toLp, h1, h2, h3,
        WithLp.ofLp_sub, Prod.fst_sub, PiLp.sub_apply, projPrimalDualDomain_apply_inl,
        slackQPVecG_def, PiLp.add_apply, Sum.elim_inl, Pi.add_apply, slackNaturalResidual_def,
        Pi.sub_apply]; ring
    · simp only [naturalResidual_apply, saddleAffineMap_apply, WithLp.ofLp_toLp, h1, h2, h3,
        WithLp.ofLp_sub, Prod.fst_sub, PiLp.sub_apply, projPrimalDualDomain_apply_inr,
        slackQPVecG_def, PiLp.add_apply, Sum.elim_inr, Pi.zero_apply, Pi.neg_apply, add_zero,
        zero_add, sub_neg_eq_add, slackNaturalResidual_def]
  · apply PiLp.ext; intro k; obtain ⟨j | i, rfl⟩ := finSumFinEquiv.surjective k
    · simp only [naturalResidual_apply, saddleAffineMap_apply, WithLp.ofLp_toLp, h1, h2, h3,
        WithLp.ofLp_sub, Prod.snd_sub, PiLp.sub_apply, projPrimalDualDomain_apply_snd,
        slackQPVecB_def, Function.comp_apply, finSumFinEquiv.symm_apply_apply, Sum.elim_inl,
        slackNaturalResidual_def, Pi.sub_apply]; ring
    · simp only [naturalResidual_apply, saddleAffineMap_apply, WithLp.ofLp_toLp, h1, h2, h3,
        WithLp.ofLp_sub, Prod.snd_sub, PiLp.sub_apply, projPrimalDualDomain_apply_snd,
        slackQPVecB_def, Function.comp_apply, finSumFinEquiv.symm_apply_apply, Sum.elim_inr,
        Pi.zero_apply, sub_zero, slackNaturalResidual_def]; ring

/-- Exact agreement between `regNaturalResidual` on the slack QP data and the explicit 4-block
formula `slackRegNaturalResidual`. -/
theorem regNaturalResidual_slackQP_eq {d₁ m₁ : ℕ} (H : Matrix (Fin d₁) (Fin d₁) ℝ) (g : Fin d₁ → ℝ)
    (A : Matrix (Fin m₁) (Fin d₁) ℝ) (b : Fin m₁ → ℝ) (ρ δ : ℝ) (xₖ zₖ : Fin d₁ → ℝ)
    (y₁ₖ : Fin m₁ → ℝ) (y₂ₖ x z : Fin d₁ → ℝ) (y₁ : Fin m₁ → ℝ) (y₂ : Fin d₁ → ℝ) :
    regNaturalResidual (slackQPMatrixH H) (slackQPVecG g) (slackQPMatrixA A) (slackQPVecB d₁ b) ρ δ
        (WithLp.toLp 2 (WithLp.toLp 2 (Sum.elim xₖ zₖ),
          WithLp.toLp 2 (Sum.elim y₁ₖ y₂ₖ ∘ finSumFinEquiv.symm)))
        (WithLp.toLp 2 (WithLp.toLp 2 (Sum.elim x z),
          WithLp.toLp 2 (Sum.elim y₁ y₂ ∘ finSumFinEquiv.symm))) =
      slackRegNaturalResidual H g A b ρ δ xₖ zₖ y₁ₖ y₂ₖ x z y₁ y₂ := by
  obtain ⟨h1, h2, h3⟩ := slackQP_toEuclideanLin_eqs H A x z y₁ y₂
  apply WithLp.ofLp_injective 2; apply Prod.ext
  · apply PiLp.ext; rintro (i | i)
    · simp only [regNaturalResidual_apply, saddleAffineMap_apply, regMetricOp_apply, h1, h2, h3,
        WithLp.ofLp_sub, WithLp.ofLp_add, Prod.fst_sub, Prod.fst_add, PiLp.sub_apply,
        PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, projPrimalDualDomain_apply_inl,
        slackQPVecG_def, Sum.elim_inl, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
        slackRegNaturalResidual_def]; ring
    · simp only [regNaturalResidual_apply, saddleAffineMap_apply, regMetricOp_apply, h1, h2, h3,
        WithLp.ofLp_sub, WithLp.ofLp_add, Prod.fst_sub, Prod.fst_add, PiLp.sub_apply,
        PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, projPrimalDualDomain_apply_inr,
        slackQPVecG_def, Sum.elim_inr, Pi.zero_apply, Pi.neg_apply, slackRegNaturalResidual_def]
      congr 2; ring
  · apply PiLp.ext; intro k; obtain ⟨j | i, rfl⟩ := finSumFinEquiv.surjective k
    · simp only [regNaturalResidual_apply, saddleAffineMap_apply, regMetricOp_apply, h1, h2, h3,
        WithLp.ofLp_sub, WithLp.ofLp_add, Prod.snd_sub, Prod.snd_add, PiLp.sub_apply,
        PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, projPrimalDualDomain_apply_snd,
        slackQPVecB_def, Function.comp_apply, finSumFinEquiv.symm_apply_apply, Sum.elim_inl,
        Pi.add_apply, Pi.sub_apply, Pi.smul_apply, slackRegNaturalResidual_def]; ring
    · simp only [regNaturalResidual_apply, saddleAffineMap_apply, regMetricOp_apply, h1, h2, h3,
        WithLp.ofLp_sub, WithLp.ofLp_add, Prod.snd_sub, Prod.snd_add, PiLp.sub_apply,
        PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, projPrimalDualDomain_apply_snd,
        slackQPVecB_def, Function.comp_apply, finSumFinEquiv.symm_apply_apply, Sum.elim_inr,
        Pi.zero_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
        slackRegNaturalResidual_def]; ring

end SlackNaturalResiduals

/-! ### 4. Further Schur Complement Bridges ($S(\Theta) \to L_1(\Theta)$ and
$\mathcal{N}_C(\Theta) \to L_2(\Theta)$) -/

section FurtherSchurBridges

private lemma diagonal_inv_of_pos {n : Type*} [Fintype n] [DecidableEq n]
    {d : n → ℝ} (hd : ∀ i, 0 < d i) :
    (Matrix.diagonal d)⁻¹ = Matrix.diagonal (fun i ↦ (d i)⁻¹) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one (α := ℝ) (n := n) using 1
  congr 1; ext i; exact mul_inv_cancel₀ (hd i).ne'

/-- At $H = 0$, the $(2, 2)$ Schur complement of `separationSchurMatrix 0 A ρ δ θ` equals
`furtherSchurL1 A ρ δ θ`. -/
theorem separationSchurMatrix_zero_schur_eq_furtherSchurL1 {d₁ m₁ : ℕ}
    (A : Matrix (Fin m₁) (Fin d₁) ℝ) {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ)
    {θ : Fin d₁ → ℝ} (hθ : ∀ i, 0 ≤ θ i) :
    (-(δ • (1 : Matrix (Fin m₁) (Fin m₁) ℝ))) -
      A * ((0 : Matrix (Fin d₁) (Fin d₁) ℝ) + ρ • 1 +
        Matrix.diagonal (fun i ↦ (δ + (θ i + ρ)⁻¹)⁻¹))⁻¹ * Aᵀ =
      furtherSchurL1 A ρ δ θ := by
  have hdiag : (0 : Matrix (Fin d₁) (Fin d₁) ℝ) + ρ • 1 +
      Matrix.diagonal (fun i ↦ (δ + (θ i + ρ)⁻¹)⁻¹) =
      Matrix.diagonal (fun i ↦ ρ + (δ + (θ i + ρ)⁻¹)⁻¹) := by
    ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply]; split_ifs <;> ring
  have hpos : ∀ i : Fin d₁, 0 < ρ + (δ + (θ i + ρ)⁻¹)⁻¹ := fun i ↦ by
    have := hθ i
    positivity
  rw [hdiag, diagonal_inv_of_pos hpos, furtherSchurL1_def]
  ext i j; simp [Matrix.sub_apply, Matrix.add_apply]; ring

/-- At $H = 0$, the $(2, 2)$ Schur complement of `stdNewtonMatrix 0 A ρ δ θ` equals
`furtherSchurL2 A ρ δ θ`. -/
theorem stdNewtonMatrix_zero_schur_eq_furtherSchurL2 {d₁ m₁ : ℕ}
    (A : Matrix (Fin m₁) (Fin d₁) ℝ) {ρ : ℝ} (hρ : 0 < ρ) (δ : ℝ)
    {θ : Fin d₁ → ℝ} (hθ : ∀ i, 0 ≤ θ i) :
    (-(δ • (1 : Matrix (Fin m₁) (Fin m₁) ℝ))) -
      A * ((0 : Matrix (Fin d₁) (Fin d₁) ℝ) + ρ • 1 + Matrix.diagonal θ)⁻¹ * Aᵀ =
      furtherSchurL2 A ρ δ θ := by
  have hdiag : (0 : Matrix (Fin d₁) (Fin d₁) ℝ) + ρ • 1 + Matrix.diagonal θ =
      Matrix.diagonal (fun i ↦ ρ + θ i) := by
    ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply]; split_ifs <;> ring
  have hpos : ∀ i : Fin d₁, 0 < ρ + θ i := fun i ↦ add_pos_of_pos_of_nonneg hρ (hθ i)
  rw [hdiag, diagonal_inv_of_pos hpos, furtherSchurL2_def]
  ext i j; simp [Matrix.sub_apply, Matrix.add_apply]; ring

/-- Block Schur linear-system reduction of `separationSchurMatrix 0 A ρ δ θ` to
`furtherSchurL1 A ρ δ θ`. -/
theorem separationSchurMatrix_zero_mulVec_iff {d₁ m₁ : ℕ}
    (A : Matrix (Fin m₁) (Fin d₁) ℝ) {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ)
    {θ : Fin d₁ → ℝ} (hθ : ∀ i, 0 ≤ θ i)
    (dx b₁ : Fin d₁ → ℝ) (ndy b₂ : Fin m₁ → ℝ) :
    let D₁ : Matrix (Fin d₁) (Fin d₁) ℝ :=
      (0 : Matrix (Fin d₁) (Fin d₁) ℝ) + ρ • 1 +
        Matrix.diagonal (fun i ↦ (δ + (θ i + ρ)⁻¹)⁻¹)
    separationSchurMatrix 0 A ρ δ θ *ᵥ Sum.elim dx ndy = Sum.elim b₁ b₂ ↔
      furtherSchurL1 A ρ δ θ *ᵥ ndy = b₂ - A *ᵥ (D₁⁻¹ *ᵥ b₁) ∧
        dx = D₁⁻¹ *ᵥ (b₁ - Aᵀ *ᵥ ndy) := by
  intro D₁
  have hD₁_pos : D₁.PosDef := by
    have hdiag : D₁ = Matrix.diagonal (fun i ↦ ρ + (δ + (θ i + ρ)⁻¹)⁻¹) := by
      ext i j; simp [D₁, Matrix.diagonal_apply, Matrix.one_apply]; split_ifs <;> ring
    rw [hdiag]
    exact Matrix.PosDef.diagonal fun i ↦ by have := hθ i; positivity
  rw [separationSchurMatrix_def,
    fromBlocks_mulVec_iff_schur_solve hD₁_pos.isUnit Aᵀ A (-(δ • 1)) dx b₁ ndy b₂,
    separationSchurMatrix_zero_schur_eq_furtherSchurL1 A hρ hδ hθ]

/-- Block Schur linear-system reduction of `stdNewtonMatrix 0 A ρ δ θ` to
`furtherSchurL2 A ρ δ θ`. -/
theorem stdNewtonMatrix_zero_mulVec_iff {d₁ m₁ : ℕ}
    (A : Matrix (Fin m₁) (Fin d₁) ℝ) {ρ : ℝ} (hρ : 0 < ρ) (δ : ℝ)
    {θ : Fin d₁ → ℝ} (hθ : ∀ i, 0 ≤ θ i)
    (dx b₁ : Fin d₁ → ℝ) (ndy b₂ : Fin m₁ → ℝ) :
    let D₂ : Matrix (Fin d₁) (Fin d₁) ℝ :=
      (0 : Matrix (Fin d₁) (Fin d₁) ℝ) + ρ • 1 + Matrix.diagonal θ
    stdNewtonMatrix 0 A ρ δ θ *ᵥ Sum.elim dx ndy = Sum.elim b₁ b₂ ↔
      furtherSchurL2 A ρ δ θ *ᵥ ndy = b₂ - A *ᵥ (D₂⁻¹ *ᵥ b₁) ∧
        dx = D₂⁻¹ *ᵥ (b₁ - Aᵀ *ᵥ ndy) := by
  intro D₂
  have hD₂_pos : D₂.PosDef := by
    have hdiag : D₂ = Matrix.diagonal (fun i ↦ ρ + θ i) := by
      ext i j; simp [D₂, Matrix.diagonal_apply, Matrix.one_apply]; split_ifs <;> ring
    rw [hdiag]
    exact Matrix.PosDef.diagonal fun i ↦ add_pos_of_pos_of_nonneg hρ (hθ i)
  rw [stdNewtonMatrix_def,
    fromBlocks_mulVec_iff_schur_solve hD₂_pos.isUnit Aᵀ A (-(δ • 1)) dx b₁ ndy b₂,
    stdNewtonMatrix_zero_schur_eq_furtherSchurL2 A hρ δ hθ]

end FurtherSchurBridges

/-! ### 5. Matrix-Level Eigenvalue Clustering Limit (`\eqref{eq:cluster_limit}`) -/

section MatrixClusteringLimit

/-- Diagonal matrix $(\delta I + (\Theta^{-1} + \rho I)^{-1})^{-1}$ appearing in $S(\Theta)$, where
`θ i` represents $\Theta_{ii}^{-1}$. -/
noncomputable def schurDiagMatrix {d₁ : ℕ} (ρ δ : ℝ) (θ : Fin d₁ → ℝ) :
    Matrix (Fin d₁) (Fin d₁) ℝ :=
  Matrix.diagonal (fun i ↦ schurDiagScalar ρ δ (θ i))

theorem schurDiagMatrix_def {d₁ : ℕ} (ρ δ : ℝ) (θ : Fin d₁ → ℝ) :
    schurDiagMatrix ρ δ θ = Matrix.diagonal (fun i ↦ schurDiagScalar ρ δ (θ i)) := by rfl

/-- Exact matrix-inverse identity
$(\delta I + (\mathrm{diag}(\theta) + \rho I)^{-1})^{-1} =
\mathrm{schurDiagMatrix}\;\rho\,\delta\,\theta$ for $\rho > 0, \delta > 0, \theta_i \ge 0$. -/
theorem schurDiagMatrix_eq_inv {d₁ : ℕ} {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ)
    {θ : Fin d₁ → ℝ} (hθ : ∀ i, 0 ≤ θ i) :
    (δ • (1 : Matrix (Fin d₁) (Fin d₁) ℝ) +
      (Matrix.diagonal θ + ρ • (1 : Matrix (Fin d₁) (Fin d₁) ℝ))⁻¹)⁻¹ =
      schurDiagMatrix ρ δ θ := by
  have h1 : Matrix.diagonal θ + ρ • (1 : Matrix (Fin d₁) (Fin d₁) ℝ) =
      Matrix.diagonal (fun i ↦ θ i + ρ) := by
    ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply]; split_ifs <;> ring
  have hp1 : ∀ i : Fin d₁, 0 < θ i + ρ := fun i ↦ add_pos_of_nonneg_of_pos (hθ i) hρ
  rw [h1, diagonal_inv_of_pos hp1]
  have h2 : δ • (1 : Matrix (Fin d₁) (Fin d₁) ℝ) + Matrix.diagonal (fun i ↦ (θ i + ρ)⁻¹) =
      Matrix.diagonal (fun i ↦ δ + (θ i + ρ)⁻¹) := by
    ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply]; split_ifs <;> ring
  have hp2 : ∀ i : Fin d₁, 0 < δ + (θ i + ρ)⁻¹ := fun i ↦ add_pos hδ (inv_pos.mpr (hp1 i))
  rw [h2, diagonal_inv_of_pos hp2, schurDiagMatrix_def]
  simp_rw [schurDiagScalar_def]

/-- Minimum eigenvalue of a real diagonal matrix equals the minimum of its diagonal entries. -/
theorem minEigenvalue_diagonal_eq_inf' {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (d : n → ℝ) :
    (Matrix.isSymm_diagonal d).minEigenvalue = Finset.univ.inf' Finset.univ_nonempty d := by
  let hM := Matrix.isSymm_diagonal d
  refine le_antisymm ?_ (hM.le_minEigenvalue_of_forall_dotProduct_le fun c ↦ ?_)
  · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty d
    let e₀ : n → ℝ := fun j ↦ if j = i₀ then 1 else 0
    have hv : e₀ ≠ 0 := fun h0 ↦ (one_ne_zero (α := ℝ)) (by simpa [e₀] using congr_fun h0 i₀)
    have heig : Matrix.diagonal d *ᵥ e₀ = d i₀ • e₀ := by
      ext j; simp [e₀, Matrix.mulVec_diagonal]; split_ifs with h <;> simp [h]
    exact hi₀ ▸ (hM.eigenvalue_mem_Icc_of_mulVec_eq_smul hv heig).1
  · simp only [dotProduct, Matrix.mulVec_diagonal, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    exact (mul_le_mul_of_nonneg_right (Finset.inf'_le d (Finset.mem_univ i))
      (mul_self_nonneg (c i))).trans_eq (by ring)

/-- Maximum eigenvalue of a real diagonal matrix equals the maximum of its diagonal entries. -/
theorem maxEigenvalue_diagonal_eq_sup' {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (d : n → ℝ) :
    (Matrix.isSymm_diagonal d).maxEigenvalue = Finset.univ.sup' Finset.univ_nonempty d := by
  let hM := Matrix.isSymm_diagonal d
  refine le_antisymm (hM.maxEigenvalue_le_of_forall_le_dotProduct fun c ↦ ?_) ?_
  · simp only [dotProduct, Matrix.mulVec_diagonal, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    exact (by ring : c i * (d i * c i) = d i * (c i * c i)).trans_le
      (mul_le_mul_of_nonneg_right (Finset.le_sup' d (Finset.mem_univ i)) (mul_self_nonneg (c i)))
  · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty d
    let e₀ : n → ℝ := fun j ↦ if j = i₀ then 1 else 0
    have hv : e₀ ≠ 0 := fun h0 ↦ (one_ne_zero (α := ℝ)) (by simpa [e₀] using congr_fun h0 i₀)
    have heig : Matrix.diagonal d *ᵥ e₀ = d i₀ • e₀ := by
      ext j; simp [e₀, Matrix.mulVec_diagonal]; split_ifs with h <;> simp [h]
    exact hi₀ ▸ (hM.eigenvalue_mem_Icc_of_mulVec_eq_smul hv heig).2

private lemma schurDiagScalar_monotoneOn {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ) :
    MonotoneOn (schurDiagScalar ρ δ) (Set.Ici 0) := by
  intro a ha b hb hab
  have ha' : 0 < a + ρ := add_pos_of_nonneg_of_pos ha hρ
  have hb' : 0 < b + ρ := add_pos_of_nonneg_of_pos hb hρ
  have hinv1 : (b + ρ)⁻¹ ≤ (a + ρ)⁻¹ := inv_anti₀ ha' (by linarith)
  have hpos : 0 < δ + (b + ρ)⁻¹ := add_pos hδ (inv_pos.mpr hb')
  simpa only [schurDiagScalar_def] using inv_anti₀ hpos (by linarith)

/-- Extremal eigenvalues of `schurDiagMatrix ρ δ θ` equal `schurDiagScalar ρ δ` applied to the
extremal eigenvalues of `Matrix.diagonal θ` whenever $\theta_i \ge 0$. -/
theorem schurDiagMatrix_minMaxEigenvalue_eq {d₁ : ℕ} [Nonempty (Fin d₁)]
    {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ) {θ : Fin d₁ → ℝ} (hθ : ∀ i, 0 ≤ θ i) :
    (Matrix.isSymm_diagonal (fun i ↦ schurDiagScalar ρ δ (θ i))).minEigenvalue =
      schurDiagScalar ρ δ (Matrix.isSymm_diagonal θ).minEigenvalue ∧
    (Matrix.isSymm_diagonal (fun i ↦ schurDiagScalar ρ δ (θ i))).maxEigenvalue =
      schurDiagScalar ρ δ (Matrix.isSymm_diagonal θ).maxEigenvalue := by
  have hmono := schurDiagScalar_monotoneOn hρ hδ
  rw [minEigenvalue_diagonal_eq_inf', minEigenvalue_diagonal_eq_inf',
    maxEigenvalue_diagonal_eq_sup', maxEigenvalue_diagonal_eq_sup']
  obtain ⟨imin, _, himin⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty θ
  obtain ⟨imax, _, himax⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty θ
  rw [himin, himax]
  refine ⟨le_antisymm ?_ ?_, le_antisymm ?_ ?_⟩
  · exact Finset.inf'_le (fun i ↦ schurDiagScalar ρ δ (θ i)) (Finset.mem_univ imin)
  · refine Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ hmono (hθ imin) (hθ i) ?_
    rw [← himin]; exact Finset.inf'_le θ (Finset.mem_univ i)
  · refine Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ hmono (hθ i) (hθ imax) ?_
    rw [← himax]; exact Finset.le_sup' θ (Finset.mem_univ i)
  · exact Finset.le_sup' (fun i ↦ schurDiagScalar ρ δ (θ i)) (Finset.mem_univ imax)

/-- Matrix-level eigenvalue clustering limit: along any barrier parameter filter $\mu \to 0^+$ for
which $\theta(\mu) > 0$, $\lambda_{\min}(\Theta(\mu)^{-1}) \to 0^+$, and
$\lambda_{\max}(\Theta(\mu)^{-1}) \to +\infty$, the extremal eigenvalues of
$(\delta I + (\Theta(\mu)^{-1} + \rho I)^{-1})^{-1}$ converge to $\rho / (\delta \rho + 1)$ and
$1 / \delta$. -/
theorem tendsto_schurDiagMatrix_minMaxEigenvalue {d₁ : ℕ} [Nonempty (Fin d₁)]
    {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ) {θ : ℝ → Fin d₁ → ℝ}
    (hθ_pos : ∀ᶠ μ in 𝓝[>] 0, ∀ i : Fin d₁, 0 < θ μ i)
    (hmin : Tendsto (fun μ ↦ (Matrix.isSymm_diagonal (θ μ)).minEigenvalue) (𝓝[>] 0) (𝓝[>] 0))
    (hmax : Tendsto (fun μ ↦ (Matrix.isSymm_diagonal (θ μ)).maxEigenvalue) (𝓝[>] 0) atTop) :
    Tendsto
      (fun μ ↦ (Matrix.isSymm_diagonal (fun i ↦ schurDiagScalar ρ δ (θ μ i))).minEigenvalue)
      (𝓝[>] 0) (𝓝 (ρ / (δ * ρ + 1))) ∧
    Tendsto
      (fun μ ↦ (Matrix.isSymm_diagonal (fun i ↦ schurDiagScalar ρ δ (θ μ i))).maxEigenvalue)
      (𝓝[>] 0) (𝓝 (1 / δ)) := by
  have hev_min :
      (fun μ ↦
        (Matrix.isSymm_diagonal (fun i ↦ schurDiagScalar ρ δ (θ μ i))).minEigenvalue) =ᶠ[𝓝[>] 0]
      fun μ ↦ schurDiagScalar ρ δ (Matrix.isSymm_diagonal (θ μ)).minEigenvalue :=
    hθ_pos.mono fun μ hμ ↦
      (schurDiagMatrix_minMaxEigenvalue_eq hρ hδ fun i ↦ (hμ i).le).1
  have hev_max :
      (fun μ ↦
        (Matrix.isSymm_diagonal (fun i ↦ schurDiagScalar ρ δ (θ μ i))).maxEigenvalue) =ᶠ[𝓝[>] 0]
      fun μ ↦ schurDiagScalar ρ δ (Matrix.isSymm_diagonal (θ μ)).maxEigenvalue :=
    hθ_pos.mono fun μ hμ ↦
      (schurDiagMatrix_minMaxEigenvalue_eq hρ hδ fun i ↦ (hμ i).le).2
  exact ⟨((tendsto_schurDiagScalar_zero hρ hδ).comp hmin).congr' hev_min.symm,
    ((tendsto_schurDiagScalar_atTop hδ).comp hmax).congr' hev_max.symm⟩

/-- Matrix-level eigenvalue clustering limit under explicit active/inactive scaling bounds
$\lambda_{\min}(\Theta(\mu)^{-1}) \le C \mu$ and $\lambda_{\max}(\Theta(\mu)^{-1}) \ge c / \mu$
with $c > 0$ as $\mu \to 0^+$. -/
theorem tendsto_schurDiagMatrix_minMaxEigenvalue_of_scaling {d₁ : ℕ} [Nonempty (Fin d₁)]
    {ρ δ c : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ) (C : ℝ) (hc : 0 < c)
    {θ : ℝ → Fin d₁ → ℝ}
    (hθ_pos : ∀ᶠ μ in 𝓝[>] 0, ∀ i : Fin d₁, 0 < θ μ i)
    (hmin_ub : ∀ᶠ μ in 𝓝[>] 0, (Matrix.isSymm_diagonal (θ μ)).minEigenvalue ≤ C * μ)
    (hmax_lb : ∀ᶠ μ in 𝓝[>] 0, c / μ ≤ (Matrix.isSymm_diagonal (θ μ)).maxEigenvalue) :
    Tendsto
      (fun μ ↦ (Matrix.isSymm_diagonal (fun i ↦ schurDiagScalar ρ δ (θ μ i))).minEigenvalue)
      (𝓝[>] 0) (𝓝 (ρ / (δ * ρ + 1))) ∧
    Tendsto
      (fun μ ↦ (Matrix.isSymm_diagonal (fun i ↦ schurDiagScalar ρ δ (θ μ i))).maxEigenvalue)
      (𝓝[>] 0) (𝓝 (1 / δ)) := by
  have hmin_pos : ∀ᶠ μ in 𝓝[>] 0, 0 < (Matrix.isSymm_diagonal (θ μ)).minEigenvalue :=
    hθ_pos.mono fun μ hμ ↦ by
      rw [minEigenvalue_diagonal_eq_inf']
      exact (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hμ i
  have hCμ : Tendsto (fun μ : ℝ ↦ C * μ) (𝓝[>] 0) (𝓝 0) := by
    have hid : Tendsto (fun μ : ℝ ↦ μ) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [mul_zero] using hid.const_mul C
  have hmin_nhds : Tendsto (fun μ ↦ (Matrix.isSymm_diagonal (θ μ)).minEigenvalue)
      (𝓝[>] 0) (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hCμ
      (hmin_pos.mono fun _ h ↦ h.le) hmin_ub
  have hmin : Tendsto (fun μ ↦ (Matrix.isSymm_diagonal (θ μ)).minEigenvalue)
      (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hmin_nhds, hmin_pos⟩
  have hinv_atTop : Tendsto (fun μ : ℝ ↦ c / μ) (𝓝[>] 0) atTop := by
    simp only [div_eq_mul_inv]
    exact Filter.Tendsto.const_mul_atTop hc tendsto_inv_nhdsGT_zero
  have hmax : Tendsto (fun μ ↦ (Matrix.isSymm_diagonal (θ μ)).maxEigenvalue)
      (𝓝[>] 0) atTop :=
    tendsto_atTop_mono' (𝓝[>] 0) hmax_lb hinv_atTop
  exact tendsto_schurDiagMatrix_minMaxEigenvalue hρ hδ hθ_pos hmin hmax

/-- Every complex eigenvalue $\eta \in \mathbb{C}$ of the preconditioned Schur matrix
$S(\Theta)^{-1} S(\widehat{\Theta})$ is real ($\eta.\mathrm{im} = 0$) and is realized by a nonzero
real eigenvector, so the real spectral enclosures apply to the entire complex spectrum. -/
theorem precondSchurMatrix_complex_eigenvalue_im_eq_zero {d₁ m₁ : ℕ}
    {H : Matrix (Fin d₁) (Fin d₁) ℝ} (hH : H.PosSemidef) (A : Matrix (Fin m₁) (Fin d₁) ℝ)
    {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ) {θ : Fin d₁ → ℝ} (hθ : ∀ i, 0 < θ i)
    (θHat : Fin d₁ → ℝ) {u : Fin d₁ ⊕ Fin m₁ → ℂ} (hu : u ≠ 0) {η : ℂ}
    (heig : (precondSchurMatrix H A ρ δ θ θHat).map Complex.ofReal *ᵥ u = η • u) :
    η.im = 0 ∧
      ∃ v : Fin d₁ ⊕ Fin m₁ → ℝ, v ≠ 0 ∧
        precondSchurMatrix H A ρ δ θ θHat *ᵥ v = η.re • v := by
  have him : η.im = 0 := by
    by_cases hη1 : η = 1
    · rw [hη1]; exact Complex.one_im
    · let S := separationSchurMatrix H A ρ δ θ
      let SHat := separationSchurMatrix H A ρ δ θHat
      have hdet : IsUnit S.det :=
        (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_separationSchurMatrix hH A hρ hδ hθ)
      have hSP : S * precondSchurMatrix H A ρ δ θ θHat = SHat := by
        rw [precondSchurMatrix_def, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet,
          Matrix.one_mul]
      have hmap_mul : S.map Complex.ofReal *
          (precondSchurMatrix H A ρ δ θ θHat).map Complex.ofReal = SHat.map Complex.ofReal := by
        rw [← hSP]; ext i k; simp [Matrix.mul_apply]
      have hgen : SHat.map Complex.ofReal *ᵥ u = η • (S.map Complex.ofReal *ᵥ u) := by
        rw [← hmap_mul, ← Matrix.mulVec_mulVec, heig, Matrix.mulVec_smul]
      let u₁ : Fin d₁ → ℂ := u ∘ Sum.inl
      let u₂ : Fin m₁ → ℂ := u ∘ Sum.inr
      have hrow2_eq : ∀ (θ' : Fin d₁ → ℝ) (j : Fin m₁),
          ((separationSchurMatrix H A ρ δ θ').map Complex.ofReal *ᵥ u) (Sum.inr j) =
            (A.map Complex.ofReal *ᵥ u₁) j - (δ : ℂ) * u₂ j := fun θ' j ↦ by
        simp [separationSchurMatrix_def, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
          Matrix.one_apply, apply_ite Complex.ofReal, u₁, u₂, sub_eq_add_neg]
      have hAu₁ : ∀ j : Fin m₁, (A.map Complex.ofReal *ᵥ u₁) j = (δ : ℂ) * u₂ j := fun j ↦ by
        have hj := congr_fun hgen (Sum.inr j)
        simp only [Pi.smul_apply, smul_eq_mul, S, SHat, hrow2_eq] at hj
        have hzero : (1 - η) * ((A.map Complex.ofReal *ᵥ u₁) j - (δ : ℂ) * u₂ j) = 0 := by
          linear_combination hj
        exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr (Ne.symm hη1)))
      have hδC : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδ.ne'
      have hu₂_eq : u₂ = ((1 / δ : ℝ) : ℂ) • (A.map Complex.ofReal *ᵥ u₁) := by
        ext j; simp only [Pi.smul_apply, smul_eq_mul, hAu₁ j, Complex.ofReal_div,
          Complex.ofReal_one]
        field_simp [hδC]
      have hu₁_ne : u₁ ≠ 0 := fun h0 ↦ hu (by
        have hu₂0 : u₂ = 0 := by rw [hu₂_eq, h0, Matrix.mulVec_zero, smul_zero]
        ext (i | j)
        · exact congr_fun h0 i
        · exact congr_fun hu₂0 j)
      let HA := precondCongruenceMatrix H A ρ δ θ
      let DA := dampingDiffA ρ δ θHat θ
      have hSu₁ : ∀ i : Fin d₁,
          (S.map Complex.ofReal *ᵥ u) (Sum.inl i) = (HA.map Complex.ofReal *ᵥ u₁) i := fun i ↦ by
        have hAT : (Aᵀ.map Complex.ofReal *ᵥ u₂) i =
            (((1 / δ) • (Aᵀ * A)).map Complex.ofReal *ᵥ u₁) i := by
          have hmul : Aᵀ.map Complex.ofReal * A.map Complex.ofReal =
              (Aᵀ * A).map Complex.ofReal := by ext r c; simp [Matrix.mul_apply]
          rw [hu₂_eq, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hmul]
          simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
        have h1 : (S.map Complex.ofReal *ᵥ u) (Sum.inl i) =
            ((H + ρ • 1 + Matrix.diagonal (fun l ↦ (δ + (θ l + ρ)⁻¹)⁻¹)).map
              Complex.ofReal *ᵥ u₁) i + (Aᵀ.map Complex.ofReal *ᵥ u₂) i := by
          simp [S, separationSchurMatrix_def, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
            u₁, u₂]
        rw [h1, hAT]
        simp [HA, precondCongruenceMatrix_def, schurDiagScalar_def, Matrix.mulVec, dotProduct,
          Matrix.diagonal_apply, Matrix.one_apply, add_mul, Finset.sum_add_distrib]
        ring
      have hdiff : ∀ i : Fin d₁,
          (SHat.map Complex.ofReal *ᵥ u) (Sum.inl i) - (S.map Complex.ofReal *ᵥ u) (Sum.inl i) =
            (DA.map Complex.ofReal *ᵥ u₁) i := fun i ↦ by
        simp only [S, SHat, separationSchurMatrix_def, DA, dampingDiffA_def, Matrix.mulVec,
          dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
          Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply,
          smul_eq_mul, Complex.ofReal_add, Complex.ofReal_mul, u₁]
        rw [add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        split_ifs <;> simp [schurDiagScalar_def]; ring
      have hDA_eq : DA.map Complex.ofReal *ᵥ u₁ = (η - 1) • (HA.map Complex.ofReal *ᵥ u₁) := by
        ext i; have hi := congr_fun hgen (Sum.inl i)
        simp only [Pi.smul_apply, smul_eq_mul] at hi ⊢
        rw [← hdiff i, hi, hSu₁ i]; ring
      have hquad : (Matrix.complexQuadForm DA u₁ : ℂ) =
          (η - 1) * (Matrix.complexQuadForm HA u₁ : ℂ) := by
        rw [← (isSymm_dampingDiffA ρ δ θHat θ).star_dotProduct_map_ofReal_mulVec_eq_ofReal u₁,
          ← (isSymm_precondCongruenceMatrix hH.isHermitian.isSymm A ρ δ θ
            ).star_dotProduct_map_ofReal_mulVec_eq_ofReal u₁,
          hDA_eq, dotProduct_smul, smul_eq_mul]
      have hHA_pos : 0 < Matrix.complexQuadForm HA u₁ :=
        (posDef_precondCongruenceMatrix hH A hρ hδ hθ).complexQuadForm_pos hu₁_ne
      have him_eq := congrArg Complex.im hquad
      simp only [Complex.ofReal_im, Complex.mul_im, Complex.sub_im, Complex.one_im, sub_zero,
        mul_zero, zero_add, Complex.ofReal_re] at him_eq
      exact (mul_eq_zero.mp him_eq.symm).resolve_right hHA_pos.ne'
  refine ⟨him, ?_⟩
  have hη_re : (η.re : ℂ) = η := Complex.ext rfl him.symm
  let P := precondSchurMatrix H A ρ δ θ θHat
  let uRe : Fin d₁ ⊕ Fin m₁ → ℝ := fun k ↦ (u k).re
  let uIm : Fin d₁ ⊕ Fin m₁ → ℝ := fun k ↦ (u k).im
  have heig_re : P *ᵥ uRe = η.re • uRe := by
    ext k; have hk := congrArg Complex.re (congr_fun heig k)
    rw [← hη_re] at hk
    simpa [P, Matrix.mulVec, dotProduct, uRe] using hk
  have heig_im : P *ᵥ uIm = η.re • uIm := by
    ext k; have hk := congrArg Complex.im (congr_fun heig k)
    rw [← hη_re] at hk
    simpa [P, Matrix.mulVec, dotProduct, uIm] using hk
  by_cases hre : uRe = 0
  · refine ⟨uIm, fun him0 ↦ hu ?_, heig_im⟩
    ext k; exact Complex.ext (congr_fun hre k) (congr_fun him0 k)
  · exact ⟨uRe, hre, heig_re⟩

end MatrixClusteringLimit

/-! ### 6. Algorithm 2 to Algorithm 3 Inner-to-Outer Stopping Bridge -/

section InnerOuterBridge

/-- Pointwise bound on the regularized natural residual norm at any interior-point iterate
$(x, y, s)$ with $x_{\mathcal{C}} \ge 0$ and $s \ge 0$ in terms of the regularized dual residual,
regularized primal residual, and complementarity sum. -/
theorem norm_regNaturalResidual_le_of_ipm_iter {dFree dPos m : ℕ}
    (H : Matrix (Fin dFree ⊕ Fin dPos) (Fin dFree ⊕ Fin dPos) ℝ)
    (g : PrimalSpace dFree dPos)
    (A : Matrix (Fin m) (Fin dFree ⊕ Fin dPos) ℝ)
    (b : DualSpace m) (ρ δ : ℝ)
    (zk : PrimalDualSpace dFree dPos m)
    (x : PrimalSpace dFree dPos) (y : DualSpace m) (s : Fin dPos → ℝ)
    (hxs : ∀ i : Fin dPos, 0 ≤ x (Sum.inr i) ∧ 0 ≤ s i) :
    let ξd : PrimalSpace dFree dPos :=
      (H + ρ • 1).toEuclideanLin x + (g - ρ • zk.ofLp.1) - Aᵀ.toEuclideanLin y -
        WithLp.toLp 2 (Sum.elim (0 : Fin dFree → ℝ) s)
    let ξp : DualSpace m := A.toEuclideanLin x + δ • (y - zk.ofLp.2) - b
    ‖regNaturalResidual H g A b ρ δ zk (WithLp.toLp 2 (x, y))‖ ≤
      Real.sqrt (∑ i : Fin dPos, x (Sum.inr i) * s i) + ‖ξd‖ + ‖ξp‖ := by
  intro ξd ξp
  let z : PrimalDualSpace dFree dPos m := WithLp.toLp 2 (x, y)
  let sVec : PrimalDualSpace dFree dPos m :=
    WithLp.toLp 2 (WithLp.toLp 2 (Sum.elim (0 : Fin dFree → ℝ) s), 0)
  let errVec : PrimalDualSpace dFree dPos m := WithLp.toLp 2 (ξd, ξp)
  let q₁ : PrimalDualSpace dFree dPos m := z - sVec
  let q₂ : PrimalDualSpace dFree dPos m :=
    z - (saddleAffineMap H g A b z + regMetricOp dFree dPos m ρ δ (z - zk))
  have hHp : (H + ρ • 1).toEuclideanLin x = H.toEuclideanLin x + ρ • x := by
    apply PiLp.ext; intro k
    simp [Matrix.toLpLin_apply]
  have hq : q₁ - q₂ = errVec := by
    apply WithLp.ofLp_injective 2; apply Prod.ext
    · apply PiLp.ext; rintro (i | i) <;>
        (simp only [q₁, q₂, z, sVec, errVec, ξd, hHp, saddleAffineMap_apply, regMetricOp_apply,
          WithLp.ofLp_sub, WithLp.ofLp_add, Prod.fst_sub, Prod.fst_add,
          PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          Sum.elim_inl, Sum.elim_inr, Pi.zero_apply]; ring)
    · apply PiLp.ext; intro j
      simp only [q₁, q₂, z, sVec, errVec, ξp, saddleAffineMap_apply, regMetricOp_apply,
        WithLp.ofLp_sub, WithLp.ofLp_add, Prod.snd_sub, Prod.snd_add,
        PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul]
      ring
  have hcomp_bound : ‖z - projPrimalDualDomain dFree dPos m q₁‖ ≤
      Real.sqrt (∑ i : Fin dPos, x (Sum.inr i) * s i) := by
    rw [← Real.sqrt_sq (norm_nonneg _)]
    refine Real.sqrt_le_sqrt ?_
    rw [WithLp.prod_norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fintype.sum_sum_type]
    have hfst_inl : ∑ i : Fin dFree,
        ‖(WithLp.fst (z - projPrimalDualDomain dFree dPos m q₁)).ofLp (Sum.inl i)‖ ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      change ‖z.ofLp.1 (Sum.inl i) -
        (projPrimalDualDomain dFree dPos m q₁).ofLp.1 (Sum.inl i)‖ ^ 2 = 0
      rw [projPrimalDualDomain_apply_inl]
      simp [z, q₁, sVec]
    have hsnd : ‖WithLp.snd (z - projPrimalDualDomain dFree dPos m q₁)‖ ^ 2 = 0 := by
      have h0 : WithLp.snd (z - projPrimalDualDomain dFree dPos m q₁) = 0 := by
        apply PiLp.ext; intro j
        change z.ofLp.2 j - (projPrimalDualDomain dFree dPos m q₁).ofLp.2 j = 0
        rw [projPrimalDualDomain_apply_snd]
        simp [z, q₁, sVec]
      rw [h0, norm_zero, zero_pow two_ne_zero]
    rw [hfst_inl, zero_add, hsnd, add_zero]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hcoord : (WithLp.fst (z - projPrimalDualDomain dFree dPos m q₁)).ofLp (Sum.inr i) =
        min (x (Sum.inr i)) (s i) := by
      change (z - projPrimalDualDomain dFree dPos m q₁).ofLp.1 (Sum.inr i) =
        min (x (Sum.inr i)) (s i)
      rw [WithLp.ofLp_sub, Prod.fst_sub, PiLp.sub_apply, projPrimalDualDomain_apply_inr]
      simp only [z, q₁, sVec, WithLp.ofLp_sub, Prod.fst_sub, PiLp.sub_apply, Sum.elim_inr]
      rcases le_total (s i) (x (Sum.inr i)) with hle | hle
      · rw [max_eq_right (sub_nonneg.mpr hle), min_eq_right hle]; ring
      · rw [max_eq_left (sub_nonpos.mpr hle), min_eq_left hle, sub_zero]
    rw [hcoord, Real.norm_eq_abs, sq_abs]
    have hm0 : 0 ≤ min (x (Sum.inr i)) (s i) := le_min (hxs i).1 (hxs i).2
    nlinarith [min_le_left (x (Sum.inr i)) (s i), min_le_right (x (Sum.inr i)) (s i)]
  have herr_bound : ‖projPrimalDualDomain dFree dPos m q₁ -
      projPrimalDualDomain dFree dPos m q₂‖ ≤ ‖ξd‖ + ‖ξp‖ := by
    calc ‖projPrimalDualDomain dFree dPos m q₁ - projPrimalDualDomain dFree dPos m q₂‖
        ≤ ‖q₁ - q₂‖ := norm_projPrimalDualDomain_sub_le dFree dPos m q₁ q₂
      _ = ‖errVec‖ := by rw [hq]
      _ ≤ ‖ξd‖ + ‖ξp‖ := by
          have hsq : ‖errVec‖ ^ 2 ≤ (‖ξd‖ + ‖ξp‖) ^ 2 := by
            rw [WithLp.prod_norm_sq_eq_of_L2]
            change ‖ξd‖ ^ 2 + ‖ξp‖ ^ 2 ≤ (‖ξd‖ + ‖ξp‖) ^ 2
            nlinarith [norm_nonneg ξd, norm_nonneg ξp]
          nlinarith [norm_nonneg errVec, norm_nonneg ξd, norm_nonneg ξp]
  have hsplit : regNaturalResidual H g A b ρ δ zk z =
      (z - projPrimalDualDomain dFree dPos m q₁) +
        (projPrimalDualDomain dFree dPos m q₁ - projPrimalDualDomain dFree dPos m q₂) := by
    rw [regNaturalResidual_apply]; dsimp only [q₂]; abel
  calc ‖regNaturalResidual H g A b ρ δ zk z‖
      ≤ ‖z - projPrimalDualDomain dFree dPos m q₁‖ +
          ‖projPrimalDualDomain dFree dPos m q₁ - projPrimalDualDomain dFree dPos m q₂‖ := by
        rw [hsplit]; exact norm_add_le _ _
    _ ≤ Real.sqrt (∑ i : Fin dPos, x (Sum.inr i) * s i) + ‖ξd‖ + ‖ξp‖ := by linarith

/-- Along any inner IPM sequence driving complementarity and regularized primal/dual residuals to
zero, `‖regNaturalResidual H g A b ρ δ zk (z j)‖ → 0` and `(z j)` converges to the exact proximal
point `saddleProxOp H g A b ρ δ zk`. -/
theorem tendsto_regNaturalResidual_zero_of_ipm {dFree dPos m : ℕ}
    {H : Matrix (Fin dFree ⊕ Fin dPos) (Fin dFree ⊕ Fin dPos) ℝ} (hH : H.PosSemidef)
    (g : PrimalSpace dFree dPos) (A : Matrix (Fin m) (Fin dFree ⊕ Fin dPos) ℝ)
    (b : DualSpace m) {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ)
    (zk : PrimalDualSpace dFree dPos m)
    {x : ℕ → PrimalSpace dFree dPos} {y : ℕ → DualSpace m} {s : ℕ → Fin dPos → ℝ}
    (hxs : ∀ j i, 0 ≤ x j (Sum.inr i) ∧ 0 ≤ s j i)
    (hcomp : Tendsto (fun j ↦ ∑ i : Fin dPos, x j (Sum.inr i) * s j i) atTop (𝓝 0))
    (hprim : Tendsto (fun j ↦ A.toEuclideanLin (x j) + δ • (y j - zk.ofLp.2) - b) atTop (𝓝 0))
    (hdual : Tendsto (fun j ↦
      (H + ρ • 1).toEuclideanLin (x j) + (g - ρ • zk.ofLp.1) - Aᵀ.toEuclideanLin (y j) -
        WithLp.toLp 2 (Sum.elim (0 : Fin dFree → ℝ) (s j))) atTop (𝓝 0)) :
    Tendsto (fun j ↦ ‖regNaturalResidual H g A b ρ δ zk (WithLp.toLp 2 (x j, y j))‖)
      atTop (𝓝 0) ∧
    Tendsto (fun j ↦ (WithLp.toLp 2 (x j, y j) : PrimalDualSpace dFree dPos m))
      atTop (𝓝 (saddleProxOp H g A b ρ δ zk)) := by
  have hsqrt : Tendsto (fun j ↦ Real.sqrt (∑ i : Fin dPos, x j (Sum.inr i) * s j i))
      atTop (𝓝 0) := by
    have h0 := (Real.continuous_sqrt.tendsto 0).comp hcomp
    rwa [Real.sqrt_zero] at h0
  have hupp : Tendsto (fun j ↦
      Real.sqrt (∑ i : Fin dPos, x j (Sum.inr i) * s j i) +
      ‖(H + ρ • 1).toEuclideanLin (x j) + (g - ρ • zk.ofLp.1) - Aᵀ.toEuclideanLin (y j) -
        WithLp.toLp 2 (Sum.elim (0 : Fin dFree → ℝ) (s j))‖ +
      ‖A.toEuclideanLin (x j) + δ • (y j - zk.ofLp.2) - b‖) atTop (𝓝 0) := by
    simpa only [add_zero] using
      (hsqrt.add (tendsto_zero_iff_norm_tendsto_zero.mp hdual)).add
        (tendsto_zero_iff_norm_tendsto_zero.mp hprim)
  have hres : Tendsto
      (fun j ↦ ‖regNaturalResidual H g A b ρ δ zk (WithLp.toLp 2 (x j, y j))‖) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupp
      (fun _ ↦ norm_nonneg _)
      (fun j ↦ norm_regNaturalResidual_le_of_ipm_iter H g A b ρ δ zk (x j) (y j) (s j) (hxs j))
  let C : ℝ := (min ρ δ + 2 + ‖saddleLinearMap H A + regMetricOp dFree dPos m ρ δ‖) / min ρ δ
  have hdist : Tendsto
      (fun j ↦ ‖(WithLp.toLp 2 (x j, y j) : PrimalDualSpace dFree dPos m) -
        saddleProxOp H g A b ρ δ zk‖) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [mul_zero] using hres.const_mul C)
      (fun _ ↦ norm_nonneg _)
      (fun j ↦ norm_sub_saddleProxOp_le_regNaturalResidual hH g A b hρ hδ zk _)
  exact ⟨hres, tendsto_iff_norm_sub_tendsto_zero.mpr hdist⟩

/-- Finite inner-loop stopping guarantee: whenever the current outer iterate $z_k$ satisfies
`naturalResidual H g A b zk ≠ 0` (in particular whenever `‖naturalResidual H g A b zk‖ > tol ≥ 0`),
any convergent inner IPM sequence attains the strict stopping inequality
`‖regNaturalResidual H g A b ρ δ zk (z J)‖ < c * min 1 ‖z J - zk‖` at a finite inner iteration
$J \in \mathbb{N}$ for every $c > 0$. -/
theorem exists_inner_ipm_iter_satisfying_stopping_condition {dFree dPos m : ℕ}
    {H : Matrix (Fin dFree ⊕ Fin dPos) (Fin dFree ⊕ Fin dPos) ℝ} (hH : H.PosSemidef)
    (g : PrimalSpace dFree dPos) (A : Matrix (Fin m) (Fin dFree ⊕ Fin dPos) ℝ)
    (b : DualSpace m) {ρ δ c : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ) (hc : 0 < c)
    {zk : PrimalDualSpace dFree dPos m} (hzk : naturalResidual H g A b zk ≠ 0)
    {x : ℕ → PrimalSpace dFree dPos} {y : ℕ → DualSpace m} {s : ℕ → Fin dPos → ℝ}
    (hxs : ∀ j i, 0 ≤ x j (Sum.inr i) ∧ 0 ≤ s j i)
    (hcomp : Tendsto (fun j ↦ ∑ i : Fin dPos, x j (Sum.inr i) * s j i) atTop (𝓝 0))
    (hprim : Tendsto (fun j ↦ A.toEuclideanLin (x j) + δ • (y j - zk.ofLp.2) - b) atTop (𝓝 0))
    (hdual : Tendsto (fun j ↦
      (H + ρ • 1).toEuclideanLin (x j) + (g - ρ • zk.ofLp.1) - Aᵀ.toEuclideanLin (y j) -
        WithLp.toLp 2 (Sum.elim (0 : Fin dFree → ℝ) (s j))) atTop (𝓝 0)) :
    ∃ J : ℕ,
      let zJ : PrimalDualSpace dFree dPos m := WithLp.toLp 2 (x J, y J)
      ‖regNaturalResidual H g A b ρ δ zk zJ‖ < c * min 1 ‖zJ - zk‖ := by
  obtain ⟨hres, hz_tend⟩ :=
    tendsto_regNaturalResidual_zero_of_ipm hH g A b hρ hδ zk hxs hcomp hprim hdual
  have hzk_not_zero : zk ∉ MonotoneOperator.zeroSet (saddleOperator H g A b) :=
    fun hmem ↦ hzk ((naturalResidual_eq_zero_iff H g A b zk).mpr hmem)
  have hne_prox : saddleProxOp H g A b ρ δ zk ≠ zk :=
    fun hfix ↦ hzk_not_zero ((isFixedPt_saddleProxOp_iff hH g A b hρ hδ zk).mp hfix)
  have hpos_lim : 0 < c * min 1 ‖saddleProxOp H g A b ρ δ zk - zk‖ :=
    mul_pos hc (lt_min zero_lt_one (norm_sub_pos_iff.mpr hne_prox))
  have hrhs_tend : Tendsto
      (fun j ↦ c * min 1 ‖(WithLp.toLp 2 (x j, y j) : PrimalDualSpace dFree dPos m) - zk‖)
      atTop (𝓝 (c * min 1 ‖saddleProxOp H g A b ρ δ zk - zk‖)) :=
    (tendsto_const_nhds.min (hz_tend.sub_const zk).norm).const_mul c
  have hev : ∀ᶠ j in atTop,
      ‖regNaturalResidual H g A b ρ δ zk (WithLp.toLp 2 (x j, y j))‖ <
        c * min 1 ‖(WithLp.toLp 2 (x j, y j) : PrimalDualSpace dFree dPos m) - zk‖ := by
    have h1 := hres.eventually (gt_mem_nhds (half_pos hpos_lim))
    have h2 := hrhs_tend.eventually (lt_mem_nhds (half_lt_self hpos_lim))
    exact (h1.and h2).mono fun j ⟨hj1, hj2⟩ ↦ hj1.trans hj2
  exact hev.exists

private lemma exists_regIPM_newtonDirection {d₁ m₁ : ℕ}
    {H : Matrix (Fin d₁) (Fin d₁) ℝ} (hH : H.PosSemidef)
    (g : EuclideanSpace ℝ (Fin d₁)) (A : Matrix (Fin m₁) (Fin d₁) ℝ)
    (b : EuclideanSpace ℝ (Fin m₁)) {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ)
    (xk : EuclideanSpace ℝ (Fin d₁)) (yk : EuclideanSpace ℝ (Fin m₁)) (σ : ℝ)
    {x s : EuclideanSpace ℝ (Fin d₁)} (y : EuclideanSpace ℝ (Fin m₁))
    (hx : ∀ i : Fin d₁, 0 < x i) (hs : ∀ i : Fin d₁, 0 < s i) :
    ∃ (dx : EuclideanSpace ℝ (Fin d₁)) (dy : EuclideanSpace ℝ (Fin m₁))
      (ds : EuclideanSpace ℝ (Fin d₁)),
      (H + ρ • 1).toEuclideanLin dx - Aᵀ.toEuclideanLin dy - ds =
        -((H + ρ • 1).toEuclideanLin x + (g - ρ • xk) - Aᵀ.toEuclideanLin y - s) ∧
      A.toEuclideanLin dx + δ • dy = -(A.toEuclideanLin x + δ • (y - yk) - b) ∧
      (∀ i : Fin d₁,
        s i * dx i + x i * ds i =
          σ * (if d₁ = 0 then 0 else ⟪x, s⟫_ℝ / (d₁ : ℝ)) - x i * s i) := by
  let θ : Fin d₁ → ℝ := fun i ↦ s i / x i
  have htop : (H + ρ • 1 + Matrix.diagonal θ).PosDef :=
    (Matrix.PosDef.posSemidef_add hH (Matrix.PosDef.one.smul hρ)).add_posSemidef
      (Matrix.PosSemidef.diagonal fun i ↦ div_nonneg (hs i).le (hx i).le)
  have hbot : (δ • (1 : Matrix (Fin m₁) (Fin m₁) ℝ)).PosDef := Matrix.PosDef.one.smul hδ
  have hM_unit : IsUnit (stdNewtonMatrix H A ρ δ θ) := by
    have heq : stdNewtonMatrix H A ρ δ θ =
        Matrix.stabilizedSaddleMatrix (H + ρ • 1 + Matrix.diagonal θ) A (δ • 1) := by
      rw [stdNewtonMatrix_def, Matrix.stabilizedSaddleMatrix_def]
    rw [heq]
    exact Matrix.isUnit_stabilizedSaddleMatrix_of_posDef htop hbot.posSemidef
      fun q _ hSq ↦ hbot.mulVec_injective (by simpa using hSq)
  have hM_det : IsUnit (stdNewtonMatrix H A ρ δ θ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hM_unit
  let μ : ℝ := if d₁ = 0 then 0 else ⟪x, s⟫_ℝ / (d₁ : ℝ)
  set rD := (H + ρ • 1).toEuclideanLin x + (g - ρ • xk) - Aᵀ.toEuclideanLin y - s
  set rP := A.toEuclideanLin x + δ • (y - yk) - b
  let ξc : Fin d₁ → ℝ := fun i ↦ σ * μ - x i * s i
  let rhs₁ : Fin d₁ → ℝ := fun i ↦ -rD i + (x i)⁻¹ * ξc i; let rhs₂ : Fin m₁ → ℝ := fun j ↦ -rP j
  let w := (stdNewtonMatrix H A ρ δ θ)⁻¹ *ᵥ Sum.elim rhs₁ rhs₂
  let dxVec : Fin d₁ → ℝ := w ∘ Sum.inl; let dyVec : Fin m₁ → ℝ := -(w ∘ Sum.inr)
  let dsVec : Fin d₁ → ℝ := fun i ↦ (x i)⁻¹ * ξc i - θ i * dxVec i
  have hw_eq : Sum.elim dxVec (-dyVec) = w := by ext (i | j) <;> simp [dxVec, dyVec]
  have hMw : stdNewtonMatrix H A ρ δ θ *ᵥ Sum.elim dxVec (-dyVec) = Sum.elim rhs₁ rhs₂ := by
    rw [hw_eq, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hM_det, Matrix.one_mulVec]
  rw [stdNewtonMatrix_def, Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr] at hMw
  refine ⟨WithLp.toLp 2 dxVec, WithLp.toLp 2 dyVec, WithLp.toLp 2 dsVec, ?_, ?_, ?_⟩
  · ext i; have hi := congr_fun hMw (Sum.inl i)
    simp only [Sum.elim_inl, Matrix.add_mulVec, Matrix.mulVec_diagonal, Matrix.mulVec_neg,
      Pi.add_apply, Pi.neg_apply, rhs₁] at hi
    simp only [Matrix.toLpLin_apply, Matrix.add_mulVec, Pi.add_apply, PiLp.sub_apply,
      PiLp.neg_apply, dsVec]
    linarith
  · ext j; have hj := congr_fun hMw (Sum.inr j)
    simp only [Sum.elim_inr, Matrix.neg_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.mulVec_neg, neg_neg, Pi.add_apply, Pi.smul_apply, smul_eq_mul, rhs₂] at hj
    simp only [Matrix.toLpLin_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul]
    linarith
  · intro i
    have hxi : x i ≠ 0 := (hx i).ne'
    change s i * dxVec i + x i * ((x i)⁻¹ * ξc i - (s i / x i) * dxVec i) = ξc i
    field_simp [hxi]; ring

/-- Unconditional inner-to-outer stopping guarantee for any maximum-step regularized IPM sequence
on an all-nonnegative convex QP (`dFree = 0`): without assuming any external step-size lower bound,
every maximum-step trajectory in $\mathcal{N}_k$ reaches the outer proximal stopping condition in
finitely many inner iterations whenever $r(z_k) \neq 0$. -/
theorem exists_regIPM_iter_satisfying_stopping_condition {d₁ m₁ : ℕ}
    {H : Matrix (Fin d₁) (Fin d₁) ℝ} (hH : H.PosSemidef)
    (g : Fin d₁ → ℝ) (A : Matrix (Fin m₁) (Fin d₁) ℝ) (b : Fin m₁ → ℝ)
    {ρ δ σr gammaBar gammaUnder gammaP gammaD σ sigmaBar : ℝ}
    (hρ : 0 < ρ) (hδ : 0 < δ) (hσr : 0 < σr)
    (hγU0 : 0 < gammaUnder) (hγU1 : gammaUnder < 1) (hγB1 : 1 < gammaBar)
    (hσ0 : 0 < σ) (hσσ : σ < sigmaBar) (hσBar1 : sigmaBar < 1)
    (k : ℕ) {zk : PrimalDualSpace 0 d₁ m₁}
    (hzk : naturalResidual (nonnegQPMatrixH H) (nonnegQPVecG g)
      (nonnegQPMatrixA A) (nonnegQPVecB b) zk ≠ 0)
    {x s dx ds : ℕ → EuclideanSpace ℝ (Fin d₁)} {y dy : ℕ → EuclideanSpace ℝ (Fin m₁)}
    {α : ℕ → ℝ}
    (hx0_nn : ∀ i : Fin d₁, 0 ≤ x 0 i ∧ 0 ≤ s 0 i)
    (hnbhd0 : InRegCentralPathNbhd H (WithLp.toLp 2 g) A (WithLp.toLp 2 b) ρ δ
      (WithLp.toLp 2 (zk.ofLp.1.ofLp ∘ Sum.inr)) zk.ofLp.2
      gammaBar gammaUnder gammaP gammaD (x 0) (y 0) (s 0))
    (hstep : ∀ j : ℕ,
      (⟪x j, s j⟫_ℝ = 0 ∧ x (j + 1) = x j ∧ y (j + 1) = y j ∧ s (j + 1) = s j ∧ α j = 1) ∨
      (0 < ⟪x j, s j⟫_ℝ ∧
        IsGreatest
          (validIPMStepSet H (WithLp.toLp 2 g) A (WithLp.toLp 2 b) ρ δ
            (WithLp.toLp 2 (zk.ofLp.1.ofLp ∘ Sum.inr)) zk.ofLp.2
            gammaBar gammaUnder gammaP gammaD σ sigmaBar
            (x j) (y j) (s j) (dx j) (dy j) (ds j))
          (α j) ∧
        ipmTrialPoint (x j) (y j) (s j) (dx j) (dy j) (ds j) (α j) =
          (x (j + 1), y (j + 1), s (j + 1)))) :
    ∃ J : ℕ,
      let zJ : PrimalDualSpace 0 d₁ m₁ :=
        WithLp.toLp 2 (WithLp.toLp 2 (Sum.elim Fin.elim0 (x J).ofLp), y J)
      let τ₁ : ℝ := min ρ δ + 2 +
        ‖saddleLinearMap (nonnegQPMatrixH H) (nonnegQPMatrixA A) + regMetricOp 0 d₁ m₁ ρ δ‖
      ‖regNaturalResidual (nonnegQPMatrixH H) (nonnegQPVecG g)
          (nonnegQPMatrixA A) (nonnegQPVecB b) ρ δ zk zJ‖ <
        (min ρ δ / τ₁) * σr ^ k * min 1 ‖zJ - zk‖ := by
  have hpoly := regIPM_polynomial_convergence hH (WithLp.toLp 2 g) A (WithLp.toLp 2 b) hρ hδ
    (WithLp.toLp 2 (zk.ofLp.1.ofLp ∘ Sum.inr)) zk.ofLp.2
    hγU0 hγU1 hγB1 hσ0 hσσ hσBar1 hx0_nn hnbhd0 hstep
  obtain ⟨_, _, _, _, _, hcomp0, hprim0, hdual0⟩ := hpoly
  have hxs : ∀ j : ℕ, ∀ i : Fin d₁, 0 ≤ x j i ∧ 0 ≤ s j i := by
    intro j
    induction j with
    | zero => exact hx0_nn
    | succ j ih =>
      rcases hstep j with ⟨_, hxj, _, hsj, _⟩ | ⟨_, hgreat, htrial⟩
      · rw [hxj, hsj]; exact ih
      · have hxj1 : (ipmTrialPoint (x j) (y j) (s j) (dx j) (dy j) (ds j) (α j)).1 = x (j + 1) :=
          congrArg Prod.fst htrial
        have hsj1 : (ipmTrialPoint (x j) (y j) (s j) (dx j) (dy j) (ds j) (α j)).2.2 = s (j + 1) :=
          congrArg (Prod.snd ∘ Prod.snd) htrial
        have hnn := (mem_validIPMStepSet_iff.mp hgreat.1).1
        rwa [hxj1, hsj1] at hnn
  have hH' : (nonnegQPMatrixH H).PosSemidef := (posSemidef_nonnegQPMatrixH_iff H).mpr hH
  let τ₁ : ℝ := min ρ δ + 2 +
    ‖saddleLinearMap (nonnegQPMatrixH H) (nonnegQPMatrixA A) + regMetricOp 0 d₁ m₁ ρ δ‖
  have hmin_pos : 0 < min ρ δ := lt_min hρ hδ
  have hc_pos : 0 < (min ρ δ / τ₁) * σr ^ k := by positivity
  have hcomp : Tendsto
      (fun j ↦ ∑ i : Fin d₁,
        (WithLp.toLp 2 (Sum.elim Fin.elim0 (x j).ofLp) : PrimalSpace 0 d₁) (Sum.inr i) * s j i)
      atTop (𝓝 0) :=
    hcomp0.congr fun j ↦ by
      rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have hprim : Tendsto (fun j ↦
      (nonnegQPMatrixA A).toEuclideanLin (WithLp.toLp 2 (Sum.elim Fin.elim0 (x j).ofLp)) +
        δ • (y j - zk.ofLp.2) - nonnegQPVecB b) atTop (𝓝 0) :=
    hprim0.congr fun j ↦ by
      apply PiLp.ext; intro l
      simp [nonnegQPMatrixA_def, nonnegQPVecB_def, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  have hdual : Tendsto (fun j ↦
      (nonnegQPMatrixH H + ρ • 1).toEuclideanLin (WithLp.toLp 2 (Sum.elim Fin.elim0 (x j).ofLp)) +
        (nonnegQPVecG g - ρ • zk.ofLp.1) - (nonnegQPMatrixA A)ᵀ.toEuclideanLin (y j) -
        WithLp.toLp 2 (Sum.elim (0 : Fin 0 → ℝ) (s j).ofLp)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine (tendsto_zero_iff_norm_tendsto_zero.mp hdual0).congr fun j ↦ ?_
    have hsq :
        ‖(H + ρ • 1).toEuclideanLin (x j) +
          (WithLp.toLp 2 g - ρ • WithLp.toLp 2 (zk.ofLp.1.ofLp ∘ Sum.inr)) -
          Aᵀ.toEuclideanLin (y j) - s j‖ ^ 2 =
        ‖(nonnegQPMatrixH H + ρ • 1).toEuclideanLin
            (WithLp.toLp 2 (Sum.elim Fin.elim0 (x j).ofLp)) +
          (nonnegQPVecG g - ρ • zk.ofLp.1) - (nonnegQPMatrixA A)ᵀ.toEuclideanLin (y j) -
          WithLp.toLp 2 (Sum.elim (0 : Fin 0 → ℝ) (s j).ofLp)‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fintype.sum_sum_type]
      simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 2
      simp [nonnegQPMatrixH_def, nonnegQPVecG_def, nonnegQPMatrixA_def, Matrix.toLpLin_apply,
        Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  exact exists_inner_ipm_iter_satisfying_stopping_condition hH' (nonnegQPVecG g)
    (nonnegQPMatrixA A) (nonnegQPVecB b) hρ hδ hc_pos hzk
    (x := fun j ↦ WithLp.toLp 2 (Sum.elim Fin.elim0 (x j).ofLp))
    (y := y) (s := fun j ↦ (s j).ofLp) hxs hcomp hprim hdual

/-- Complete inner-trajectory existence and finite termination from any initial neighborhood point:
given any nonnegative initial triple $(x_0, y_0, s_0) \in \mathcal{N}_k$ at a non-optimal outer
iterate $z_k$, solving the regularized Newton system and taking the maximum valid stepsize at each
inner iteration constructs a well-defined sequence reaching the outer proximal stopping condition in
finitely many inner iterations. -/
theorem exists_regIPM_trajectory_satisfying_stopping_condition {d₁ m₁ : ℕ}
    {H : Matrix (Fin d₁) (Fin d₁) ℝ} (hH : H.PosSemidef)
    (g : Fin d₁ → ℝ) (A : Matrix (Fin m₁) (Fin d₁) ℝ) (b : Fin m₁ → ℝ)
    {ρ δ σr gammaBar gammaUnder gammaP gammaD σ sigmaBar : ℝ}
    (hρ : 0 < ρ) (hδ : 0 < δ) (hσr : 0 < σr)
    (hγU0 : 0 < gammaUnder) (hγU1 : gammaUnder < 1) (hγB1 : 1 < gammaBar)
    (hσ0 : 0 < σ) (hσσ : σ < sigmaBar) (hσBar1 : sigmaBar < 1)
    (k : ℕ) {zk : PrimalDualSpace 0 d₁ m₁}
    (hzk : naturalResidual (nonnegQPMatrixH H) (nonnegQPVecG g)
      (nonnegQPMatrixA A) (nonnegQPVecB b) zk ≠ 0)
    (x₀ : EuclideanSpace ℝ (Fin d₁)) (y₀ : EuclideanSpace ℝ (Fin m₁))
    (s₀ : EuclideanSpace ℝ (Fin d₁))
    (hx₀_nn : ∀ i : Fin d₁, 0 ≤ x₀ i ∧ 0 ≤ s₀ i)
    (hnbhd₀ : InRegCentralPathNbhd H (WithLp.toLp 2 g) A (WithLp.toLp 2 b) ρ δ
      (WithLp.toLp 2 (zk.ofLp.1.ofLp ∘ Sum.inr)) zk.ofLp.2
      gammaBar gammaUnder gammaP gammaD x₀ y₀ s₀) :
    ∃ (x s dx ds : ℕ → EuclideanSpace ℝ (Fin d₁)) (y dy : ℕ → EuclideanSpace ℝ (Fin m₁))
      (α : ℕ → ℝ) (J : ℕ),
      x 0 = x₀ ∧ y 0 = y₀ ∧ s 0 = s₀ ∧
      (∀ j : ℕ,
        (⟪x j, s j⟫_ℝ = 0 ∧ x (j + 1) = x j ∧ y (j + 1) = y j ∧ s (j + 1) = s j ∧ α j = 1) ∨
        (0 < ⟪x j, s j⟫_ℝ ∧
          IsGreatest
            (validIPMStepSet H (WithLp.toLp 2 g) A (WithLp.toLp 2 b) ρ δ
              (WithLp.toLp 2 (zk.ofLp.1.ofLp ∘ Sum.inr)) zk.ofLp.2
              gammaBar gammaUnder gammaP gammaD σ sigmaBar
              (x j) (y j) (s j) (dx j) (dy j) (ds j))
            (α j) ∧
          ipmTrialPoint (x j) (y j) (s j) (dx j) (dy j) (ds j) (α j) =
            (x (j + 1), y (j + 1), s (j + 1)))) ∧
      let zJ : PrimalDualSpace 0 d₁ m₁ :=
        WithLp.toLp 2 (WithLp.toLp 2 (Sum.elim Fin.elim0 (x J).ofLp), y J)
      let τ₁ : ℝ := min ρ δ + 2 +
        ‖saddleLinearMap (nonnegQPMatrixH H) (nonnegQPMatrixA A) + regMetricOp 0 d₁ m₁ ρ δ‖
      ‖regNaturalResidual (nonnegQPMatrixH H) (nonnegQPVecG g)
          (nonnegQPMatrixA A) (nonnegQPVecB b) ρ δ zk zJ‖ <
        (min ρ δ / τ₁) * σr ^ k * min 1 ‖zJ - zk‖ := by
  let gLP := WithLp.toLp 2 g
  let bLP := WithLp.toLp 2 b
  let xk := WithLp.toLp 2 (zk.ofLp.1.ofLp ∘ Sum.inr)
  let yk := zk.ofLp.2
  let Inv (p : EuclideanSpace ℝ (Fin d₁) × EuclideanSpace ℝ (Fin m₁) ×
      EuclideanSpace ℝ (Fin d₁)) : Prop :=
    (∀ i : Fin d₁, 0 ≤ p.1 i ∧ 0 ≤ p.2.2 i) ∧
    InRegCentralPathNbhd H gLP A bLP ρ δ xk yk gammaBar gammaUnder gammaP gammaD
      p.1 p.2.1 p.2.2
  have hnext : ∀ st : { p // Inv p },
      ∃ (dx : EuclideanSpace ℝ (Fin d₁)) (dy : EuclideanSpace ℝ (Fin m₁))
        (ds : EuclideanSpace ℝ (Fin d₁)) (α : ℝ) (st' : { p // Inv p }),
        (⟪st.1.1, st.1.2.2⟫_ℝ = 0 ∧ st'.1 = st.1 ∧ α = 1) ∨
        (0 < ⟪st.1.1, st.1.2.2⟫_ℝ ∧
          IsGreatest (validIPMStepSet H gLP A bLP ρ δ xk yk gammaBar gammaUnder gammaP gammaD
            σ sigmaBar st.1.1 st.1.2.1 st.1.2.2 dx dy ds) α ∧
          ipmTrialPoint st.1.1 st.1.2.1 st.1.2.2 dx dy ds α = st'.1) := by
    rintro ⟨⟨xj, yj, sj⟩, hnn, hnbhd⟩
    have hxs_nn : 0 ≤ ⟪xj, sj⟫_ℝ := by
      rw [PiLp.inner_apply]; exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hnn i).2 (hnn i).1
    rcases eq_or_lt_of_le hxs_nn with hz0 | hpos
    · exact ⟨0, 0, 0, 1, ⟨(xj, yj, sj), hnn, hnbhd⟩, Or.inl ⟨hz0.symm, rfl, rfl⟩⟩
    · have hd0 : d₁ ≠ 0 := fun hd_eq ↦ by subst hd_eq; simp [PiLp.inner_apply] at hpos
      have hN_pos : (0 : ℝ) < (d₁ : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd0)
      have hx_pos : ∀ i : Fin d₁, 0 < xj i := fun i ↦ by
        have hcent := (inRegCentralPathNbhd_iff.mp hnbhd).1 i
        simp only [hd0, ↓reduceIte] at hcent
        have hp : 0 < xj i * sj i :=
          lt_of_lt_of_le (mul_pos hγU0 (div_pos hpos hN_pos)) hcent.1
        exact lt_of_le_of_ne (hnn i).1 fun h0 ↦ by rw [← h0, zero_mul] at hp; linarith
      have hs_pos : ∀ i : Fin d₁, 0 < sj i := fun i ↦ by
        have hcent := (inRegCentralPathNbhd_iff.mp hnbhd).1 i
        simp only [hd0, ↓reduceIte] at hcent
        have hp : 0 < xj i * sj i :=
          lt_of_lt_of_le (mul_pos hγU0 (div_pos hpos hN_pos)) hcent.1
        exact lt_of_le_of_ne (hnn i).2 fun h0 ↦ by rw [← h0, mul_zero] at hp; linarith
      obtain ⟨dx, dy, ds, hd, hp, hcomp⟩ :=
        exists_regIPM_newtonDirection hH gLP A bLP hρ hδ xk yk σ yj hx_pos hs_pos
      obtain ⟨αMax, hgreat, _, _⟩ :=
        exists_isGreatest_validIPMStep hH gLP A bLP hρ hδ xk yk hγU0 hγU1 hγB1 hσ0 hσσ
          hx_pos hs_pos hnbhd le_rfl hd hp hcomp
      let nextPt := ipmTrialPoint xj yj sj dx dy ds αMax
      have hinv_next : Inv nextPt :=
        ⟨(mem_validIPMStepSet_iff.mp hgreat.1).1,
          (isValidIPMStep_iff.mp (mem_validIPMStepSet_iff.mp hgreat.1).2).2.2.2.2.2.1⟩
      exact ⟨dx, dy, ds, αMax, ⟨nextPt, hinv_next⟩, Or.inr ⟨hpos, hgreat, rfl⟩⟩
  choose dxF dyF dsF αF nextSt hstepF using hnext
  let seq : ℕ → { p // Inv p } := fun j ↦ Nat.rec ⟨(x₀, y₀, s₀), hx₀_nn, hnbhd₀⟩
    (fun _ st ↦ nextSt st) j
  let x := fun j ↦ (seq j).1.1; let y := fun j ↦ (seq j).1.2.1
  let s := fun j ↦ (seq j).1.2.2; let dx := fun j ↦ dxF (seq j)
  let dy := fun j ↦ dyF (seq j); let ds := fun j ↦ dsF (seq j); let α := fun j ↦ αF (seq j)
  have hstep : ∀ j : ℕ,
      (⟪x j, s j⟫_ℝ = 0 ∧ x (j + 1) = x j ∧ y (j + 1) = y j ∧ s (j + 1) = s j ∧ α j = 1) ∨
      (0 < ⟪x j, s j⟫_ℝ ∧
        IsGreatest (validIPMStepSet H gLP A bLP ρ δ xk yk gammaBar gammaUnder gammaP gammaD
          σ sigmaBar (x j) (y j) (s j) (dx j) (dy j) (ds j)) (α j) ∧
        ipmTrialPoint (x j) (y j) (s j) (dx j) (dy j) (ds j) (α j) =
          (x (j + 1), y (j + 1), s (j + 1))) := fun j ↦ by
    rcases hstepF (seq j) with ⟨hz0, hst, hα1⟩ | ⟨hpos, hgreat, htr⟩
    · exact Or.inl ⟨hz0, congrArg Prod.fst hst, congrArg (Prod.fst ∘ Prod.snd) hst,
        congrArg (Prod.snd ∘ Prod.snd) hst, hα1⟩
    · exact Or.inr ⟨hpos, hgreat, htr⟩
  obtain ⟨J, hJ⟩ := exists_regIPM_iter_satisfying_stopping_condition hH g A b hρ hδ hσr
    hγU0 hγU1 hγB1 hσ0 hσσ hσBar1 k hzk hx₀_nn hnbhd₀ hstep
  exact ⟨x, s, dx, ds, y, dy, α, J, rfl, rfl, rfl, hstep, hJ⟩

end InnerOuterBridge

/-! ### 7. End-to-End Rank-Deficient Convex QP Joint Witness -/

section JointRankDeficientWitness

/-- Concrete rank-deficient convex QP ($d_1 = 3, m_1 = 2$, $\mathrm{rank}(A) = 1 < 2$, nonzero
positive semidefinite $H = \mathrm{diag}(1, 0, 0)$) jointly inhabiting all main algorithmic and
spectral properties: rank deficiency of $A$ and $A^T$, nonemptiness of both the original
and slack saddle zero sets, positivity of `ipmRegParam`, unique solvability of the regularized
IPM Newton system, invertibility of `separationSchurMatrix`, geometric multiplicity $\ge 2$ of
$\eta = 1$ in `precondSchurMatrix`, strict spectral damping, central-path neighborhood
membership `InRegCentralPathNbhd`, and finite inner-trajectory stopping termination. -/
theorem rankDeficient_psIPM_joint_witness :
    let A : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of ![![1, 1, 0], ![1, 1, 0]]
    let b : Fin 2 → ℝ := ![2, 2]
    let H : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, 0, 0]
    let g : Fin 3 → ℝ := ![0, 0, 1]
    let ρ : ℝ := ipmRegParam A H; let δ : ℝ := ρ
    let θ : Fin 3 → ℝ := ![1, 2, 3]; let θHat : Fin 3 → ℝ := ![2, 3, 4]
    let x₀ : PrimalSpace 0 3 := WithLp.toLp 2 (Sum.elim Fin.elim0 ![1, 1, 1]); let s₀ : Fin 3 → ℝ :=
      ![1, 1, 1]
    let x₀' : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 1, 1]; let s₀' := x₀'
    ¬ Function.Injective A.mulVec ∧ ¬ Function.Injective Aᵀ.mulVec ∧
      H.PosSemidef ∧ H ≠ 0 ∧ A ≠ 0 ∧ 0 < ρ ∧
      (MonotoneOperator.zeroSet (saddleOperator (nonnegQPMatrixH H) (nonnegQPVecG g)
        (nonnegQPMatrixA A) (nonnegQPVecB b))).Nonempty ∧
      (MonotoneOperator.zeroSet (saddleOperator (slackQPMatrixH H) (slackQPVecG g)
        (slackQPMatrixA A) (slackQPVecB 3 b))).Nonempty ∧
      (∀ (ξd : Fin 0 ⊕ Fin 3 → ℝ) (ξp : Fin 2 → ℝ) (ξμσ : Fin 3 → ℝ),
        ∃! sol : (Fin 0 ⊕ Fin 3 → ℝ) × (Fin 2 → ℝ) × (Fin 3 → ℝ),
          unreducedIPMNewtonMatrix (nonnegQPMatrixH H) (nonnegQPMatrixA A) ρ δ x₀ s₀ *ᵥ
            Matrix.vec3 sol.1 sol.2.1 sol.2.2 = Matrix.vec3 ξd ξp ξμσ) ∧
      IsUnit (separationSchurMatrix H A ρ δ θ) ∧
      2 ≤ Module.finrank ℝ
        (Module.End.eigenspace (precondSchurMatrix H A ρ δ θ θHat).mulVecLin 1) ∧
      ‖separationSchurMatrix H A ρ δ θHat - separationSchurMatrix H A ρ δ θ‖ <
        ‖stdNewtonMatrix H A ρ δ θHat - stdNewtonMatrix H A ρ δ θ‖ ∧
      InRegCentralPathNbhd H (WithLp.toLp 2 g) A (WithLp.toLp 2 b) ρ δ 0 0
        2 (1 / 2) 10 10 x₀' 0 s₀' ∧
      (∃ (x s dx ds : ℕ → EuclideanSpace ℝ (Fin 3)) (y dy : ℕ → EuclideanSpace ℝ (Fin 2))
        (α : ℕ → ℝ) (J : ℕ), x 0 = x₀' ∧ y 0 = 0 ∧ s 0 = s₀' ∧
        (∀ j : ℕ, (⟪x j, s j⟫_ℝ = 0 ∧ x (j + 1) = x j ∧ y (j + 1) = y j ∧
          s (j + 1) = s j ∧ α j = 1) ∨ (0 < ⟪x j, s j⟫_ℝ ∧
          IsGreatest (validIPMStepSet H (WithLp.toLp 2 g) A (WithLp.toLp 2 b) ρ δ 0 0
            2 (1 / 2) 10 10 (1 / 4) (1 / 2) (x j) (y j) (s j) (dx j) (dy j) (ds j)) (α j) ∧
          ipmTrialPoint (x j) (y j) (s j) (dx j) (dy j) (ds j) (α j) =
            (x (j + 1), y (j + 1), s (j + 1)))) ∧
        let zJ : PrimalDualSpace 0 3 2 :=
          WithLp.toLp 2 (WithLp.toLp 2 (Sum.elim Fin.elim0 (x J).ofLp), y J)
        let τ₁ : ℝ := min ρ δ + 2 +
          ‖saddleLinearMap (nonnegQPMatrixH H) (nonnegQPMatrixA A) + regMetricOp 0 3 2 ρ δ‖
        ‖regNaturalResidual (nonnegQPMatrixH H) (nonnegQPVecG g)
          (nonnegQPMatrixA A)
            (nonnegQPVecB b) ρ δ 0 zJ‖ < (min ρ δ / τ₁) * (1 / 2 : ℝ) ^ 0 * min 1 ‖zJ - 0‖) := by
  intro A b H g ρ δ θ θHat x₀ s₀ x₀' s₀'
  have hnotA : ¬ Function.Injective A.mulVec := fun hinj ↦ by
    have hmul : A *ᵥ ![1, -1, 0] = A *ᵥ 0 := by
      ext i; fin_cases i <;> simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    simpa using congr_fun (hinj hmul) 0
  have hnotAT : ¬ Function.Injective Aᵀ.mulVec := fun hinj ↦ by
    have hmul : Aᵀ *ᵥ ![1, -1] = Aᵀ *ᵥ 0 := by
      ext i; fin_cases i <;> simp [A, Matrix.mulVec, dotProduct]
    simpa using congr_fun (hinj hmul) 0
  have hH : H.PosSemidef := Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hH_ne : H ≠ 0 := fun h0 ↦ by have h := congr_fun (congr_fun h0 0) 0; simp [H] at h
  have hA_ne : A ≠ 0 := fun h0 ↦ by have h := congr_fun (congr_fun h0 0) 0; simp [A] at h
  have hρ : 0 < ρ := ipmRegParam_pos A H; have hδ : 0 < δ := hρ
  have hkkt : IsQPPrimalDualKKT (nonnegQPMatrixH H) (nonnegQPVecG g)
      (nonnegQPMatrixA A) (nonnegQPVecB b)
      (WithLp.toLp 2 (Sum.elim Fin.elim0 ![0, 2, 0])) (WithLp.toLp 2 ![0, 0]) ![0, 0, 1] := by
    rw [isQPPrimalDualKKT_iff]
    refine ⟨?_, fun i ↦ by fin_cases i <;> simp, ?_, fun i ↦ by fin_cases i <;> simp,
      fun i ↦ by fin_cases i <;> simp⟩
    · ext j; fin_cases j <;> simp [nonnegQPMatrixA_def, nonnegQPVecB_def, b, A, Matrix.mulVec,
        dotProduct, Fintype.sum_sum_type, Fin.sum_univ_three]
    · ext (i | i)
      · exact i.elim0
      · fin_cases i <;> simp [nonnegQPMatrixH_def, nonnegQPVecG_def, nonnegQPMatrixA_def, H, g, A,
          Matrix.fromBlocks_mulVec, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hzero_orig : (MonotoneOperator.zeroSet (saddleOperator (nonnegQPMatrixH H) (nonnegQPVecG g)
      (nonnegQPMatrixA A) (nonnegQPVecB b))).Nonempty :=
    ⟨WithLp.toLp 2 (WithLp.toLp 2 (Sum.elim Fin.elim0 ![0, 2, 0]), WithLp.toLp 2 ![0, 0]),
      (mem_zeroSet_saddleOperator_iff_exists_kkt _ _ _ _ _).mpr ⟨![0, 0, 1], hkkt⟩⟩
  have hzero_slack := (nonempty_zeroSet_slackQP_iff H g A b).mpr hzero_orig
  have hH' : (nonnegQPMatrixH H).PosSemidef := (posSemidef_nonnegQPMatrixH_iff H).mpr hH
  have hxs₀ : ∀ i : Fin 3, 0 < x₀ (Sum.inr i) ∧ 0 < s₀ i := fun i ↦ by
    fin_cases i <;> simp [x₀, s₀]
  have hθ_pos : ∀ i : Fin 3, 0 < θ i := fun i ↦ by fin_cases i <;> norm_num [θ]
  have hθHat_nn : ∀ i : Fin 3, 0 ≤ θHat i := fun i ↦ by fin_cases i <;> norm_num [θHat]
  have hθ_ne : θHat ≠ θ := fun heq ↦ by
    have h0 := congr_fun heq 0; norm_num [θ, θHat] at h0
  have hdamp := l2OpNorm_separationSchurMatrix_sub_lt H A hρ hδ
    (fun i ↦ (hθ_pos i).le) hθHat_nn hθ_ne
  have h1m : (1 : ℝ) ≤ max (matrixInftyNorm A) (matrixInftyNorm H) := by
    simpa [A] using (abs_apply_le_matrixInftyNorm A 0 0).trans (le_max_left _ _)
  have hρ_le1 : ρ ≤ 1 := by
    rw [show ρ = ipmRegParam A H from rfl, (ipmRegParam_eq_max_of_ne_zero (Or.inl hA_ne)).2]
    exact max_le (div_le_one_of_le₀ h1m (by positivity)) (by norm_num)
  have hxs_inner : ⟪x₀', s₀'⟫_ℝ = 3 := by
    rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [x₀', s₀']; norm_num
  have hnbhd₀ : InRegCentralPathNbhd H (WithLp.toLp 2 g) A (WithLp.toLp 2 b) ρ δ 0 0
      2 (1 / 2) 10 10 x₀' 0 s₀' := by
    rw [inRegCentralPathNbhd_iff]
    simp only [show (3 : ℕ) ≠ 0 by decide, ↓reduceIte, hxs_inner]
    refine ⟨fun i ↦ by fin_cases i <;> simp [x₀', s₀'] <;> norm_num, ?_, ?_⟩
    · have hrP : A.toEuclideanLin x₀' + δ • ((0 : EuclideanSpace ℝ (Fin 2)) - 0) -
          WithLp.toLp 2 b = 0 := by
        rw [sub_self, smul_zero, add_zero, sub_eq_zero]
        ext j; fin_cases j <;> simp [A, x₀', b, Matrix.toLpLin_apply] <;> norm_num
      rw [hrP, norm_zero]; norm_num
    · have hrD_sq : ‖(H + ρ • 1).toEuclideanLin x₀' + (WithLp.toLp 2 g - ρ • 0) -
          Aᵀ.toEuclideanLin 0 - s₀'‖ ^ 2 ≤ (10 * 3) ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
        simp [H, x₀', g, s₀', Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
        nlinarith
      nlinarith [norm_nonneg ((H + ρ • 1).toEuclideanLin x₀' + (WithLp.toLp 2 g - ρ • 0) -
        Aᵀ.toEuclideanLin 0 - s₀')]
  have hzk : naturalResidual (nonnegQPMatrixH H) (nonnegQPVecG g)
      (nonnegQPMatrixA A) (nonnegQPVecB b) 0 ≠ 0 := by
    rw [ne_eq, naturalResidual_eq_zero_iff, mem_zeroSet_saddleOperator_iff_exists_kkt]
    rintro ⟨s, hkkt0⟩
    have hrow := congrFun ((isQPPrimalDualKKT_iff _ _ _ _ _ _ s).mp hkkt0).1 0
    simp [nonnegQPMatrixA_def, nonnegQPVecB_def, b] at hrow
  have htraj := exists_regIPM_trajectory_satisfying_stopping_condition hH g A b hρ hδ
    (σr := 1 / 2) (gammaBar := 2) (gammaUnder := 1 / 2) (gammaP := 10) (gammaD := 10)
    (σ := 1 / 4) (sigmaBar := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) 0 (zk := 0) hzk x₀' 0 s₀'
    (fun i ↦ by fin_cases i <;> simp [x₀', s₀']) hnbhd₀
  exact ⟨hnotA, hnotAT, hH, hH_ne, hA_ne, hρ, hzero_orig, hzero_slack,
    fun ξd ξp ξμσ ↦ existsUnique_ipmNewtonDirection hH' (nonnegQPMatrixA A) hρ hδ hxs₀ ξd ξp ξμσ,
    isUnit_separationSchurMatrix hH A hρ hδ hθ_pos,
    finrank_eigenspace_one_precondSchurMatrix_ge hH A hρ hδ hθ_pos θHat,
    by linarith [hdamp.1, hdamp.2.1, hdamp.2.2], hnbhd₀, htraj⟩

end JointRankDeficientWitness

end Papers.arxiv_2205_01775

end
