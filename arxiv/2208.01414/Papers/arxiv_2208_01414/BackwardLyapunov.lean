module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianliang Zhang, Feiqi Deng, Peng Shi,
   "Non-fragile Finite-time Stabilization for Discrete Mean-field Stochastic Systems",
   arXiv:2208.01414v3 (2022-08-02), https://arxiv.org/abs/2208.01414. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_01414.ForwardLyapunovErrata
public import Papers.arxiv_2208_01414.StabilizationSTM

/-!
# Backward Lyapunov Theorems and Block-Trace Propagation

Formalization of the block-trace lemmas and repaired Theorems 4.1–4.2 from Section 4 of Tianliang
Zhang, Feiqi Deng, and Peng Shi, *Non-fragile Finite-time Stabilization for Discrete Mean-field
Stochastic Systems* (`ss.tex`, `arXiv:2208.01414v3`):

1. **Block-trace properties and forward-covariance propagation**:
   bridges `Matrix.blockTrace` to transpose symmetry, Kronecker sandwiching, and the propagation of
   `blockTrace (phiBarBlock ... * (phiBarBlock ...)ᵀ)` under `forwardLyapOp`.
2. **Backward Lyapunov operator and iteration**: defines `backwardLyapOp` and `backwardLyapIter`,
   proving symmetry, positive semidefiniteness, Loewner monotonicity, and exact identification with
   `(psiBlock ...)ᵀ * (1 ⊗ₖ Q) * psiBlock ...` and `(psiBarBlock ...)ᵀ * psiBarBlock ...`.
3. **Repaired Theorem 4.1**: exact necessary and sufficient backward
   Lyapunov-equation characterizations for `IsLinearStochFiniteTimeStable` (full space),
   `IsFiniteTimeStable` (`E₁`-projected, unnormalized and normalized), and
   `IsFiniteTimeStabilizable`.
4. **Repaired Theorem 4.2**: exact necessary and sufficient
   horizon-indexed backward Lyapunov-inequality characterizations, single-sequence sufficiency, and
   rational `n = 2, T = 2` counterexamples showing that both single-sequence necessity (under
   time-varying `R_k`) and strict `PosDef` necessity (at the horizon boundary) fail.

## Main declarations

- `Papers.arxiv_2208_01414.lemma4_1_blockTrace_transpose`,
  `Papers.arxiv_2208_01414.lemma4_1_blockTrace_sandwich`,
  `Papers.arxiv_2208_01414.forwardCovBlockTrace_succ`
- `Papers.arxiv_2208_01414.backwardLyapOp`,
  `Papers.arxiv_2208_01414.backwardLyapOp_def`,
  `Papers.arxiv_2208_01414.backwardLyapOp_eq_sum`,
  `Papers.arxiv_2208_01414.backwardLyapOp_eq_stepBlocks`,
  `Papers.arxiv_2208_01414.backwardLyapOp_eq_stepStack`,
  `Papers.arxiv_2208_01414.backwardLyapOp_isSymm`,
  `Papers.arxiv_2208_01414.backwardLyapOp_posSemidef`,
  `Papers.arxiv_2208_01414.backwardLyapOp_mono`
- `Papers.arxiv_2208_01414.backwardLyapIter`,
  `Papers.arxiv_2208_01414.backwardLyapIter_zero`,
  `Papers.arxiv_2208_01414.backwardLyapIter_succ`,
  `Papers.arxiv_2208_01414.backwardLyapIter_eq_psiBlock`,
  `Papers.arxiv_2208_01414.backwardLyapIter_norm_eq_psiBarBlock`
- `Papers.arxiv_2208_01414.isLinearStochFiniteTimeStable_aug_iff_backwardLyapEq`,
  `Papers.arxiv_2208_01414.isFiniteTimeStable_iff_backwardLyapEq`,
  `Papers.arxiv_2208_01414.isFiniteTimeStable_iff_normBackwardLyapEq`,
  `Papers.arxiv_2208_01414.isFiniteTimeStabilizable_iff_backwardLyapEq`
- `Papers.arxiv_2208_01414.isFiniteTimeStable_iff_backwardLyapIneqFamily`,
  `Papers.arxiv_2208_01414.isFiniteTimeStabilizable_iff_backwardLyapIneqFamily`,
  `Papers.arxiv_2208_01414.isFiniteTimeStable_of_backwardLyapIneq`,
  `Papers.arxiv_2208_01414.isFiniteTimeStabilizable_of_backwardLyapIneq`,
  `Papers.arxiv_2208_01414.exists_fts_not_singleSeqBackwardLyapIneq`,
  `Papers.arxiv_2208_01414.exists_fts_not_posDefBackwardLyap`

## Source correspondence

- Lemma 4.1 and `ss.tex:765`:
  `lemma4_1_blockTrace_transpose`, `lemma4_1_blockTrace_sandwich`, `forwardCovBlockTrace_succ`.
- Repaired Theorem 4.1:
  `isLinearStochFiniteTimeStable_aug_iff_backwardLyapEq`,
  `isFiniteTimeStable_iff_backwardLyapEq`, `isFiniteTimeStable_iff_normBackwardLyapEq`,
  `isFiniteTimeStabilizable_iff_backwardLyapEq`.
- Repaired Theorem 4.2:
  `isFiniteTimeStable_iff_backwardLyapIneqFamily`,
  `isFiniteTimeStabilizable_iff_backwardLyapIneqFamily`,
  `isFiniteTimeStable_of_backwardLyapIneq`, `isFiniteTimeStabilizable_of_backwardLyapIneq`,
  `exists_fts_not_singleSeqBackwardLyapIneq`, `exists_fts_not_posDefBackwardLyap`.

## Formalization Notes

- Forward Lyapunov criteria in `\label{2019finite-th5}` and `\label{2019finite-th6}` fail in both
  directions (`Papers.arxiv_2208_01414.ForwardLyapunovErrata`). The backward recursion
  `backwardLyapOp` with `E₁`-projection and positive semidefinite horizon-indexed chains provides
  exact necessary and sufficient conditions, whereas single-sequence necessity and `PosDef`
  necessity fail (`exists_fts_not_singleSeqBackwardLyapIneq`,
  `exists_fts_not_posDefBackwardLyap`).
-/

@[expose] public section

namespace Papers.arxiv_2208_01414

open MeasureTheory ProbabilityTheory Matrix
open scoped MatrixOrder Kronecker

/-! ### 1. Lemma 4.1 (`blockTrace`) and forward-covariance recursion -/

/-- Rectangular `Matrix.blockTrace` commutes with matrix transposition on `Fin`-indexed
block matrices. -/
theorem lemma4_1_blockTrace_transpose {r m n : ℕ}
    (A : Matrix (Fin r × Fin m) (Fin r × Fin n) ℝ) :
    (Matrix.blockTrace A)ᵀ = Matrix.blockTrace Aᵀ :=
  Matrix.blockTrace_transpose A

/-- Kronecker block-sandwiching under `Matrix.blockTrace` for stacked block families
`C : Fin s → Matrix (Fin p) (Fin m) ℝ` and `D : Fin s → Matrix (Fin q) (Fin n) ℝ`. -/
theorem lemma4_1_blockTrace_sandwich {r s m n p q : ℕ}
    (A : Matrix (Fin r × Fin m) (Fin r × Fin n) ℝ) (C : Fin s → Matrix (Fin p) (Fin m) ℝ)
    (D : Fin s → Matrix (Fin q) (Fin n) ℝ) :
    Matrix.blockTrace (reindex (Equiv.prodAssoc (Fin r) (Fin s) (Fin p)).symm
      (Equiv.prodAssoc (Fin r) (Fin s) (Fin q)).symm
      (((1 : Matrix (Fin r) (Fin r) ℝ) ⊗ₖ of fun (j, a) b ↦ C j a b) * A *
        ((1 : Matrix (Fin r) (Fin r) ℝ) ⊗ₖ of fun (j, a) b ↦ D j a b)ᵀ)) =
      ∑ j : Fin s, C j * Matrix.blockTrace A * (D j)ᵀ :=
  Matrix.blockTrace_reindex_one_kronecker_of_mul_mul_transpose A C D

private lemma blockTrace_phiBlock_eq_phiVarBlock {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : ℕ → Fin 4 → Matrix ι ι ℝ) (k : ℕ) :
    Matrix.blockTrace (phiBlock B 0 k * (phiBlock B 0 k)ᵀ) =
      Matrix.blockTrace (phiVarBlock B 0 k * (phiVarBlock B 0 k)ᵀ) := by
  rw [phiBlock_eq_reindex_psiBlock, ← phiVarBlock_eq_psiBlock]
  rw [Matrix.blockTrace_mul_transpose_self, Matrix.blockTrace_mul_transpose_self]
  refine Fintype.sum_equiv (revFourPerm k) _ _ fun p ↦ ?_
  have hrow : (of fun i j ↦ reindex ((revFourPerm k).prodCongr (Equiv.refl ι)) (Equiv.refl ι)
      (phiVarBlock B 0 k) (p, i) j) = of fun i j ↦ phiVarBlock B 0 k (revFourPerm k p, i) j := by
    ext i j; simp [reindex_apply, Prod.map_apply]
  rw [hrow]

/-- Forward block-trace covariance propagation for `phiVarBlock`. -/
theorem forwardCovBlockTrace_phiVarBlock_succ {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : ℕ → Fin 4 → Matrix ι ι ℝ) (k : ℕ) :
    Matrix.blockTrace (phiVarBlock B 0 (k + 1) * (phiVarBlock B 0 (k + 1))ᵀ) =
      ∑ b : Fin 4, B k b * Matrix.blockTrace (phiVarBlock B 0 k * (phiVarBlock B 0 k)ᵀ) *
        (B k b)ᵀ := by
  rw [Matrix.blockTrace_mul_transpose_self]
  have hrow : ∀ (q : Fin (4 ^ k)) (b : Fin 4),
      (of fun i j ↦ phiVarBlock B 0 (k + 1) (eInner k (q, b), i) j) =
        B k b * of fun i j ↦ phiVarBlock B 0 k (q, i) j := fun q b ↦ by
    ext i j
    rw [of_apply, phiVarBlock_succ_eInner, zero_add, Matrix.mul_apply]
    rfl
  have hsum :
      (∑ p : Fin (4 ^ (k + 1)),
        (of fun i j ↦ phiVarBlock B 0 (k + 1) (p, i) j) *
          (of fun i j ↦ phiVarBlock B 0 (k + 1) (p, i) j)ᵀ) =
      ∑ x : Fin (4 ^ k) × Fin 4,
        (B k x.2 * of fun i j ↦ phiVarBlock B 0 k (x.1, i) j) *
          (B k x.2 * of fun i j ↦ phiVarBlock B 0 k (x.1, i) j)ᵀ :=
    (Fintype.sum_equiv (eInner k) _ _ fun ⟨q, b⟩ ↦ by simp only [hrow q b]).symm
  rw [hsum, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Matrix.blockTrace_mul_transpose_self, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [Matrix.transpose_mul]
  simp only [Matrix.mul_assoc]

/-- Forward block-trace covariance recursion for `phiBarBlock` under `forwardLyapOp`: when
`0 ≤ αBar ≤ 1` and `k < T`, `blockTrace (phiBarBlock ... 0 (k + 1) * (phiBarBlock ... 0 (k + 1))ᵀ)`
evolves by `forwardLyapOp` from step `k`. -/
theorem forwardCovBlockTrace_succ {n m p q T : ℕ} (plant : Plant n m p q) (ctrl : Controller m n)
    (F : Fin T → Matrix (Fin p) (Fin q) ℝ) {αBar : ℝ} (h0 : 0 ≤ αBar) (h1 : αBar ≤ 1)
    {R : Fin (T + 1) → Matrix (Fin n) (Fin n) ℝ} (hR : ∀ j, (R j).PosDef) {k : ℕ}
    (hk : k < T) :
    Matrix.blockTrace (phiBarBlock plant ctrl F αBar hR 0 (k + 1) *
        (phiBarBlock plant ctrl F αBar hR 0 (k + 1))ᵀ) =
      forwardLyapOp (normA₁ plant ctrl F αBar hR ⟨k, hk⟩) (normA₂ plant F hR ⟨k, hk⟩)
        (normC₁ plant ctrl hR ⟨k, hk⟩) (normC₂ plant F hR ⟨k, hk⟩) αBar
        (Matrix.blockTrace (phiBarBlock plant ctrl F αBar hR 0 k *
          (phiBarBlock plant ctrl F αBar hR 0 k)ᵀ)) := by
  rw [phiBarBlock_def, phiBarBlock_def, blockTrace_phiBlock_eq_phiVarBlock,
    blockTrace_phiBlock_eq_phiVarBlock, forwardCovBlockTrace_phiVarBlock_succ, forwardLyapOp_eq_sum]
  rw [Fin.sum_univ_four, normStepBlocks_def, augLinearStepBlocks_of_lt _ _ _ _ _ hk]
  simp only [stepBlocks_zero, stepBlocks_one, stepBlocks_two, stepBlocks_three,
    Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Real.mul_self_sqrt h0, Real.mul_self_sqrt (sub_nonneg.mpr h1)]

/-! ### 2. Backward Lyapunov operator and iteration -/

/-- Backward discrete mean-field stochastic Lyapunov operator:
`A₁ᵀ Q A₁ + αBar (A₁ᵀ Q A₂ + A₂ᵀ Q A₁ + A₂ᵀ Q A₂)` plus the corresponding `(C₁, C₂)` terms. -/
def backwardLyapOp {ι : Type*} [Fintype ι] (A₁ A₂ C₁ C₂ : Matrix ι ι ℝ)
    (αBar : ℝ) (Q : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  A₁ᵀ * Q * A₁ + αBar • (A₁ᵀ * Q * A₂) + αBar • (A₂ᵀ * Q * A₁) + αBar • (A₂ᵀ * Q * A₂) +
    C₁ᵀ * Q * C₁ + αBar • (C₁ᵀ * Q * C₂) + αBar • (C₂ᵀ * Q * C₁) + αBar • (C₂ᵀ * Q * C₂)

/-- Definitional equation for `backwardLyapOp`. -/
theorem backwardLyapOp_def {ι : Type*} [Fintype ι] (A₁ A₂ C₁ C₂ : Matrix ι ι ℝ)
    (αBar : ℝ) (Q : Matrix ι ι ℝ) :
    backwardLyapOp A₁ A₂ C₁ C₂ αBar Q =
      A₁ᵀ * Q * A₁ + αBar • (A₁ᵀ * Q * A₂) + αBar • (A₂ᵀ * Q * A₁) + αBar • (A₂ᵀ * Q * A₂) +
        C₁ᵀ * Q * C₁ + αBar • (C₁ᵀ * Q * C₂) + αBar • (C₂ᵀ * Q * C₁) + αBar • (C₂ᵀ * Q * C₂) :=
  rfl

/-- Convex-combination rewrite of `backwardLyapOp` in terms of `A₁ + A₂`, `A₁`, `C₁ + C₂`,
and `C₁`. -/
theorem backwardLyapOp_eq_sum {ι : Type*} [Fintype ι] (A₁ A₂ C₁ C₂ : Matrix ι ι ℝ)
    (αBar : ℝ) (Q : Matrix ι ι ℝ) :
    backwardLyapOp A₁ A₂ C₁ C₂ αBar Q =
      αBar • ((A₁ + A₂)ᵀ * Q * (A₁ + A₂)) + (1 - αBar) • (A₁ᵀ * Q * A₁) +
        αBar • ((C₁ + C₂)ᵀ * Q * (C₁ + C₂)) + (1 - αBar) • (C₁ᵀ * Q * C₁) := by
  rw [backwardLyapOp_def]
  simp only [transpose_add, Matrix.add_mul, Matrix.mul_add, smul_add]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Expression of `backwardLyapOp` as the sum of congruence sandwiches over `stepBlocks` for
`0 ≤ αBar ≤ 1`. -/
theorem backwardLyapOp_eq_stepBlocks {ι : Type*} [Fintype ι] (A₁ A₂ C₁ C₂ : Matrix ι ι ℝ)
    {αBar : ℝ} (h0 : 0 ≤ αBar) (h1 : αBar ≤ 1) (Q : Matrix ι ι ℝ) :
    backwardLyapOp A₁ A₂ C₁ C₂ αBar Q =
      ∑ b : Fin 4,
        (stepBlocks A₁ A₂ C₁ C₂ αBar b)ᵀ * Q * stepBlocks A₁ A₂ C₁ C₂ αBar b := by
  rw [backwardLyapOp_eq_sum, Fin.sum_univ_four]
  simp only [stepBlocks_zero, stepBlocks_one, stepBlocks_two, stepBlocks_three,
    Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Real.mul_self_sqrt h0, Real.mul_self_sqrt (sub_nonneg.mpr h1)]

private lemma one_kronecker_mul_entry {r ι : Type*} [Fintype r] [DecidableEq r] [Fintype ι]
    (Q : Matrix ι ι ℝ) (M : Matrix (r × ι) ι ℝ) (p : r) (u j : ι) :
    (((1 : Matrix r r ℝ) ⊗ₖ Q) * M) (p, u) j = ∑ v : ι, Q u v * M (p, v) j := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kronecker_apply, Matrix.one_apply, ite_mul,
    one_mul, zero_mul]
  rw [Finset.sum_comm]; simp

private lemma transpose_mul_one_kronecker_mul_entry {r ι : Type*} [Fintype r] [DecidableEq r]
    [Fintype ι] (M : Matrix (r × ι) ι ℝ) (Q : Matrix ι ι ℝ) (i j : ι) :
    (Mᵀ * ((1 : Matrix r r ℝ) ⊗ₖ Q) * M) i j =
      ∑ p : r, ∑ u : ι, M (p, u) i * ∑ v : ι, Q u v * M (p, v) j := by
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  simp_rw [Fintype.sum_prod_type, transpose_apply, one_kronecker_mul_entry]

/-- Expression of `backwardLyapOp` as a single congruence `(stepStack B)ᵀ * (1 ⊗ₖ Q) * stepStack B`
for `B = stepBlocks A₁ A₂ C₁ C₂ αBar` when `0 ≤ αBar ≤ 1`. -/
theorem backwardLyapOp_eq_stepStack {ι : Type*} [Fintype ι]
    (A₁ A₂ C₁ C₂ : Matrix ι ι ℝ) {αBar : ℝ} (h0 : 0 ≤ αBar) (h1 : αBar ≤ 1)
    (Q : Matrix ι ι ℝ) :
    backwardLyapOp A₁ A₂ C₁ C₂ αBar Q =
      (stepStack (stepBlocks A₁ A₂ C₁ C₂ αBar))ᵀ *
        ((1 : Matrix (Fin 4) (Fin 4) ℝ) ⊗ₖ Q) * stepStack (stepBlocks A₁ A₂ C₁ C₂ αBar) := by
  classical
  rw [backwardLyapOp_eq_stepBlocks A₁ A₂ C₁ C₂ h0 h1 Q]
  ext i j
  rw [transpose_mul_one_kronecker_mul_entry]
  simp only [Matrix.sum_apply, Matrix.mul_apply, stepStack_apply, transpose_apply, Finset.mul_sum,
    mul_assoc]

/-- Symmetry preservation of `backwardLyapOp`. -/
theorem backwardLyapOp_isSymm {ι : Type*} [Fintype ι] (A₁ A₂ C₁ C₂ : Matrix ι ι ℝ)
    (αBar : ℝ) {Q : Matrix ι ι ℝ} (hQ : Q.IsSymm) :
    (backwardLyapOp A₁ A₂ C₁ C₂ αBar Q).IsSymm := by
  rw [Matrix.IsSymm, backwardLyapOp_def]
  simp only [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_mul,
    Matrix.transpose_transpose, hQ.eq, Matrix.mul_assoc]
  abel

/-- Positive semidefiniteness preservation of `backwardLyapOp` when `0 ≤ αBar ≤ 1`. -/
theorem backwardLyapOp_posSemidef {ι : Type*} [Fintype ι] (A₁ A₂ C₁ C₂ : Matrix ι ι ℝ)
    {αBar : ℝ} (h0 : 0 ≤ αBar) (h1 : αBar ≤ 1) {Q : Matrix ι ι ℝ} (hQ : Q.PosSemidef) :
    (backwardLyapOp A₁ A₂ C₁ C₂ αBar Q).PosSemidef := by
  rw [backwardLyapOp_eq_stepBlocks A₁ A₂ C₁ C₂ h0 h1 Q]
  refine Finset.sum_induction _ Matrix.PosSemidef (fun _ _ ha hb ↦ ha.add hb)
    PosSemidef.zero fun b _ ↦ ?_
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    hQ.conjTranspose_mul_mul_same (stepBlocks A₁ A₂ C₁ C₂ αBar b)

/-- Loewner monotonicity of `backwardLyapOp` when `0 ≤ αBar ≤ 1`. -/
theorem backwardLyapOp_mono {ι : Type*} [Fintype ι] (A₁ A₂ C₁ C₂ : Matrix ι ι ℝ)
    {αBar : ℝ} (h0 : 0 ≤ αBar) (h1 : αBar ≤ 1) {Q₁ Q₂ : Matrix ι ι ℝ} (hle : Q₁ ≤ Q₂) :
    backwardLyapOp A₁ A₂ C₁ C₂ αBar Q₁ ≤ backwardLyapOp A₁ A₂ C₁ C₂ αBar Q₂ := by
  rw [backwardLyapOp_eq_stepBlocks A₁ A₂ C₁ C₂ h0 h1 Q₁,
    backwardLyapOp_eq_stepBlocks A₁ A₂ C₁ C₂ h0 h1 Q₂]
  exact Finset.sum_le_sum fun b _ ↦
    Matrix.transpose_mul_mul_le_transpose_mul_mul hle (stepBlocks A₁ A₂ C₁ C₂ αBar b)

/-- Multi-step backward iteration of `backwardLyapOp` starting at time `k` and stepping backward
from terminal time `k + m` with terminal weight `Q`. -/
def backwardLyapIter {ι : Type*} [Fintype ι] {T : ℕ}
    (A₁ A₂ C₁ C₂ : Fin T → Matrix ι ι ℝ) (αBar : ℝ) (Q : Matrix ι ι ℝ) (k : ℕ) :
    ℕ → Matrix ι ι ℝ
  | 0 => Q
  | m + 1 =>
    if hk : k < T then
      backwardLyapOp (A₁ ⟨k, hk⟩) (A₂ ⟨k, hk⟩) (C₁ ⟨k, hk⟩) (C₂ ⟨k, hk⟩) αBar
        (backwardLyapIter A₁ A₂ C₁ C₂ αBar Q (k + 1) m)
    else backwardLyapIter A₁ A₂ C₁ C₂ αBar Q (k + 1) m

/-- Zero-step evaluation of `backwardLyapIter`. -/
@[simp]
theorem backwardLyapIter_zero {ι : Type*} [Fintype ι] {T : ℕ}
    (A₁ A₂ C₁ C₂ : Fin T → Matrix ι ι ℝ) (αBar : ℝ) (Q : Matrix ι ι ℝ) (k : ℕ) :
    backwardLyapIter A₁ A₂ C₁ C₂ αBar Q k 0 = Q := rfl

/-- Step equation for `backwardLyapIter` when `k < T`. -/
theorem backwardLyapIter_succ {ι : Type*} [Fintype ι] {T : ℕ}
    (A₁ A₂ C₁ C₂ : Fin T → Matrix ι ι ℝ) (αBar : ℝ) (Q : Matrix ι ι ℝ) {k : ℕ}
    (hk : k < T) (m : ℕ) :
    backwardLyapIter A₁ A₂ C₁ C₂ αBar Q k (m + 1) =
      backwardLyapOp (A₁ ⟨k, hk⟩) (A₂ ⟨k, hk⟩) (C₁ ⟨k, hk⟩) (C₂ ⟨k, hk⟩) αBar
        (backwardLyapIter A₁ A₂ C₁ C₂ αBar Q (k + 1) m) :=
  dite_eq_left hk

/-- Symmetry preservation of `backwardLyapIter`. -/
theorem backwardLyapIter_isSymm {ι : Type*} [Fintype ι] {T : ℕ}
    (A₁ A₂ C₁ C₂ : Fin T → Matrix ι ι ℝ) (αBar : ℝ) {Q : Matrix ι ι ℝ} (hQ : Q.IsSymm) :
    ∀ (m k : ℕ), (backwardLyapIter A₁ A₂ C₁ C₂ αBar Q k m).IsSymm
  | 0, _ => hQ
  | m + 1, k => by
    by_cases hk : k < T
    · rw [backwardLyapIter_succ A₁ A₂ C₁ C₂ αBar Q hk m]
      exact backwardLyapOp_isSymm _ _ _ _ αBar (backwardLyapIter_isSymm A₁ A₂ C₁ C₂ αBar hQ m _)
    · dsimp only [backwardLyapIter]; rw [dite_eq_right hk]
      exact backwardLyapIter_isSymm A₁ A₂ C₁ C₂ αBar hQ m (k + 1)

/-- Positive semidefiniteness preservation of `backwardLyapIter` when `0 ≤ αBar ≤ 1`. -/
theorem backwardLyapIter_posSemidef {ι : Type*} [Fintype ι] {T : ℕ}
    (A₁ A₂ C₁ C₂ : Fin T → Matrix ι ι ℝ) {αBar : ℝ} (h0 : 0 ≤ αBar) (h1 : αBar ≤ 1)
    {Q : Matrix ι ι ℝ} (hQ : Q.PosSemidef) :
    ∀ (m k : ℕ), (backwardLyapIter A₁ A₂ C₁ C₂ αBar Q k m).PosSemidef
  | 0, _ => hQ
  | m + 1, k => by
    by_cases hk : k < T
    · rw [backwardLyapIter_succ A₁ A₂ C₁ C₂ αBar Q hk m]
      exact backwardLyapOp_posSemidef _ _ _ _ h0 h1
        (backwardLyapIter_posSemidef A₁ A₂ C₁ C₂ h0 h1 hQ m _)
    · dsimp only [backwardLyapIter]; rw [dite_eq_right hk]
      exact backwardLyapIter_posSemidef A₁ A₂ C₁ C₂ h0 h1 hQ m (k + 1)

/-- Identification of `backwardLyapIter` with `(ψ_{k+m, k})ᵀ (1 ⊗ₖ Q) ψ_{k+m, k}` for `k + m ≤ T`
and `0 ≤ αBar ≤ 1`. -/
theorem backwardLyapIter_eq_psiBlock {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ℕ}
    (A₁ A₂ C₁ C₂ : Fin T → Matrix ι ι ℝ) {αBar : ℝ} (h0 : 0 ≤ αBar) (h1 : αBar ≤ 1)
    (Q : Matrix ι ι ℝ) :
    ∀ (m k : ℕ), k + m ≤ T →
      backwardLyapIter A₁ A₂ C₁ C₂ αBar Q k m =
        (psiBlock (augLinearStepBlocks A₁ A₂ C₁ C₂ αBar) k m)ᵀ *
          ((1 : Matrix (Fin (4 ^ m)) (Fin (4 ^ m)) ℝ) ⊗ₖ Q) *
          psiBlock (augLinearStepBlocks A₁ A₂ C₁ C₂ αBar) k m
  | 0, k, _ => by
    rw [backwardLyapIter_zero]
    ext i j
    rw [transpose_mul_one_kronecker_mul_entry]
    have huniv : (Finset.univ : Finset (Fin (4 ^ 0))) = {0} := by
      ext p; fin_cases p; rfl
    rw [huniv, Finset.sum_singleton]
    simp only [psiBlock_zero_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  | m + 1, k, hkm => by
    have hk : k < T := lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.succ_pos m)) hkm
    have hk1m : (k + 1) + m ≤ T := by lia
    rw [backwardLyapIter_succ A₁ A₂ C₁ C₂ αBar Q hk m,
      backwardLyapOp_eq_stepBlocks _ _ _ _ h0 h1,
      backwardLyapIter_eq_psiBlock A₁ A₂ C₁ C₂ h0 h1 Q m (k + 1) hk1m]
    let B := augLinearStepBlocks A₁ A₂ C₁ C₂ αBar
    have hB : stepBlocks (A₁ ⟨k, hk⟩) (A₂ ⟨k, hk⟩) (C₁ ⟨k, hk⟩) (C₂ ⟨k, hk⟩) αBar = B k :=
      (augLinearStepBlocks_of_lt A₁ A₂ C₁ C₂ αBar hk).symm
    rw [hB]
    change (∑ b : Fin 4, (B k b)ᵀ * ((psiBlock B (k + 1) m)ᵀ *
        ((1 : Matrix (Fin (4 ^ m)) (Fin (4 ^ m)) ℝ) ⊗ₖ Q) * psiBlock B (k + 1) m) * B k b) =
      (psiBlock B k (m + 1))ᵀ *
        ((1 : Matrix (Fin (4 ^ (m + 1))) (Fin (4 ^ (m + 1))) ℝ) ⊗ₖ Q) * psiBlock B k (m + 1)
    ext i j
    rw [transpose_mul_one_kronecker_mul_entry]
    have hrhs : ∀ b : Fin 4,
        ((B k b)ᵀ * ((psiBlock B (k + 1) m)ᵀ *
            ((1 : Matrix (Fin (4 ^ m)) (Fin (4 ^ m)) ℝ) ⊗ₖ Q) * psiBlock B (k + 1) m) *
          B k b) i j =
          ∑ q : Fin (4 ^ m), ∑ u : ι,
            (psiBlock B (k + 1) m * B k b) (q, u) i *
              ∑ v : ι, Q u v * (psiBlock B (k + 1) m * B k b) (q, v) j := fun b ↦ by
      have hassoc :
          (B k b)ᵀ * ((psiBlock B (k + 1) m)ᵀ *
              ((1 : Matrix (Fin (4 ^ m)) (Fin (4 ^ m)) ℝ) ⊗ₖ Q) * psiBlock B (k + 1) m) *
            B k b =
          (psiBlock B (k + 1) m * B k b)ᵀ *
            ((1 : Matrix (Fin (4 ^ m)) (Fin (4 ^ m)) ℝ) ⊗ₖ Q) *
            (psiBlock B (k + 1) m * B k b) := by
        rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      rw [hassoc, transpose_mul_one_kronecker_mul_entry]
    simp_rw [Matrix.sum_apply, hrhs]
    symm
    refine (Fintype.sum_equiv (eOuter m) _ _ fun _ ↦ rfl).symm.trans ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    simp only [psiBlock_succ_eOuter]

/-- Specialization of `backwardLyapIter_eq_psiBlock` to the normalized system (`Q = 1`),
identifying `backwardLyapIter` with `(psiBarBlock ...)ᵀ * psiBarBlock ...`. -/
theorem backwardLyapIter_norm_eq_psiBarBlock {n m' p q T : ℕ} (plant : Plant n m' p q)
    (ctrl : Controller m' n) (F : Fin T → Matrix (Fin p) (Fin q) ℝ) {αBar : ℝ}
    (h0 : 0 ≤ αBar) (h1 : αBar ≤ 1) {R : Fin (T + 1) → Matrix (Fin n) (Fin n) ℝ}
    (hR : ∀ j, (R j).PosDef) {m k : ℕ} (hkm : k + m ≤ T) :
    backwardLyapIter (normA₁ plant ctrl F αBar hR) (normA₂ plant F hR)
        (normC₁ plant ctrl hR) (normC₂ plant F hR) αBar 1 k m =
      (psiBarBlock plant ctrl F αBar hR k m)ᵀ * psiBarBlock plant ctrl F αBar hR k m := by
  have h := backwardLyapIter_eq_psiBlock (normA₁ plant ctrl F αBar hR) (normA₂ plant F hR)
    (normC₁ plant ctrl hR) (normC₂ plant F hR) h0 h1 1 m k hkm
  have hB : augLinearStepBlocks (normA₁ plant ctrl F αBar hR) (normA₂ plant F hR)
      (normC₁ plant ctrl hR) (normC₂ plant F hR) αBar =
      normStepBlocks plant ctrl F αBar hR :=
    (funext (normStepBlocks_def plant ctrl F αBar hR)).symm
  rw [one_kronecker_one, Matrix.mul_one, hB] at h
  simpa only [psiBarBlock_def] using h

private lemma backwardLyapIter_eq_of_eq {ι : Type*} [Fintype ι] {T : ℕ}
    (A₁ A₂ C₁ C₂ : Fin T → Matrix ι ι ℝ) (αBar : ℝ) {k : ℕ} (hk : k ≤ T)
    (P : Fin (k + 1) → Matrix ι ι ℝ)
    (hstep : ∀ j : Fin k,
      P j.castSucc = backwardLyapOp (A₁ ⟨j.val, lt_of_lt_of_le j.isLt hk⟩)
        (A₂ ⟨j.val, lt_of_lt_of_le j.isLt hk⟩) (C₁ ⟨j.val, lt_of_lt_of_le j.isLt hk⟩)
        (C₂ ⟨j.val, lt_of_lt_of_le j.isLt hk⟩) αBar (P j.succ)) :
    ∀ (d : ℕ) (_hd : d ≤ k),
      P ⟨k - d, Nat.lt_succ_of_le (Nat.sub_le k d)⟩ =
        backwardLyapIter A₁ A₂ C₁ C₂ αBar (P ⟨k, Nat.lt_succ_self k⟩) (k - d) d
  | 0, _ => by simp
  | d + 1, hd => by
    have hk_sub : k - (d + 1) < k :=
      Nat.sub_lt (lt_of_lt_of_le (Nat.succ_pos d) hd) (Nat.succ_pos d)
    have hkT : k - (d + 1) < T := lt_of_lt_of_le hk_sub hk
    have hsucc : (⟨k - (d + 1), hk_sub⟩ : Fin k).succ =
        ⟨k - d, Nat.lt_succ_of_le (Nat.sub_le k d)⟩ := by
      ext; dsimp only [Fin.succ]; omega
    have hcast : (⟨k - (d + 1), hk_sub⟩ : Fin k).castSucc =
        ⟨k - (d + 1), Nat.lt_succ_of_le (Nat.sub_le k (d + 1))⟩ := rfl
    have hih := backwardLyapIter_eq_of_eq A₁ A₂ C₁ C₂ αBar hk P hstep d (Nat.le_of_succ_le hd)
    rw [← hcast, hstep ⟨k - (d + 1), hk_sub⟩, hsucc, hih,
      backwardLyapIter_succ A₁ A₂ C₁ C₂ αBar _ hkT d]
    have hadd : k - (d + 1) + 1 = k - d := by omega
    rw [hadd]

private lemma backwardLyapIter_le_of_ineq {ι : Type*} [Fintype ι] {T : ℕ}
    (A₁ A₂ C₁ C₂ : Fin T → Matrix ι ι ℝ) {αBar : ℝ} (h0 : 0 ≤ αBar) (h1 : αBar ≤ 1)
    {k : ℕ} (hk : k ≤ T) {Q₀ : Matrix ι ι ℝ} (P : Fin (k + 1) → Matrix ι ι ℝ)
    (hQ₀ : Q₀ ≤ P ⟨k, Nat.lt_succ_self k⟩)
    (hstep : ∀ j : Fin k,
      backwardLyapOp (A₁ ⟨j.val, lt_of_lt_of_le j.isLt hk⟩)
        (A₂ ⟨j.val, lt_of_lt_of_le j.isLt hk⟩) (C₁ ⟨j.val, lt_of_lt_of_le j.isLt hk⟩)
        (C₂ ⟨j.val, lt_of_lt_of_le j.isLt hk⟩) αBar (P j.succ) ≤ P j.castSucc) :
    ∀ (d : ℕ) (_hd : d ≤ k),
      backwardLyapIter A₁ A₂ C₁ C₂ αBar Q₀ (k - d) d ≤
        P ⟨k - d, Nat.lt_succ_of_le (Nat.sub_le k d)⟩
  | 0, _ => by simpa using hQ₀
  | d + 1, hd => by
    have hk_sub : k - (d + 1) < k :=
      Nat.sub_lt (lt_of_lt_of_le (Nat.succ_pos d) hd) (Nat.succ_pos d)
    have hkT : k - (d + 1) < T := lt_of_lt_of_le hk_sub hk
    have hsucc : (⟨k - (d + 1), hk_sub⟩ : Fin k).succ =
        ⟨k - d, Nat.lt_succ_of_le (Nat.sub_le k d)⟩ := by
      ext; dsimp only [Fin.succ]; omega
    have hcast : (⟨k - (d + 1), hk_sub⟩ : Fin k).castSucc =
        ⟨k - (d + 1), Nat.lt_succ_of_le (Nat.sub_le k (d + 1))⟩ := rfl
    have hadd : k - (d + 1) + 1 = k - d := by omega
    rw [backwardLyapIter_succ A₁ A₂ C₁ C₂ αBar Q₀ hkT d, hadd]
    have hmono := backwardLyapOp_mono (A₁ ⟨k - (d + 1), hkT⟩) (A₂ ⟨k - (d + 1), hkT⟩)
      (C₁ ⟨k - (d + 1), hkT⟩) (C₂ ⟨k - (d + 1), hkT⟩) h0 h1
      (backwardLyapIter_le_of_ineq A₁ A₂ C₁ C₂ h0 h1 hk P hQ₀ hstep d (Nat.le_of_succ_le hd))
    exact hmono.trans (hsucc ▸ hcast ▸ hstep ⟨k - (d + 1), hk_sub⟩)

/-! ### 3. Repaired Theorem 4.1 (backward Lyapunov equations) -/

section RepairedTheorem41

variable {n m p q T : ℕ} {Ω : Type*} [MeasurableSpace Ω]

private lemma augStepBlocks_eq_lin {plant : Plant n m p q} {ctrl : Controller m n}
    {F : Fin T → Matrix (Fin p) (Fin q) ℝ} {αBar : ℝ} :
    augStepBlocks plant ctrl F αBar =
      augLinearStepBlocks (augA₁ plant ctrl F αBar) (augA₂ plant F)
        (fun _ ↦ augC₁ plant ctrl) (augC₂ plant F) αBar :=
  funext (augStepBlocks_def plant ctrl F αBar)

private lemma backwardLyapIter_slice_step {ι : Type*} [Fintype ι] {T : ℕ}
    (A₁ A₂ C₁ C₂ : Fin T → Matrix ι ι ℝ) (αBar : ℝ) (Q : Matrix ι ι ℝ)
    {k : ℕ} (hk : k ≤ T) (j : Fin k) :
    backwardLyapIter A₁ A₂ C₁ C₂ αBar Q j.val (k - j.val) =
      backwardLyapOp (A₁ ⟨j.val, lt_of_lt_of_le j.isLt hk⟩)
        (A₂ ⟨j.val, lt_of_lt_of_le j.isLt hk⟩) (C₁ ⟨j.val, lt_of_lt_of_le j.isLt hk⟩)
        (C₂ ⟨j.val, lt_of_lt_of_le j.isLt hk⟩) αBar
        (backwardLyapIter A₁ A₂ C₁ C₂ αBar Q j.succ.val (k - j.succ.val)) := by
  have hj_lt : j.val < T := lt_of_lt_of_le j.isLt hk
  have hsub : k - j.val = (k - j.succ.val) + 1 := by simp [Fin.succ]; omega
  rw [hsub, backwardLyapIter_succ A₁ A₂ C₁ C₂ αBar Q hj_lt (k - j.succ.val)]
  rfl

/-- Full-space backward Lyapunov-equation characterization: `IsLinearStochFiniteTimeStable`
of the augmented system is equivalent to existence, for each horizon `k : Fin (T + 1)`, of a
symmetric positive semidefinite backward chain terminating at `Rbar R k` with initial matrix
`≤ (ε₂ / ε₁) • Rbar R 0`. -/
theorem isLinearStochFiniteTimeStable_aug_iff_backwardLyapEq (P : Measure Ω)
    [IsProbabilityMeasure P] (plant : Plant n m p q) (ctrl : Controller m n)
    (F : Fin T → Matrix (Fin p) (Fin q) ℝ) (noise : BernoulliWhiteNoise Ω P T)
    {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 ≤ ε₂)
    {R : Fin (T + 1) → Matrix (Fin n) (Fin n) ℝ} (hR : ∀ k, (R k).PosDef) :
    IsLinearStochFiniteTimeStable P (augA₁ plant ctrl F noise.αBar) (augA₂ plant F)
        (fun _ ↦ augC₁ plant ctrl) (augC₂ plant F) noise ε₁ ε₂ (Rbar R) ↔
      ∀ k : Fin (T + 1), ∃ Q : Fin (k.val + 1) → Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ,
        (∀ j, (Q j).IsSymm ∧ (Q j).PosSemidef) ∧
        Q ⟨k.val, Nat.lt_succ_self k.val⟩ = Rbar R k ∧
        (∀ j : Fin k.val,
          Q j.castSucc = backwardLyapOp (augA₁ plant ctrl F noise.αBar ⟨j.val,
              lt_of_lt_of_le j.isLt (Nat.le_of_lt_succ k.isLt)⟩)
            (augA₂ plant F ⟨j.val, lt_of_lt_of_le j.isLt (Nat.le_of_lt_succ k.isLt)⟩)
            (augC₁ plant ctrl)
            (augC₂ plant F ⟨j.val, lt_of_lt_of_le j.isLt (Nat.le_of_lt_succ k.isLt)⟩)
            noise.αBar (Q j.succ)) ∧
        Q 0 ≤ (ε₂ / ε₁) • Rbar R 0 := by
  rw [isLinearStochFiniteTimeStable_aug_iff_psiBlock P plant ctrl F noise hε₁ hε₂ hR]
  refine forall_congr' fun k ↦ ⟨fun hpsi ↦ ?_, fun ⟨Q, _, hQk, hstep, hQ0⟩ ↦ ?_⟩
  · have hk_le : k.val ≤ T := Nat.le_of_lt_succ k.isLt
    let Q : Fin (k.val + 1) → Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := fun j ↦
      backwardLyapIter (augA₁ plant ctrl F noise.αBar) (augA₂ plant F)
        (fun _ ↦ augC₁ plant ctrl) (augC₂ plant F) noise.αBar (Rbar R k) j.val (k.val - j.val)
    refine ⟨Q, fun j ↦ ?_, ?_, fun j ↦ ?_, ?_⟩
    · have hpsd := (posDef_Rbar (hR k)).posSemidef
      exact ⟨backwardLyapIter_isSymm _ _ _ _ noise.αBar
          (isHermitian_iff_isSymm.mp hpsd.isHermitian) _ _,
        backwardLyapIter_posSemidef _ _ _ _ noise.αBar_nonneg noise.αBar_le_one hpsd _ _⟩
    · simp [Q]
    · exact backwardLyapIter_slice_step _ _ _ _ noise.αBar (Rbar R k) hk_le j
    · have hrew := backwardLyapIter_eq_psiBlock (augA₁ plant ctrl F noise.αBar) (augA₂ plant F)
        (fun _ ↦ augC₁ plant ctrl) (augC₂ plant F) noise.αBar_nonneg noise.αBar_le_one
        (Rbar R k) k.val 0 (by simpa only [zero_add] using Nat.le_of_lt_succ k.isLt)
      dsimp only [Q]
      rw [Fin.val_zero, Nat.sub_zero, hrew]
      simpa only [augStepBlocks_eq_lin] using hpsi
  · have hk_le : k.val ≤ T := Nat.le_of_lt_succ k.isLt
    have heq := backwardLyapIter_eq_of_eq (augA₁ plant ctrl F noise.αBar) (augA₂ plant F)
      (fun _ ↦ augC₁ plant ctrl) (augC₂ plant F) noise.αBar hk_le Q hstep k.val le_rfl
    have h0 : (⟨k.val - k.val, Nat.lt_succ_of_le (Nat.sub_le k.val k.val)⟩ :
        Fin (k.val + 1)) = 0 := by ext; simp
    rw [h0, Nat.sub_self, hQk, backwardLyapIter_eq_psiBlock _ _ _ _ noise.αBar_nonneg
      noise.αBar_le_one (Rbar R k) k.val 0
      (by simpa only [zero_add] using Nat.le_of_lt_succ k.isLt)] at heq
    rw [heq] at hQ0
    simpa only [augStepBlocks_eq_lin] using hQ0

/-- Backward Lyapunov-equation characterization of `IsFiniteTimeStable`: finite-time stability
of the closed-loop LDMFS system is equivalent to existence, for each horizon `k : Fin (T + 1)`,
of a symmetric positive semidefinite backward chain terminating at `Rbar R k` whose
`E₁`-projection at `0` is bounded by `(ε₂ / ε₁) • R 0`. -/
theorem isFiniteTimeStable_iff_backwardLyapEq (P : Measure Ω) [IsProbabilityMeasure P]
    (plant : Plant n m p q) (ctrl : Controller m n) (F : Fin T → Matrix (Fin p) (Fin q) ℝ)
    (noise : BernoulliWhiteNoise Ω P T) {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 ≤ ε₂)
    {R : Fin (T + 1) → Matrix (Fin n) (Fin n) ℝ} (hR : ∀ k, (R k).PosDef) :
    IsFiniteTimeStable P plant ctrl F noise ε₁ ε₂ R ↔
      ∀ k : Fin (T + 1), ∃ Q : Fin (k.val + 1) → Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ,
        (∀ j, (Q j).IsSymm ∧ (Q j).PosSemidef) ∧
        Q ⟨k.val, Nat.lt_succ_self k.val⟩ = Rbar R k ∧
        (∀ j : Fin k.val,
          Q j.castSucc = backwardLyapOp (augA₁ plant ctrl F noise.αBar ⟨j.val,
              lt_of_lt_of_le j.isLt (Nat.le_of_lt_succ k.isLt)⟩)
            (augA₂ plant F ⟨j.val, lt_of_lt_of_le j.isLt (Nat.le_of_lt_succ k.isLt)⟩)
            (augC₁ plant ctrl)
            (augC₂ plant F ⟨j.val, lt_of_lt_of_le j.isLt (Nat.le_of_lt_succ k.isLt)⟩)
            noise.αBar (Q j.succ)) ∧
        (projE₁ n)ᵀ * Q 0 * projE₁ n ≤ (ε₂ / ε₁) • R 0 := by
  rw [isFiniteTimeStable_iff_proj_psiBlock P plant ctrl F noise hε₁ hε₂ hR]
  refine forall_congr' fun k ↦ ⟨fun hpsi ↦ ?_, fun ⟨Q, _, hQk, hstep, hQ0⟩ ↦ ?_⟩
  · have hk_le : k.val ≤ T := Nat.le_of_lt_succ k.isLt
    let Q : Fin (k.val + 1) → Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := fun j ↦
      backwardLyapIter (augA₁ plant ctrl F noise.αBar) (augA₂ plant F)
        (fun _ ↦ augC₁ plant ctrl) (augC₂ plant F) noise.αBar (Rbar R k) j.val (k.val - j.val)
    refine ⟨Q, fun j ↦ ?_, ?_, fun j ↦ ?_, ?_⟩
    · have hpsd := (posDef_Rbar (hR k)).posSemidef
      exact ⟨backwardLyapIter_isSymm _ _ _ _ noise.αBar
          (isHermitian_iff_isSymm.mp hpsd.isHermitian) _ _,
        backwardLyapIter_posSemidef _ _ _ _ noise.αBar_nonneg noise.αBar_le_one hpsd _ _⟩
    · simp [Q]
    · exact backwardLyapIter_slice_step _ _ _ _ noise.αBar (Rbar R k) hk_le j
    · have hrew := backwardLyapIter_eq_psiBlock (augA₁ plant ctrl F noise.αBar) (augA₂ plant F)
        (fun _ ↦ augC₁ plant ctrl) (augC₂ plant F) noise.αBar_nonneg noise.αBar_le_one
        (Rbar R k) k.val 0 (by simpa only [zero_add] using Nat.le_of_lt_succ k.isLt)
      dsimp only [Q]
      rw [Fin.val_zero, Nat.sub_zero, hrew, ← augStepBlocks_eq_lin]
      simpa only [Matrix.transpose_mul, Matrix.mul_assoc] using hpsi
  · have hk_le : k.val ≤ T := Nat.le_of_lt_succ k.isLt
    have heq := backwardLyapIter_eq_of_eq (augA₁ plant ctrl F noise.αBar) (augA₂ plant F)
      (fun _ ↦ augC₁ plant ctrl) (augC₂ plant F) noise.αBar hk_le Q hstep k.val le_rfl
    have h0 : (⟨k.val - k.val, Nat.lt_succ_of_le (Nat.sub_le k.val k.val)⟩ :
        Fin (k.val + 1)) = 0 := by ext; simp
    rw [h0, Nat.sub_self, hQk, backwardLyapIter_eq_psiBlock _ _ _ _ noise.αBar_nonneg
      noise.αBar_le_one (Rbar R k) k.val 0
      (by simpa only [zero_add] using Nat.le_of_lt_succ k.isLt)] at heq
    rw [heq, ← augStepBlocks_eq_lin] at hQ0
    simpa only [Matrix.transpose_mul, Matrix.mul_assoc] using hQ0

/-- Normalized backward Lyapunov-equation characterization of `IsFiniteTimeStable`, terminating
at `1` with initial `E₁`-projection bounded by `(ε₂ / ε₁) • 1`. -/
theorem isFiniteTimeStable_iff_normBackwardLyapEq (P : Measure Ω) [IsProbabilityMeasure P]
    (plant : Plant n m p q) (ctrl : Controller m n) (F : Fin T → Matrix (Fin p) (Fin q) ℝ)
    (noise : BernoulliWhiteNoise Ω P T) {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 ≤ ε₂)
    {R : Fin (T + 1) → Matrix (Fin n) (Fin n) ℝ} (hR : ∀ k, (R k).PosDef) :
    IsFiniteTimeStable P plant ctrl F noise ε₁ ε₂ R ↔
      ∀ k : Fin (T + 1), ∃ Q : Fin (k.val + 1) → Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ,
        (∀ j, (Q j).IsSymm ∧ (Q j).PosSemidef) ∧
        Q ⟨k.val, Nat.lt_succ_self k.val⟩ = 1 ∧
        (∀ j : Fin k.val,
          Q j.castSucc = backwardLyapOp (normA₁ plant ctrl F noise.αBar hR ⟨j.val,
              lt_of_lt_of_le j.isLt (Nat.le_of_lt_succ k.isLt)⟩)
            (normA₂ plant F hR ⟨j.val, lt_of_lt_of_le j.isLt (Nat.le_of_lt_succ k.isLt)⟩)
            (normC₁ plant ctrl hR ⟨j.val, lt_of_lt_of_le j.isLt (Nat.le_of_lt_succ k.isLt)⟩)
            (normC₂ plant F hR ⟨j.val, lt_of_lt_of_le j.isLt (Nat.le_of_lt_succ k.isLt)⟩)
            noise.αBar (Q j.succ)) ∧
        (projE₁ n)ᵀ * Q 0 * projE₁ n ≤ (ε₂ / ε₁) • 1 := by
  rw [isFiniteTimeStable_iff_proj_psiBarBlock P plant ctrl F noise hε₁ hε₂ hR]
  refine forall_congr' fun k ↦ ⟨fun hpsi ↦ ?_, fun ⟨Q, _, hQk, hstep, hQ0⟩ ↦ ?_⟩
  · have hk_le : k.val ≤ T := Nat.le_of_lt_succ k.isLt
    let Q : Fin (k.val + 1) → Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := fun j ↦
      backwardLyapIter (normA₁ plant ctrl F noise.αBar hR) (normA₂ plant F hR)
        (normC₁ plant ctrl hR) (normC₂ plant F hR) noise.αBar 1 j.val (k.val - j.val)
    refine ⟨Q, fun j ↦ ?_, ?_, fun j ↦ ?_, ?_⟩
    · exact ⟨backwardLyapIter_isSymm _ _ _ _ noise.αBar isSymm_one _ _,
        backwardLyapIter_posSemidef _ _ _ _ noise.αBar_nonneg noise.αBar_le_one PosSemidef.one _ _⟩
    · simp [Q]
    · exact backwardLyapIter_slice_step _ _ _ _ noise.αBar 1 hk_le j
    · have hrew := backwardLyapIter_norm_eq_psiBarBlock plant ctrl F noise.αBar_nonneg
        noise.αBar_le_one hR (m := k.val) (k := 0) (by omega)
      dsimp only [Q]
      rw [Fin.val_zero, Nat.sub_zero, hrew]
      simpa only [Matrix.transpose_mul, Matrix.mul_assoc] using hpsi
  · have hk_le : k.val ≤ T := Nat.le_of_lt_succ k.isLt
    have heq := backwardLyapIter_eq_of_eq (normA₁ plant ctrl F noise.αBar hR) (normA₂ plant F hR)
      (normC₁ plant ctrl hR) (normC₂ plant F hR) noise.αBar hk_le Q hstep k.val le_rfl
    have h0 : (⟨k.val - k.val, Nat.lt_succ_of_le (Nat.sub_le k.val k.val)⟩ :
        Fin (k.val + 1)) = 0 := by ext; simp
    rw [h0, Nat.sub_self, hQk, backwardLyapIter_norm_eq_psiBarBlock plant ctrl F noise.αBar_nonneg
      noise.αBar_le_one hR (m := k.val) (k := 0) (by omega)] at heq
    rw [heq] at hQ0
    simpa only [Matrix.transpose_mul, Matrix.mul_assoc] using hQ0

/-- Exact horizon-indexed backward Lyapunov-equation characterization of non-fragile
`IsFiniteTimeStabilizable`. -/
theorem isFiniteTimeStabilizable_iff_backwardLyapEq (P : Measure Ω) [IsProbabilityMeasure P]
    (plant : Plant n m p q) (noise : BernoulliWhiteNoise Ω P T)
    {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 ≤ ε₂)
    {R : Fin (T + 1) → Matrix (Fin n) (Fin n) ℝ} (hR : ∀ k, (R k).PosDef) :
    IsFiniteTimeStabilizable P plant noise ε₁ ε₂ R ↔
      ∃ ctrl : Controller m n, ∀ F : Fin T → Matrix (Fin p) (Fin q) ℝ,
        IsAdmissibleUncertainty F →
        ∀ k : Fin (T + 1), ∃ Q : Fin (k.val + 1) → Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ,
          (∀ j, (Q j).IsSymm ∧ (Q j).PosSemidef) ∧
          Q ⟨k.val, Nat.lt_succ_self k.val⟩ = Rbar R k ∧
          (∀ j : Fin k.val,
            Q j.castSucc = backwardLyapOp (augA₁ plant ctrl F noise.αBar ⟨j.val,
                lt_of_lt_of_le j.isLt (Nat.le_of_lt_succ k.isLt)⟩)
              (augA₂ plant F ⟨j.val, lt_of_lt_of_le j.isLt (Nat.le_of_lt_succ k.isLt)⟩)
              (augC₁ plant ctrl)
              (augC₂ plant F ⟨j.val, lt_of_lt_of_le j.isLt (Nat.le_of_lt_succ k.isLt)⟩)
              noise.αBar (Q j.succ)) ∧
          (projE₁ n)ᵀ * Q 0 * projE₁ n ≤ (ε₂ / ε₁) • R 0 := by
  rw [isFiniteTimeStabilizable_iff]
  exact exists_congr fun ctrl ↦ forall_congr' fun F ↦ imp_congr_right fun _ ↦
    isFiniteTimeStable_iff_backwardLyapEq P plant ctrl F noise hε₁ hε₂ hR

end RepairedTheorem41

/-! ### 4. Repaired Theorem 4.2 (backward Lyapunov inequalities and counterexamples) -/

section RepairedTheorem42

variable {n m p q T : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- Backward Lyapunov-inequality characterization of `IsFiniteTimeStable`: finite-time stability
of the closed-loop LDMFS system is equivalent to existence, for each horizon `k : Fin (T + 1)`,
of a symmetric positive semidefinite backward inequality chain `Rbar R k ≤ Q_k`,
`backwardLyapOp Q_{j+1} ≤ Q_j`, and `(projE₁ n)ᵀ Q_0 projE₁ n ≤ (ε₂ / ε₁) • R 0`. -/
theorem isFiniteTimeStable_iff_backwardLyapIneqFamily (P : Measure Ω) [IsProbabilityMeasure P]
    (plant : Plant n m p q) (ctrl : Controller m n) (F : Fin T → Matrix (Fin p) (Fin q) ℝ)
    (noise : BernoulliWhiteNoise Ω P T) {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 ≤ ε₂)
    {R : Fin (T + 1) → Matrix (Fin n) (Fin n) ℝ} (hR : ∀ k, (R k).PosDef) :
    IsFiniteTimeStable P plant ctrl F noise ε₁ ε₂ R ↔
      ∀ k : Fin (T + 1), ∃ Q : Fin (k.val + 1) → Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ,
        (∀ j, (Q j).IsSymm ∧ (Q j).PosSemidef) ∧
        Rbar R k ≤ Q ⟨k.val, Nat.lt_succ_self k.val⟩ ∧
        (∀ j : Fin k.val,
          backwardLyapOp (augA₁ plant ctrl F noise.αBar ⟨j.val,
              lt_of_lt_of_le j.isLt (Nat.le_of_lt_succ k.isLt)⟩)
            (augA₂ plant F ⟨j.val, lt_of_lt_of_le j.isLt (Nat.le_of_lt_succ k.isLt)⟩)
            (augC₁ plant ctrl)
            (augC₂ plant F ⟨j.val, lt_of_lt_of_le j.isLt (Nat.le_of_lt_succ k.isLt)⟩)
            noise.αBar (Q j.succ) ≤ Q j.castSucc) ∧
        (projE₁ n)ᵀ * Q 0 * projE₁ n ≤ (ε₂ / ε₁) • R 0 := by
  rw [isFiniteTimeStable_iff_backwardLyapEq P plant ctrl F noise hε₁ hε₂ hR]
  refine forall_congr' fun k ↦ ⟨?_, ?_⟩
  · rintro ⟨Q, hsym, hQk, hstep, hQ0⟩
    exact ⟨Q, hsym, le_of_eq hQk.symm, fun j ↦ le_of_eq (hstep j).symm, hQ0⟩
  · rintro ⟨Q, _, hQk, hstep, hQ0⟩
    have hk_le : k.val ≤ T := Nat.le_of_lt_succ k.isLt
    let Pseq : Fin (k.val + 1) → Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := fun j ↦
      backwardLyapIter (augA₁ plant ctrl F noise.αBar) (augA₂ plant F)
        (fun _ ↦ augC₁ plant ctrl) (augC₂ plant F) noise.αBar (Rbar R k) j.val (k.val - j.val)
    refine ⟨Pseq, fun j ↦ ?_, by simp [Pseq], fun j ↦ ?_, ?_⟩
    · have hpsd := (posDef_Rbar (hR k)).posSemidef
      exact ⟨backwardLyapIter_isSymm _ _ _ _ noise.αBar
          (isHermitian_iff_isSymm.mp hpsd.isHermitian) _ _,
        backwardLyapIter_posSemidef _ _ _ _ noise.αBar_nonneg noise.αBar_le_one hpsd _ _⟩
    · exact backwardLyapIter_slice_step _ _ _ _ noise.αBar (Rbar R k) hk_le j
    · have hle := backwardLyapIter_le_of_ineq (augA₁ plant ctrl F noise.αBar) (augA₂ plant F)
        (fun _ ↦ augC₁ plant ctrl) (augC₂ plant F) noise.αBar_nonneg noise.αBar_le_one hk_le Q
        hQk hstep k.val le_rfl
      have h0 : (⟨k.val - k.val, Nat.lt_succ_of_le (Nat.sub_le k.val k.val)⟩ :
          Fin (k.val + 1)) = 0 := by ext; simp
      rw [h0, Nat.sub_self] at hle
      have hproj := Matrix.transpose_mul_mul_le_transpose_mul_mul (by simpa [Pseq] using hle)
        (projE₁ n)
      exact hproj.trans hQ0

/-- Exact horizon-indexed backward Lyapunov-inequality characterization of non-fragile
`IsFiniteTimeStabilizable`. -/
theorem isFiniteTimeStabilizable_iff_backwardLyapIneqFamily (P : Measure Ω) [IsProbabilityMeasure P]
    (plant : Plant n m p q) (noise : BernoulliWhiteNoise Ω P T)
    {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 ≤ ε₂)
    {R : Fin (T + 1) → Matrix (Fin n) (Fin n) ℝ} (hR : ∀ k, (R k).PosDef) :
    IsFiniteTimeStabilizable P plant noise ε₁ ε₂ R ↔
      ∃ ctrl : Controller m n, ∀ F : Fin T → Matrix (Fin p) (Fin q) ℝ,
        IsAdmissibleUncertainty F →
        ∀ k : Fin (T + 1), ∃ Q : Fin (k.val + 1) → Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ,
          (∀ j, (Q j).IsSymm ∧ (Q j).PosSemidef) ∧
          Rbar R k ≤ Q ⟨k.val, Nat.lt_succ_self k.val⟩ ∧
          (∀ j : Fin k.val,
            backwardLyapOp (augA₁ plant ctrl F noise.αBar ⟨j.val,
                lt_of_lt_of_le j.isLt (Nat.le_of_lt_succ k.isLt)⟩)
              (augA₂ plant F ⟨j.val, lt_of_lt_of_le j.isLt (Nat.le_of_lt_succ k.isLt)⟩)
              (augC₁ plant ctrl)
              (augC₂ plant F ⟨j.val, lt_of_lt_of_le j.isLt (Nat.le_of_lt_succ k.isLt)⟩)
              noise.αBar (Q j.succ) ≤ Q j.castSucc) ∧
          (projE₁ n)ᵀ * Q 0 * projE₁ n ≤ (ε₂ / ε₁) • R 0 := by
  rw [isFiniteTimeStabilizable_iff]
  exact exists_congr fun ctrl ↦ forall_congr' fun F ↦ imp_congr_right fun _ ↦
    isFiniteTimeStable_iff_backwardLyapIneqFamily P plant ctrl F noise hε₁ hε₂ hR

/-- **Single-sequence sufficiency (`IsFiniteTimeStable`)**: a single sequence
`Q : Fin (T + 1) → ...` satisfying `Rbar R k ≤ Q k`, `backwardLyapOp (Q k.succ) ≤ Q k.castSucc`,
and `(projE₁ n)ᵀ * Q 0 * projE₁ n ≤ (ε₂ / ε₁) • R 0` implies finite-time stability. -/
theorem isFiniteTimeStable_of_backwardLyapIneq (P : Measure Ω) [IsProbabilityMeasure P]
    (plant : Plant n m p q) (ctrl : Controller m n) (F : Fin T → Matrix (Fin p) (Fin q) ℝ)
    (noise : BernoulliWhiteNoise Ω P T) {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 ≤ ε₂)
    {R : Fin (T + 1) → Matrix (Fin n) (Fin n) ℝ} (hR : ∀ k, (R k).PosDef)
    {Q : Fin (T + 1) → Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (hQk : ∀ k : Fin (T + 1), Rbar R k ≤ Q k)
    (hstep : ∀ k : Fin T,
      backwardLyapOp (augA₁ plant ctrl F noise.αBar k) (augA₂ plant F k)
        (augC₁ plant ctrl) (augC₂ plant F k) noise.αBar (Q k.succ) ≤ Q k.castSucc)
    (hQ0 : (projE₁ n)ᵀ * Q 0 * projE₁ n ≤ (ε₂ / ε₁) • R 0) :
    IsFiniteTimeStable P plant ctrl F noise ε₁ ε₂ R := by
  rw [isFiniteTimeStable_iff_backwardLyapIneqFamily P plant ctrl F noise hε₁ hε₂ hR]
  intro k
  let Qk : Fin (k.val + 1) → Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := fun j ↦
    Q ⟨j.val, lt_of_lt_of_le j.isLt k.isLt⟩
  refine ⟨Qk, fun j ↦ ?_, hQk k, fun j ↦ hstep ⟨j.val, by omega⟩, hQ0⟩
  let j' : Fin (T + 1) := ⟨j.val, lt_of_lt_of_le j.isLt k.isLt⟩
  have hpsd : (Q j').PosSemidef := by
    have hdiff := Matrix.le_iff.mp (hQk j')
    simpa only [sub_add_cancel] using hdiff.add (posDef_Rbar (hR j')).posSemidef
  exact ⟨isHermitian_iff_isSymm.mp hpsd.isHermitian, hpsd⟩

/-- **Single-sequence sufficiency (`IsFiniteTimeStabilizable`)**: if a controller admits a single
backward Lyapunov-inequality sequence across all admissible uncertainties, the LDMFS plant is
finite-time stabilizable. -/
theorem isFiniteTimeStabilizable_of_backwardLyapIneq (P : Measure Ω) [IsProbabilityMeasure P]
    (plant : Plant n m p q) (noise : BernoulliWhiteNoise Ω P T)
    {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 ≤ ε₂)
    {R : Fin (T + 1) → Matrix (Fin n) (Fin n) ℝ} (hR : ∀ k, (R k).PosDef)
    (hctrl : ∃ ctrl : Controller m n, ∀ F : Fin T → Matrix (Fin p) (Fin q) ℝ,
      IsAdmissibleUncertainty F →
      ∃ Q : Fin (T + 1) → Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ,
        (∀ k : Fin (T + 1), Rbar R k ≤ Q k) ∧
        (∀ k : Fin T,
          backwardLyapOp (augA₁ plant ctrl F noise.αBar k) (augA₂ plant F k)
            (augC₁ plant ctrl) (augC₂ plant F k) noise.αBar (Q k.succ) ≤ Q k.castSucc) ∧
        (projE₁ n)ᵀ * Q 0 * projE₁ n ≤ (ε₂ / ε₁) • R 0) :
    IsFiniteTimeStabilizable P plant noise ε₁ ε₂ R :=
  let ⟨ctrl, hF⟩ := hctrl
  ⟨ctrl, fun F hadm ↦
    let ⟨_, hQk, hstep, hQ0⟩ := hF F hadm
    isFiniteTimeStable_of_backwardLyapIneq P plant ctrl F noise hε₁ hε₂ hR hQk hstep hQ0⟩

private noncomputable def twoStepCounterPlant : Plant 2 1 1 1 where
  A₁ := !![1 / 2, 0; 0, 0]
  A₂ := 0
  C₁ := !![0, 0; 1 / 2, 0]
  C₂ := 0
  B := 0
  D := 0
  M := 0
  N₁ := 0
  N₂ := 0

private lemma twoStepCounterPlant_state1 (ctrl : Controller 1 2)
    (F : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ) (ξ : Fin 2 → ℝ) (ω : ProductNoiseOmega 2) :
    let noise := productNoise 2 (1 / 2) (by norm_num) (by norm_num)
    state twoStepCounterPlant ctrl F noise ξ 1 ω =
      ![(1 / 2 : ℝ) * ξ 0, (1 / 2 : ℝ) * ξ 0 * noise.w 0 ω] := by
  dsimp only
  rw [state_succ_of_lt twoStepCounterPlant ctrl F _ ξ (by omega) ω, meanState_zero, state_zero]
  ext i; fin_cases i
  · simp only [twoStepCounterPlant, Matrix.zero_mul, add_zero, smul_zero, zero_mulVec,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, Fin.sum_univ_two, of_apply,
      cons_val', cons_val_zero, cons_val_one, cons_val_fin_one, empty_val', Fin.isValue,
      Fin.zero_eta, mul_zero, zero_mul]
  · simp only [twoStepCounterPlant, Matrix.zero_mul, add_zero, smul_zero, zero_mulVec,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, Fin.sum_univ_two, of_apply,
      cons_val', cons_val_zero, cons_val_one, cons_val_fin_one, empty_val', Fin.isValue,
      Fin.zero_eta, Fin.mk_one, zero_mul, zero_add]; ring

private lemma twoStepCounterPlant_state2 (ctrl : Controller 1 2)
    (F : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ) (ξ : Fin 2 → ℝ) (ω : ProductNoiseOmega 2) :
    let noise := productNoise 2 (1 / 2) (by norm_num) (by norm_num)
    state twoStepCounterPlant ctrl F noise ξ 2 ω =
      ![(1 / 4 : ℝ) * ξ 0, (1 / 4 : ℝ) * ξ 0 * noise.w 1 ω] := by
  dsimp only
  rw [state_succ_of_lt twoStepCounterPlant ctrl F _ ξ (by omega) ω, twoStepCounterPlant_state1]
  ext i; fin_cases i
  · simp [twoStepCounterPlant]; ring
  · simp [twoStepCounterPlant]; ring

private lemma twoStepCounterPlant_step_quad (ctrl : Controller 1 2)
    (F : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ) (ξ : Fin 2 → ℝ) (a b : ℝ) :
    let Pmeas := productNoiseMeasure 2 (1 / 2) (by norm_num) (by norm_num)
    let noise := productNoise 2 (1 / 2) (by norm_num) (by norm_num)
    (∫ ω, state twoStepCounterPlant ctrl F noise ξ 1 ω ⬝ᵥ
        (diagonal ![a, b] *ᵥ state twoStepCounterPlant ctrl F noise ξ 1 ω) ∂Pmeas =
      (a + b) / 4 * ξ 0 ^ 2) ∧
    (∫ ω, state twoStepCounterPlant ctrl F noise ξ 2 ω ⬝ᵥ
        (diagonal ![a, b] *ᵥ state twoStepCounterPlant ctrl F noise ξ 2 ω) ∂Pmeas =
      (a + b) / 16 * ξ 0 ^ 2) := by
  dsimp only
  set Pmeas := productNoiseMeasure 2 (1 / 2) (by norm_num) (by norm_num)
  set noise := productNoise 2 (1 / 2) (by norm_num) (by norm_num)
  refine ⟨?_, ?_⟩
  · have hq : ∀ ω, state twoStepCounterPlant ctrl F noise ξ 1 ω ⬝ᵥ
          (diagonal ![a, b] *ᵥ state twoStepCounterPlant ctrl F noise ξ 1 ω) =
        a / 4 * ξ 0 ^ 2 + b / 4 * ξ 0 ^ 2 * (noise.w 0 ω) ^ 2 := fun ω ↦ by
      rw [twoStepCounterPlant_state1]
      simp [dotProduct, mulVec, diagonal_apply, Fin.sum_univ_two]; ring
    simp_rw [hq]
    rw [integral_add (integrable_const _) ((noise.w_sq_integrable 0).const_mul _),
      integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul,
      noise.w_sq_integral_one 0, mul_one]
    ring
  · have hq : ∀ ω, state twoStepCounterPlant ctrl F noise ξ 2 ω ⬝ᵥ
          (diagonal ![a, b] *ᵥ state twoStepCounterPlant ctrl F noise ξ 2 ω) =
        a / 16 * ξ 0 ^ 2 + b / 16 * ξ 0 ^ 2 * (noise.w 1 ω) ^ 2 := fun ω ↦ by
      rw [twoStepCounterPlant_state2]
      simp [dotProduct, mulVec, diagonal_apply, Fin.sum_univ_two]; ring
    simp_rw [hq]
    rw [integral_add (integrable_const _) ((noise.w_sq_integrable 1).const_mul _),
      integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul,
      noise.w_sq_integral_one 1, mul_one]
    ring

private lemma basis_le_of_matrix_le {ι : Type*} {A B : Matrix ι ι ℝ} (h : A ≤ B) (i : ι) :
    A i i ≤ B i i := by
  have hnn : 0 ≤ (B - A) i i := (Matrix.le_iff.mp h).diag_nonneg
  simp only [Matrix.sub_apply] at hnn; linarith

private lemma twoStepCounter_backward_entry {ctrl : Controller 1 2}
    {F : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ} (k : Fin 2)
    {M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ} (_hM : M.IsSymm) :
    backwardLyapOp (augA₁ twoStepCounterPlant ctrl F (1 / 2) k)
        (augA₂ twoStepCounterPlant F k) (augC₁ twoStepCounterPlant ctrl)
        (augC₂ twoStepCounterPlant F k) (1 / 2) M (Sum.inl 0) (Sum.inl 0) =
      (1 / 4 : ℝ) * M (Sum.inl 0) (Sum.inl 0) + (1 / 4 : ℝ) * M (Sum.inr 1) (Sum.inr 1) := by
  have hA2 : augA₂ twoStepCounterPlant F k = 0 := by simp [augA₂_def, twoStepCounterPlant]
  have hC2 : augC₂ twoStepCounterPlant F k = 0 := by simp [augC₂_def, twoStepCounterPlant]
  have hA1 : augA₁ twoStepCounterPlant ctrl F (1 / 2) k =
      fromBlocks !![1 / 2, 0; 0, 0] 0 0 !![1 / 2, 0; 0, 0] := by
    simp [augA₁_def, twoStepCounterPlant]
  have hC1 : augC₁ twoStepCounterPlant ctrl =
      fromBlocks 0 0 !![0, 0; 1 / 2, 0] !![0, 0; 1 / 2, 0] := by
    simp [augC₁_def, twoStepCounterPlant]
  rw [backwardLyapOp_def, hA2, hC2, hA1, hC1]
  simp only [transpose_zero, Matrix.mul_zero, Matrix.zero_mul, smul_zero, add_zero]
  simp only [Matrix.add_apply, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two,
    fromBlocks_apply₁₁, fromBlocks_apply₂₁, transpose_apply, Matrix.zero_apply, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one, Matrix.cons_val_one,
    Fin.isValue]
  ring

private lemma projE1_00_apply {Q : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ} :
    ((projE₁ 2)ᵀ * Q * projE₁ 2) 0 0 = Q (Sum.inl 0) (Sum.inl 0) := by
  simp [projE₁_def, Matrix.mul_apply, Fintype.sum_sum_type, transpose_apply, Matrix.one_apply]

/-- Counterexample refuting single-sequence backward-inequality necessity under time-varying
weights: on `n = 2`, `T = 2`, `ε₁ = ε₂ = 1`, `αBar = 1 / 2`, with
`R = ![1, diagonal ![1, 3], diagonal ![12, 1]]`, `twoStepCounterPlant` is finite-time stable (and
stabilizable) for every controller and uncertainty, yet no single sequence `Q : Fin 3 → ...`
satisfies `Rbar R k ≤ Q k`, `backwardLyapOp (Q k.succ) ≤ Q k.castSucc`, and
`(projE₁ 2)ᵀ Q 0 projE₁ 2 ≤ 1`. -/
theorem exists_fts_not_singleSeqBackwardLyapIneq :
    let Pmeas := productNoiseMeasure 2 (1 / 2) (by norm_num) (by norm_num)
    let noise := productNoise 2 (1 / 2) (by norm_num) (by norm_num)
    let R : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ := ![1, diagonal ![1, 3], diagonal ![12, 1]]
    ∃ plant : Plant 2 1 1 1,
      (∀ k, (R k).PosDef) ∧ IsFiniteTimeStabilizable Pmeas plant noise 1 1 R ∧
      ∀ (ctrl : Controller 1 2) (F : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ),
        IsFiniteTimeStable Pmeas plant ctrl F noise 1 1 R ∧
        ¬ ∃ Q : Fin 3 → Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ,
          (∀ k, (Q k).IsSymm) ∧ (∀ k, Rbar R k ≤ Q k) ∧
          (∀ k : Fin 2,
            backwardLyapOp (augA₁ plant ctrl F noise.αBar k) (augA₂ plant F k)
              (augC₁ plant ctrl) (augC₂ plant F k) noise.αBar (Q k.succ) ≤ Q k.castSucc) ∧
          (projE₁ 2)ᵀ * Q 0 * projE₁ 2 ≤ ((1 : ℝ) / 1) • R 0 := by
  dsimp only
  set Pmeas := productNoiseMeasure 2 (1 / 2) (by norm_num) (by norm_num)
  set noise := productNoise 2 (1 / 2) (by norm_num) (by norm_num)
  let R : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ := ![1, diagonal ![1, 3], diagonal ![12, 1]]
  have hR : ∀ k : Fin 3, (R k).PosDef := fun k ↦ by
    fin_cases k
    · exact PosDef.one
    · exact posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
    · exact posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have hstable : ∀ (ctrl : Controller 1 2) (F : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ),
      IsFiniteTimeStable Pmeas twoStepCounterPlant ctrl F noise 1 1 R := by
    intro ctrl F ξ hξ k
    have hξ0 : ξ 0 ^ 2 ≤ 1 := by
      have h0 : R 0 = 1 := rfl
      rw [h0, one_mulVec, dotProduct, Fin.sum_univ_two] at hξ
      linarith [mul_self_nonneg (ξ 1)]
    fin_cases k
    · simpa [probReal_univ] using hξ
    · have h1 : R 1 = diagonal ![1, 3] := rfl
      change ∫ ω, state twoStepCounterPlant ctrl F noise ξ 1 ω ⬝ᵥ
        (R 1 *ᵥ state twoStepCounterPlant ctrl F noise ξ 1 ω) ∂Pmeas ≤ 1
      rw [h1, (twoStepCounterPlant_step_quad ctrl F ξ 1 3).1]; linarith
    · have h2 : R 2 = diagonal ![12, 1] := rfl
      change ∫ ω, state twoStepCounterPlant ctrl F noise ξ 2 ω ⬝ᵥ
        (R 2 *ᵥ state twoStepCounterPlant ctrl F noise ξ 2 ω) ∂Pmeas ≤ 1
      rw [h2, (twoStepCounterPlant_step_quad ctrl F ξ 12 1).2]; linarith [sq_nonneg (ξ 0)]
  refine ⟨twoStepCounterPlant, hR, ⟨⟨0, 0⟩, fun F _ ↦ hstable ⟨0, 0⟩ F⟩,
    fun ctrl F ↦ ⟨hstable ctrl F, ?_⟩⟩
  rintro ⟨Q, hsym, hQk, hstep, hQ0⟩
  have hQ2_00 : 12 ≤ Q 2 (Sum.inl 0) (Sum.inl 0) := by
    simpa [Rbar_def, R] using basis_le_of_matrix_le (hQk 2) (Sum.inl 0)
  have hQ2_11 : 1 ≤ Q 2 (Sum.inr 1) (Sum.inr 1) := by
    simpa [Rbar_def, R] using basis_le_of_matrix_le (hQk 2) (Sum.inr 1)
  have hQ1_00 : (13 / 4 : ℝ) ≤ Q 1 (Sum.inl 0) (Sum.inl 0) := by
    have h := basis_le_of_matrix_le (hstep 1) (Sum.inl 0)
    rw [show ((1 : Fin 2).succ : Fin 3) = 2 from rfl,
      show ((1 : Fin 2).castSucc : Fin 3) = 1 from rfl,
      show noise.αBar = 1 / 2 from rfl, twoStepCounter_backward_entry 1 (hsym 2)] at h
    linarith
  have hQ1_11 : 3 ≤ Q 1 (Sum.inr 1) (Sum.inr 1) := by
    simpa [Rbar_def, R] using basis_le_of_matrix_le (hQk 1) (Sum.inr 1)
  have hQ0_00 : (25 / 16 : ℝ) ≤ Q 0 (Sum.inl 0) (Sum.inl 0) := by
    have h := basis_le_of_matrix_le (hstep 0) (Sum.inl 0)
    rw [show ((0 : Fin 2).succ : Fin 3) = 1 from rfl,
      show ((0 : Fin 2).castSucc : Fin 3) = 0 from rfl,
      show noise.αBar = 1 / 2 from rfl, twoStepCounter_backward_entry 0 (hsym 1)] at h
    linarith
  have hbound : Q 0 (Sum.inl 0) (Sum.inl 0) ≤ 1 := by
    have h := basis_le_of_matrix_le hQ0 0
    rw [projE1_00_apply] at h
    simpa [R] using h
  linarith

/-- Counterexample refuting strict positive-definite necessity in backward Lyapunov chains:
on `n = 2`, `T = 2`, `ε₁ = ε₂ = 1`, `αBar = 1 / 2`, and `R = ![1, 2 • 1, 8 • 1]`,
`twoStepCounterPlant` is finite-time stable (and stabilizable) for every controller and
uncertainty, yet no `k = 2` backward inequality chain `(Q 0, Q 1, Q 2)` consists of positive
definite matrices. -/
theorem exists_fts_not_posDefBackwardLyap :
    let Pmeas := productNoiseMeasure 2 (1 / 2) (by norm_num) (by norm_num)
    let noise := productNoise 2 (1 / 2) (by norm_num) (by norm_num)
    let R : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ := ![1, (2 : ℝ) • 1, (8 : ℝ) • 1]
    ∃ plant : Plant 2 1 1 1,
      (∀ k, (R k).PosDef) ∧ IsFiniteTimeStabilizable Pmeas plant noise 1 1 R ∧
      ∀ (ctrl : Controller 1 2) (F : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ),
        IsFiniteTimeStable Pmeas plant ctrl F noise 1 1 R ∧
        ¬ ∃ Q : Fin 3 → Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ,
          (∀ j, (Q j).PosDef) ∧ Rbar R 2 ≤ Q 2 ∧
          (∀ j : Fin 2,
            backwardLyapOp (augA₁ plant ctrl F noise.αBar j) (augA₂ plant F j)
              (augC₁ plant ctrl) (augC₂ plant F j) noise.αBar (Q j.succ) ≤ Q j.castSucc) ∧
          (projE₁ 2)ᵀ * Q 0 * projE₁ 2 ≤ ((1 : ℝ) / 1) • R 0 := by
  dsimp only
  set Pmeas := productNoiseMeasure 2 (1 / 2) (by norm_num) (by norm_num)
  set noise := productNoise 2 (1 / 2) (by norm_num) (by norm_num)
  let R : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ := ![1, (2 : ℝ) • 1, (8 : ℝ) • 1]
  have hR : ∀ k : Fin 3, (R k).PosDef := fun k ↦ by
    fin_cases k
    · exact PosDef.one
    · exact PosDef.one.smul (by norm_num)
    · exact PosDef.one.smul (by norm_num)
  have hstable : ∀ (ctrl : Controller 1 2) (F : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ),
      IsFiniteTimeStable Pmeas twoStepCounterPlant ctrl F noise 1 1 R := by
    intro ctrl F ξ hξ k
    have hξ0 : ξ 0 ^ 2 ≤ 1 := by
      have h0 : R 0 = 1 := rfl
      rw [h0, one_mulVec, dotProduct, Fin.sum_univ_two] at hξ
      linarith [mul_self_nonneg (ξ 1)]
    fin_cases k
    · simpa [probReal_univ] using hξ
    · have h1 : R 1 = diagonal ![2, 2] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [R]
      change ∫ ω, state twoStepCounterPlant ctrl F noise ξ 1 ω ⬝ᵥ
        (R 1 *ᵥ state twoStepCounterPlant ctrl F noise ξ 1 ω) ∂Pmeas ≤ 1
      rw [h1, (twoStepCounterPlant_step_quad ctrl F ξ 2 2).1]; linarith
    · have h2 : R 2 = diagonal ![8, 8] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [R]
      change ∫ ω, state twoStepCounterPlant ctrl F noise ξ 2 ω ⬝ᵥ
        (R 2 *ᵥ state twoStepCounterPlant ctrl F noise ξ 2 ω) ∂Pmeas ≤ 1
      rw [h2, (twoStepCounterPlant_step_quad ctrl F ξ 8 8).2]; linarith
  refine ⟨twoStepCounterPlant, hR, ⟨⟨0, 0⟩, fun F _ ↦ hstable ⟨0, 0⟩ F⟩,
    fun ctrl F ↦ ⟨hstable ctrl F, ?_⟩⟩
  rintro ⟨Q, hpos, hQ2, hstep, hQ0⟩
  have hsym : ∀ j, (Q j).IsSymm := fun j ↦ isHermitian_iff_isSymm.mp (hpos j).isHermitian
  have hQ2_00 : 8 ≤ Q 2 (Sum.inl 0) (Sum.inl 0) := by
    simpa [Rbar_def, R] using basis_le_of_matrix_le hQ2 (Sum.inl 0)
  have hQ2_11 : 8 ≤ Q 2 (Sum.inr 1) (Sum.inr 1) := by
    simpa [Rbar_def, R] using basis_le_of_matrix_le hQ2 (Sum.inr 1)
  have hQ1_00 : 4 ≤ Q 1 (Sum.inl 0) (Sum.inl 0) := by
    have h := basis_le_of_matrix_le (hstep 1) (Sum.inl 0)
    rw [show ((1 : Fin 2).succ : Fin 3) = 2 from rfl,
      show ((1 : Fin 2).castSucc : Fin 3) = 1 from rfl,
      show noise.αBar = 1 / 2 from rfl, twoStepCounter_backward_entry 1 (hsym 2)] at h
    linarith
  have hQ1_11 : 0 < Q 1 (Sum.inr 1) (Sum.inr 1) := by
    have hquad := (hpos 1).dotProduct_mulVec_pos (x := Pi.single (Sum.inr 1) 1) (by simp)
    simpa [dotProduct, mulVec] using hquad
  have hQ0_00 : 1 < Q 0 (Sum.inl 0) (Sum.inl 0) := by
    have h := basis_le_of_matrix_le (hstep 0) (Sum.inl 0)
    rw [show ((0 : Fin 2).succ : Fin 3) = 1 from rfl,
      show ((0 : Fin 2).castSucc : Fin 3) = 0 from rfl,
      show noise.αBar = 1 / 2 from rfl, twoStepCounter_backward_entry 0 (hsym 1)] at h
    linarith
  have hbound : Q 0 (Sum.inl 0) (Sum.inl 0) ≤ 1 := by
    have h := basis_le_of_matrix_le hQ0 0
    rw [projE1_00_apply] at h
    simpa [R] using h
  linarith

end RepairedTheorem42

end Papers.arxiv_2208_01414
