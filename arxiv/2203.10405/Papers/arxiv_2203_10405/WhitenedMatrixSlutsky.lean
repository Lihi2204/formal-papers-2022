module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrey Sarantsev, "IID Time Series
   Testing", arXiv:2203.10405, https://arxiv.org/abs/2203.10405. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_10405.CovarianceCLT
public import Papers.arxiv_2203_10405.SymmetricTestFunctions
public import TauCeti.Probability.Distributions.Gaussian.ChiSquared
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Measurable
import TauCeti.Analysis.Matrix.MeasurableSpace
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Matrix Whitening, Kronecker Quadratic Forms, and Slutsky Transfers (`arXiv:2203.10405v2`)

This module formalizes the whitening-map infrastructure (`IsContinuousWhiteningMap`,
`canonicalWhiteningMap`, `isContinuousWhiteningMap_canonicalWhiteningMap`,
`mul_transpose_eq_inv_iff_transpose_mul_eq_inv_of_isSymm`), erratum counterexample
(`exists_posDef_mul_transpose_eq_inv_and_mul_mul_transpose_ne_one`), Kronecker quadratic-form
identities, and matrix-Slutsky / chi-squared / Ljung–Box transfer theorems underlying
Lemma 4 (`\label{lemma:CLT-iid}`), Theorem 5 (`\label{thm:empirical}`), and Corollaries 6–8
(`\label{cor:iid}`, `\label{cor:iid-Ljung}`, `\label{cor:test-general}`) of Andrey Sarantsev,
*"IID Time Series Testing"* (`arXiv:2203.10405v2`, `testing.tex:226-375`).
-/

public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory Real
open scoped ENNReal Kronecker MatrixOrder NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2203_10405

/-! ### 1. Continuous Whitening Maps, Canonical Square-Root Inverse, and Erratum Counterexample -/

section WhiteningMaps

/-- A measurable map $\Phi : \mathbb{R}^{m \times m} \to \mathbb{R}^{m \times m}$ continuous on
the cone $\mathcal{P}(m)$ of positive-definite symmetric matrices with
$\Phi(A)^\top \Phi(A) = A^{-1}$ and $\Phi(A) A \Phi(A)^\top = I_m$ (`testing.tex:226, 242, 373`). -/
def IsContinuousWhiteningMap {m : ℕ}
    (Φ : Matrix (Fin m) (Fin m) ℝ → Matrix (Fin m) (Fin m) ℝ) : Prop :=
  Measurable Φ ∧
    ∀ A : Matrix (Fin m) (Fin m) ℝ, A.PosDef →
      ContinuousWithinAt Φ {B : Matrix (Fin m) (Fin m) ℝ | B.PosDef} A ∧
        (Φ A)ᵀ * Φ A = A⁻¹ ∧ Φ A * A * (Φ A)ᵀ = 1

lemma isContinuousWhiteningMap_def {m : ℕ}
    (Φ : Matrix (Fin m) (Fin m) ℝ → Matrix (Fin m) (Fin m) ℝ) :
    IsContinuousWhiteningMap Φ =
      (Measurable Φ ∧
        ∀ A : Matrix (Fin m) (Fin m) ℝ, A.PosDef →
          ContinuousWithinAt Φ {B : Matrix (Fin m) (Fin m) ℝ | B.PosDef} A ∧
            (Φ A)ᵀ * Φ A = A⁻¹ ∧ Φ A * A * (Φ A)ᵀ = 1) := by rfl

@[simp]
lemma isContinuousWhiteningMap_iff {m : ℕ}
    (Φ : Matrix (Fin m) (Fin m) ℝ → Matrix (Fin m) (Fin m) ℝ) :
    IsContinuousWhiteningMap Φ ↔
      Measurable Φ ∧
        ∀ A : Matrix (Fin m) (Fin m) ℝ, A.PosDef →
          ContinuousWithinAt Φ {B : Matrix (Fin m) (Fin m) ℝ | B.PosDef} A ∧
            (Φ A)ᵀ * Φ A = A⁻¹ ∧ Φ A * A * (Φ A)ᵀ = 1 := by rfl

/-- For any invertible matrix $A$, $B^\top B = A^{-1}$ implies $B A B^\top = I$. -/
theorem mul_mul_transpose_eq_one_of_transpose_mul_eq_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℝ} (hA : IsUnit A) (hB : Bᵀ * B = A⁻¹) : B * A * Bᵀ = 1 := by
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  exact mul_eq_one_comm.mp (by rw [← Matrix.mul_assoc, hB, Matrix.nonsing_inv_mul A hdet])

/-- For any invertible matrix $A$, $B^\top B = A^{-1}$ is equivalent to $B A B^\top = I$. -/
theorem transpose_mul_eq_inv_iff_mul_mul_transpose_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℝ} (hA : IsUnit A) : Bᵀ * B = A⁻¹ ↔ B * A * Bᵀ = 1 := by
  refine ⟨mul_mul_transpose_eq_one_of_transpose_mul_eq_inv hA, fun hB ↦ ?_⟩
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  have hleft : Bᵀ * (B * A) = 1 := mul_eq_one_comm.mp hB
  calc
    Bᵀ * B = (Bᵀ * B) * (A * A⁻¹) := by rw [Matrix.mul_nonsing_inv A hdet, Matrix.mul_one]
    _ = (Bᵀ * (B * A)) * A⁻¹ := by simp only [Matrix.mul_assoc]
    _ = A⁻¹ := by rw [hleft, Matrix.one_mul]

/-- When $B$ is symmetric, $B B^\top = A^{-1}$ and $B^\top B = A^{-1}$ are equivalent. -/
theorem mul_transpose_eq_inv_iff_transpose_mul_eq_inv_of_isSymm {ι : Type*} [Fintype ι]
    [DecidableEq ι] {A B : Matrix ι ι ℝ} (hB : B.IsSymm) : B * Bᵀ = A⁻¹ ↔ Bᵀ * B = A⁻¹ := by
  rw [hB.eq]

/-- The paper's canonical whitening map $\Phi(A) := (A^{1/2})^{-1}$ (`testing.tex:226`). -/
noncomputable def canonicalWhiteningMap {m : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  open scoped Matrix.Norms.L2Operator in
  (CFC.sqrt A)⁻¹

lemma canonicalWhiteningMap_def {m : ℕ} :
    canonicalWhiteningMap (m := m) =
      fun A : Matrix (Fin m) (Fin m) ℝ ↦
        open scoped Matrix.Norms.L2Operator in (CFC.sqrt A)⁻¹ := by rfl

@[simp]
lemma canonicalWhiteningMap_apply {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) :
    canonicalWhiteningMap A = open scoped Matrix.Norms.L2Operator in (CFC.sqrt A)⁻¹ := by rfl

/-- For positive-definite $A$, $(A^{1/2})^{-1}$ is symmetric. -/
theorem isSymm_canonicalWhiteningMap_of_posDef {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.PosDef) : (canonicalWhiteningMap A).IsSymm := hA.inv_cfc_sqrt_transpose

/-- For positive-definite $A$, $\Phi(A) \Phi(A)^\top = A^{-1}$ for $\Phi(A) = (A^{1/2})^{-1}$. -/
theorem canonicalWhiteningMap_mul_transpose_of_posDef {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.PosDef) : canonicalWhiteningMap A * (canonicalWhiteningMap A)ᵀ = A⁻¹ :=
  hA.inv_cfc_sqrt_mul_transpose

/-- For positive-definite $A$, $\Phi(A)^\top \Phi(A) = A^{-1}$ for $\Phi(A) = (A^{1/2})^{-1}$. -/
theorem canonicalWhiteningMap_transpose_mul_of_posDef {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.PosDef) : (canonicalWhiteningMap A)ᵀ * canonicalWhiteningMap A = A⁻¹ := by
  rw [(isSymm_canonicalWhiteningMap_of_posDef hA).eq]
  simpa only [(isSymm_canonicalWhiteningMap_of_posDef hA).eq] using
    canonicalWhiteningMap_mul_transpose_of_posDef hA

/-- For positive-definite $A$, $\Phi(A) A \Phi(A)^\top = I_m$ for $\Phi(A) = (A^{1/2})^{-1}$. -/
theorem canonicalWhiteningMap_mul_mul_transpose_of_posDef {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.PosDef) : canonicalWhiteningMap A * A * (canonicalWhiteningMap A)ᵀ = 1 :=
  mul_mul_transpose_eq_one_of_transpose_mul_eq_inv
    ((Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr hA.det_pos.ne'))
    (canonicalWhiteningMap_transpose_mul_of_posDef hA)

/-- Continuity of `canonicalWhiteningMap` along any filter of eventually Hermitian matrices
converging to a positive-definite limit $A$. -/
theorem tendsto_canonicalWhiteningMap_of_isHermitian {m : ℕ} {α : Type*} {l : Filter α}
    {M_seq : α → Matrix (Fin m) (Fin m) ℝ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.PosDef) (hlim : Tendsto M_seq l (𝓝 A))
    (hherm : ∀ᶠ n in l, (M_seq n).IsHermitian) :
    Tendsto (fun n ↦ canonicalWhiteningMap (M_seq n)) l (𝓝 (canonicalWhiteningMap A)) :=
  hA.tendsto_inv_cfc_sqrt_of_isHermitian hlim hherm

/-- Measurability of `canonicalWhiteningMap` on real $m \times m$ matrices. -/
theorem measurable_canonicalWhiteningMap {m : ℕ} :
    Measurable (canonicalWhiteningMap (m := m)) := by
  open scoped Matrix.Norms.L2Operator in
  exact TauCeti.measurable_matrix_inv.comp CFC.measurable_sqrt

/-- Continuity of `canonicalWhiteningMap` on the cone $\mathcal{P}(m)$ of positive-definite
symmetric matrices (`testing.tex:226`). -/
theorem continuousWithinAt_canonicalWhiteningMap_of_posDef {m : ℕ}
    {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.PosDef) :
    ContinuousWithinAt (canonicalWhiteningMap (m := m))
      {B : Matrix (Fin m) (Fin m) ℝ | B.PosDef} A :=
  tendsto_canonicalWhiteningMap_of_isHermitian hA
    (tendsto_id.mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall fun _ hB ↦ hB.isHermitian)

/-- The paper's canonical whitening map $\Phi(A) = (A^{1/2})^{-1}$ satisfies
`IsContinuousWhiteningMap` for every dimension $m$ (`testing.tex:226`). -/
theorem isContinuousWhiteningMap_canonicalWhiteningMap {m : ℕ} :
    IsContinuousWhiteningMap (canonicalWhiteningMap (m := m)) :=
  ⟨measurable_canonicalWhiteningMap, fun _ hA ↦
    ⟨continuousWithinAt_canonicalWhiteningMap_of_posDef hA,
      canonicalWhiteningMap_transpose_mul_of_posDef hA,
      canonicalWhiteningMap_mul_mul_transpose_of_posDef hA⟩⟩

/-- **Erratum Counterexample (`testing.tex:226, 242, 373`)**: for non-symmetric $B$, the condition
$B B^\top = A^{-1}$ on a positive-definite matrix $A$ does not imply $B A B^\top = I$ or
$B^\top B = A^{-1}$. Witness: $A = \mathrm{diag}(1, 4)$ and
$B = \begin{pmatrix} 0 & 1 \\ -1/2 & 0 \end{pmatrix}$. -/
theorem exists_posDef_mul_transpose_eq_inv_and_mul_mul_transpose_ne_one :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ,
      A.PosDef ∧ B * Bᵀ = A⁻¹ ∧ B * A * Bᵀ ≠ 1 ∧ Bᵀ * B ≠ A⁻¹ := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 4]
  let B : Matrix (Fin 2) (Fin 2) ℝ := ![![0, 1], ![-2⁻¹, 0]]
  have hA_pos : A.PosDef := Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hA_inv : A⁻¹ = Matrix.diagonal ![1, (4 : ℝ)⁻¹] := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply, Fin.sum_univ_two]
  have hBBt : B * Bᵀ = A⁻¹ := by
    rw [hA_inv]; ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    simp only [Matrix.transpose_apply]
    fin_cases i <;> fin_cases j <;> simp [B]; norm_num
  have hBABt : B * A * Bᵀ ≠ 1 := by
    intro h
    have h00 : (B * A * Bᵀ) 0 0 = (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 :=
      congrFun (congrFun h 0) 0
    rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.mul_apply, Fin.sum_univ_two] at h00
    simp only [Matrix.transpose_apply] at h00
    simp [A, B] at h00
  have hBtB : Bᵀ * B ≠ A⁻¹ := by
    intro h
    have h00 : (Bᵀ * B) 0 0 = A⁻¹ 0 0 := congrFun (congrFun h 0) 0
    rw [hA_inv, Matrix.mul_apply, Fin.sum_univ_two] at h00
    simp only [Matrix.transpose_apply] at h00
    simp [B] at h00
    norm_num at h00
  exact ⟨A, B, hA_pos, hBBt, hBABt, hBtB⟩

end WhiteningMaps

/-! ### 2. Kronecker Block-Diagonal Whitening Action and Quadratic-Form Identities -/

section KroneckerWhitening

/-- The $K$-lag block-diagonal Kronecker whitening matrix $I_K \otimes (B \otimes B)$
(`testing.tex:231, 242, 371`). -/
noncomputable def blockKroneckerMatrix (K : ℕ) {m : ℕ} (B : Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin K × (Fin m × Fin m)) (Fin K × (Fin m × Fin m)) ℝ :=
  (1 : Matrix (Fin K) (Fin K) ℝ) ⊗ₖ (B ⊗ₖ B)

lemma blockKroneckerMatrix_def (K : ℕ) {m : ℕ} (B : Matrix (Fin m) (Fin m) ℝ) :
    blockKroneckerMatrix K B = (1 : Matrix (Fin K) (Fin K) ℝ) ⊗ₖ (B ⊗ₖ B) := by rfl

@[simp]
lemma blockKroneckerMatrix_apply (K : ℕ) {m : ℕ} (B : Matrix (Fin m) (Fin m) ℝ)
    (p q : Fin K × (Fin m × Fin m)) :
    blockKroneckerMatrix K B p q =
      (1 : Matrix (Fin K) (Fin K) ℝ) p.1 q.1 * (B p.2.1 q.2.1 * B p.2.2 q.2.2) := by rfl

/-- The map $B \mapsto I_K \otimes (B \otimes B)$ is continuous. -/
theorem continuous_blockKroneckerMatrix (K m : ℕ) :
    Continuous (blockKroneckerMatrix K (m := m)) := by
  refine continuous_pi fun p ↦ continuous_pi fun q ↦ ?_
  simp only [blockKroneckerMatrix_apply]
  exact continuous_const.mul ((Continuous.matrix_elem continuous_id p.2.1 q.2.1).mul
    (Continuous.matrix_elem continuous_id p.2.2 q.2.2))

/-- The map $B \mapsto I_K \otimes (B \otimes B)$ is measurable. -/
theorem measurable_blockKroneckerMatrix (K m : ℕ) :
    Measurable (blockKroneckerMatrix K (m := m)) :=
  (continuous_blockKroneckerMatrix K m).measurable

/-- The whitened multi-lag vector $(I_K \otimes (B \otimes B)) v$ (`testing.tex:231, 253, 371`). -/
noncomputable def whitenedMultiVec {m K : ℕ} (B : Matrix (Fin m) (Fin m) ℝ)
    (v : EuclideanSpace ℝ (Fin K × (Fin m × Fin m))) :
    EuclideanSpace ℝ (Fin K × (Fin m × Fin m)) :=
  (blockKroneckerMatrix K B).toEuclideanLin v

lemma whitenedMultiVec_def {m K : ℕ} (B : Matrix (Fin m) (Fin m) ℝ)
    (v : EuclideanSpace ℝ (Fin K × (Fin m × Fin m))) :
    whitenedMultiVec B v = (blockKroneckerMatrix K B).toEuclideanLin v := by rfl

@[simp]
lemma whitenedMultiVec_apply {m K : ℕ} (B : Matrix (Fin m) (Fin m) ℝ)
    (v : EuclideanSpace ℝ (Fin K × (Fin m × Fin m))) (q : Fin K × (Fin m × Fin m)) :
    whitenedMultiVec B v q = (blockKroneckerMatrix K B).toEuclideanLin v q := by rfl

private lemma toEuclideanLin_apply_eq {κ ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix κ ι ℝ) (v : EuclideanSpace ℝ ι) (i : κ) :
    M.toEuclideanLin v i = M.mulVec v.ofLp i := by
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]

/-- Lag-wise coordinate action of `whitenedMultiVec`: at lag $k$, `whitenedMultiVec B v` acts by
the single-lag Kronecker matrix $B \otimes B$. -/
theorem whitenedMultiVec_apply_eq_kronecker_mulVec {m K : ℕ} (B : Matrix (Fin m) (Fin m) ℝ)
    (v : EuclideanSpace ℝ (Fin K × (Fin m × Fin m))) (k : Fin K) (p : Fin m × Fin m) :
    whitenedMultiVec B v (k, p) = (B ⊗ₖ B).mulVec (fun p' ↦ v (k, p')) p := by
  rw [whitenedMultiVec_apply, toEuclideanLin_apply_eq, Matrix.mulVec, dotProduct,
    Fintype.sum_prod_type]
  simp only [blockKroneckerMatrix_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply]

/-- **Kronecker covariance-whitening identity** (`testing.tex:242`): if $B A B^\top = I_m$, then
$(I_K \otimes (B \otimes B)) (I_K \otimes (A \otimes A)) (I_K \otimes (B \otimes B))^\top = I$. -/
theorem blockKroneckerMatrix_mul_cov_mul_transpose (K : ℕ) {m : ℕ}
    {A B : Matrix (Fin m) (Fin m) ℝ} (hB : B * A * Bᵀ = 1) :
    blockKroneckerMatrix K B * ((1 : Matrix (Fin K) (Fin K) ℝ) ⊗ₖ (A ⊗ₖ A)) *
      (blockKroneckerMatrix K B)ᵀ = 1 := by
  rw [blockKroneckerMatrix_def, ← Matrix.kroneckerMap_transpose, Matrix.transpose_one,
    ← Matrix.kroneckerMap_transpose, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, Matrix.one_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    hB, Matrix.one_kronecker_one, Matrix.one_kronecker_one]

/-- Inversion commutes with the Kronecker square for any invertible matrix $A$:
$(A \otimes A)^{-1} = A^{-1} \otimes A^{-1}$ (`testing.tex:242`). -/
theorem kronecker_inv_eq_inv_kronecker {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : IsUnit A) : (A ⊗ₖ A)⁻¹ = A⁻¹ ⊗ₖ A⁻¹ := by
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  refine Matrix.inv_eq_left_inv ?_
  rw [← Matrix.mul_kronecker_mul, Matrix.nonsing_inv_mul A hdet, Matrix.one_kronecker_one]

/-- **Kronecker quadratic-form factorization** (`testing.tex:373`): if $A$ is invertible and
$B^\top B = A^{-1}$, then $(B \otimes B)^\top (B \otimes B) = (A \otimes A)^{-1}$. -/
theorem kronecker_transpose_mul_eq_inv {m : ℕ} {A B : Matrix (Fin m) (Fin m) ℝ}
    (hA : IsUnit A) (hB : Bᵀ * B = A⁻¹) : (B ⊗ₖ B)ᵀ * (B ⊗ₖ B) = (A ⊗ₖ A)⁻¹ := by
  rw [← Matrix.kroneckerMap_transpose, ← Matrix.mul_kronecker_mul, hB,
    kronecker_inv_eq_inv_kronecker hA]

/-- **Single-lag quadratic-form identity** (`testing.tex:373`): if $A$ is invertible and
$B^\top B = A^{-1}$, then $\|(B \otimes B) w\|^2 = w^\top (A \otimes A)^{-1} w$. -/
theorem norm_sq_kronecker_toEuclideanLin {m : ℕ} {A B : Matrix (Fin m) (Fin m) ℝ}
    (hA : IsUnit A) (hB : Bᵀ * B = A⁻¹) (w : EuclideanSpace ℝ (Fin m × Fin m)) :
    ‖(B ⊗ₖ B).toEuclideanLin w‖ ^ 2 = w.ofLp ⬝ᵥ (A ⊗ₖ A)⁻¹.mulVec w.ofLp := by
  rw [EuclideanSpace.real_norm_sq_eq]
  have hdot : ∑ i : Fin m × Fin m, ((B ⊗ₖ B).toEuclideanLin w i) ^ 2 =
      (B ⊗ₖ B).mulVec w.ofLp ⬝ᵥ (B ⊗ₖ B).mulVec w.ofLp := by
    simp only [dotProduct, toEuclideanLin_apply_eq, sq]
  rw [hdot, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm,
    Matrix.mulVec_mulVec, kronecker_transpose_mul_eq_inv hA hB]

/-- Multi-lag decomposition of `‖whitenedMultiVec B v‖ ^ 2` into lag-wise quadratic forms. -/
theorem norm_sq_whitenedMultiVec {m K : ℕ} {A B : Matrix (Fin m) (Fin m) ℝ}
    (hA : IsUnit A) (hB : Bᵀ * B = A⁻¹) (v : EuclideanSpace ℝ (Fin K × (Fin m × Fin m))) :
    ‖whitenedMultiVec B v‖ ^ 2 =
      ∑ k : Fin K, (fun p ↦ v (k, p)) ⬝ᵥ (A ⊗ₖ A)⁻¹.mulVec (fun p ↦ v (k, p)) := by
  rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  let w : EuclideanSpace ℝ (Fin m × Fin m) := WithLp.toLp 2 (fun p ↦ v (k, p))
  have hlag : ∑ p : Fin m × Fin m, (whitenedMultiVec B v (k, p)) ^ 2 =
      ‖(B ⊗ₖ B).toEuclideanLin w‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [whitenedMultiVec_apply_eq_kronecker_mulVec, toEuclideanLin_apply_eq]
  rw [hlag, norm_sq_kronecker_toEuclideanLin hA hB w]

private lemma sum_fin_succ_eq_sum_Icc (K : ℕ) (g : ℕ → ℝ) :
    ∑ k : Fin K, g (k.1 + 1) = ∑ j ∈ Finset.Icc 1 K, g j := by
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ g (k + 1))]
  refine Finset.sum_nbij (· + 1) ?_ (fun _ _ _ _ h ↦ Nat.succ.inj h) ?_ fun _ _ ↦ rfl
  · intro k hk; exact Finset.mem_Icc.mpr ⟨Nat.succ_pos k, Finset.mem_range.mp hk⟩
  · intro j hj
    rcases Finset.mem_Icc.mp (Finset.mem_coe.mp hj) with ⟨h1, hK⟩
    exact ⟨j - 1, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), Nat.sub_add_cancel h1⟩

private lemma empiricalCorrMultiVec_slice_eq {Ω : Type*} (X : ℕ → Ω → ℝ) {m : ℕ}
    (f : Fin m → ℝ → ℝ) (K N : ℕ) (ω : Ω) (k : Fin K) :
    (fun p : Fin m × Fin m ↦ (empiricalCorrMultiVec X f K N ω).ofLp (k, p)) =
      (empiricalCorrVec X f N (k.1 + 1) ω).ofLp := by
  ext p; rw [empiricalCorrMultiVec_apply, empiricalCorrVec_apply]

private lemma empiricalCovMultiVec_slice_eq {Ω : Type*} (X : ℕ → Ω → ℝ) {m : ℕ}
    (f : Fin m → ℝ → ℝ) (K N : ℕ) (ω : Ω) (k : Fin K) :
    (fun p : Fin m × Fin m ↦ (empiricalCovMultiVec X f K N ω).ofLp (k, p)) =
      (empiricalCovVec X f N (k.1 + 1) ω).ofLp := by
  ext p; rw [empiricalCovMultiVec_apply, empiricalCovVec_apply]

/-- **Corollary 8 quadratic-form identity for correlation statistics** (`testing.tex:371-375`):
if $\hat{\mathcal{C}}$ is invertible and $B^\top B = \hat{\mathcal{C}}^{-1}$, then
$\|N^{1/2} (I_K \otimes (B \otimes B)) \hat{\mathbb{C}}\|^2 = \tilde{\mathbb{T}}_N$. -/
theorem norm_sq_whitened_empiricalCorrMultiVec_of_transpose_mul {Ω : Type*}
    (X : ℕ → Ω → ℝ) {m : ℕ} (f : Fin m → ℝ → ℝ) (K N : ℕ) (ω : Ω)
    {B : Matrix (Fin m) (Fin m) ℝ} (hunit : IsUnit (empiricalZeroLagCorrMatrix X f N ω))
    (hB : Bᵀ * B = (empiricalZeroLagCorrMatrix X f N ω)⁻¹) :
    ‖√(N : ℝ) • whitenedMultiVec B (empiricalCorrMultiVec X f K N ω)‖ ^ 2 =
      generalBoxPierceCorrStat X f K N ω := by
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, Real.sq_sqrt (Nat.cast_nonneg N),
    norm_sq_whitenedMultiVec hunit hB, generalBoxPierceCorrStat_def,
    empiricalLimitingCorrMatrix_def]
  congr 1; simp_rw [empiricalCorrMultiVec_slice_eq]
  exact sum_fin_succ_eq_sum_Icc K fun j ↦ (empiricalCorrVec X f N j ω).ofLp ⬝ᵥ
    (empiricalZeroLagCorrMatrix X f N ω ⊗ₖ empiricalZeroLagCorrMatrix X f N ω)⁻¹.mulVec
      (empiricalCorrVec X f N j ω).ofLp

/-- **Corollary 8 quadratic-form identity for correlation statistics with canonical whitening**
(`testing.tex:371-375`). -/
theorem norm_sq_whitened_empiricalCorrMultiVec {Ω : Type*}
    (X : ℕ → Ω → ℝ) {m : ℕ} (f : Fin m → ℝ → ℝ) (K N : ℕ) (ω : Ω)
    (hpos : (empiricalZeroLagCorrMatrix X f N ω).PosDef) :
    ‖√(N : ℝ) • whitenedMultiVec (canonicalWhiteningMap (empiricalZeroLagCorrMatrix X f N ω))
        (empiricalCorrMultiVec X f K N ω)‖ ^ 2 = generalBoxPierceCorrStat X f K N ω :=
  norm_sq_whitened_empiricalCorrMultiVec_of_transpose_mul X f K N ω
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hpos.det_pos.ne'))
    (canonicalWhiteningMap_transpose_mul_of_posDef hpos)

/-- **Corollary 8 quadratic-form identity for covariance statistics** (`testing.tex:366, 371-375`):
if $\hat{\mathcal{Q}}$ is invertible and $B^\top B = \hat{\mathcal{Q}}^{-1}$, then
$\|N^{1/2} (I_K \otimes (B \otimes B)) \hat{\mathbb{Q}}\|^2 = \tilde{\mathbb{T}}_N$. -/
theorem norm_sq_whitened_empiricalCovMultiVec_of_transpose_mul {Ω : Type*}
    (X : ℕ → Ω → ℝ) {m : ℕ} (f : Fin m → ℝ → ℝ) (K N : ℕ) (ω : Ω)
    {B : Matrix (Fin m) (Fin m) ℝ} (hunit : IsUnit (empiricalZeroLagCovMatrix X f N ω))
    (hB : Bᵀ * B = (empiricalZeroLagCovMatrix X f N ω)⁻¹) :
    ‖√(N : ℝ) • whitenedMultiVec B (empiricalCovMultiVec X f K N ω)‖ ^ 2 =
      generalBoxPierceCovStat X f K N ω := by
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, Real.sq_sqrt (Nat.cast_nonneg N),
    norm_sq_whitenedMultiVec hunit hB, generalBoxPierceCovStat_def, empiricalLimitingCovMatrix_def]
  congr 1; simp_rw [empiricalCovMultiVec_slice_eq]
  exact sum_fin_succ_eq_sum_Icc K fun j ↦ (empiricalCovVec X f N j ω).ofLp ⬝ᵥ
    (empiricalZeroLagCovMatrix X f N ω ⊗ₖ empiricalZeroLagCovMatrix X f N ω)⁻¹.mulVec
      (empiricalCovVec X f N j ω).ofLp

/-- **Corollary 8 quadratic-form identity for covariance statistics with canonical whitening**
(`testing.tex:366, 371-375`). -/
theorem norm_sq_whitened_empiricalCovMultiVec {Ω : Type*}
    (X : ℕ → Ω → ℝ) {m : ℕ} (f : Fin m → ℝ → ℝ) (K N : ℕ) (ω : Ω)
    (hpos : (empiricalZeroLagCovMatrix X f N ω).PosDef) :
    ‖√(N : ℝ) • whitenedMultiVec (canonicalWhiteningMap (empiricalZeroLagCovMatrix X f N ω))
        (empiricalCovMultiVec X f K N ω)‖ ^ 2 = generalBoxPierceCovStat X f K N ω :=
  norm_sq_whitened_empiricalCovMultiVec_of_transpose_mul X f K N ω
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hpos.det_pos.ne'))
    (canonicalWhiteningMap_transpose_mul_of_posDef hpos)

/-- **Corollary 8 Ljung–Box quadratic-form identity**: for `N > K`, `0 ≤ (N : ℝ) + c`, invertible
`A`, and `Bᵀ * B = A⁻¹`, the squared norm of the Ljung–Box rescaled whitened vector equals the
weighted sum of quadratic forms. -/
theorem norm_sq_ljungBox_rescaled_whitenedMultiVec {m K N : ℕ} {c : ℝ}
    (hNK : K < N) (hc : 0 ≤ (N : ℝ) + c)
    {A B : Matrix (Fin m) (Fin m) ℝ} (hA : IsUnit A) (hB : Bᵀ * B = A⁻¹)
    (v : EuclideanSpace ℝ (Fin K × (Fin m × Fin m))) :
    ‖WithLp.toLp 2 (fun q : Fin K × (Fin m × Fin m) ↦
        √((N : ℝ) * ((N : ℝ) + c) / ((N : ℝ) - ((q.1.1 + 1 : ℕ) : ℝ))) *
          whitenedMultiVec B v q)‖ ^ 2 =
      (N : ℝ) * ((N : ℝ) + c) * ∑ k : Fin K,
        ((N : ℝ) - ((k.1 + 1 : ℕ) : ℝ))⁻¹ *
          ((fun p ↦ v (k, p)) ⬝ᵥ (A ⊗ₖ A)⁻¹.mulVec (fun p ↦ v (k, p))) := by
  rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hden : 0 < (N : ℝ) - ((k.1 + 1 : ℕ) : ℝ) := by
    have hlt : ((k.1 + 1 : ℕ) : ℝ) < (N : ℝ) := Nat.cast_lt.mpr (lt_of_le_of_lt k.2 hNK)
    linarith
  have hfrac : 0 ≤ (N : ℝ) * ((N : ℝ) + c) / ((N : ℝ) - ((k.1 + 1 : ℕ) : ℝ)) :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg N) hc) hden.le
  let w : EuclideanSpace ℝ (Fin m × Fin m) := WithLp.toLp 2 (fun p ↦ v (k, p))
  have hlag : ∑ p : Fin m × Fin m, (whitenedMultiVec B v (k, p)) ^ 2 =
      (fun p ↦ v (k, p)) ⬝ᵥ (A ⊗ₖ A)⁻¹.mulVec (fun p ↦ v (k, p)) := by
    have h1 : ∑ p : Fin m × Fin m, (whitenedMultiVec B v (k, p)) ^ 2 =
        ‖(B ⊗ₖ B).toEuclideanLin w‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      exact Finset.sum_congr rfl fun p _ ↦ by
        rw [whitenedMultiVec_apply_eq_kronecker_mulVec, toEuclideanLin_apply_eq]
    rw [h1, norm_sq_kronecker_toEuclideanLin hA hB w]
  calc
    ∑ p : Fin m × Fin m, (√((N : ℝ) * ((N : ℝ) + c) / ((N : ℝ) - ((k.1 + 1 : ℕ) : ℝ))) *
          whitenedMultiVec B v (k, p)) ^ 2
        = ((N : ℝ) * ((N : ℝ) + c) / ((N : ℝ) - ((k.1 + 1 : ℕ) : ℝ))) *
            ∑ p : Fin m × Fin m, (whitenedMultiVec B v (k, p)) ^ 2 := by
          simp_rw [mul_pow, Real.sq_sqrt hfrac, ← Finset.mul_sum]
    _ = (N : ℝ) * ((N : ℝ) + c) * (((N : ℝ) - ((k.1 + 1 : ℕ) : ℝ))⁻¹ *
          ((fun p ↦ v (k, p)) ⬝ᵥ (A ⊗ₖ A)⁻¹.mulVec (fun p ↦ v (k, p)))) := by
          rw [hlag, div_eq_mul_inv, mul_assoc]

/-- Corollary 8 Ljung–Box squared-norm identity for correlation statistics with canonical
whitening (`testing.tex:359, 371-375`). -/
theorem norm_sq_ljungBox_whitened_empiricalCorrMultiVec {Ω : Type*}
    (X : ℕ → Ω → ℝ) {m : ℕ} (f : Fin m → ℝ → ℝ) (c : ℝ) (K N : ℕ) (ω : Ω)
    (hNK : K < N) (hc : 0 ≤ (N : ℝ) + c) (hpos : (empiricalZeroLagCorrMatrix X f N ω).PosDef) :
    ‖WithLp.toLp 2 (fun q : Fin K × (Fin m × Fin m) ↦
        √((N : ℝ) * ((N : ℝ) + c) / ((N : ℝ) - ((q.1.1 + 1 : ℕ) : ℝ))) *
          whitenedMultiVec (canonicalWhiteningMap (empiricalZeroLagCorrMatrix X f N ω))
            (empiricalCorrMultiVec X f K N ω) q)‖ ^ 2 =
      generalLjungBoxCorrStat X f c K N ω := by
  rw [norm_sq_ljungBox_rescaled_whitenedMultiVec hNK hc
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hpos.det_pos.ne'))
    (canonicalWhiteningMap_transpose_mul_of_posDef hpos),
    generalLjungBoxCorrStat_def, empiricalLimitingCorrMatrix_def]
  congr 1; simp_rw [empiricalCorrMultiVec_slice_eq]
  exact sum_fin_succ_eq_sum_Icc K fun j ↦ ((N : ℝ) - (j : ℝ))⁻¹ *
    ((empiricalCorrVec X f N j ω).ofLp ⬝ᵥ
      (empiricalZeroLagCorrMatrix X f N ω ⊗ₖ empiricalZeroLagCorrMatrix X f N ω)⁻¹.mulVec
        (empiricalCorrVec X f N j ω).ofLp)

/-- Corollary 8 Ljung–Box squared-norm identity for covariance statistics with canonical
whitening (`testing.tex:359, 366, 371-375`). -/
theorem norm_sq_ljungBox_whitened_empiricalCovMultiVec {Ω : Type*}
    (X : ℕ → Ω → ℝ) {m : ℕ} (f : Fin m → ℝ → ℝ) (c : ℝ) (K N : ℕ) (ω : Ω)
    (hNK : K < N) (hc : 0 ≤ (N : ℝ) + c) (hpos : (empiricalZeroLagCovMatrix X f N ω).PosDef) :
    ‖WithLp.toLp 2 (fun q : Fin K × (Fin m × Fin m) ↦
        √((N : ℝ) * ((N : ℝ) + c) / ((N : ℝ) - ((q.1.1 + 1 : ℕ) : ℝ))) *
          whitenedMultiVec (canonicalWhiteningMap (empiricalZeroLagCovMatrix X f N ω))
            (empiricalCovMultiVec X f K N ω) q)‖ ^ 2 =
      generalLjungBoxCovStat X f c K N ω := by
  rw [norm_sq_ljungBox_rescaled_whitenedMultiVec hNK hc
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hpos.det_pos.ne'))
    (canonicalWhiteningMap_transpose_mul_of_posDef hpos),
    generalLjungBoxCovStat_def, empiricalLimitingCovMatrix_def]
  congr 1; simp_rw [empiricalCovMultiVec_slice_eq]
  exact sum_fin_succ_eq_sum_Icc K fun j ↦ ((N : ℝ) - (j : ℝ))⁻¹ *
    ((empiricalCovVec X f N j ω).ofLp ⬝ᵥ
      (empiricalZeroLagCovMatrix X f N ω ⊗ₖ empiricalZeroLagCovMatrix X f N ω)⁻¹.mulVec
        (empiricalCovVec X f N j ω).ofLp)

end KroneckerWhitening

/-! ### 3. Matrix-Slutsky, Chi-Squared, and Ljung–Box Transfer Theorems -/

section MatrixSlutskyTransfers

private lemma tendstoInDistribution_congr_target {J E Ω₁ Ω₂ : Type*} {Ω : J → Type*}
    [∀ i, MeasurableSpace (Ω i)] {P : (i : J) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    [MeasurableSpace Ω₁] {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁]
    [MeasurableSpace Ω₂] {P₂ : Measure Ω₂} [IsProbabilityMeasure P₂]
    [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {X : (i : J) → Ω i → E} {Z₁ : Ω₁ → E} {Z₂ : Ω₂ → E} {l : Filter J}
    (hX : TendstoInDistribution X l Z₁ P P₁) (hZ₂ : AEMeasurable Z₂ P₂)
    (hmap : P₁.map Z₁ = P₂.map Z₂) : TendstoInDistribution X l Z₂ P P₂ := by
  have hp1 : IsProbabilityMeasure (P₁.map Z₁) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hX.aemeasurable_limit MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  have hp2 : IsProbabilityMeasure (P₂.map Z₂) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hZ₂ MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  have hpm : (⟨P₁.map Z₁, hp1⟩ : ProbabilityMeasure E) = ⟨P₂.map Z₂, hp2⟩ := Subtype.ext hmap
  exact ⟨hX.forall_aemeasurable, hZ₂, hpm ▸ hX.tendsto⟩

private lemma smul_whitenedMultiVec_eq {m K : ℕ} (c : ℝ) (B : Matrix (Fin m) (Fin m) ℝ)
    (v : EuclideanSpace ℝ (Fin K × (Fin m × Fin m))) :
    c • whitenedMultiVec B v = (blockKroneckerMatrix K B).toEuclideanLin (c • v) := by
  rw [whitenedMultiVec_def, map_smul]

variable {Ω Ω' Ω'' : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
  [MeasurableSpace Ω''] {P'' : Measure Ω''} [IsProbabilityMeasure P'']

private lemma tendstoInDistribution_whitenedMultiVec_of_matrix_ae
    {m K : ℕ} {V : ℕ → Ω → EuclideanSpace ℝ (Fin K × (Fin m × Fin m))}
    {Z : Ω' → EuclideanSpace ℝ (Fin K × (Fin m × Fin m))}
    {Y : Ω'' → EuclideanSpace ℝ (Fin K × (Fin m × Fin m))}
    {A B₀ : Matrix (Fin m) (Fin m) ℝ} {B_seq : ℕ → Ω → Matrix (Fin m) (Fin m) ℝ}
    (hV : TendstoInDistribution (fun (N : ℕ) ω ↦ √(N : ℝ) • V N ω) atTop Z (fun _ ↦ P) P')
    (hZ : HasLaw Z (multivariateGaussian 0 ((1 : Matrix (Fin K) (Fin K) ℝ) ⊗ₖ (A ⊗ₖ A))) P')
    (hA : A.PosSemidef) (hB₀ : B₀ * A * B₀ᵀ = 1)
    (hB_meas : ∀ N, AEMeasurable (B_seq N) P)
    (hB_ae : ∀ᵐ ω ∂P, Tendsto (fun N ↦ B_seq N ω) atTop (𝓝 B₀))
    (hY : HasLaw Y (multivariateGaussian 0 1) P'') :
    TendstoInDistribution (fun (N : ℕ) ω ↦ √(N : ℝ) • whitenedMultiVec (B_seq N ω) (V N ω))
      atTop Y (fun _ ↦ P) P'' := by
  have hS : ((1 : Matrix (Fin K) (Fin K) ℝ) ⊗ₖ (A ⊗ₖ A)).PosSemidef :=
    posSemidef_kronecker Matrix.PosSemidef.one (posSemidef_kronecker hA hA)
  have hcov := blockKroneckerMatrix_mul_cov_mul_transpose K hB₀
  have hclt := ProbabilityTheory.tendstoInDistribution_matrix_multivariateGaussian_of_tendsto_ae
    hS hV hZ (fun N ↦ (measurable_blockKroneckerMatrix K m).comp_aemeasurable (hB_meas N))
    (hB_ae.mono fun _ hω ↦ (continuous_blockKroneckerMatrix K m).continuousAt.tendsto.comp hω)
    (hcov.symm ▸ hY)
  have heq : (fun (N : ℕ) ω ↦ (blockKroneckerMatrix K (B_seq N ω)).toEuclideanLin
      (√(N : ℝ) • V N ω)) =
      fun (N : ℕ) ω ↦ √(N : ℝ) • whitenedMultiVec (B_seq N ω) (V N ω) := by
    ext N ω q; rw [← smul_whitenedMultiVec_eq]
  exact heq ▸ hclt

/-- **Lemma 4 transfer (`\label{lemma:CLT-iid}`, `testing.tex:228-243`)**: if
$N^{1/2} V_N \Rightarrow \mathcal{N}(0, I_K \otimes (A \otimes A))$ with $A$ positive semidefinite
and $B A B^\top = I_m$, then
$N^{1/2} (I_K \otimes (B \otimes B)) V_N \Rightarrow \mathcal{N}(0, I)$. -/
theorem tendstoInDistribution_whitenedMultiVec_of_clt
    {m K : ℕ} {V : ℕ → Ω → EuclideanSpace ℝ (Fin K × (Fin m × Fin m))}
    {Z : Ω' → EuclideanSpace ℝ (Fin K × (Fin m × Fin m))}
    {Y : Ω'' → EuclideanSpace ℝ (Fin K × (Fin m × Fin m))}
    {A B : Matrix (Fin m) (Fin m) ℝ}
    (hV : TendstoInDistribution (fun (N : ℕ) ω ↦ √(N : ℝ) • V N ω) atTop Z (fun _ ↦ P) P')
    (hZ : HasLaw Z (multivariateGaussian 0 ((1 : Matrix (Fin K) (Fin K) ℝ) ⊗ₖ (A ⊗ₖ A))) P')
    (hA : A.PosSemidef) (hB : B * A * Bᵀ = 1)
    (hY : HasLaw Y (multivariateGaussian 0 1) P'') :
    TendstoInDistribution (fun (N : ℕ) ω ↦ √(N : ℝ) • whitenedMultiVec B (V N ω))
      atTop Y (fun _ ↦ P) P'' :=
  tendstoInDistribution_whitenedMultiVec_of_matrix_ae hV hZ hA hB (B_seq := fun _ _ ↦ B)
    (fun _ ↦ aemeasurable_const) (ae_of_all _ fun _ ↦ tendsto_const_nhds) hY

/-- **Theorem 5 transfer for general continuous whitening maps (`\label{thm:empirical}`,
`testing.tex:250-268`)**. -/
theorem tendstoInDistribution_estimated_whitenedMultiVec_of_clt
    {m K : ℕ} {V : ℕ → Ω → EuclideanSpace ℝ (Fin K × (Fin m × Fin m))}
    {Z : Ω' → EuclideanSpace ℝ (Fin K × (Fin m × Fin m))}
    {Y : Ω'' → EuclideanSpace ℝ (Fin K × (Fin m × Fin m))}
    {A : Matrix (Fin m) (Fin m) ℝ} {A_hat : ℕ → Ω → Matrix (Fin m) (Fin m) ℝ}
    {Φ : Matrix (Fin m) (Fin m) ℝ → Matrix (Fin m) (Fin m) ℝ}
    (hV : TendstoInDistribution (fun (N : ℕ) ω ↦ √(N : ℝ) • V N ω) atTop Z (fun _ ↦ P) P')
    (hZ : HasLaw Z (multivariateGaussian 0 ((1 : Matrix (Fin K) (Fin K) ℝ) ⊗ₖ (A ⊗ₖ A))) P')
    (hA : A.PosSemidef)
    (hΦ_meas : Measurable Φ) (hΦ_cont : ContinuousAt Φ A) (hΦ_white : Φ A * A * (Φ A)ᵀ = 1)
    (hA_hat_meas : ∀ N, AEMeasurable (A_hat N) P)
    (hA_hat_ae : ∀ᵐ ω ∂P, Tendsto (fun N ↦ A_hat N ω) atTop (𝓝 A))
    (hY : HasLaw Y (multivariateGaussian 0 1) P'') :
    TendstoInDistribution (fun (N : ℕ) ω ↦ √(N : ℝ) • whitenedMultiVec (Φ (A_hat N ω)) (V N ω))
      atTop Y (fun _ ↦ P) P'' :=
  tendstoInDistribution_whitenedMultiVec_of_matrix_ae hV hZ hA hΦ_white
    (fun N ↦ hΦ_meas.comp_aemeasurable (hA_hat_meas N))
    (hA_hat_ae.mono fun _ hω ↦ hΦ_cont.tendsto.comp hω) hY

/-- Theorem 5 transfer specialized to any `IsContinuousWhiteningMap Φ` at positive-definite $A$
for symmetric estimators $\hat{A}_N \to A$ a.s. (`testing.tex:250-268`). -/
theorem tendstoInDistribution_estimated_whitenedMultiVec_of_isContinuousWhiteningMap
    {m K : ℕ} {V : ℕ → Ω → EuclideanSpace ℝ (Fin K × (Fin m × Fin m))}
    {Z : Ω' → EuclideanSpace ℝ (Fin K × (Fin m × Fin m))}
    {Y : Ω'' → EuclideanSpace ℝ (Fin K × (Fin m × Fin m))}
    {A : Matrix (Fin m) (Fin m) ℝ} {A_hat : ℕ → Ω → Matrix (Fin m) (Fin m) ℝ}
    {Φ : Matrix (Fin m) (Fin m) ℝ → Matrix (Fin m) (Fin m) ℝ}
    (hV : TendstoInDistribution (fun (N : ℕ) ω ↦ √(N : ℝ) • V N ω) atTop Z (fun _ ↦ P) P')
    (hZ : HasLaw Z (multivariateGaussian 0 ((1 : Matrix (Fin K) (Fin K) ℝ) ⊗ₖ (A ⊗ₖ A))) P')
    (hA : A.PosDef) (hΦ : IsContinuousWhiteningMap Φ)
    (hA_hat_meas : ∀ N, AEMeasurable (A_hat N) P)
    (hA_hat_symm : ∀ N ω, (A_hat N ω).IsSymm)
    (hA_hat_ae : ∀ᵐ ω ∂P, Tendsto (fun N ↦ A_hat N ω) atTop (𝓝 A))
    (hY : HasLaw Y (multivariateGaussian 0 1) P'') :
    TendstoInDistribution (fun (N : ℕ) ω ↦ √(N : ℝ) • whitenedMultiVec (Φ (A_hat N ω)) (V N ω))
      atTop Y (fun _ ↦ P) P'' := by
  rcases hΦ with ⟨hΦ_meas, hΦ_pos⟩
  rcases hΦ_pos A hA with ⟨hΦ_cont, _, hΦ_white⟩
  refine tendstoInDistribution_whitenedMultiVec_of_matrix_ae hV hZ hA.posSemidef hΦ_white
    (fun N ↦ hΦ_meas.comp_aemeasurable (hA_hat_meas N)) ?_ hY
  filter_upwards [hA_hat_ae] with ω hω
  have hpos := hA.eventually_posDef_of_isHermitian hω (Eventually.of_forall fun N ↦ by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hA_hat_symm N ω)
  exact hΦ_cont.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hω hpos)

/-- **Theorem 5 transfer for the canonical square-root inverse whitening map**
(`testing.tex:226, 250-268`), obtained directly from
`tendstoInDistribution_estimated_whitenedMultiVec_of_isContinuousWhiteningMap` and
`isContinuousWhiteningMap_canonicalWhiteningMap`. -/
theorem tendstoInDistribution_estimated_canonical_whitenedMultiVec_of_clt
    {m K : ℕ} {V : ℕ → Ω → EuclideanSpace ℝ (Fin K × (Fin m × Fin m))}
    {Z : Ω' → EuclideanSpace ℝ (Fin K × (Fin m × Fin m))}
    {Y : Ω'' → EuclideanSpace ℝ (Fin K × (Fin m × Fin m))}
    {A : Matrix (Fin m) (Fin m) ℝ} {A_hat : ℕ → Ω → Matrix (Fin m) (Fin m) ℝ}
    (hV : TendstoInDistribution (fun (N : ℕ) ω ↦ √(N : ℝ) • V N ω) atTop Z (fun _ ↦ P) P')
    (hZ : HasLaw Z (multivariateGaussian 0 ((1 : Matrix (Fin K) (Fin K) ℝ) ⊗ₖ (A ⊗ₖ A))) P')
    (hA : A.PosDef) (hA_hat_meas : ∀ N, AEMeasurable (A_hat N) P)
    (hA_hat_symm : ∀ N ω, (A_hat N ω).IsSymm)
    (hA_hat_ae : ∀ᵐ ω ∂P, Tendsto (fun N ↦ A_hat N ω) atTop (𝓝 A))
    (hY : HasLaw Y (multivariateGaussian 0 1) P'') :
    TendstoInDistribution
      (fun (N : ℕ) ω ↦ √(N : ℝ) • whitenedMultiVec (canonicalWhiteningMap (A_hat N ω)) (V N ω))
      atTop Y (fun _ ↦ P) P'' :=
  tendstoInDistribution_estimated_whitenedMultiVec_of_isContinuousWhiteningMap hV hZ hA
    isContinuousWhiteningMap_canonicalWhiteningMap hA_hat_meas hA_hat_symm hA_hat_ae hY

omit [IsProbabilityMeasure P'] in
/-- The squared Euclidean norm of a standard multivariate Gaussian vector $\mathcal{N}(0, I_d)$
follows the chi-squared distribution $\chi^2_d$ (`testing.tex:295`). -/
theorem hasLaw_norm_sq_multivariateGaussian_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Z : Ω' → EuclideanSpace ℝ ι}
    (hZ : HasLaw Z (multivariateGaussian 0 (1 : Matrix ι ι ℝ)) P') :
    HasLaw (fun ω' ↦ ‖Z ω'‖ ^ 2)
      (TauCeti.Probability.chiSquaredMeasure (Fintype.card ι)) P' := by
  have hcont : Continuous (fun x : EuclideanSpace ℝ ι ↦ ‖x‖ ^ 2) := continuous_norm.pow 2
  refine ⟨hcont.measurable.comp_aemeasurable hZ.aemeasurable, ?_⟩
  change P'.map ((fun x : EuclideanSpace ℝ ι ↦ ‖x‖ ^ 2) ∘ Z) = _
  rw [← AEMeasurable.map_map_of_aemeasurable hcont.measurable.aemeasurable hZ.aemeasurable,
    hZ.map_eq, TauCeti.Probability.multivariateGaussian_one_eq_map_pi 0]
  have h0 : (fun i : ι ↦ gaussianReal ((0 : EuclideanSpace ℝ ι) i) 1) =
      fun _ : ι ↦ gaussianReal 0 1 := by ext i; rfl
  rw [h0, Measure.map_map hcont.measurable (WithLp.measurable_toLp 2 (ι → ℝ))]
  have hcomp : ((fun x : EuclideanSpace ℝ ι ↦ ‖x‖ ^ 2) ∘ WithLp.toLp 2) =
      fun y : ι → ℝ ↦ ∑ i : ι, (y i) ^ 2 := by
    ext y; simp only [Function.comp_apply, EuclideanSpace.real_norm_sq_eq]
  rw [hcomp, TauCeti.Probability.map_sum_sq_pi_gaussianReal 1]
  have hid : (fun x : ℝ ↦ ((1 : ℝ≥0) : ℝ) * x) = id := by ext x; simp
  rw [hid, Measure.map_id]

/-- Continuous-mapping transfer to $\chi^2_d$: if $W_N \Rightarrow \mathcal{N}(0, I_d)$, then
$\|W_N\|^2 \Rightarrow \chi^2_d$ (`testing.tex:295`). -/
theorem tendstoInDistribution_norm_sq_chiSquaredMeasure {ι : Type*} [Fintype ι] [DecidableEq ι]
    {W : ℕ → Ω → EuclideanSpace ℝ ι} {Z : Ω' → EuclideanSpace ℝ ι} {W_chi : Ω'' → ℝ}
    (hWZ : TendstoInDistribution W atTop Z (fun _ ↦ P) P')
    (hZ : HasLaw Z (multivariateGaussian 0 (1 : Matrix ι ι ℝ)) P')
    (hW_chi : HasLaw W_chi (TauCeti.Probability.chiSquaredMeasure (Fintype.card ι)) P'') :
    TendstoInDistribution (fun N ω ↦ ‖W N ω‖ ^ 2) atTop W_chi (fun _ ↦ P) P'' :=
  tendstoInDistribution_congr_target (hWZ.continuous_comp (continuous_norm.pow 2))
    hW_chi.aemeasurable
    ((hasLaw_norm_sq_multivariateGaussian_one hZ).map_eq.trans hW_chi.map_eq.symm)

/-- **Ljung–Box scaling limit** (`\label{eq:conv}`, `testing.tex:322`): for any $c \in \mathbb{R}$
and lag $k \in \mathbb{N}$, $\sqrt{(N + c) / (N - k)} \to 1$ as $N \to \infty$. -/
theorem tendsto_ljungBox_scale (c : ℝ) (k : ℕ) :
    Tendsto (fun N : ℕ ↦ √(((N : ℝ) + c) / ((N : ℝ) - (k : ℝ)))) atTop (𝓝 1) := by
  have hinv : Tendsto (fun N : ℕ ↦ ((N : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hnum : Tendsto (fun N : ℕ ↦ 1 + c * ((N : ℝ))⁻¹) atTop (𝓝 1) := by
    simpa only [mul_zero, add_zero] using tendsto_const_nhds.add (tendsto_const_nhds.mul hinv)
  have hden : Tendsto (fun N : ℕ ↦ 1 - (k : ℝ) * ((N : ℝ))⁻¹) atTop (𝓝 1) := by
    simpa only [mul_zero, sub_zero] using tendsto_const_nhds.sub (tendsto_const_nhds.mul hinv)
  have hquot : Tendsto (fun N : ℕ ↦ ((N : ℝ) + c) / ((N : ℝ) - (k : ℝ))) atTop (𝓝 1) := by
    have hdiv : Tendsto ((fun N : ℕ ↦ 1 + c * ((N : ℝ))⁻¹) /
        (fun N : ℕ ↦ 1 - (k : ℝ) * ((N : ℝ))⁻¹)) atTop (𝓝 1) := by
      simpa only [div_one] using hnum.div hden one_ne_zero
    refine hdiv.congr' ?_
    filter_upwards [eventually_gt_atTop (max 0 k)] with N hN
    have hN0 : (N : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt (lt_of_le_of_lt (le_max_left 0 k) hN))
    have hNk : (N : ℝ) - (k : ℝ) ≠ 0 := by
      have hlt : (k : ℝ) < (N : ℝ) := Nat.cast_lt.mpr (lt_of_le_of_lt (le_max_right 0 k) hN)
      linarith
    simp only [Pi.div_apply]
    field_simp [hN0, hNk]
  simpa only [Function.comp_def, Real.sqrt_one] using
    Real.continuous_sqrt.continuousAt.tendsto.comp hquot

/-- **Ljung–Box rescaled vector transfer** (`\label{eq:new-conv}`, `testing.tex:327-330`):
if $N^{1/2} U_N \Rightarrow \mathcal{N}(0, I_{m^2 K})$, then rescaling lag $k$ by
$\sqrt{N(N+c)/(N-k)}$ still converges in distribution to $\mathcal{N}(0, I_{m^2 K})$. -/
theorem tendstoInDistribution_ljungBox_rescaled_multiVec
    {m K : ℕ} (c : ℝ)
    {U : ℕ → Ω → EuclideanSpace ℝ (Fin K × (Fin m × Fin m))}
    {Z : Ω' → EuclideanSpace ℝ (Fin K × (Fin m × Fin m))}
    {Y : Ω'' → EuclideanSpace ℝ (Fin K × (Fin m × Fin m))}
    (hU : TendstoInDistribution (fun (N : ℕ) ω ↦ √(N : ℝ) • U N ω) atTop Z (fun _ ↦ P) P')
    (hZ : HasLaw Z (multivariateGaussian 0 1) P')
    (hY : HasLaw Y (multivariateGaussian 0 1) P'') :
    TendstoInDistribution
      (fun (N : ℕ) ω ↦ WithLp.toLp 2 (fun q : Fin K × (Fin m × Fin m) ↦
        √((N : ℝ) * ((N : ℝ) + c) / ((N : ℝ) - ((q.1.1 + 1 : ℕ) : ℝ))) * U N ω q))
      atTop Y (fun _ ↦ P) P'' := by
  let ι := Fin K × (Fin m × Fin m)
  let D : ℕ → Matrix ι ι ℝ := fun N ↦
    Matrix.diagonal fun q : ι ↦ √(((N : ℝ) + c) / ((N : ℝ) - ((q.1.1 + 1 : ℕ) : ℝ)))
  have hD_lim : Tendsto D atTop (𝓝 (1 : Matrix ι ι ℝ)) := by
    refine tendsto_pi_nhds.mpr fun p ↦ tendsto_pi_nhds.mpr fun q ↦ ?_
    by_cases hpq : p = q
    · subst hpq
      simpa only [D, Matrix.diagonal_apply_eq, Matrix.one_apply_eq] using
        tendsto_ljungBox_scale c (p.1.1 + 1)
    · simp only [D, Matrix.diagonal_apply_ne _ hpq, Matrix.one_apply_ne hpq]
      exact tendsto_const_nhds
  have hcov : (1 : Matrix ι ι ℝ) * 1 * (1 : Matrix ι ι ℝ)ᵀ = 1 := by simp [Matrix.transpose_one]
  have hD_clt := ProbabilityTheory.tendstoInDistribution_matrix_multivariateGaussian_of_tendsto_ae
    Matrix.PosSemidef.one hU hZ (A := fun N _ ↦ D N)
    (fun _ ↦ aemeasurable_const) (ae_of_all _ fun _ ↦ hD_lim) (hcov.symm ▸ hY)
  have hmeas : ∀ N : ℕ, AEMeasurable (fun ω ↦ WithLp.toLp 2 (fun q : ι ↦
      √((N : ℝ) * ((N : ℝ) + c) / ((N : ℝ) - ((q.1.1 + 1 : ℕ) : ℝ))) * U N ω q)) P := by
    intro N
    by_cases hN : N = 0
    · subst hN
      have hzero : (fun ω ↦ WithLp.toLp 2 (fun q : ι ↦
          √(((0 : ℕ) : ℝ) * (((0 : ℕ) : ℝ) + c) / (((0 : ℕ) : ℝ) - ((q.1.1 + 1 : ℕ) : ℝ))) *
            U 0 ω q)) = fun _ ↦ (0 : EuclideanSpace ℝ ι) := by ext ω q; simp
      rw [hzero]; exact aemeasurable_const
    · have hsqrt_ne : √(N : ℝ) ≠ 0 :=
        (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN))).ne'
      let M : Matrix ι ι ℝ := Matrix.diagonal fun q : ι ↦
        √((N : ℝ) * ((N : ℝ) + c) / ((N : ℝ) - ((q.1.1 + 1 : ℕ) : ℝ))) * (√(N : ℝ))⁻¹
      have hfun : (fun ω ↦ WithLp.toLp 2 (fun q : ι ↦
          √((N : ℝ) * ((N : ℝ) + c) / ((N : ℝ) - ((q.1.1 + 1 : ℕ) : ℝ))) * U N ω q)) =
          fun ω ↦ M.toEuclideanLin (√(N : ℝ) • U N ω) := by
        ext ω q
        simp only [M, toEuclideanLin_apply_eq, Matrix.mulVec_diagonal, PiLp.smul_apply, smul_eq_mul]
        rw [mul_assoc, ← mul_assoc (√(N : ℝ))⁻¹, inv_mul_cancel₀ hsqrt_ne, one_mul]
      rw [hfun]
      exact M.toEuclideanLin.toContinuousLinearMap.continuous.measurable.comp_aemeasurable
        (hU.forall_aemeasurable N)
  have hev : ∀ᵐ ω ∂P, ∀ᶠ N : ℕ in atTop, WithLp.toLp 2 (fun q : ι ↦
        √((N : ℝ) * ((N : ℝ) + c) / ((N : ℝ) - ((q.1.1 + 1 : ℕ) : ℝ))) * U N ω q) =
      (D N).toEuclideanLin (√(N : ℝ) • U N ω) := by
    refine ae_of_all _ fun ω ↦ ?_
    filter_upwards [eventually_gt_atTop K] with N _
    ext q
    simp only [D, toEuclideanLin_apply_eq, Matrix.mulVec_diagonal, PiLp.smul_apply, smul_eq_mul]
    rw [mul_div_assoc, Real.sqrt_mul (Nat.cast_nonneg N)]; ring
  exact hD_clt.congr_ae_eventually_eq hmeas hev

/-- **Ljung–Box squared-norm chi-squared transfer** (`testing.tex:327-330, 359-375`):
if $N^{1/2} U_N \Rightarrow \mathcal{N}(0, I_{m^2 K})$, then the squared norm of the Ljung–Box
rescaled vector converges in distribution to $\chi^2_{m^2 K}$. -/
theorem tendstoInDistribution_ljungBox_norm_sq_chiSquaredMeasure
    {m K : ℕ} (c : ℝ)
    {U : ℕ → Ω → EuclideanSpace ℝ (Fin K × (Fin m × Fin m))}
    {Z : Ω' → EuclideanSpace ℝ (Fin K × (Fin m × Fin m))}
    {W_chi : Ω'' → ℝ}
    (hU : TendstoInDistribution (fun (N : ℕ) ω ↦ √(N : ℝ) • U N ω) atTop Z (fun _ ↦ P) P')
    (hZ : HasLaw Z (multivariateGaussian 0 1) P')
    (hW_chi : HasLaw W_chi (TauCeti.Probability.chiSquaredMeasure ((m ^ 2 * K : ℕ) : ℝ)) P'') :
    TendstoInDistribution
      (fun (N : ℕ) ω ↦ ‖WithLp.toLp 2 (fun q : Fin K × (Fin m × Fin m) ↦
        √((N : ℝ) * ((N : ℝ) + c) / ((N : ℝ) - ((q.1.1 + 1 : ℕ) : ℝ))) * U N ω q)‖ ^ 2)
      atTop W_chi (fun _ ↦ P) P'' := by
  have hvec := tendstoInDistribution_ljungBox_rescaled_multiVec c hU hZ hZ
  have hcard : (Fintype.card (Fin K × (Fin m × Fin m)) : ℝ) = ((m ^ 2 * K : ℕ) : ℝ) := by
    have hnat : Fintype.card (Fin K × (Fin m × Fin m)) = m ^ 2 * K := by
      simp only [Fintype.card_prod, Fintype.card_fin]; ring
    exact congrArg Nat.cast hnat
  exact tendstoInDistribution_norm_sq_chiSquaredMeasure hvec hZ (hcard.symm ▸ hW_chi)

end MatrixSlutskyTransfers

end Papers.arxiv_2203_10405
