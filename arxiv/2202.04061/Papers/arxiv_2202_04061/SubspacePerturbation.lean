module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Agterberg, Jeremias Sulam,
   "Entrywise Recovery Guarantees for Sparse PCA via Sparsistent Algorithms",
   arXiv:2202.04061v1 (v1), https://arxiv.org/abs/2202.04061. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.OrthogonalProcrustes
public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import PaperLib.Analysis.Matrix.SparsityNorm
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.Order
public import TauCeti.Analysis.Matrix.Eigenvalues.Basic

import Mathlib.Analysis.Matrix.Spectrum
import TauCeti.Analysis.InnerProductSpace.Projection.Gap
import TauCeti.Analysis.InnerProductSpace.Projection.SinTheta
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Matrix Norms, Subspace Perturbation, and Hermitian Davis--Kahan Bounds

Deterministic matrix-norm inequalities, orthogonal Procrustes alignment, $\sin\Theta$ subspace
distances, sorted eigenvalues, leading eigenframes, and Hermitian Davis--Kahan perturbation for
Joshua Agterberg and Jeremias Sulam, *Entrywise Recovery Guarantees for Sparse PCA via Sparsistent
Algorithms* (`arXiv:2202.04061v1`), formalized in Lean under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2202_04061.frobeniusNorm`, `Papers.arxiv_2202_04061.maxEntryNorm`,
  `Papers.arxiv_2202_04061.maxRowEuclideanNorm_mul_le`: Frobenius and maximum-entry norms and
  $(2 \to \infty)$-to-spectral submultiplicativity.
* `Papers.arxiv_2202_04061.subspaceDistFrob`, `Papers.arxiv_2202_04061.subspaceDistTwoInfty`,
  `Papers.arxiv_2202_04061.procrustesAligner`, `Papers.arxiv_2202_04061.sinThetaNorm`,
  `Papers.arxiv_2202_04061.lem_sintheta`: Procrustes alignment and $\sin\Theta$ equivalences.
* `Papers.arxiv_2202_04061.eigenval`, `Papers.arxiv_2202_04061.reducedCondNum`,
  `Papers.arxiv_2202_04061.topEigenDiag`, `Papers.arxiv_2202_04061.IsLeadingEigenframe`,
  `Papers.arxiv_2202_04061.leadingEigenframe`,
  `Papers.arxiv_2202_04061.davis_kahan_proj_bound`: sorted eigenvalues, leading eigenframes, and
  Hermitian Davis--Kahan bound.

## Source correspondence

* `main.tex`, lines 128--184, 526, 667--898, 2260--2271.

## Formalization Notes

* None in this module (the Proposition 2 erratum witness resides in `SparsePCAModel`).
-/

@[expose] public section

open scoped InnerProductSpace Matrix MatrixOrder NNReal

namespace Papers.arxiv_2202_04061

theorem toEuclideanLin_mul_apply {l m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] (A : Matrix l m ℝ) (B : Matrix m n ℝ) (x : EuclideanSpace ℝ n) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  ext i; exact (congrFun (Matrix.mulVec_mulVec x.ofLp A B) i).symm

theorem toEuclideanLin_one_apply {m : Type*} [Fintype m] [DecidableEq m]
    (x : EuclideanSpace ℝ m) : (1 : Matrix m m ℝ).toEuclideanLin x = x := by
  ext i; exact congrFun (Matrix.one_mulVec x.ofLp) i

theorem inner_toEuclideanLin_of_mul_diagonal {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {A : Matrix m m ℝ} {U : Matrix m n ℝ} {μ : n → ℝ}
    (hU : U.IsOrthonormalCols) (heig : A * U = U * Matrix.diagonal μ) (y : EuclideanSpace ℝ n) :
    ⟪A.toEuclideanLin (U.toEuclideanLin y), U.toEuclideanLin y⟫_ℝ =
      ∑ j : n, μ j * (y.ofLp j) ^ 2 := by
  have hmul : A.toEuclideanLin (U.toEuclideanLin y) =
      U.toEuclideanLin ((Matrix.diagonal μ).toEuclideanLin y) :=
    (toEuclideanLin_mul_apply A U y).symm.trans
      ((congrArg (fun M ↦ M.toEuclideanLin y) heig).trans
        (toEuclideanLin_mul_apply U (Matrix.diagonal μ) y))
  rw [hmul, show ⟪U.toEuclideanLin ((Matrix.diagonal μ).toEuclideanLin y), U.toEuclideanLin y⟫_ℝ =
      ⟪(Matrix.diagonal μ).toEuclideanLin y, y⟫_ℝ from hU.toLinearIsometry.inner_map_map _ _,
    PiLp.inner_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Matrix.toLpLin_apply, Matrix.mulVec_diagonal, RCLike.inner_apply, conj_trivial]; ring

/-! ### 1. Matrix Norms and $2 \to \infty$ Submultiplicativity -/

section MatrixNorms

/-- Frobenius norm $\|A\|_F = (\sum_{i, j} A_{ij}^2)^{1/2}$ of a real matrix `A`. -/
noncomputable def frobeniusNorm {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) : ℝ :=
  Real.sqrt (∑ i, ∑ j, (A i j) ^ 2)

/-- Definitional expansion of `frobeniusNorm`. -/
theorem frobeniusNorm_def {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    frobeniusNorm A = Real.sqrt (∑ i, ∑ j, (A i j) ^ 2) := rfl

/-- Nonnegativity of `frobeniusNorm`. -/
theorem frobeniusNorm_nonneg {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    0 ≤ frobeniusNorm A := Real.sqrt_nonneg _

/-- Squared Frobenius norm identity $\|A\|_F^2 = \sum_{i, j} A_{ij}^2$. -/
theorem frobeniusNorm_sq {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    frobeniusNorm A ^ 2 = ∑ i, ∑ j, (A i j) ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

open scoped Matrix.Norms.Frobenius in
/-- `frobeniusNorm` agrees with Mathlib's scoped `Matrix.Norms.Frobenius` norm. -/
theorem frobeniusNorm_eq_norm {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    frobeniusNorm A = ‖A‖ := by
  refine (sq_eq_sq₀ (frobeniusNorm_nonneg A) (norm_nonneg A)).mp ?_
  rw [frobeniusNorm_sq, ← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ sq (A i j)

/-- Maximum-entry norm $\|A\|_{\max} = \sup_{i, j} |A_{ij}|$ of a finite real matrix `A`. -/
noncomputable def maxEntryNorm {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) : ℝ :=
  ↑(Finset.univ.sup fun ij : m × n ↦ ‖A ij.1 ij.2‖₊)

/-- Definitional expansion of `maxEntryNorm`. -/
theorem maxEntryNorm_def {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    maxEntryNorm A = ↑(Finset.univ.sup fun ij : m × n ↦ ‖A ij.1 ij.2‖₊) := rfl

/-- Nonnegativity of `maxEntryNorm`. -/
theorem maxEntryNorm_nonneg {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    0 ≤ maxEntryNorm A := maxEntryNorm_def A ▸ NNReal.coe_nonneg _

/-- Every entry of `A` is bounded in absolute value by `maxEntryNorm A`. -/
theorem abs_entry_le_maxEntryNorm {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ)
    (i : m) (j : n) : |A i j| ≤ maxEntryNorm A := by
  rw [maxEntryNorm_def, ← Real.norm_eq_abs, ← coe_nnNorm]
  exact NNReal.coe_le_coe.mpr
    (Finset.le_sup (f := fun ij : m × n ↦ ‖A ij.1 ij.2‖₊) (Finset.mem_univ (i, j)))

/-- Upper-bound characterization of `maxEntryNorm` for nonnegative `c`. -/
theorem maxEntryNorm_le_iff {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) {c : ℝ}
    (hc : 0 ≤ c) : maxEntryNorm A ≤ c ↔ ∀ i j, |A i j| ≤ c := by
  refine ⟨fun h i j ↦ (abs_entry_le_maxEntryNorm A i j).trans h, fun h ↦ ?_⟩
  rw [maxEntryNorm_def, ← NNReal.coe_mk c hc, NNReal.coe_le_coe, Finset.sup_le_iff]
  rintro ⟨i, j⟩ _
  rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_mk, Real.norm_eq_abs]; exact h i j

open scoped Matrix.Norms.Elementwise in
/-- `maxEntryNorm` agrees with Mathlib's scoped `Matrix.Norms.Elementwise` norm. -/
theorem maxEntryNorm_eq_elementwise_norm {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    maxEntryNorm A = ‖A‖ := by
  refine le_antisymm ((maxEntryNorm_le_iff A (norm_nonneg A)).mpr fun i j ↦ ?_) ?_
  · rw [← Real.norm_eq_abs]; exact (norm_le_pi_norm (A i) j).trans (norm_le_pi_norm A i)
  · refine (pi_norm_le_iff_of_nonneg (maxEntryNorm_nonneg A)).mpr fun i ↦
      (pi_norm_le_iff_of_nonneg (maxEntryNorm_nonneg A)).mpr fun j ↦ ?_
    rw [Real.norm_eq_abs]; exact abs_entry_le_maxEntryNorm A i j

/-- Mixed $(2 \to \infty)$-to-spectral submultiplicativity:
$\|A B\|_{2 \to \infty} \le \|A\|_{2 \to \infty}\,\|B\|$. -/
theorem maxRowEuclideanNorm_mul_le {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    [DecidableEq p] (A : Matrix m n ℝ) (B : Matrix n p ℝ) :
    (A * B).maxRowEuclideanNorm ≤ A.maxRowEuclideanNorm * Matrix.spectralNorm B := by
  have hprod_nn : 0 ≤ A.maxRowEuclideanNorm * Matrix.spectralNorm B :=
    mul_nonneg A.maxRowEuclideanNorm_nonneg (Matrix.spectralNorm_nonneg B)
  refine ((A * B).maxRowEuclideanNorm_le_iff_rowL2Norm hprod_nn).mpr fun i ↦ ?_
  let u : EuclideanSpace ℝ p := WithLp.toLp 2 ((A * B) i)
  let a : EuclideanSpace ℝ n := WithLp.toLp 2 (A i)
  have ha_eq : A.rowL2Norm i = ‖a‖ := A.rowL2Norm_eq_norm_toLp i
  rw [(A * B).rowL2Norm_eq_norm_toLp i]
  rcases eq_or_lt_of_le (norm_nonneg u) with hu0 | hupos
  · rw [← hu0]; exact hprod_nn
  · have hinner : ‖u‖ ^ 2 = ⟪a, B.toEuclideanLin u⟫_ℝ := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, PiLp.inner_apply]
      simp only [u, a, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply, Matrix.mul_apply,
        Matrix.mulVec, dotProduct]
      calc ∑ k : p, (∑ j : n, A i j * B j k) * u.ofLp k
          = ∑ k : p, ∑ j : n, u.ofLp k * (A i j * B j k) :=
            Finset.sum_congr rfl fun k _ ↦ by
              rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring
        _ = ∑ j : n, ∑ k : p, (B j k * u.ofLp k) * A i j := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
        _ = ∑ j : n, (∑ k : p, B j k * u.ofLp k) * A i j :=
            Finset.sum_congr rfl fun j _ ↦ (Finset.sum_mul _ _ _).symm
    refine le_of_mul_le_mul_right ?_ hupos
    calc ‖u‖ * ‖u‖ = ⟪a, B.toEuclideanLin u⟫_ℝ := (sq ‖u‖).symm.trans hinner
      _ ≤ ‖a‖ * ‖B.toEuclideanLin u‖ := real_inner_le_norm a (B.toEuclideanLin u)
      _ ≤ A.maxRowEuclideanNorm * (Matrix.spectralNorm B * ‖u‖) :=
        mul_le_mul (ha_eq ▸ A.rowL2Norm_le_maxRowEuclideanNorm i)
          (Matrix.norm_toEuclideanLin_le_spectralNorm B u) (norm_nonneg _)
          A.maxRowEuclideanNorm_nonneg
      _ = (A.maxRowEuclideanNorm * Matrix.spectralNorm B) * ‖u‖ := (mul_assoc _ _ _).symm

open scoped Matrix.Norms.L2Operator in
/-- The $(2 \to \infty)$ row norm `A.maxRowEuclideanNorm` never exceeds `Matrix.spectralNorm A`. -/
theorem maxRowEuclideanNorm_le_spectralNorm {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) : A.maxRowEuclideanNorm ≤ Matrix.spectralNorm A := by
  rw [Matrix.spectralNorm_eq_l2OpNorm]; exact A.maxRowEuclideanNorm_le_l2_opNorm

/-- Row-norm to max-entry bound: $\|A\|_{2 \to \infty} \le \sqrt{|n|}\,\|A\|_{\max}$. -/
theorem maxRowEuclideanNorm_le_sqrt_card_mul_maxEntryNorm {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) : A.maxRowEuclideanNorm ≤ Real.sqrt (Fintype.card n) * maxEntryNorm A := by
  have hnn : 0 ≤ Real.sqrt (Fintype.card n) * maxEntryNorm A :=
    mul_nonneg (Real.sqrt_nonneg _) (maxEntryNorm_nonneg A)
  refine (A.maxRowEuclideanNorm_le_iff_rowL2Norm hnn).mpr fun i ↦
    (sq_le_sq₀ (A.rowL2Norm_nonneg i) hnn).mp ?_
  rw [A.rowL2Norm_sq i, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  calc ∑ j : n, A i j ^ 2 ≤ ∑ _ : n, maxEntryNorm A ^ 2 := Finset.sum_le_sum fun j _ ↦ by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_entry_le_maxEntryNorm A i j) 2
    _ = (Fintype.card n : ℝ) * maxEntryNorm A ^ 2 := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

open scoped Matrix.Norms.Frobenius in
/-- The spectral norm never exceeds `frobeniusNorm`: $\|A\| \le \|A\|_F$. -/
theorem spectralNorm_le_frobeniusNorm {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) : Matrix.spectralNorm A ≤ frobeniusNorm A := by
  rw [frobeniusNorm_eq_norm]; exact Matrix.spectralNorm_le_frobenius_norm A

/-- Square Frobenius-to-max-entry bound: $\|A\|_F \le |n|\,\|A\|_{\max}$. -/
theorem frobeniusNorm_le_card_mul_maxEntryNorm {n : Type*} [Fintype n] (A : Matrix n n ℝ) :
    frobeniusNorm A ≤ (Fintype.card n : ℝ) * maxEntryNorm A := by
  have hnn : 0 ≤ (Fintype.card n : ℝ) * maxEntryNorm A :=
    mul_nonneg (Nat.cast_nonneg _) (maxEntryNorm_nonneg A)
  refine (sq_le_sq₀ (frobeniusNorm_nonneg A) hnn).mp ?_
  rw [frobeniusNorm_sq, mul_pow]
  calc ∑ i : n, ∑ j : n, (A i j) ^ 2 ≤ ∑ _ : n, ∑ _ : n, maxEntryNorm A ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_entry_le_maxEntryNorm A i j) 2
    _ = (Fintype.card n : ℝ) ^ 2 * maxEntryNorm A ^ 2 := by
      simp [Finset.sum_const, nsmul_eq_mul, sq, mul_assoc]

open scoped Matrix.Norms.L2Operator in
/-- Spectral norm of a diagonal matrix is bounded by any uniform bound on its diagonal entries. -/
theorem spectralNorm_diagonal_le {n : Type*} [Fintype n] [DecidableEq n] {d : n → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hd : ∀ j, |d j| ≤ c) : Matrix.spectralNorm (Matrix.diagonal d) ≤ c := by
  rw [Matrix.spectralNorm_eq_l2OpNorm, Matrix.l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg hc).mpr fun j ↦ by simpa [Real.norm_eq_abs] using hd j

/-- Diagonal inverse norm bound: if $0 < c \le d_j$ for all $j$, then
$\|\mathrm{diag}(d_j^{-1})\| \le c^{-1}$. -/
theorem spectralNorm_diagonal_inv_le {k : ℕ} {d : Fin k → ℝ} {c : ℝ} (hc : 0 < c)
    (hd : ∀ j : Fin k, c ≤ d j) : Matrix.spectralNorm (Matrix.diagonal fun j ↦ (d j)⁻¹) ≤ c⁻¹ := by
  refine spectralNorm_diagonal_le (inv_nonneg.mpr hc.le) fun j ↦ ?_
  rw [abs_of_pos (inv_pos.mpr (lt_of_lt_of_le hc (hd j)))]; exact inv_anti₀ hc (hd j)

/-- Right inverse identity for a strictly positive diagonal matrix. -/
theorem diagonal_mul_diagonal_inv_eq_one {k : ℕ} {d : Fin k → ℝ} {c : ℝ} (hc : 0 < c)
    (hd : ∀ j : Fin k, c ≤ d j) : Matrix.diagonal d * Matrix.diagonal (fun j ↦ (d j)⁻¹) = 1 := by
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; ext j
  exact mul_inv_cancel₀ (lt_of_lt_of_le hc (hd j)).ne'

end MatrixNorms

/-! ### 2. Subspace Distances, Orthogonal Procrustes Aligner, and $\sin\Theta$ Equivalences -/

section SubspaceDistances

/-- For square real matrices, `Matrix.orthogonalGroup` coincides with `Matrix.IsOrthonormalCols`. -/
theorem mem_orthogonalGroup_iff_isOrthonormalCols {n : Type*} [Fintype n] [DecidableEq n]
    (W : Matrix n n ℝ) : W ∈ Matrix.orthogonalGroup n ℝ ↔ W.IsOrthonormalCols := by
  rw [Matrix.mem_orthogonalGroup_iff', Matrix.isOrthonormalCols_iff]

/-- Frobenius subspace distance $d_F(V, V') = \inf_{W \in \mathbb{O}(k)} \|V - V' W\|_F$. -/
noncomputable def subspaceDistFrob {m : Type*} [Fintype m] {k : ℕ} (V V' : Matrix m (Fin k) ℝ) :
    ℝ := sInf ((fun W ↦ frobeniusNorm (V - V' * W)) '' {W | W ∈ Matrix.orthogonalGroup (Fin k) ℝ})

/-- Definitional expansion of `subspaceDistFrob`. -/
theorem subspaceDistFrob_def {m : Type*} [Fintype m] {k : ℕ} (V V' : Matrix m (Fin k) ℝ) :
    subspaceDistFrob V V' =
      sInf ((fun W ↦ frobeniusNorm (V - V' * W)) '' {W | W ∈ Matrix.orthogonalGroup (Fin k) ℝ}) :=
  rfl

/-- Two-to-infinity subspace distance
$d_{2 \to \infty}(V, V') = \inf_{W \in \mathbb{O}(k)} \|V - V' W\|_{2 \to \infty}$. -/
noncomputable def subspaceDistTwoInfty {m : Type*} [Fintype m] {k : ℕ} (V V' : Matrix m (Fin k) ℝ) :
    ℝ :=
  sInf ((fun W ↦ (V - V' * W).maxRowEuclideanNorm) '' {W | W ∈ Matrix.orthogonalGroup (Fin k) ℝ})

/-- Definitional expansion of `subspaceDistTwoInfty`. -/
theorem subspaceDistTwoInfty_def {m : Type*} [Fintype m] {k : ℕ} (V V' : Matrix m (Fin k) ℝ) :
    subspaceDistTwoInfty V V' = sInf ((fun W ↦ (V - V' * W).maxRowEuclideanNorm) ''
      {W | W ∈ Matrix.orthogonalGroup (Fin k) ℝ}) := rfl

/-- Explicit orthogonal Procrustes aligner $W_* = V_1 V_2^\top \in \mathbb{O}(k)$ from
an SVD $U^\top \tilde U = V_1 \Sigma V_2^\top$. -/
noncomputable def procrustesAligner {m : Type*} [Fintype m] {k : ℕ}
    (U Utilde : Matrix m (Fin k) ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  (Matrix.exists_real_svd (Uᵀ * Utilde)).choose *
    (Matrix.exists_real_svd (Uᵀ * Utilde)).choose_spec.chooseᵀ

/-- Simultaneous SVD of $U^\top \tilde U$ and representation of `procrustesAligner`. -/
theorem exists_svd_procrustesAligner {m : Type*} [Fintype m] {k : ℕ}
    (U Utilde : Matrix m (Fin k) ℝ) :
    ∃ (V₁ V₂ : Matrix (Fin k) (Fin k) ℝ) (σ : Fin k → ℝ),
      V₁ᵀ * V₁ = 1 ∧ V₂ᵀ * V₂ = 1 ∧ (∀ i, 0 ≤ σ i) ∧
      Uᵀ * Utilde = V₁ * Matrix.diagonal σ * V₂ᵀ ∧ procrustesAligner U Utilde = V₁ * V₂ᵀ := by
  let h := Matrix.exists_real_svd (Uᵀ * Utilde)
  obtain ⟨σ, hV₁, hV₂, hσ, hsvd⟩ := h.choose_spec.choose_spec
  exact ⟨h.choose, h.choose_spec.choose, σ, hV₁, hV₂, hσ, hsvd, rfl⟩

/-- `procrustesAligner U Utilde` belongs to `Matrix.orthogonalGroup (Fin k) ℝ`. -/
theorem procrustesAligner_mem_orthogonalGroup {m : Type*} [Fintype m] {k : ℕ}
    (U Utilde : Matrix m (Fin k) ℝ) :
    procrustesAligner U Utilde ∈ Matrix.orthogonalGroup (Fin k) ℝ := by
  obtain ⟨V₁, V₂, _, hV₁, hV₂, _, _, hW⟩ := exists_svd_procrustesAligner U Utilde
  rw [Matrix.mem_orthogonalGroup_iff', hW, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.mul_assoc, ← Matrix.mul_assoc V₁ᵀ V₁, hV₁, Matrix.one_mul, mul_eq_one_comm.mp hV₂]

/-- `procrustesAligner U Utilde` has orthonormal columns. -/
theorem procrustesAligner_isOrthonormalCols {m : Type*} [Fintype m] {k : ℕ}
    (U Utilde : Matrix m (Fin k) ℝ) : (procrustesAligner U Utilde).IsOrthonormalCols :=
  (mem_orthogonalGroup_iff_isOrthonormalCols _).mp (procrustesAligner_mem_orthogonalGroup U Utilde)

open scoped Matrix.Norms.Frobenius in
/-- `procrustesAligner U Utilde` attains $d_F(\tilde U, U) = \|\tilde U - U W_*\|_F$. -/
theorem subspaceDistFrob_eq_procrustes {m : Type*} [Fintype m] {k : ℕ}
    (U Utilde : Matrix m (Fin k) ℝ) :
    subspaceDistFrob Utilde U = frobeniusNorm (Utilde - U * procrustesAligner U Utilde) := by
  obtain ⟨V₁, V₂, σ, hV₁, hV₂, hσ, hsvd, hW⟩ := exists_svd_procrustesAligner U Utilde
  have hsvd_t : Utildeᵀ * U = V₂ * Matrix.diagonal σ * V₁ᵀ := by
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
      Matrix.mul_assoc] using congrArg Matrix.transpose hsvd
  have hmax : procrustesAligner U Utilde ∈ Matrix.traceMaximizerSet (Utildeᵀ * U) :=
    hW ▸ Matrix.mul_transpose_mem_traceMaximizerSet_of_svd hV₂ hV₁ hσ hsvd_t
  have hW_orth : (procrustesAligner U Utilde)ᵀ * procrustesAligner U Utilde = 1 :=
    (Matrix.mem_orthogonalGroup_iff' (Fin k) ℝ).mp (procrustesAligner_mem_orthogonalGroup U Utilde)
  have hval_sq := (Matrix.frobenius_sub_mul_sq_eq_iff_mem_traceMaximizerSet Utilde U hW_orth).mpr
    hmax
  have hval : ‖Utilde - U * procrustesAligner U Utilde‖ =
      Real.sqrt (‖Utilde‖ ^ 2 + ‖U‖ ^ 2 - 2 * Matrix.nuclearNorm (Utildeᵀ * U)) := by
    rw [← hval_sq, Real.sqrt_sq (norm_nonneg _)]
  have hset : ((fun W ↦ frobeniusNorm (Utilde - U * W)) ''
      {W | W ∈ Matrix.orthogonalGroup (Fin k) ℝ}) =
      ((fun Q ↦ ‖Utilde - U * Q‖) '' {Q : Matrix (Fin k) (Fin k) ℝ | Qᵀ * Q = 1}) := by
    ext x; simp only [Set.mem_image, Set.mem_ofPred_eq, Matrix.mem_orthogonalGroup_iff',
      frobeniusNorm_eq_norm]
  rw [subspaceDistFrob_def, hset, (Matrix.isLeast_frobenius_sub_orthogonal Utilde U).csInf_eq,
    ← hval, frobeniusNorm_eq_norm]

/-- Upper bound $d_{2 \to \infty}(\tilde U, U) \le \|\tilde U - U W_*\|_{2 \to \infty}$. -/
theorem subspaceDistTwoInfty_le_procrustes {m : Type*} [Fintype m] {k : ℕ}
    (U Utilde : Matrix m (Fin k) ℝ) :
    subspaceDistTwoInfty Utilde U ≤
      (Utilde - U * procrustesAligner U Utilde).maxRowEuclideanNorm :=
  csInf_le ⟨0, by rintro _ ⟨W, _, rfl⟩; exact Matrix.maxRowEuclideanNorm_nonneg _⟩
    ⟨procrustesAligner U Utilde, procrustesAligner_mem_orthogonalGroup U Utilde, rfl⟩

/-- Spectral $\sin\Theta$ distance $\|\sin\Theta(\hat U, U)\| = \|(I - U U^\top)\hat U\|$. -/
noncomputable def sinThetaNorm {m : Type*} [Fintype m] [DecidableEq m] {k : ℕ}
    (Uhat U : Matrix m (Fin k) ℝ) : ℝ := Matrix.spectralNorm ((1 - U * Uᵀ) * Uhat)

/-- Definitional expansion of `sinThetaNorm`. -/
theorem sinThetaNorm_def {m : Type*} [Fintype m] [DecidableEq m] {k : ℕ}
    (Uhat U : Matrix m (Fin k) ℝ) :
    sinThetaNorm Uhat U = Matrix.spectralNorm ((1 - U * Uᵀ) * Uhat) := rfl

/-- Nonnegativity of `sinThetaNorm`. -/
theorem sinThetaNorm_nonneg {m : Type*} [Fintype m] [DecidableEq m] {k : ℕ}
    (Uhat U : Matrix m (Fin k) ℝ) : 0 ≤ sinThetaNorm Uhat U := Matrix.spectralNorm_nonneg _

/-- Complementary representation $\|\sin\Theta(\hat U, U)\| = \|U_\perp^\top \hat U\|$. -/
theorem sinThetaNorm_eq_spectralNorm_compl_transpose_mul {m s : Type*} [Fintype m] [DecidableEq m]
    [Fintype s] [DecidableEq s] {k : ℕ} {U Uhat : Matrix m (Fin k) ℝ} {Uperp : Matrix m s ℝ}
    (hUperp : Uperp.IsOrthonormalCols) (hsum : U * Uᵀ + Uperp * Uperpᵀ = 1) :
    sinThetaNorm Uhat U = Matrix.spectralNorm (Uperpᵀ * Uhat) := by
  rw [sinThetaNorm_def, ← eq_sub_of_add_eq' hsum, Matrix.mul_assoc, hUperp.spectralNorm_mul_left]

/-- Transposed complementary representation $\|\sin\Theta(\hat U, U)\| = \|\hat U^\top U_\perp\|$.
-/
theorem sinThetaNorm_eq_spectralNorm_transpose_mul_compl {m s : Type*} [Fintype m] [DecidableEq m]
    [Fintype s] [DecidableEq s] {k : ℕ} {U Uhat : Matrix m (Fin k) ℝ} {Uperp : Matrix m s ℝ}
    (hUperp : Uperp.IsOrthonormalCols) (hsum : U * Uᵀ + Uperp * Uperpᵀ = 1) :
    sinThetaNorm Uhat U = Matrix.spectralNorm (Uhatᵀ * Uperp) := by
  rw [sinThetaNorm_eq_spectralNorm_compl_transpose_mul hUperp hsum,
    ← Matrix.spectralNorm_transpose (Uperpᵀ * Uhat), Matrix.transpose_mul,
    Matrix.transpose_transpose]

/-- Projector-difference identity $\|\hat U \hat U^\top - U U^\top\| = \|\sin\Theta(\hat U, U)\|$.
-/
theorem spectralNorm_proj_sub_eq_sinThetaNorm {m : Type*} [Fintype m] [DecidableEq m] {k : ℕ}
    {Uhat U : Matrix m (Fin k) ℝ} (hUhat : Uhat.IsOrthonormalCols) (hU : U.IsOrthonormalCols) :
    Matrix.spectralNorm (Uhat * Uhatᵀ - U * Uᵀ) = sinThetaNorm Uhat U := by
  obtain ⟨Uperp, hUp, _, hsum⟩ := Matrix.exists_isOrthonormalCols_compl_of_fintype hU
  rw [Matrix.spectralNorm_proj_sub_eq_spectralNorm_compl_transpose_mul hUhat hU hUp hsum,
    sinThetaNorm_eq_spectralNorm_compl_transpose_mul hUp hsum]

/-- Symmetry of `sinThetaNorm` on equal-rank orthonormal frames. -/
theorem sinThetaNorm_comm {m : Type*} [Fintype m] [DecidableEq m] {k : ℕ}
    {Uhat U : Matrix m (Fin k) ℝ} (hUhat : Uhat.IsOrthonormalCols) (hU : U.IsOrthonormalCols) :
    sinThetaNorm Uhat U = sinThetaNorm U Uhat := by
  rw [← spectralNorm_proj_sub_eq_sinThetaNorm hUhat hU, Matrix.spectralNorm_sub_rev,
    spectralNorm_proj_sub_eq_sinThetaNorm hU hUhat]

private theorem mul_sub_mul_diagonal_mul {n : Type*} [Fintype n] [DecidableEq n]
    (V₁ V₂ : Matrix n n ℝ) (f : n → ℝ) :
    V₁ * V₂ - V₁ * Matrix.diagonal f * V₂ = V₁ * Matrix.diagonal (fun i ↦ 1 - f i) * V₂ := by
  have h1 : (1 : Matrix n n ℝ) - Matrix.diagonal f = Matrix.diagonal (fun i ↦ 1 - f i) := by
    ext i j; by_cases hij : i = j <;> simp [hij, Matrix.diagonal]
  calc V₁ * V₂ - V₁ * Matrix.diagonal f * V₂
      = V₁ * (1 - Matrix.diagonal f) * V₂ := by
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
    _ = V₁ * Matrix.diagonal (fun i ↦ 1 - f i) * V₂ := by rw [h1]

private theorem svd_cos_sin_identities {m : Type*} [Fintype m] [DecidableEq m] {k : ℕ}
    {U Utilde : Matrix m (Fin k) ℝ} (hU : U.IsOrthonormalCols) (hUtilde : Utilde.IsOrthonormalCols)
    {V₁ V₂ : Matrix (Fin k) (Fin k) ℝ} {σ : Fin k → ℝ} (hV₁ : V₁ᵀ * V₁ = 1) (hV₂ : V₂ᵀ * V₂ = 1)
    (hσ : ∀ i, 0 ≤ σ i) (hsvd : Uᵀ * Utilde = V₁ * Matrix.diagonal σ * V₂ᵀ) :
    (∀ i, σ i ≤ 1) ∧
      Matrix.spectralNorm (Matrix.diagonal fun i ↦ 1 - (σ i) ^ 2) = sinThetaNorm Utilde U ^ 2 := by
  have hV₁_orth : V₁.IsOrthonormalCols := Matrix.isOrthonormalCols_iff.mpr hV₁
  have hV₂_orth : V₂.IsOrthonormalCols := Matrix.isOrthonormalCols_iff.mpr hV₂
  have hdiag_norm : Matrix.spectralNorm (Matrix.diagonal σ) ≤ 1 := by
    have heq : Matrix.spectralNorm (Uᵀ * Utilde) = Matrix.spectralNorm (Matrix.diagonal σ) := by
      rw [hsvd, hV₂_orth.spectralNorm_mul_transpose_right, hV₁_orth.spectralNorm_mul_left]
    calc Matrix.spectralNorm (Matrix.diagonal σ) = Matrix.spectralNorm (Uᵀ * Utilde) := heq.symm
      _ ≤ Matrix.spectralNorm Uᵀ * Matrix.spectralNorm Utilde := Matrix.spectralNorm_mul_le _ _
      _ = Matrix.spectralNorm U * Matrix.spectralNorm Utilde := by
          rw [Matrix.spectralNorm_transpose]
      _ ≤ 1 * 1 := mul_le_mul hU.spectralNorm_le_one hUtilde.spectralNorm_le_one
          (Matrix.spectralNorm_nonneg _) zero_le_one
      _ = 1 := mul_one 1
  have hσ_le : ∀ i, σ i ≤ 1 := fun i ↦ by
    open scoped Matrix.Norms.L2Operator in
    have hentry := Matrix.norm_apply_le_l2_opNorm (Matrix.diagonal σ) i i
    rw [Matrix.diagonal_apply_eq, Real.norm_of_nonneg (hσ i), ← Matrix.spectralNorm_eq_l2OpNorm]
      at hentry
    exact hentry.trans hdiag_norm
  obtain ⟨Uperp, hUp, _, hsum⟩ := Matrix.exists_isOrthonormalCols_compl_of_fintype hU
  have hgram : (Uperpᵀ * Utilde)ᵀ * (Uperpᵀ * Utilde) =
      V₂ * Matrix.diagonal (fun i ↦ 1 - (σ i) ^ 2) * V₂ᵀ := by
    have h1 : (Uperpᵀ * Utilde)ᵀ * (Uperpᵀ * Utilde) =
        Utildeᵀ * Utilde - (Uᵀ * Utilde)ᵀ * (Uᵀ * Utilde) := by
      calc (Uperpᵀ * Utilde)ᵀ * (Uperpᵀ * Utilde)
          = Utildeᵀ * (Uperp * Uperpᵀ) * Utilde := by
            simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
        _ = Utildeᵀ * (1 - U * Uᵀ) * Utilde := by rw [← eq_sub_of_add_eq' hsum]
        _ = Utildeᵀ * Utilde - (Uᵀ * Utilde)ᵀ * (Uᵀ * Utilde) := by
            simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.transpose_mul,
              Matrix.transpose_transpose, Matrix.mul_assoc]
    have h2 : (Uᵀ * Utilde)ᵀ * (Uᵀ * Utilde) =
        V₂ * Matrix.diagonal (fun i ↦ (σ i) ^ 2) * V₂ᵀ := by
      rw [hsvd]
      calc (V₁ * Matrix.diagonal σ * V₂ᵀ)ᵀ * (V₁ * Matrix.diagonal σ * V₂ᵀ)
          = V₂ * Matrix.diagonal σ * (V₁ᵀ * V₁) * Matrix.diagonal σ * V₂ᵀ := by
            simp only [Matrix.transpose_mul, Matrix.transpose_transpose,
              Matrix.diagonal_transpose, Matrix.mul_assoc]
        _ = V₂ * (Matrix.diagonal σ * Matrix.diagonal σ) * V₂ᵀ := by
            rw [hV₁, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = V₂ * Matrix.diagonal (fun i ↦ (σ i) ^ 2) * V₂ᵀ := by
            rw [Matrix.diagonal_mul_diagonal]; simp only [sq]
    rw [h1, Matrix.isOrthonormalCols_iff.mp hUtilde, h2, ← mul_eq_one_comm.mp hV₂]
    exact mul_sub_mul_diagonal_mul V₂ V₂ᵀ (fun i ↦ (σ i) ^ 2)
  refine ⟨hσ_le, ?_⟩
  rw [sinThetaNorm_eq_spectralNorm_compl_transpose_mul hUp hsum,
    ← Matrix.spectralNorm_transpose_mul_self (Uperpᵀ * Utilde), hgram,
    hV₂_orth.spectralNorm_mul_transpose_right, hV₂_orth.spectralNorm_mul_left]

/-- Quadratic Procrustes alignment bound:
$\|W_* - U^\top \tilde U\| \le \|U U^\top - \tilde U \tilde U^\top\|^2$. -/
theorem spectralNorm_procrustesAligner_sub_le {m : Type*} [Fintype m] [DecidableEq m] {k : ℕ}
    {U Utilde : Matrix m (Fin k) ℝ} (hU : U.IsOrthonormalCols)
    (hUtilde : Utilde.IsOrthonormalCols) :
    Matrix.spectralNorm (procrustesAligner U Utilde - Uᵀ * Utilde) ≤
      Matrix.spectralNorm (U * Uᵀ - Utilde * Utildeᵀ) ^ 2 := by
  obtain ⟨V₁, V₂, σ, hV₁, hV₂, hσ, hsvd, hW⟩ := exists_svd_procrustesAligner U Utilde
  obtain ⟨hσ_le, hsin_sq⟩ := svd_cos_sin_identities hU hUtilde hV₁ hV₂ hσ hsvd
  have hV₁_orth : V₁.IsOrthonormalCols := Matrix.isOrthonormalCols_iff.mpr hV₁
  have hV₂_orth : V₂.IsOrthonormalCols := Matrix.isOrthonormalCols_iff.mpr hV₂
  have hdiff : procrustesAligner U Utilde - Uᵀ * Utilde =
      V₁ * Matrix.diagonal (fun i ↦ 1 - σ i) * V₂ᵀ := by
    rw [hW, hsvd]; exact mul_sub_mul_diagonal_mul V₁ V₂ᵀ σ
  rw [hdiff, hV₂_orth.spectralNorm_mul_transpose_right, hV₁_orth.spectralNorm_mul_left,
    Matrix.spectralNorm_sub_rev (U * Uᵀ) (Utilde * Utildeᵀ),
    spectralNorm_proj_sub_eq_sinThetaNorm hUtilde hU, ← hsin_sq]
  refine spectralNorm_diagonal_le (Matrix.spectralNorm_nonneg _) fun i ↦ ?_
  rw [abs_of_nonneg (sub_nonneg.mpr (hσ_le i))]
  refine (by nlinarith [hσ i, hσ_le i] : 1 - σ i ≤ 1 - (σ i) ^ 2).trans ?_
  open scoped Matrix.Norms.L2Operator in
  have hentry := Matrix.norm_apply_le_l2_opNorm (Matrix.diagonal fun j ↦ 1 - (σ j) ^ 2) i i
  rwa [Matrix.diagonal_apply_eq, Real.norm_of_nonneg (by nlinarith [hσ i, hσ_le i]),
    ← Matrix.spectralNorm_eq_l2OpNorm] at hentry

/-- Spectral alignment bound $\|\hat U - U W_*\| \le \sqrt{2}\,\|\sin\Theta(\hat U, U)\|$. -/
theorem spectralNorm_sub_procrustesAligner_le {m : Type*} [Fintype m] [DecidableEq m] {k : ℕ}
    {Uhat U : Matrix m (Fin k) ℝ} (hUhat : Uhat.IsOrthonormalCols) (hU : U.IsOrthonormalCols) :
    Matrix.spectralNorm (Uhat - U * procrustesAligner U Uhat) ≤
      Real.sqrt 2 * sinThetaNorm Uhat U := by
  obtain ⟨V₁, V₂, σ, hV₁, hV₂, hσ, hsvd, hW⟩ := exists_svd_procrustesAligner U Uhat
  obtain ⟨hσ_le, hsin_sq⟩ := svd_cos_sin_identities hU hUhat hV₁ hV₂ hσ hsvd
  have hV₂_orth : V₂.IsOrthonormalCols := Matrix.isOrthonormalCols_iff.mpr hV₂
  have hV₂t : V₂ * V₂ᵀ = 1 := mul_eq_one_comm.mp hV₂
  have hW_orth : (procrustesAligner U Uhat)ᵀ * procrustesAligner U Uhat = 1 :=
    (Matrix.mem_orthogonalGroup_iff' (Fin k) ℝ).mp (procrustesAligner_mem_orthogonalGroup U Uhat)
  have hgram : (Uhat - U * procrustesAligner U Uhat)ᵀ * (Uhat - U * procrustesAligner U Uhat) =
      V₂ * Matrix.diagonal (fun i ↦ 2 * (1 - σ i)) * V₂ᵀ := by
    have hcross1 : Uhatᵀ * (U * procrustesAligner U Uhat) = V₂ * Matrix.diagonal σ * V₂ᵀ := by
      have hsvd_t : Uhatᵀ * U = V₂ * Matrix.diagonal σ * V₁ᵀ := by
        simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
          Matrix.mul_assoc] using congrArg Matrix.transpose hsvd
      calc Uhatᵀ * (U * procrustesAligner U Uhat)
          = (Uhatᵀ * U) * (V₁ * V₂ᵀ) := by rw [hW, Matrix.mul_assoc]
        _ = V₂ * Matrix.diagonal σ * (V₁ᵀ * V₁) * V₂ᵀ := by
            rw [hsvd_t]; simp only [Matrix.mul_assoc]
        _ = V₂ * Matrix.diagonal σ * V₂ᵀ := by rw [hV₁, Matrix.mul_one]
    have hcross2 : (procrustesAligner U Uhat)ᵀ * (Uᵀ * Uhat) = V₂ * Matrix.diagonal σ * V₂ᵀ := by
      rw [hW, hsvd, Matrix.transpose_mul, Matrix.transpose_transpose]
      simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc V₁ᵀ V₁, hV₁, Matrix.one_mul]
    calc (Uhat - U * procrustesAligner U Uhat)ᵀ * (Uhat - U * procrustesAligner U Uhat)
        = Uhatᵀ * Uhat - Uhatᵀ * (U * procrustesAligner U Uhat) -
            (procrustesAligner U Uhat)ᵀ * (Uᵀ * Uhat) +
            (procrustesAligner U Uhat)ᵀ * (Uᵀ * U) * procrustesAligner U Uhat := by
          simp only [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.sub_mul, Matrix.mul_sub,
            Matrix.mul_assoc]; abel
      _ = (V₂ * V₂ᵀ - V₂ * Matrix.diagonal σ * V₂ᵀ) +
            (V₂ * V₂ᵀ - V₂ * Matrix.diagonal σ * V₂ᵀ) := by
          rw [Matrix.isOrthonormalCols_iff.mp hUhat, hcross1, hcross2,
            Matrix.isOrthonormalCols_iff.mp hU, Matrix.mul_one, hW_orth, hV₂t]; abel
      _ = V₂ * Matrix.diagonal (fun i ↦ 2 * (1 - σ i)) * V₂ᵀ := by
          rw [mul_sub_mul_diagonal_mul V₂ V₂ᵀ σ, ← Matrix.add_mul, ← Matrix.mul_add]
          congr 2; ext i j; by_cases hij : i = j <;> simp [hij, two_mul]
  have hnn : 0 ≤ Real.sqrt 2 * sinThetaNorm Uhat U :=
    mul_nonneg (Real.sqrt_nonneg 2) (sinThetaNorm_nonneg Uhat U)
  refine (sq_le_sq₀ (Matrix.spectralNorm_nonneg _) hnn).mp ?_
  rw [← Matrix.spectralNorm_transpose_mul_self, hgram, hV₂_orth.spectralNorm_mul_transpose_right,
    hV₂_orth.spectralNorm_mul_left, mul_pow, Real.sq_sqrt (by norm_num), ← hsin_sq]
  refine spectralNorm_diagonal_le (mul_nonneg zero_le_two (Matrix.spectralNorm_nonneg _)) fun i ↦ ?_
  rw [abs_of_nonneg (by linarith [hσ_le i])]
  refine (by nlinarith [hσ i, hσ_le i] : 2 * (1 - σ i) ≤ 2 * (1 - (σ i) ^ 2)).trans
    (mul_le_mul_of_nonneg_left ?_ zero_le_two)
  open scoped Matrix.Norms.L2Operator in
  have hentry := Matrix.norm_apply_le_l2_opNorm (Matrix.diagonal fun j ↦ 1 - (σ j) ^ 2) i i
  rwa [Matrix.diagonal_apply_eq, Real.norm_of_nonneg (by nlinarith [hσ i, hσ_le i]),
    ← Matrix.spectralNorm_eq_l2OpNorm] at hentry

/-- Equivalence inequalities between `sinThetaNorm`, optimal orthogonal alignment in spectral norm,
and projector-difference spectral norm for orthonormal frames `Uhat` and `U`. -/
theorem lem_sintheta {m : Type*} [Fintype m] [DecidableEq m] {k : ℕ}
    {Uhat U : Matrix m (Fin k) ℝ} (hUhat : Uhat.IsOrthonormalCols) (hU : U.IsOrthonormalCols) :
    (sinThetaNorm Uhat U ≤ sInf ((fun W ↦ Matrix.spectralNorm (Uhat - U * W)) ''
        {W | W ∈ Matrix.orthogonalGroup (Fin k) ℝ}) ∧
      sInf ((fun W ↦ Matrix.spectralNorm (Uhat - U * W)) ''
        {W | W ∈ Matrix.orthogonalGroup (Fin k) ℝ}) ≤ Real.sqrt 2 * sinThetaNorm Uhat U) ∧
    (sinThetaNorm Uhat U ≤ Matrix.spectralNorm (Uhat * Uhatᵀ - U * Uᵀ) ∧
      Matrix.spectralNorm (Uhat * Uhatᵀ - U * Uᵀ) ≤ 2 * sinThetaNorm Uhat U) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · have hmem1 : (1 : Matrix (Fin k) (Fin k) ℝ) ∈ Matrix.orthogonalGroup (Fin k) ℝ :=
      Submonoid.one_mem _
    refine le_csInf ⟨Matrix.spectralNorm (Uhat - U * 1), 1, hmem1, rfl⟩ ?_
    rintro _ ⟨W, _, rfl⟩
    have hproj : (1 - U * Uᵀ) * (Uhat - U * W) = (1 - U * Uᵀ) * Uhat := by
      rw [Matrix.mul_sub, show (1 - U * Uᵀ) * (U * W) = 0 by
        rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc U Uᵀ, ← Matrix.mul_assoc Uᵀ U,
          Matrix.isOrthonormalCols_iff.mp hU, Matrix.one_mul, sub_self], sub_zero]
    rw [sinThetaNorm_def, ← hproj]
    exact (Matrix.spectralNorm_mul_le _ _).trans <|
      (mul_le_mul_of_nonneg_right hU.spectralNorm_one_sub_mul_transpose_self_le_one
        (Matrix.spectralNorm_nonneg _)).trans_eq (one_mul _)
  · refine le_trans ?_ (spectralNorm_sub_procrustesAligner_le hUhat hU)
    refine csInf_le ⟨0, ?_⟩
      ⟨procrustesAligner U Uhat, procrustesAligner_mem_orthogonalGroup U Uhat, rfl⟩
    rintro _ ⟨W, _, rfl⟩; exact Matrix.spectralNorm_nonneg _
  · rw [spectralNorm_proj_sub_eq_sinThetaNorm hUhat hU]
  · rw [spectralNorm_proj_sub_eq_sinThetaNorm hUhat hU]; linarith [sinThetaNorm_nonneg Uhat U]

end SubspaceDistances

/-! ### 3. Sorted Eigenvalues, Leading Eigenframes, and Davis--Kahan Perturbation -/

section EigenvaluesAndDavisKahan

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- The $j$-th sorted eigenvalue (0-indexed, zero-extended when $j \ge |m|$ or not symmetric). -/
noncomputable def eigenval (A : Matrix m m ℝ) (j : ℕ) : ℝ := by
  classical
  exact if hA : A.IsHermitian then
    if hj : j < Fintype.card m then hA.eigenvalues₀ ⟨j, hj⟩ else 0
  else 0

/-- Definitional expansion of `eigenval`. -/
theorem eigenval_def (A : Matrix m m ℝ) (j : ℕ) :
    eigenval A j = by
      classical
      exact if hA : A.IsHermitian then
        if hj : j < Fintype.card m then hA.eigenvalues₀ ⟨j, hj⟩ else 0
      else 0 := rfl

/-- Agreement of `eigenval A j` with `hA.eigenvalues₀ ⟨j, hj⟩` when `j < Fintype.card m`. -/
theorem eigenval_eq_eigenvalues₀ {A : Matrix m m ℝ} (hA : A.IsHermitian) {j : ℕ}
    (hj : j < Fintype.card m) : eigenval A j = hA.eigenvalues₀ ⟨j, hj⟩ := by
  rw [eigenval_def]; split_ifs; rfl

/-- Beyond `Fintype.card m`, `eigenval A j` vanishes. -/
theorem eigenval_of_card_le (A : Matrix m m ℝ) {j : ℕ} (hj : Fintype.card m ≤ j) :
    eigenval A j = 0 := by
  rw [eigenval_def]; have hnot : ¬ j < Fintype.card m := not_lt.mpr hj; split_ifs <;> rfl

/-- When `A` is not Hermitian, `eigenval A j` vanishes. -/
theorem eigenval_of_not_isHermitian {A : Matrix m m ℝ} (hA : ¬ A.IsHermitian) (j : ℕ) :
    eigenval A j = 0 := by
  rw [eigenval_def]; split_ifs; rfl

/-- Within `Fintype.card m`, `eigenval A` is nonincreasing in the index. -/
theorem eigenval_le_eigenval_of_lt (A : Matrix m m ℝ) {i j : ℕ} (hij : i ≤ j)
    (hj : j < Fintype.card m) : eigenval A j ≤ eigenval A i := by
  classical
  by_cases hA : A.IsHermitian
  · rw [eigenval_eq_eigenvalues₀ hA hj, eigenval_eq_eigenvalues₀ hA (lt_of_le_of_lt hij hj)]
    exact hA.eigenvalues₀_antitone hij
  · rw [eigenval_of_not_isHermitian hA, eigenval_of_not_isHermitian hA]

/-- All sorted eigenvalues of a positive-semidefinite matrix are nonnegative. -/
theorem eigenval_nonneg_of_posSemidef {A : Matrix m m ℝ} (hA : A.PosSemidef) (j : ℕ) :
    0 ≤ eigenval A j := by
  by_cases hj : j < Fintype.card m
  · rw [eigenval_eq_eigenvalues₀ hA.isHermitian hj]; exact hA.eigenvalues₀_nonneg ⟨j, hj⟩
  · rw [eigenval_of_card_le A (not_lt.mp hj)]

/-- For a positive-semidefinite matrix `A`, `eigenval A : ℕ → ℝ` is globally antitone. -/
theorem eigenval_antitone {A : Matrix m m ℝ} (hA : A.PosSemidef) : Antitone (eigenval A) := by
  intro i j hij
  by_cases hj : j < Fintype.card m
  · exact eigenval_le_eigenval_of_lt A hij hj
  · rw [eigenval_of_card_le A (not_lt.mp hj)]; exact eigenval_nonneg_of_posSemidef hA i

open scoped Matrix.Norms.L2Operator in
/-- For positive-semidefinite `A`, `eigenval A 0 = Matrix.spectralNorm A`. -/
theorem eigenval_zero_eq_spectralNorm_of_posSemidef {A : Matrix m m ℝ} (hA : A.PosSemidef) :
    eigenval A 0 = Matrix.spectralNorm A := by
  rcases isEmpty_or_nonempty m with hm | hm
  · rw [eigenval_of_card_le A (by simp), show A = 0 from Subsingleton.elim _ _,
      Matrix.spectralNorm_zero]
  · rw [eigenval_eq_eigenvalues₀ hA.isHermitian Fintype.card_pos,
      ← hA.l2_opNorm_eq_eigenvalues₀_zero, Matrix.spectralNorm_eq_l2OpNorm]

open scoped Matrix.Norms.L2Operator in
/-- Weyl's eigenvalue perturbation inequality: $|\lambda_j(A) - \lambda_j(B)| \le \|A - B\|$. -/
theorem abs_eigenval_sub_le_spectralNorm {A B : Matrix m m ℝ} (hA : A.IsHermitian)
    (hB : B.IsHermitian) (j : ℕ) : |eigenval A j - eigenval B j| ≤ Matrix.spectralNorm (A - B) := by
  by_cases hj : j < Fintype.card m
  · rw [eigenval_eq_eigenvalues₀ hA hj, eigenval_eq_eigenvalues₀ hB hj,
      Matrix.spectralNorm_eq_l2OpNorm]
    exact hA.abs_eigenvalues₀_sub_le_norm hB ⟨j, hj⟩
  · rw [eigenval_of_card_le A (not_lt.mp hj), eigenval_of_card_le B (not_lt.mp hj), sub_self,
      abs_zero]
    exact Matrix.spectralNorm_nonneg _

/-- Reduced condition number $\kappa_k(A) = \lambda_1(A) / \lambda_k(A)$. -/
noncomputable def reducedCondNum (A : Matrix m m ℝ) (k : ℕ) : ℝ :=
  eigenval A 0 / eigenval A (k - 1)

/-- Definitional expansion of `reducedCondNum`. -/
theorem reducedCondNum_def (A : Matrix m m ℝ) (k : ℕ) :
    reducedCondNum A k = eigenval A 0 / eigenval A (k - 1) := rfl

/-- Diagonal matrix $\Lambda_k(A) = \mathrm{diag}(\lambda_1(A), \dots, \lambda_k(A))$. -/
noncomputable def topEigenDiag (A : Matrix m m ℝ) (k : ℕ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.diagonal fun j : Fin k ↦ eigenval A j.val

/-- Definitional expansion of `topEigenDiag`. -/
theorem topEigenDiag_def (A : Matrix m m ℝ) (k : ℕ) :
    topEigenDiag A k = Matrix.diagonal fun j : Fin k ↦ eigenval A j.val := rfl

/-- `U : Matrix m (Fin k) ℝ` is a leading `k`-dimensional eigenframe of `A`. -/
def IsLeadingEigenframe (A : Matrix m m ℝ) (k : ℕ) (U : Matrix m (Fin k) ℝ) : Prop :=
  A.IsHermitian ∧ U.IsOrthonormalCols ∧ A * U = U * topEigenDiag A k

/-- Definitional expansion of `IsLeadingEigenframe`. -/
theorem isLeadingEigenframe_def (A : Matrix m m ℝ) (k : ℕ) (U : Matrix m (Fin k) ℝ) :
    IsLeadingEigenframe A k U ↔
      A.IsHermitian ∧ U.IsOrthonormalCols ∧ A * U = U * topEigenDiag A k := Iff.rfl

/-- Canonical leading `k`-frame of `A` when `A` is symmetric and `k ≤ Fintype.card m`. -/
noncomputable def leadingEigenframe (A : Matrix m m ℝ) (k : ℕ) : Matrix m (Fin k) ℝ := by
  classical
  exact if h : A.IsHermitian ∧ k ≤ Fintype.card m then
    (h.1.eigenvectorUnitary : Matrix m m ℝ).submatrix id
      (fun j : Fin k ↦ Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card m))
        ⟨j.val, lt_of_lt_of_le j.2 h.2⟩)
  else 0

/-- `leadingEigenframe A k` satisfies `IsLeadingEigenframe A k` when `A` is symmetric and
`k ≤ Fintype.card m`. -/
theorem isLeadingEigenframe_leadingEigenframe {A : Matrix m m ℝ} (hA : A.IsHermitian) {k : ℕ}
    (hk : k ≤ Fintype.card m) : IsLeadingEigenframe A k (leadingEigenframe A k) := by
  have hdef : leadingEigenframe A k = (hA.eigenvectorUnitary : Matrix m m ℝ).submatrix id
      (fun j : Fin k ↦ Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card m))
        ⟨j.val, lt_of_lt_of_le j.2 hk⟩) := by
    rw [leadingEigenframe, dite_eq_left_of_eq_true (eq_true ⟨hA, hk⟩)]
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card m))
  let idx : Fin k → m := fun j ↦ e ⟨j.val, lt_of_lt_of_le j.2 hk⟩
  have hidx_inj : Function.Injective idx := fun j₁ j₂ hj ↦
    Fin.ext (Fin.mk.inj (e.injective hj))
  have hQ : (hA.eigenvectorUnitary : Matrix m m ℝ)ᵀ * (hA.eigenvectorUnitary : Matrix m m ℝ) = 1 :=
    by simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.mem_unitaryGroup_iff'.mp hA.eigenvectorUnitary.2
  refine ⟨hA, ?_, ?_⟩
  · rw [hdef, Matrix.isOrthonormalCols_iff]; ext j₁ j₂
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
      Matrix.one_apply, hidx_inj.eq_iff] using congrFun (congrFun hQ (idx j₁)) (idx j₂)
  · rw [hdef, topEigenDiag_def]; ext i j
    have hcol := congrFun (hA.mulVec_eigenvectorBasis (idx j)) i
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hcol
    have hev : hA.eigenvalues (idx j) = eigenval A j.val := by
      rw [eigenval_eq_eigenvalues₀ hA (lt_of_lt_of_le j.2 hk)]
      exact hA.eigenvalues_apply_equivOfCardEq ⟨j.val, lt_of_lt_of_le j.2 hk⟩
    rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_eq_single j]
    · simp only [Matrix.submatrix_apply, id_eq, hA.eigenvectorUnitary_apply,
        Matrix.diagonal_apply_eq]; rw [hcol, hev, mul_comm]
    · intro l _ hlj; simp [Matrix.diagonal_apply_ne _ hlj]
    · exact fun hj ↦ absurd (Finset.mem_univ j) hj

/-- Every leading eigenframe has card bound `k ≤ Fintype.card m`. -/
theorem IsLeadingEigenframe.le_card {A : Matrix m m ℝ} {k : ℕ} {U : Matrix m (Fin k) ℝ}
    (hU : IsLeadingEigenframe A k U) : k ≤ Fintype.card m := by
  calc k = Fintype.card (Fin k) := (Fintype.card_fin k).symm
    _ = U.rank := hU.2.1.rank_eq_card.symm
    _ ≤ Fintype.card m := by
      rw [Matrix.rank_eq_finrank_range_toEuclideanLin]
      exact (Submodule.finrank_le _).trans_eq finrank_euclideanSpace

/-- Full spectral decomposition of `A` into a given leading `k`-frame `U` and an orthonormal bottom
eigenspace completion `Uperp` with sorted bottom eigenvalues $\lambda_{k+1}(A), \dots$. -/
theorem IsLeadingEigenframe.exists_compl_spectral_decomp {A : Matrix m m ℝ} {k d : ℕ}
    {U : Matrix m (Fin k) ℝ} (hU : IsLeadingEigenframe A k U) (hd : Fintype.card m - k = d) :
    ∃ Uperp : Matrix m (Fin d) ℝ,
      Uperp.IsOrthonormalCols ∧ Uᵀ * Uperp = 0 ∧ U * Uᵀ + Uperp * Uperpᵀ = 1 ∧
      A = U * topEigenDiag A k * Uᵀ +
        Uperp * Matrix.diagonal (fun r : Fin d ↦ eigenval A (k + r.val)) * Uperpᵀ := by
  obtain ⟨hA, hUorth, hAU⟩ := hU
  have hk : k ≤ Fintype.card m := IsLeadingEigenframe.le_card ⟨hA, hUorth, hAU⟩
  have hU0 : ∃ U₀ : Matrix m (Fin d) ℝ,
      U₀.IsOrthonormalCols ∧ Uᵀ * U₀ = 0 ∧ U * Uᵀ + U₀ * U₀ᵀ = 1 := by
    obtain ⟨U₀, h1, h2, h3⟩ := Matrix.exists_isOrthonormalCols_compl_of_fintype hUorth
    let e := finCongr (by simp [hd] : Fintype.card m - Fintype.card (Fin k) = d)
    refine ⟨U₀.submatrix id e.symm, ?_, ?_, ?_⟩
    · rw [Matrix.isOrthonormalCols_iff]; ext r₁ r₂
      simpa [Matrix.mul_apply, Matrix.one_apply, e.symm.injective.eq_iff] using
        congrFun (congrFun (Matrix.isOrthonormalCols_iff.mp h1) (e.symm r₁)) (e.symm r₂)
    · ext j r; simpa [Matrix.mul_apply] using congrFun (congrFun h2 j) (e.symm r)
    · convert h3 using 2; ext i₁ i₂
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq]
      exact e.symm.sum_comp fun l ↦ U₀ i₁ l * U₀ i₂ l
  obtain ⟨U₀, hU₀_orth, hUU₀, hU₀_sum⟩ := hU0
  let B : Matrix (Fin d) (Fin d) ℝ := U₀ᵀ * A * U₀
  have hAsymm : Aᵀ = A := by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hA.eq
  have hB : B.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    simp only [B, Matrix.transpose_mul, Matrix.transpose_transpose, hAsymm, Matrix.mul_assoc]
  let Q : Matrix (Fin d) (Fin d) ℝ := leadingEigenframe B d
  obtain ⟨_, hQ_cols, hBQ⟩ :=
    isLeadingEigenframe_leadingEigenframe hB (le_of_eq (Fintype.card_fin d).symm)
  have hQ_orth : Qᵀ * Q = 1 := Matrix.isOrthonormalCols_iff.mp hQ_cols
  have hQ_orth' : Q * Qᵀ = 1 := mul_eq_one_comm.mp hQ_orth
  let μ : Fin d → ℝ := fun r ↦ eigenval B r.val
  let Uperp := U₀ * Q
  have hUp_orth : Uperp.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]
    calc (U₀ * Q)ᵀ * (U₀ * Q) = Qᵀ * (U₀ᵀ * U₀) * Q := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [Matrix.isOrthonormalCols_iff.mp hU₀_orth, Matrix.mul_one, hQ_orth]
  have hUUp : Uᵀ * Uperp = 0 := by rw [← Matrix.mul_assoc, hUU₀, Matrix.zero_mul]
  have hUp_sum : U * Uᵀ + Uperp * Uperpᵀ = 1 := by
    rwa [show Uperp * Uperpᵀ = U₀ * U₀ᵀ by
      calc (U₀ * Q) * (U₀ * Q)ᵀ = U₀ * (Q * Qᵀ) * U₀ᵀ := by
            simp only [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = U₀ * U₀ᵀ := by rw [hQ_orth', Matrix.mul_one]]
  have hcross : Uᵀ * A * U₀ = 0 := by
    have hUAT : Uᵀ * A = topEigenDiag A k * Uᵀ := by
      simpa only [Matrix.transpose_mul, hAsymm, topEigenDiag_def, Matrix.diagonal_transpose]
        using congrArg Matrix.transpose hAU
    rw [hUAT, Matrix.mul_assoc, hUU₀, Matrix.mul_zero]
  have hAdecomp : A = U * topEigenDiag A k * Uᵀ + Uperp * Matrix.diagonal μ * Uperpᵀ := by
    have hBdiag : U₀ * B * U₀ᵀ = Uperp * Matrix.diagonal μ * Uperpᵀ := by
      calc U₀ * B * U₀ᵀ = U₀ * (B * (Q * Qᵀ)) * U₀ᵀ := by rw [hQ_orth', Matrix.mul_one]
        _ = U₀ * ((B * Q) * Qᵀ) * U₀ᵀ := by simp only [Matrix.mul_assoc]
        _ = U₀ * ((Q * topEigenDiag B d) * Qᵀ) * U₀ᵀ := by rw [hBQ]
        _ = Uperp * Matrix.diagonal μ * Uperpᵀ := by
          rw [topEigenDiag_def]; simp only [Uperp, μ, Matrix.transpose_mul, Matrix.mul_assoc]
    have hcross' : U₀ᵀ * A * U = 0 := by
      simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, hAsymm, Matrix.transpose_zero,
        Matrix.mul_assoc] using congrArg Matrix.transpose hcross
    calc A = (U * Uᵀ + U₀ * U₀ᵀ) * A * (U * Uᵀ + U₀ * U₀ᵀ) := by
          rw [hU₀_sum, Matrix.one_mul, Matrix.mul_one]
      _ = U * (Uᵀ * (A * U)) * Uᵀ + U * (Uᵀ * A * U₀) * U₀ᵀ +
            U₀ * (U₀ᵀ * A * U) * Uᵀ + U₀ * B * U₀ᵀ := by
          simp only [B, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]; abel
      _ = U * topEigenDiag A k * Uᵀ + Uperp * Matrix.diagonal μ * Uperpᵀ := by
          rw [hAU, ← Matrix.mul_assoc Uᵀ U, Matrix.isOrthonormalCols_iff.mp hUorth,
            Matrix.one_mul, hcross, hcross', hBdiag]; simp
  have hμ_eq : ∀ r : Fin d, μ r = eigenval A (k + r.val) := by
    have hk_d : k + d = Fintype.card m := by omega
    let eSum : Fin k ⊕ Fin d ≃ m :=
      (finSumFinEquiv.trans (finCongr hk_d)).trans
        (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card m)))
    let W : Matrix m (Fin k ⊕ Fin d) ℝ := Matrix.fromCols U Uperp
    have hWWt : W * Wᵀ = 1 := by
      rw [Matrix.transpose_fromCols, Matrix.fromCols_mul_fromRows]; exact hUp_sum
    let D : Matrix (Fin k ⊕ Fin d) (Fin k ⊕ Fin d) ℝ :=
      Matrix.diagonal (Sum.elim (fun j : Fin k ↦ eigenval A j.val) μ)
    have hAD : A = W * D * Wᵀ := by
      have hD : D = Matrix.fromBlocks (topEigenDiag A k) 0 0 (Matrix.diagonal μ) := by
        ext (i | i) (j | j) <;> simp [D, topEigenDiag_def, Matrix.diagonal]
      rw [hAdecomp, hD, Matrix.transpose_fromCols,
        show W * Matrix.fromBlocks (topEigenDiag A k) 0 0 (Matrix.diagonal μ) =
          Matrix.fromCols (U * topEigenDiag A k) (Uperp * Matrix.diagonal μ) by
          simp [W, Matrix.fromCols_mul_fromBlocks], Matrix.fromCols_mul_fromRows]
    let Wsq : Matrix m m ℝ := W.submatrix id eSum.symm
    let Dsq : Matrix m m ℝ := D.submatrix eSum.symm eSum.symm
    have hWsq : Wsq * Wsqᵀ = 1 := by
      calc Wsq * Wsqᵀ = (W * Wᵀ).submatrix id id := by
            ext i j; simp only [Wsq, Matrix.mul_apply, Matrix.transpose_apply,
              Matrix.submatrix_apply, id_eq]; exact eSum.symm.sum_comp fun l ↦ W i l * W j l
        _ = 1 := by rw [hWWt]; rfl
    have hADsq : A = Wsq * Dsq * Wsqᵀ := by
      rw [hAD]; ext i j
      simp only [Wsq, Dsq, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq]
      rw [← eSum.symm.sum_comp fun l ↦ (∑ s, W i s * D s l) * W j l]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      exact congrArg (· * W j (eSum.symm l))
        (eSum.symm.sum_comp fun s ↦ W i s * D s (eSum.symm l)).symm
    have hchar : A.charpoly = D.charpoly := by
      rw [hADsq, Matrix.mul_assoc Wsq Dsq, Matrix.charpoly_mul_comm, Matrix.mul_assoc,
        mul_eq_one_comm.mp hWsq, Matrix.mul_one,
        show Dsq = Matrix.reindex eSum eSum D from rfl, Matrix.charpoly_reindex]
    have hrootsA : A.charpoly.roots = Multiset.map hA.eigenvalues₀ Finset.univ.val := by
      simpa [Function.comp_def] using hA.roots_charpoly_eq_eigenvalues₀
    have hsum_univ : (Finset.univ : Finset (Fin k ⊕ Fin d)).val =
        Finset.univ.val.map Sum.inl + Finset.univ.val.map Sum.inr := by
      have hnd : (Finset.univ.val.map Sum.inl + Finset.univ.val.map Sum.inr :
          Multiset (Fin k ⊕ Fin d)).Nodup := by
        rw [Multiset.nodup_add]
        refine ⟨Finset.univ.nodup.map Sum.inl_injective,
          Finset.univ.nodup.map Sum.inr_injective, ?_⟩
        rw [Multiset.disjoint_left]
        intro x hx₁ hx₂
        rw [Multiset.mem_map] at hx₁ hx₂
        obtain ⟨u, _, rfl⟩ := hx₁
        obtain ⟨v, _, hv⟩ := hx₂
        cases hv
      exact Multiset.Nodup.ext Finset.univ.nodup hnd |>.mpr fun x ↦ by cases x <;> simp
    have hrootsD : D.charpoly.roots =
        Multiset.map (fun j : Fin k ↦ eigenval A j.val) Finset.univ.val +
          Multiset.map μ Finset.univ.val := by
      rw [Matrix.charpoly_diagonal, Polynomial.roots_prod]
      · simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton]
        rw [hsum_univ, Multiset.map_add, Multiset.map_map, Multiset.map_map]; rfl
      · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
    have hsplitA : Multiset.map hA.eigenvalues₀ Finset.univ.val =
        Multiset.map (fun j : Fin k ↦ eigenval A j.val) Finset.univ.val +
          Multiset.map (fun r : Fin d ↦ eigenval A (k + r.val)) Finset.univ.val := by
      let f : Fin k ⊕ Fin d ≃ Fin (Fintype.card m) := finSumFinEquiv.trans (finCongr hk_d)
      have hmap : Multiset.map hA.eigenvalues₀ Finset.univ.val =
          Multiset.map (hA.eigenvalues₀ ∘ f) Finset.univ.val := by
        have hfv : Finset.univ.val.map (⇑f) = Finset.univ.val := by simp
        rw [← hfv, Multiset.map_map]
      rw [hmap, hsum_univ, Multiset.map_add, Multiset.map_map, Multiset.map_map]
      congr 1
      · refine Multiset.map_congr rfl fun j _ ↦ ?_
        rw [Function.comp_apply, eigenval_eq_eigenvalues₀ hA (lt_of_lt_of_le j.2 hk)]
        exact congrArg hA.eigenvalues₀ (Fin.ext (by simp [f]))
      · refine Multiset.map_congr rfl fun r _ ↦ ?_
        rw [Function.comp_apply,
          eigenval_eq_eigenvalues₀ hA (by omega : k + r.val < Fintype.card m)]
        exact congrArg hA.eigenvalues₀ (Fin.ext (by simp [f]))
    have hmset : Multiset.map μ Finset.univ.val =
        Multiset.map (fun r : Fin d ↦ eigenval A (k + r.val)) Finset.univ.val := by
      have heq := hrootsD.symm.trans ((congrArg Polynomial.roots hchar).symm.trans hrootsA)
      rw [hsplitA] at heq; exact add_left_cancel heq
    have hμ_anti : Antitone μ := fun r₁ r₂ hr ↦ eigenval_le_eigenval_of_lt B hr (by simp)
    have htail_anti : Antitone (fun r : Fin d ↦ eigenval A (k + r.val)) :=
      fun r₁ r₂ hr ↦ eigenval_le_eigenval_of_lt A (Nat.add_le_add_left hr k) (by omega)
    have hsort : ∀ (g : Fin d → ℝ), Antitone g →
        (Multiset.map g Finset.univ.val).sort (· ≥ ·) = List.ofFn g := fun g hg ↦ by
      have hmeq : Multiset.map g Finset.univ.val = ↑(List.ofFn g) := by
        simp [Fin.univ_val_map]
      rw [hmeq, Multiset.coe_sort]
      apply List.mergeSort_of_pairwise
      simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]; exact hg.sortedGE_ofFn
    exact congrFun (List.ofFn_inj.mp ((hsort μ hμ_anti).symm.trans (hmset ▸ hsort _ htail_anti)))
  refine ⟨Uperp, hUp_orth, hUUp, hUp_sum, ?_⟩
  rwa [show (fun r : Fin d ↦ eigenval A (k + r.val)) = μ from (funext hμ_eq).symm]

/-- Hermitian **Davis--Kahan spectral projector bound** with one-sided eigengap:
$\|U U^\top - \tilde U \tilde U^\top\| \le \|B - A\| / (\lambda_k(A) - \lambda_{k+1}(B))$. -/
theorem davis_kahan_proj_bound {A B : Matrix m m ℝ} {k : ℕ} (hk1 : 1 ≤ k) (hkm : k < Fintype.card m)
    {U Utilde : Matrix m (Fin k) ℝ} (hU : IsLeadingEigenframe A k U)
    (hUtilde : IsLeadingEigenframe B k Utilde) (hgap : 0 < eigenval A (k - 1) - eigenval B k) :
    Matrix.spectralNorm (U * Uᵀ - Utilde * Utildeᵀ) ≤
      Matrix.spectralNorm (B - A) / (eigenval A (k - 1) - eigenval B k) := by
  let LA : Submodule ℝ (EuclideanSpace ℝ m) := LinearMap.range U.toEuclideanLin
  let LB : Submodule ℝ (EuclideanSpace ℝ m) := LinearMap.range Utilde.toEuclideanLin
  let TA : EuclideanSpace ℝ m →L[ℝ] EuclideanSpace ℝ m :=
    LinearMap.toContinuousLinearMap A.toEuclideanLin
  let TB : EuclideanSpace ℝ m →L[ℝ] EuclideanSpace ℝ m :=
    LinearMap.toContinuousLinearMap B.toEuclideanLin
  have hBsymm : (TB : EuclideanSpace ℝ m →ₗ[ℝ] EuclideanSpace ℝ m).IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr hUtilde.1
  have hLA_inv : ∀ x ∈ LA, TA x ∈ LA := by
    rintro _ ⟨y, rfl⟩; refine ⟨(topEigenDiag A k).toEuclideanLin y, ?_⟩
    exact (toEuclideanLin_mul_apply U (topEigenDiag A k) y).symm.trans
      ((congrArg (fun M ↦ M.toEuclideanLin y) hU.2.2.symm).trans (toEuclideanLin_mul_apply A U y))
  have hLB_inv : ∀ x ∈ LB, TB x ∈ LB := by
    rintro _ ⟨y, rfl⟩; refine ⟨(topEigenDiag B k).toEuclideanLin y, ?_⟩
    exact (toEuclideanLin_mul_apply Utilde (topEigenDiag B k) y).symm.trans
      ((congrArg (fun M ↦ M.toEuclideanLin y) hUtilde.2.2.symm).trans
        (toEuclideanLin_mul_apply B Utilde y))
  have hAU_quad : ∀ x ∈ LA,
      (eigenval B k + (eigenval A (k - 1) - eigenval B k)) * ‖x‖ ^ 2 ≤ RCLike.re ⟪TA x, x⟫_ℝ := by
    rintro _ ⟨y, rfl⟩
    rw [add_sub_cancel, hU.2.1.norm_toEuclideanLin y, RCLike.re_to_real]
    change _ ≤ ⟪A.toEuclideanLin (U.toEuclideanLin y), U.toEuclideanLin y⟫_ℝ
    rw [inner_toEuclideanLin_of_mul_diagonal hU.2.1 (topEigenDiag_def A k ▸ hU.2.2) y,
      EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs]
    exact mul_le_mul_of_nonneg_right (eigenval_le_eigenval_of_lt A (by omega) (by omega))
      (sq_nonneg _)
  obtain ⟨Bperp, hBp_orth, hUBp, hBp_sum, hBdecomp⟩ := hUtilde.exists_compl_spectral_decomp rfl
  let Dperp := Matrix.diagonal fun r : Fin (Fintype.card m - k) ↦ eigenval B (k + r.val)
  have hBV_quad : ∀ x ∈ LBᗮ, RCLike.re ⟪TB x, x⟫_ℝ ≤ eigenval B k * ‖x‖ ^ 2 := by
    intro x hx; rw [RCLike.re_to_real]
    have hUtildeT_x : Utildeᵀ.toEuclideanLin x = 0 := by
      ext j
      have h0 : ⟪Utilde.toEuclideanLin (EuclideanSpace.single j 1), x⟫_ℝ = 0 :=
        Submodule.inner_right_of_mem_orthogonal (LinearMap.mem_range.mpr ⟨_, rfl⟩) hx
      have hadj : Utildeᵀ = Utildeᴴ := by ext r s; simp [Matrix.conjTranspose_apply]
      rw [show ⟪Utilde.toEuclideanLin (EuclideanSpace.single j 1), x⟫_ℝ =
          ⟪EuclideanSpace.single j 1, Utildeᵀ.toEuclideanLin x⟫_ℝ by
        rw [hadj, Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]]
        at h0
      simpa [EuclideanSpace.inner_single_left] using h0
    let z := Bperpᵀ.toEuclideanLin x
    have hx_eq : x = Bperp.toEuclideanLin z := by
      have h1 : x = (Utilde * Utildeᵀ + Bperp * Bperpᵀ).toEuclideanLin x := by
        rw [hBp_sum, toEuclideanLin_one_apply]
      rw [h1, map_add, LinearMap.add_apply, toEuclideanLin_mul_apply, hUtildeT_x, map_zero,
        zero_add, toEuclideanLin_mul_apply]
    have hB_Bp : B * Bperp = Bperp * Dperp := by
      calc B * Bperp = (Utilde * topEigenDiag B k * Utildeᵀ + Bperp * Dperp * Bperpᵀ) * Bperp := by
            rw [← hBdecomp]
        _ = Utilde * topEigenDiag B k * (Utildeᵀ * Bperp) + Bperp * Dperp * (Bperpᵀ * Bperp) := by
            simp only [Matrix.add_mul, Matrix.mul_assoc]
        _ = Bperp * Dperp := by
            rw [hUBp, Matrix.isOrthonormalCols_iff.mp hBp_orth, Matrix.mul_zero, zero_add,
              Matrix.mul_one]
    change ⟪B.toEuclideanLin x, x⟫_ℝ ≤ _
    rw [hx_eq, hBp_orth.norm_toEuclideanLin z,
      inner_toEuclideanLin_of_mul_diagonal hBp_orth hB_Bp z, EuclideanSpace.norm_sq_eq,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs]
    exact mul_le_mul_of_nonneg_right
      (eigenval_le_eigenval_of_lt B (Nat.le_add_right k r.val) (by omega)) (sq_nonneg _)
  have hfin : Module.finrank ℝ LA = Module.finrank ℝ LB := by
    rw [← Matrix.rank_eq_finrank_range_toEuclideanLin,
      ← Matrix.rank_eq_finrank_range_toEuclideanLin, hU.2.1.rank_eq_card,
      hUtilde.2.1.rank_eq_card]
  have hdgap := LA.directedProjectionGap_le_norm_sub_div LB hBsymm hLA_inv hLB_inv hgap
    hAU_quad hBV_quad
  rwa [Matrix.spectralNorm_def, map_sub, map_sub,
    hU.2.1.toEuclideanLin_mul_transpose_eq_starProjection,
    hUtilde.2.1.toEuclideanLin_mul_transpose_eq_starProjection, ← Submodule.projectionGap_def,
    Submodule.projectionGap_eq_directedProjectionGap_of_finrank_eq LA LB hfin,
    Matrix.spectralNorm_def, map_sub, map_sub]

end EigenvaluesAndDavisKahan

end Papers.arxiv_2202_04061
