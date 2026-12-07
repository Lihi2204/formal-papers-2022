module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Kamel Riahi, "PiTSBiCG: Parallel in
   Time Stable Bi-Conjugate Gradient Algorithm", arXiv:2203.10148,
   https://arxiv.org/abs/2203.10148. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.BiCGSTAB
public import PaperLib.NumericalAnalysis.TimeIntegration.MultipleShooting

import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Block Hilbert Space, Stopping Norm, and Left-Preconditioned Parareal System

Operator-theoretic formulation of the left-preconditioned multiple-shooting linear system
$\mathbfcal{G}^{-1} \mathbfcal{F} \boldsymbol{\Lambda} = \mathbfcal{G}^{-1} \mathbfcal{B}$ in
the block-structured real Hilbert space $(L^2(\Omega))^N$ (`arXiv:2203.10148v1`, Section 3).

## Main declarations

- `Papers.arxiv_2203_10148.BlockHilbert`,
  `Papers.arxiv_2203_10148.blockHilbert_inner_eq`,
  `Papers.arxiv_2203_10148.blockHilbert_norm_sq_eq`: block-structured Hilbert space
  `PiLp 2 (fun _ : Fin N ↦ H)` endowed with the inner product
  $\langle x, y \rangle = \sum_{n=0}^{N-1} \langle x_n, y_n \rangle$.
- `Papers.arxiv_2203_10148.blockInfNorm`,
  `Papers.arxiv_2203_10148.blockInfNorm_nonneg`,
  `Papers.arxiv_2203_10148.blockInfNorm_eq_zero_iff`,
  `Papers.arxiv_2203_10148.blockInfNorm_eq_sup'`,
  `Papers.arxiv_2203_10148.norm_apply_le_blockInfNorm`,
  `Papers.arxiv_2203_10148.blockInfNorm_le_norm`,
  `Papers.arxiv_2203_10148.norm_le_sqrt_mul_blockInfNorm`: block supremum stopping norm
  $\|x\|_{N,\infty} = \sup_{0 \le n < N} \|x_n\|_H$, definiteness, finite-maximum formula, and
  equivalence bounds against the block $\ell^2$ norm.
- `Papers.arxiv_2203_10148.primalKrylov`, `Papers.arxiv_2203_10148.dualKrylov`,
  `Papers.arxiv_2203_10148.mem_orthogonal_dualKrylov_iff`: order-$m$ primal and adjoint
  Krylov subspaces on `BlockHilbert H N` and Petrov--Galerkin dual orthogonality.
- `Papers.arxiv_2203_10148.blockLowerTriInvOp`,
  `Papers.arxiv_2203_10148.blockLowerTriInvOp_comp_right`,
  `Papers.arxiv_2203_10148.blockLowerTriInvOp_comp_left`,
  `Papers.arxiv_2203_10148.blockLowerTriInvOp_bottomLeft`,
  `Papers.arxiv_2203_10148.literalPrintedBlockInv`,
  `Papers.arxiv_2203_10148.literalPrintedBlockInv_two_ne`,
  `Papers.arxiv_2203_10148.exists_literalPrintedBlockInv_not_inv`: unconditional two-sided
  lower-triangular power inverse of `blockLowerBidiagOp N F`, confirmation of the bottom-left
  exponent $N - 1$, and a counterexample showing that placing exponent $N$ in the bottom-left
  entry fails to invert `blockLowerBidiagOp 2 F`.
- `Papers.arxiv_2203_10148.forwardSubSolve`,
  `Papers.arxiv_2203_10148.forwardSubSolve_eq_blockLowerTriInvOp`,
  `Papers.arxiv_2203_10148.blockLowerBidiagOp_forwardSubSolve`: matrix-free sequential
  forward substitution and its equivalence with `blockLowerTriInvOp`.
- `Papers.arxiv_2203_10148.precondOp`, `Papers.arxiv_2203_10148.precondRHS`,
  `Papers.arxiv_2203_10148.precondSystem_eq_iff`,
  `Papers.arxiv_2203_10148.precondOp_sub_id_apply`,
  `Papers.arxiv_2203_10148.precondOp_sub_id_pow_eq_zero`,
  `Papers.arxiv_2203_10148.primalKrylov_stabilizes`,
  `Papers.arxiv_2203_10148.dualKrylov_stabilizes`,
  `Papers.arxiv_2203_10148.norm_precondOp_sub_id_le`,
  `Papers.arxiv_2203_10148.norm_precondOp_sub_id_le_mul`,
  `Papers.arxiv_2203_10148.precond_bicgstabIterate_exact`: left-preconditioned system
  equivalence, index-$N$ nilpotency of $\mathbfcal{G}^{-1}\mathbfcal{F} - \mathbfcal{I}$,
  dimension-independent primal and dual Krylov stabilization at step $N$, $L^2$-in-time defect
  norm bounds, and finite-step BiCGSTAB exactness under non-breakdown.

## Source correspondence

- `arXiv:2203.10148`, Section 2 and Section 3 (PiTSBiCG method):
  - Block inner product $\langle \cdot, \cdot \rangle_{(L^2(\Omega))^N}$:
    `BlockHilbert`, `blockHilbert_inner_eq`, `blockHilbert_norm_sq_eq`.
  - Stopping norm $\|\cdot\|_{N,\infty}$: `blockInfNorm`,
    `blockInfNorm_nonneg`, `blockInfNorm_eq_zero_iff`, `blockInfNorm_eq_sup'`,
    `norm_apply_le_blockInfNorm`, `blockInfNorm_le_norm`, `norm_le_sqrt_mul_blockInfNorm`.
  - Primal and dual Krylov subspaces $\mathbfcal{K}_m, \mathbfcal{L}_m$:
    `primalKrylov`, `dualKrylov`, `mem_orthogonal_dualKrylov_iff`,
    `primalKrylov_stabilizes`, `dualKrylov_stabilizes`.
  - Block lower-triangular inverse Eq. (7) and forward substitution:
    `blockLowerTriInvOp`, `blockLowerTriInvOp_comp_right`, `blockLowerTriInvOp_comp_left`,
    `blockLowerTriInvOp_bottomLeft`, `literalPrintedBlockInv`,
    `literalPrintedBlockInv_two_ne`, `exists_literalPrintedBlockInv_not_inv`,
    `forwardSubSolve`, `forwardSubSolve_eq_blockLowerTriInvOp`,
    `blockLowerBidiagOp_forwardSubSolve`.
  - Preconditioned system Eq. (8): `precondOp`, `precondRHS`,
    `precondSystem_eq_iff`, `precondOp_sub_id_apply`, `precondOp_sub_id_pow_eq_zero`,
    `norm_precondOp_sub_id_le`, `norm_precondOp_sub_id_le_mul`,
    `precond_bicgstabIterate_exact`.

## Formalization Notes

- In Eq. (7) (`arXiv:2203.10148`, Section 3), the bottom-left $(N - 1, 0)$ block of the
  $N \times N$ inverse matrix $\mathbfcal{F}^{-1}$ is printed with exponent $N$ rather than
  $N - 1$; `blockLowerTriInvOp_bottomLeft` establishes the true exponent $N - 1$ and
  `exists_literalPrintedBlockInv_not_inv` exhibits an explicit counterexample for $N = 2$.
-/

public section

open scoped InnerProductSpace

namespace Papers.arxiv_2203_10148

/-! ### 1. Block-Structured Hilbert Space and Stopping Norm -/

section BlockHilbertAndNorm

/-- Block-structured real Hilbert space $(L^2(\Omega))^N$ modeled as
`PiLp 2 (fun _ : Fin N ↦ H)` endowed with the coordinatewise $\ell^2$ inner product. -/
abbrev BlockHilbert (H : Type*) (N : ℕ) :=
  PiLp 2 (fun _ : Fin N ↦ H)

/-- The inner product on `BlockHilbert H N` equals the sum of componentwise inner products
$\langle x, y \rangle = \sum_{n=0}^{N-1} \langle x_n, y_n \rangle$. -/
theorem blockHilbert_inner_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {N : ℕ} (x y : BlockHilbert H N) :
    ⟪x, y⟫_ℝ = ∑ n : Fin N, ⟪x n, y n⟫_ℝ :=
  PiLp.inner_apply x y

/-- The squared norm on `BlockHilbert H N` equals the sum of componentwise squared norms
$\|x\|^2 = \sum_{n=0}^{N-1} \|x_n\|^2$. -/
theorem blockHilbert_norm_sq_eq {H : Type*} [NormedAddCommGroup H] {N : ℕ}
    (x : BlockHilbert H N) :
    ‖x‖ ^ 2 = ∑ n : Fin N, ‖x n‖ ^ 2 :=
  PiLp.norm_sq_eq_of_L2 (β := fun _ : Fin N ↦ H) x

/-- Block supremum stopping norm $\|x\|_{N,\infty} = \sup_{0 \le n < N} \|x_n\|_H$ on
`BlockHilbert H N`. -/
@[expose]
def blockInfNorm {H : Type*} [NormedAddCommGroup H] {N : ℕ} (x : BlockHilbert H N) : ℝ :=
  ‖WithLp.ofLp x‖

/-- Definitional expansion of `blockInfNorm`. -/
theorem blockInfNorm_def {H : Type*} [NormedAddCommGroup H] {N : ℕ} (x : BlockHilbert H N) :
    blockInfNorm x = ‖WithLp.ofLp x‖ :=
  rfl

/-- Evaluation of `blockInfNorm` on `WithLp.toLp 2 f`. -/
@[simp, grind =]
theorem blockInfNorm_toLp {H : Type*} [NormedAddCommGroup H] {N : ℕ} (f : Fin N → H) :
    blockInfNorm (WithLp.toLp 2 f) = ‖f‖ :=
  rfl

/-- Vanishing of `blockInfNorm` at `0`. -/
@[simp, grind =]
theorem blockInfNorm_zero {H : Type*} [NormedAddCommGroup H] {N : ℕ} :
    blockInfNorm (0 : BlockHilbert H N) = 0 := by
  rw [blockInfNorm_def, WithLp.ofLp_zero, norm_zero]

/-- Negation invariance of `blockInfNorm`. -/
@[simp, grind =]
theorem blockInfNorm_neg {H : Type*} [NormedAddCommGroup H] {N : ℕ} (x : BlockHilbert H N) :
    blockInfNorm (-x) = blockInfNorm x := by
  rw [blockInfNorm_def, blockInfNorm_def, WithLp.ofLp_neg, norm_neg]

/-- Positive homogeneity of `blockInfNorm` under scalar multiplication. -/
@[simp, grind =]
theorem blockInfNorm_smul {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] {N : ℕ}
    (c : ℝ) (x : BlockHilbert H N) :
    blockInfNorm (c • x) = |c| * blockInfNorm x := by
  rw [blockInfNorm_def, blockInfNorm_def, WithLp.ofLp_smul, norm_smul, Real.norm_eq_abs]

/-- Nonnegativity of `blockInfNorm`. -/
theorem blockInfNorm_nonneg {H : Type*} [NormedAddCommGroup H] {N : ℕ} (x : BlockHilbert H N) :
    0 ≤ blockInfNorm x :=
  norm_nonneg (WithLp.ofLp x)

/-- Definiteness of `blockInfNorm`: `blockInfNorm x = 0` if and only if `x = 0`. -/
@[simp, grind =]
theorem blockInfNorm_eq_zero_iff {H : Type*} [NormedAddCommGroup H] {N : ℕ}
    (x : BlockHilbert H N) :
    blockInfNorm x = 0 ↔ x = 0 := by
  rw [blockInfNorm_def, norm_eq_zero]
  exact ⟨fun h ↦ WithLp.ofLp_injective 2 h, fun h ↦ congr_arg WithLp.ofLp h⟩

/-- Explicit finite-maximum formula for `blockInfNorm` on nonempty time grids `[NeZero N]`. -/
theorem blockInfNorm_eq_sup' {H : Type*} [NormedAddCommGroup H] {N : ℕ} [NeZero N]
    (x : BlockHilbert H N) :
    blockInfNorm x = Finset.univ.sup' Finset.univ_nonempty fun n ↦ ‖x n‖ := by
  rw [blockInfNorm_def]
  refine le_antisymm ?_ ?_
  · refine (pi_norm_le_iff_of_nonneg (Finset.le_sup'_of_le (fun n : Fin N ↦ ‖x n‖)
      (Finset.mem_univ (0 : Fin N)) (norm_nonneg (x 0)))).mpr fun n ↦ ?_
    exact Finset.le_sup' (fun k : Fin N ↦ ‖x k‖) (Finset.mem_univ n)
  · exact Finset.sup'_le Finset.univ_nonempty (fun n : Fin N ↦ ‖x n‖) fun n _ ↦
      norm_le_pi_norm (WithLp.ofLp x) n

/-- Componentwise bound `‖x n‖ ≤ blockInfNorm x` for every block index `n : Fin N`. -/
theorem norm_apply_le_blockInfNorm {H : Type*} [NormedAddCommGroup H] {N : ℕ}
    (x : BlockHilbert H N) (n : Fin N) :
    ‖x n‖ ≤ blockInfNorm x :=
  norm_le_pi_norm (WithLp.ofLp x) n

/-- Upper bound on the block supremum norm by the block $\ell^2$ norm:
`blockInfNorm x ≤ ‖x‖`. -/
theorem blockInfNorm_le_norm {H : Type*} [NormedAddCommGroup H] {N : ℕ}
    (x : BlockHilbert H N) :
    blockInfNorm x ≤ ‖x‖ := by
  rw [blockInfNorm_def]
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr fun n ↦ PiLp.norm_apply_le x n

/-- Norm equivalence upper bound between the block $\ell^2$ norm and `blockInfNorm`:
`‖x‖ ≤ Real.sqrt N * blockInfNorm x`. -/
theorem norm_le_sqrt_mul_blockInfNorm {H : Type*} [NormedAddCommGroup H] {N : ℕ}
    (x : BlockHilbert H N) :
    ‖x‖ ≤ Real.sqrt N * blockInfNorm x := by
  have hrhs : 0 ≤ Real.sqrt N * blockInfNorm x :=
    mul_nonneg (Real.sqrt_nonneg N) (blockInfNorm_nonneg x)
  rw [← sq_le_sq₀ (norm_nonneg x) hrhs, blockHilbert_norm_sq_eq]
  calc
    ∑ n : Fin N, ‖x n‖ ^ 2
        ≤ ∑ _n : Fin N, blockInfNorm x ^ 2 := by
          refine Finset.sum_le_sum fun n _ ↦ ?_
          exact (sq_le_sq₀ (norm_nonneg (x n)) (blockInfNorm_nonneg x)).mpr
            (norm_apply_le_blockInfNorm x n)
    _ = (N : ℝ) * blockInfNorm x ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = (Real.sqrt N) ^ 2 * blockInfNorm x ^ 2 := by
          rw [Real.sq_sqrt (Nat.cast_nonneg N)]
    _ = (Real.sqrt N * blockInfNorm x) ^ 2 := by ring

end BlockHilbertAndNorm

/-! ### 2. Primal and Dual Krylov Subspaces -/

section KrylovSubspaces

/-- Order-`m` primal Krylov subspace $\mathbfcal{K}_m =
\mathrm{span}_{\mathbb{R}}\{v, \mathbfcal{M} v, \dots, \mathbfcal{M}^{m-1} v\}$ on
`BlockHilbert H N`. -/
@[expose]
def primalKrylov {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {N : ℕ}
    (M : BlockHilbert H N →L[ℝ] BlockHilbert H N) (v : BlockHilbert H N) (m : ℕ) :
    Submodule ℝ (BlockHilbert H N) :=
  Module.End.krylovSubspace M.toLinearMap v m

/-- Definitional expansion of `primalKrylov`. -/
theorem primalKrylov_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {N : ℕ}
    (M : BlockHilbert H N →L[ℝ] BlockHilbert H N) (v : BlockHilbert H N) (m : ℕ) :
    primalKrylov M v m = Module.End.krylovSubspace M.toLinearMap v m :=
  rfl

/-- The order-`0` primal Krylov subspace is `⊥`. -/
@[simp, grind =]
theorem primalKrylov_zero {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {N : ℕ}
    (M : BlockHilbert H N →L[ℝ] BlockHilbert H N) (v : BlockHilbert H N) :
    primalKrylov M v 0 = ⊥ := by
  rw [primalKrylov_def, Module.End.krylovSubspace_zero]

/-- The order-`1` primal Krylov subspace is the cyclic submodule `ℝ ∙ v`. -/
@[simp, grind =]
theorem primalKrylov_one {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {N : ℕ}
    (M : BlockHilbert H N →L[ℝ] BlockHilbert H N) (v : BlockHilbert H N) :
    primalKrylov M v 1 = ℝ ∙ v := by
  rw [primalKrylov_def, Module.End.krylovSubspace_one]

/-- The primal Krylov subspace generated by `0` is `⊥`. -/
@[simp, grind =]
theorem primalKrylov_zero_right {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {N : ℕ}
    (M : BlockHilbert H N →L[ℝ] BlockHilbert H N) (m : ℕ) :
    primalKrylov M 0 m = ⊥ := by
  rw [primalKrylov_def, Module.End.krylovSubspace_zero_right]

/-- Monotonicity of `primalKrylov` in the subspace order `m`. -/
theorem primalKrylov_mono {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {N : ℕ}
    (M : BlockHilbert H N →L[ℝ] BlockHilbert H N) (v : BlockHilbert H N) {k m : ℕ}
    (hkm : k ≤ m) :
    primalKrylov M v k ≤ primalKrylov M v m := by
  rw [primalKrylov_def, primalKrylov_def]
  exact Module.End.krylovSubspace_mono M.toLinearMap v hkm

/-- Polynomial characterization of membership in `primalKrylov M v m`. -/
theorem mem_primalKrylov_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {N : ℕ}
    (M : BlockHilbert H N →L[ℝ] BlockHilbert H N) (v x : BlockHilbert H N) (m : ℕ) :
    x ∈ primalKrylov M v m ↔
      ∃ p ∈ Polynomial.degreeLT ℝ m, Polynomial.aeval M.toLinearMap p v = x := by
  rw [primalKrylov_def, Module.End.mem_krylovSubspace_iff_exists_degreeLT]

/-- Order-`m` dual Krylov subspace $\mathbfcal{L}_m =
\mathrm{span}_{\mathbb{R}}\{w, \mathbfcal{M}^* w, \dots, (\mathbfcal{M}^*)^{m-1} w\}$ generated by
the Hilbert-space adjoint `ContinuousLinearMap.adjoint M` on `BlockHilbert H N`. -/
@[expose]
noncomputable def dualKrylov {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {N : ℕ} (M : BlockHilbert H N →L[ℝ] BlockHilbert H N)
    (w : BlockHilbert H N) (m : ℕ) :
    Submodule ℝ (BlockHilbert H N) :=
  NumericalAnalysis.bicgstabDualKrylovSubspace M w m

/-- Definitional expansion of `dualKrylov`. -/
theorem dualKrylov_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {N : ℕ} (M : BlockHilbert H N →L[ℝ] BlockHilbert H N)
    (w : BlockHilbert H N) (m : ℕ) :
    dualKrylov M w m = NumericalAnalysis.bicgstabDualKrylovSubspace M w m :=
  rfl

/-- The order-`0` dual Krylov subspace is `⊥`. -/
@[simp, grind =]
theorem dualKrylov_zero {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {N : ℕ} (M : BlockHilbert H N →L[ℝ] BlockHilbert H N)
    (w : BlockHilbert H N) :
    dualKrylov M w 0 = ⊥ := by
  rw [dualKrylov_def, NumericalAnalysis.bicgstabDualKrylovSubspace_zero]

/-- The order-`1` dual Krylov subspace is the cyclic submodule `ℝ ∙ w`. -/
@[simp, grind =]
theorem dualKrylov_one {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {N : ℕ} (M : BlockHilbert H N →L[ℝ] BlockHilbert H N)
    (w : BlockHilbert H N) :
    dualKrylov M w 1 = ℝ ∙ w := by
  rw [dualKrylov_def, NumericalAnalysis.bicgstabDualKrylovSubspace_one]

/-- The dual Krylov subspace generated by `0` is `⊥`. -/
@[simp, grind =]
theorem dualKrylov_zero_right {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {N : ℕ} (M : BlockHilbert H N →L[ℝ] BlockHilbert H N) (m : ℕ) :
    dualKrylov M 0 m = ⊥ := by
  rw [dualKrylov_def, NumericalAnalysis.bicgstabDualKrylovSubspace_def,
    Module.End.krylovSubspace_zero_right]

/-- Monotonicity of `dualKrylov` in the subspace order `m`. -/
theorem dualKrylov_mono {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {N : ℕ} (M : BlockHilbert H N →L[ℝ] BlockHilbert H N)
    (w : BlockHilbert H N) {k m : ℕ} (hkm : k ≤ m) :
    dualKrylov M w k ≤ dualKrylov M w m := by
  rw [dualKrylov_def, dualKrylov_def, NumericalAnalysis.bicgstabDualKrylovSubspace_def,
    NumericalAnalysis.bicgstabDualKrylovSubspace_def]
  exact Module.End.krylovSubspace_mono (ContinuousLinearMap.adjoint M).toLinearMap w hkm

private lemma clm_toLinearMap_pow_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (T : V →L[ℝ] V) (j : ℕ) (v : V) :
    (T.toLinearMap ^ j) v = (T ^ j) v := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [pow_succ', pow_succ']
    change T ((T.toLinearMap ^ j) v) = T ((T ^ j) v)
    rw [ih]

private lemma inner_adjoint_pow_eq {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] (T : V →L[ℝ] V) (j : ℕ) (w v : V) :
    ⟪((ContinuousLinearMap.adjoint T) ^ j) w, v⟫_ℝ = ⟪w, (T ^ j) v⟫_ℝ := by
  induction j generalizing v with
  | zero => rfl
  | succ j ih =>
    rw [pow_succ', pow_succ]
    change ⟪(ContinuousLinearMap.adjoint T) ((ContinuousLinearMap.adjoint T ^ j) w), v⟫_ℝ =
      ⟪w, (T ^ j) (T v)⟫_ℝ
    rw [ContinuousLinearMap.adjoint_inner_left, ih (T v)]

/-- Orthogonality characterization for `dualKrylov`: `v` is orthogonal to `dualKrylov M w m`
if and only if `⟪w, (M ^ j) v⟫_ℝ = 0` for every `j < m`. -/
theorem mem_orthogonal_dualKrylov_iff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {N : ℕ}
    (M : BlockHilbert H N →L[ℝ] BlockHilbert H N) (w v : BlockHilbert H N) (m : ℕ) :
    v ∈ (dualKrylov M w m)ᗮ ↔ ∀ j < m, ⟪w, (M ^ j) v⟫_ℝ = 0 := by
  rw [dualKrylov_def, NumericalAnalysis.bicgstabDualKrylovSubspace_def,
    Module.End.krylovSubspace_def, Submodule.mem_orthogonal]
  constructor
  · intro hv j hj
    have hmem : ((ContinuousLinearMap.adjoint M).toLinearMap ^ j) w ∈
        Submodule.span ℝ ((fun k : ℕ ↦
          ((ContinuousLinearMap.adjoint M).toLinearMap ^ k) w) '' Set.Iio m) :=
      Submodule.subset_span ⟨j, hj, rfl⟩
    have h0 := hv _ hmem
    rw [clm_toLinearMap_pow_apply, inner_adjoint_pow_eq] at h0
    exact h0
  · intro hj u hu
    have hspan : Submodule.span ℝ ((fun k : ℕ ↦
        ((ContinuousLinearMap.adjoint M).toLinearMap ^ k) w) '' Set.Iio m) ≤
        (ℝ ∙ v)ᗮ := by
      rw [Submodule.span_le]
      rintro _ ⟨k, hk, rfl⟩
      dsimp only
      rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_left,
        clm_toLinearMap_pow_apply, inner_adjoint_pow_eq]
      exact hj k hk
    exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp (hspan hu)

end KrylovSubspaces

/-! ### 3. Block Lower-Triangular Inverse and Bottom-Left Exponent Counterexample -/

section BlockInverses

/-- Exact block lower-triangular inverse of `blockLowerBidiagOp N F` on `BlockHilbert H N`,
whose `(i, j)` block for `j ≤ i` is `F ^ (i - j)`. -/
@[expose]
def blockLowerTriInvOp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (N : ℕ) (F : H →L[ℝ] H) : BlockHilbert H N →L[ℝ] BlockHilbert H N :=
  NumericalAnalysis.MultipleShooting.blockLowerTriPowersOp N F

/-- Definitional expansion of `blockLowerTriInvOp`. -/
theorem blockLowerTriInvOp_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (N : ℕ) (F : H →L[ℝ] H) :
    blockLowerTriInvOp N F = NumericalAnalysis.MultipleShooting.blockLowerTriPowersOp N F :=
  rfl

/-- Coordinatewise evaluation of `blockLowerTriInvOp`. -/
@[simp, grind =]
theorem blockLowerTriInvOp_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (N : ℕ) (F : H →L[ℝ] H) (y : BlockHilbert H N) (i : Fin N) :
    blockLowerTriInvOp N F y i =
      ∑ j ∈ Finset.univ.filter (· ≤ i), (F ^ ((i : ℕ) - (j : ℕ))) (y j) :=
  (NumericalAnalysis.MultipleShooting.blockLowerTriPowersOp_apply N F y i).trans
    (NumericalAnalysis.MultipleShooting.blockLowerTriPowers_apply N F (WithLp.ofLp y) i)

/-- Exact right-inverse identity `blockLowerBidiagOp N F ∘L blockLowerTriInvOp N F = id`
without requiring invertibility of `F`. -/
@[simp, grind =]
theorem blockLowerTriInvOp_comp_right {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (N : ℕ) (F : H →L[ℝ] H) :
    NumericalAnalysis.MultipleShooting.blockLowerBidiagOp N F ∘L blockLowerTriInvOp N F =
      ContinuousLinearMap.id ℝ (BlockHilbert H N) :=
  NumericalAnalysis.MultipleShooting.blockLowerBidiagOp_comp_blockLowerTriPowersOp N F

/-- Exact left-inverse identity `blockLowerTriInvOp N F ∘L blockLowerBidiagOp N F = id`
without requiring invertibility of `F`. -/
@[simp, grind =]
theorem blockLowerTriInvOp_comp_left {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (N : ℕ) (F : H →L[ℝ] H) :
    blockLowerTriInvOp N F ∘L NumericalAnalysis.MultipleShooting.blockLowerBidiagOp N F =
      ContinuousLinearMap.id ℝ (BlockHilbert H N) :=
  NumericalAnalysis.MultipleShooting.blockLowerTriPowersOp_comp_blockLowerBidiagOp N F

private lemma sum_filter_le_single_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {N : ℕ} (hN : 0 < N) (T : Fin N → H →L[ℝ] H) (v : H)
    (i : Fin N) :
    (∑ j ∈ Finset.univ.filter (· ≤ i),
        T j ((WithLp.toLp 2 (Pi.single (M := fun _ : Fin N ↦ H) ⟨0, hN⟩ v)) j)) =
      T ⟨0, hN⟩ v := by
  have hmem : (⟨0, hN⟩ : Fin N) ∈ Finset.univ.filter (· ≤ i) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, Nat.zero_le]
  rw [Finset.sum_eq_single ⟨0, hN⟩]
  · simp
  · intro j _ hj
    have hsingle : (WithLp.toLp 2 (Pi.single (M := fun _ : Fin N ↦ H) ⟨0, hN⟩ v)) j = 0 :=
      Pi.single_eq_of_ne (M := fun _ : Fin N ↦ H) hj v
    rw [hsingle, map_zero]
  · intro hnot
    exact False.elim (hnot hmem)

/-- Bottom-left `(N - 1, 0)` block entry of `blockLowerTriInvOp N F`: applying
`blockLowerTriInvOp N F` to the impulse supported at block `0` yields `(F ^ (N - 1)) v` at block
`N - 1`. -/
theorem blockLowerTriInvOp_bottomLeft {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {N : ℕ} (hN : 0 < N) (F : H →L[ℝ] H) (v : H) :
    (blockLowerTriInvOp N F (WithLp.toLp 2 (Pi.single ⟨0, hN⟩ v)))
        ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ =
      (F ^ (N - 1)) v := by
  rw [blockLowerTriInvOp_apply]
  have hsum := sum_filter_le_single_zero hN
    (fun j : Fin N ↦ F ^ ((N - 1) - (j : ℕ))) v ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩
  simpa using hsum

/-- Block lower-triangular operator matching `blockLowerTriInvOp N F` in every block `(i, j)`
with `j ≤ i` except the bottom-left `(N - 1, 0)` entry, where it places `F ^ N` instead of
`F ^ (N - 1)`. -/
@[expose]
def literalPrintedBlockInv {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (N : ℕ) (F : H →L[ℝ] H) : BlockHilbert H N →L[ℝ] BlockHilbert H N :=
  let L : (Fin N → H) →L[ℝ] (Fin N → H) :=
    { toLinearMap :=
        { toFun := fun y i ↦
            ∑ j ∈ Finset.univ.filter (· ≤ i),
              (F ^ (if (i : ℕ) = N - 1 ∧ (j : ℕ) = 0 then N else (i : ℕ) - (j : ℕ))) (y j)
          map_add' := fun x y ↦ by
            ext i
            simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
          map_smul' := fun c x ↦ by
            ext i
            simp only [Pi.smul_apply, RingHom.id_apply, map_smul, Finset.smul_sum] }
      cont := by
        refine continuous_pi fun i ↦ ?_
        change Continuous fun y : Fin N → H ↦
          ∑ j ∈ Finset.univ.filter (· ≤ i),
            (F ^ (if (i : ℕ) = N - 1 ∧ (j : ℕ) = 0 then N else (i : ℕ) - (j : ℕ))) (y j)
        have hcont : ∀ s : Finset (Fin N), Continuous fun y : Fin N → H ↦
            ∑ j ∈ s,
              (F ^ (if (i : ℕ) = N - 1 ∧ (j : ℕ) = 0 then N else (i : ℕ) - (j : ℕ)))
                (y j) := by
          intro s
          classical
          refine Finset.induction_on s ?_ ?_
          · simpa using continuous_const
          · intro j s hj ih
            simp only [Finset.sum_insert hj]
            exact ((F ^ _).continuous.comp (continuous_apply j)).add ih
        exact hcont _ }
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin N ↦ H)).symm.toContinuousLinearMap.comp
    (L.comp (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin N ↦ H)).toContinuousLinearMap)

/-- Definitional expansion of `literalPrintedBlockInv`. -/
theorem literalPrintedBlockInv_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (N : ℕ) (F : H →L[ℝ] H) (y : BlockHilbert H N) :
    literalPrintedBlockInv N F y = WithLp.toLp 2 fun i : Fin N ↦
      ∑ j ∈ Finset.univ.filter (· ≤ i),
        (F ^ (if (i : ℕ) = N - 1 ∧ (j : ℕ) = 0 then N else (i : ℕ) - (j : ℕ))) (y j) :=
  rfl

/-- Coordinatewise evaluation of `literalPrintedBlockInv`. -/
@[simp, grind =]
theorem literalPrintedBlockInv_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (N : ℕ) (F : H →L[ℝ] H) (y : BlockHilbert H N) (i : Fin N) :
    literalPrintedBlockInv N F y i =
      ∑ j ∈ Finset.univ.filter (· ≤ i),
        (F ^ (if (i : ℕ) = N - 1 ∧ (j : ℕ) = 0 then N else (i : ℕ) - (j : ℕ))) (y j) :=
  rfl

/-- Bottom-left `(N - 1, 0)` block entry of `literalPrintedBlockInv N F`. -/
theorem literalPrintedBlockInv_bottomLeft {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {N : ℕ} (hN : 0 < N) (F : H →L[ℝ] H) (v : H) :
    (literalPrintedBlockInv N F (WithLp.toLp 2 (Pi.single ⟨0, hN⟩ v)))
        ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ =
      (F ^ N) v := by
  rw [literalPrintedBlockInv_apply]
  have hsum := sum_filter_le_single_zero hN
    (fun j : Fin N ↦ F ^ (if N - 1 = N - 1 ∧ (j : ℕ) = 0 then N else (N - 1) - (j : ℕ)))
    v ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩
  simpa using hsum

private lemma half_id_sq_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (w : H) :
    (((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ H) ^ 2) w = (1 / 4 : ℝ) • w := by
  rw [sq, mul_apply_eq_comp, smul_apply, ContinuousLinearMap.id_apply, smul_apply,
    ContinuousLinearMap.id_apply, smul_smul]
  norm_num

/-- Non-invertibility of `literalPrintedBlockInv 2 F` for `F = (1 / 2) • id` and any `v ≠ 0`
in an arbitrary real inner-product space. -/
theorem literalPrintedBlockInv_two_ne {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {v : H} (hv : v ≠ 0) :
    let F : H →L[ℝ] H := (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ H
    NumericalAnalysis.MultipleShooting.blockLowerBidiagOp 2 F
        (literalPrintedBlockInv 2 F (WithLp.toLp 2 (Pi.single 0 v))) ≠
      WithLp.toLp 2 (Pi.single 0 v) ∧
    literalPrintedBlockInv 2 F
        (NumericalAnalysis.MultipleShooting.blockLowerBidiagOp 2 F
          (WithLp.toLp 2 (Pi.single 0 v))) ≠
      WithLp.toLp 2 (Pi.single 0 v) := by
  intro F
  set x : BlockHilbert H 2 := WithLp.toLp 2 (Pi.single (M := fun _ : Fin 2 ↦ H) 0 v)
  have hx0 : x 0 = v := Pi.single_eq_same (M := fun _ : Fin 2 ↦ H) 0 v
  have hx1 : x 1 = 0 :=
    Pi.single_eq_of_ne (M := fun _ : Fin 2 ↦ H) (by decide : (1 : Fin 2) ≠ 0) v
  constructor
  · intro heq
    set y : BlockHilbert H 2 := literalPrintedBlockInv 2 F x
    have hy0 : y 0 = v := by
      have hfilter0 : Finset.univ.filter (· ≤ (0 : Fin 2)) = {0} := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Fin.ext_iff, Fin.le_def]
        omega
      rw [literalPrintedBlockInv_apply, hfilter0, Finset.sum_singleton]
      simp [hx0]
    have hy1 : y 1 = (1 / 4 : ℝ) • v := by
      have hbl := literalPrintedBlockInv_bottomLeft (by decide : 0 < 2) F v
      have hidx : (⟨2 - 1, Nat.sub_lt (by decide : 0 < 2) zero_lt_one⟩ : Fin 2) = 1 := rfl
      have hzero_idx : (⟨0, (by decide : 0 < 2)⟩ : Fin 2) = 0 := rfl
      rw [hidx, hzero_idx] at hbl
      change y 1 = (F ^ 2) v at hbl
      rw [hbl]
      exact half_id_sq_apply v
    have hcoord1 := congr_arg (fun z : BlockHilbert H 2 ↦ z 1) heq
    have hsucc : (0 : Fin 1).succ = (1 : Fin 2) := rfl
    have hcast : (0 : Fin 1).castSucc = (0 : Fin 2) := rfl
    rw [← hsucc, NumericalAnalysis.MultipleShooting.blockLowerBidiagOp_apply,
      NumericalAnalysis.MultipleShooting.blockLowerBidiag_succ, hsucc, hcast, hy1, hy0, hx1]
      at hcoord1
    have hval : F v = (1 / 2 : ℝ) • v := rfl
    rw [hval, ← sub_smul] at hcoord1
    norm_num at hcoord1
    exact hv hcoord1
  · intro heq
    set z : BlockHilbert H 2 := NumericalAnalysis.MultipleShooting.blockLowerBidiagOp 2 F x
    have hz0 : z 0 = v := by
      rw [NumericalAnalysis.MultipleShooting.blockLowerBidiagOp_apply,
        NumericalAnalysis.MultipleShooting.blockLowerBidiag_zero, hx0]
    have hz1 : z 1 = (-1 / 2 : ℝ) • v := by
      have hsucc : (0 : Fin 1).succ = (1 : Fin 2) := rfl
      have hcast : (0 : Fin 1).castSucc = (0 : Fin 2) := rfl
      rw [← hsucc, NumericalAnalysis.MultipleShooting.blockLowerBidiagOp_apply,
        NumericalAnalysis.MultipleShooting.blockLowerBidiag_succ, hsucc, hcast, hx1, hx0]
      have hval : F v = (1 / 2 : ℝ) • v := rfl
      rw [hval, zero_sub, ← neg_smul]
      norm_num
    have hcoord1 := congr_arg (fun w : BlockHilbert H 2 ↦ w 1) heq
    have hfilter1 : Finset.univ.filter (· ≤ (1 : Fin 2)) = Finset.univ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, Fin.le_def]
      omega
    rw [literalPrintedBlockInv_apply, hfilter1, Fin.sum_univ_two, hx1] at hcoord1
    simp only [Fin.val_zero, Nat.add_one_sub_one, and_self, ↓reduceIte, Fin.val_one,
      one_ne_zero, and_false, Nat.sub_self, pow_zero, one_apply_eq_self] at hcoord1
    dsimp only [F] at hcoord1
    rw [hz0, hz1, half_id_sq_apply, ← add_smul] at hcoord1
    norm_num at hcoord1
    exact hv hcoord1

/-- Counterexample on an infinite-dimensional real Hilbert space (`lp (fun _ : ℕ ↦ ℝ) 2`)
showing that placing exponent `N` instead of `N - 1` in the bottom-left `(N - 1, 0)` block of
`literalPrintedBlockInv N F` fails to invert `blockLowerBidiagOp N F` on either side for `N = 2`
and `F = (1 / 2) • id`. -/
theorem exists_literalPrintedBlockInv_not_inv :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
      (v : H),
      v ≠ 0 ∧
      let F : H →L[ℝ] H := (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ H
      NumericalAnalysis.MultipleShooting.blockLowerBidiagOp 2 F
          (literalPrintedBlockInv 2 F (WithLp.toLp 2 (Pi.single 0 v))) ≠
        WithLp.toLp 2 (Pi.single 0 v) ∧
      literalPrintedBlockInv 2 F
          (NumericalAnalysis.MultipleShooting.blockLowerBidiagOp 2 F
            (WithLp.toLp 2 (Pi.single 0 v))) ≠
        WithLp.toLp 2 (Pi.single 0 v) := by
  have hv : (lp.single 2 0 (1 : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2) ≠ 0 := by
    intro h0
    have hcoord := congr_arg (fun f : lp (fun _ : ℕ ↦ ℝ) 2 ↦ f 0) h0
    simp at hcoord
  exact ⟨lp (fun _ : ℕ ↦ ℝ) 2, inferInstance, inferInstance, inferInstance,
    lp.single 2 0 (1 : ℝ), hv, literalPrintedBlockInv_two_ne hv⟩

end BlockInverses

/-! ### 4. Matrix-Free Sequential Forward Substitution -/

section ForwardSubstitution

/-- Matrix-free sequential forward substitution solving `(I - S G) z = y` on `Fin N → H` via
`z 0 = y 0` and `z (i + 1) = y (i + 1) + G (z i)`. -/
@[expose]
def forwardSubSolve {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (G : H →L[ℝ] H) {N : ℕ} (y : Fin N → H) : Fin N → H :=
  NumericalAnalysis.MultipleShooting.forwardSub G y

/-- Definitional expansion of `forwardSubSolve`. -/
theorem forwardSubSolve_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (G : H →L[ℝ] H) {N : ℕ} (y : Fin N → H) :
    forwardSubSolve G y = NumericalAnalysis.MultipleShooting.forwardSub G y :=
  rfl

/-- Initial coordinate evaluation of `forwardSubSolve` at `0 : Fin N`. -/
@[simp, grind =]
theorem forwardSubSolve_zero {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (G : H →L[ℝ] H) {N : ℕ} [NeZero N] (y : Fin N → H) :
    forwardSubSolve G y 0 = y 0 :=
  NumericalAnalysis.MultipleShooting.forwardSub_zero G y

/-- Successor coordinate evaluation of `forwardSubSolve` on `Fin (n + 1)`. -/
@[simp, grind =]
theorem forwardSubSolve_succ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (G : H →L[ℝ] H) {n : ℕ} (y : Fin (n + 1) → H) (i : Fin n) :
    forwardSubSolve G y i.succ = y i.succ + G (forwardSubSolve G y i.castSucc) :=
  NumericalAnalysis.MultipleShooting.forwardSub_succ G y i

/-- Index-constructor successor evaluation of `forwardSubSolve`. -/
@[simp, grind =]
theorem forwardSubSolve_mk_succ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (G : H →L[ℝ] H) {N : ℕ} (y : Fin N → H) (k : ℕ) (hk : k + 1 < N) :
    forwardSubSolve G y ⟨k + 1, hk⟩ =
      y ⟨k + 1, hk⟩ + G (forwardSubSolve G y ⟨k, Nat.lt_of_succ_lt hk⟩) :=
  NumericalAnalysis.MultipleShooting.forwardSub_mk_succ G y k hk

/-- Equivalence between matrix-free sequential forward substitution `forwardSubSolve` and
coordinatewise application of `blockLowerTriInvOp`. -/
theorem forwardSubSolve_eq_blockLowerTriInvOp {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {N : ℕ} (G : H →L[ℝ] H) (y : BlockHilbert H N) (n : Fin N) :
    forwardSubSolve G (WithLp.ofLp y) n = blockLowerTriInvOp N G y n := by
  rw [forwardSubSolve_def, NumericalAnalysis.MultipleShooting.forwardSub_eq_blockLowerTriPowers,
    blockLowerTriInvOp_def, ← NumericalAnalysis.MultipleShooting.blockLowerTriPowersOp_apply]

/-- Applying `blockLowerBidiagOp N G` to the sequential forward-substitution vector recovers `y`. -/
theorem blockLowerBidiagOp_forwardSubSolve {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {N : ℕ} (G : H →L[ℝ] H) (y : BlockHilbert H N) :
    NumericalAnalysis.MultipleShooting.blockLowerBidiagOp N G
        (WithLp.toLp 2 (forwardSubSolve G (WithLp.ofLp y))) = y := by
  have hvec : WithLp.toLp 2 (forwardSubSolve G (WithLp.ofLp y)) = blockLowerTriInvOp N G y := by
    ext n
    exact forwardSubSolve_eq_blockLowerTriInvOp G y n
  rw [hvec]
  exact DFunLike.congr_fun (blockLowerTriInvOp_comp_right N G) y

end ForwardSubstitution

/-! ### 5. Left-Preconditioned System, Nilpotency, Krylov Stabilization, and Norm Bounds -/

section PreconditionedSystem

/-- Left-preconditioned Parareal block operator $\mathbfcal{G}^{-1} \mathbfcal{F}$ on
`BlockHilbert H N`. -/
@[expose]
def precondOp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (N : ℕ) (F G : H →L[ℝ] H) : BlockHilbert H N →L[ℝ] BlockHilbert H N :=
  blockLowerTriInvOp N G ∘L NumericalAnalysis.MultipleShooting.blockLowerBidiagOp N F

/-- Definitional expansion of `precondOp`. -/
theorem precondOp_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (N : ℕ) (F G : H →L[ℝ] H) :
    precondOp N F G =
      blockLowerTriInvOp N G ∘L NumericalAnalysis.MultipleShooting.blockLowerBidiagOp N F :=
  rfl

/-- Application lemma for `precondOp`. -/
@[simp, grind =]
theorem precondOp_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (N : ℕ) (F G : H →L[ℝ] H) (x : BlockHilbert H N) :
    precondOp N F G x =
      blockLowerTriInvOp N G (NumericalAnalysis.MultipleShooting.blockLowerBidiagOp N F x) :=
  rfl

/-- Exact preconditioning when `G = F`: `precondOp N F F` is the identity operator. -/
@[simp, grind =]
theorem precondOp_self {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (N : ℕ) (F : H →L[ℝ] H) :
    precondOp N F F = ContinuousLinearMap.id ℝ (BlockHilbert H N) :=
  blockLowerTriInvOp_comp_left N F

/-- Left-preconditioned right-hand side $\mathbfcal{G}^{-1} \mathbfcal{B}$ on
`BlockHilbert H N`. -/
@[expose]
def precondRHS {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (N : ℕ) (G : H →L[ℝ] H) (b : BlockHilbert H N) : BlockHilbert H N :=
  blockLowerTriInvOp N G b

/-- Definitional expansion of `precondRHS`. -/
theorem precondRHS_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (N : ℕ) (G : H →L[ℝ] H) (b : BlockHilbert H N) :
    precondRHS N G b = blockLowerTriInvOp N G b :=
  rfl

/-- Coordinatewise evaluation of `precondRHS`. -/
@[simp, grind =]
theorem precondRHS_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (N : ℕ) (G : H →L[ℝ] H) (b : BlockHilbert H N) (i : Fin N) :
    precondRHS N G b i =
      ∑ j ∈ Finset.univ.filter (· ≤ i), (G ^ ((i : ℕ) - (j : ℕ))) (b j) :=
  blockLowerTriInvOp_apply N G b i

/-- Exact equivalence between the left-preconditioned linear system
`precondOp N F G x = precondRHS N G b` and the unpreconditioned shooting system
`blockLowerBidiagOp N F x = b`. -/
theorem precondSystem_eq_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (N : ℕ) (F G : H →L[ℝ] H) (x b : BlockHilbert H N) :
    precondOp N F G x = precondRHS N G b ↔
      NumericalAnalysis.MultipleShooting.blockLowerBidiagOp N F x = b := by
  rw [precondOp_def, precondRHS_def, blockLowerTriInvOp_def]
  exact NumericalAnalysis.MultipleShooting.precond_blockLowerBidiag_eq_iff N F G x b

private lemma precondOp_sub_id_eq_precondDefectOp {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (N : ℕ) (F G : H →L[ℝ] H) :
    precondOp N F G - ContinuousLinearMap.id ℝ (BlockHilbert H N) =
      NumericalAnalysis.MultipleShooting.precondDefectOp N F G := by
  rw [precondOp_def, blockLowerTriInvOp_def,
    ← NumericalAnalysis.MultipleShooting.precondDefectOp_def]

/-- Explicit strictly lower-triangular formula for `(precondOp N F G - id) x`. -/
theorem precondOp_sub_id_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (N : ℕ) (F G : H →L[ℝ] H) (x : BlockHilbert H N) (i : Fin N) :
    (precondOp N F G - ContinuousLinearMap.id ℝ (BlockHilbert H N)) x i =
      ∑ j ∈ Finset.univ.filter (· < i),
        (G ^ ((i : ℕ) - 1 - (j : ℕ))) ((G - F) (x j)) := by
  rw [precondOp_sub_id_eq_precondDefectOp]
  exact NumericalAnalysis.MultipleShooting.precondDefectOp_apply N F G x i

/-- Index-`N` nilpotency of `precondOp N F G - id`:
`(precondOp N F G - ContinuousLinearMap.id ℝ (BlockHilbert H N)) ^ N = 0`. -/
@[simp, grind =]
theorem precondOp_sub_id_pow_eq_zero {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (N : ℕ) (F G : H →L[ℝ] H) :
    (precondOp N F G - ContinuousLinearMap.id ℝ (BlockHilbert H N)) ^ N = 0 := by
  rw [precondOp_sub_id_eq_precondDefectOp]
  exact NumericalAnalysis.MultipleShooting.precondDefectOp_pow_eq_zero N F G

/-- Dimension-independent primal Krylov subspace stabilization: for all `m ≥ N`,
`primalKrylov (precondOp N F G) v m = primalKrylov (precondOp N F G) v N`. -/
theorem primalKrylov_stabilizes {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (N : ℕ) (F G : H →L[ℝ] H) (v : BlockHilbert H N) {m : ℕ} (hm : N ≤ m) :
    primalKrylov (precondOp N F G) v m = primalKrylov (precondOp N F G) v N := by
  rw [primalKrylov_def, primalKrylov_def, precondOp_def, blockLowerTriInvOp_def]
  exact NumericalAnalysis.MultipleShooting.krylovSubspace_precond_stabilizes N F G v hm

private lemma adjoint_sub_id_pow {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] (T : V →L[ℝ] V) (k : ℕ) :
    (ContinuousLinearMap.adjoint T - ContinuousLinearMap.id ℝ V) ^ k =
      ContinuousLinearMap.adjoint ((T - ContinuousLinearMap.id ℝ V) ^ k) := by
  have hbase : ContinuousLinearMap.adjoint T - ContinuousLinearMap.id ℝ V =
      ContinuousLinearMap.adjoint (T - ContinuousLinearMap.id ℝ V) := by
    rw [map_sub, ContinuousLinearMap.adjoint_id]
  rw [hbase]
  induction k with
  | zero =>
    rw [pow_zero, pow_zero, ContinuousLinearMap.one_def, ContinuousLinearMap.adjoint_id]
  | succ k ih =>
    rw [pow_succ, pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def,
      ContinuousLinearMap.adjoint_comp, ih]

/-- Dimension-independent dual Krylov subspace stabilization on real Hilbert spaces: for all
`m ≥ N`, `dualKrylov (precondOp N F G) w m = dualKrylov (precondOp N F G) w N`. -/
theorem dualKrylov_stabilizes {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (N : ℕ) (F G : H →L[ℝ] H) (w : BlockHilbert H N) {m : ℕ}
    (hm : N ≤ m) :
    dualKrylov (precondOp N F G) w m = dualKrylov (precondOp N F G) w N := by
  rw [dualKrylov_def, dualKrylov_def, NumericalAnalysis.bicgstabDualKrylovSubspace_def,
    NumericalAnalysis.bicgstabDualKrylovSubspace_def]
  refine NumericalAnalysis.krylovSubspace_eq_of_sub_id_pow_eq_zero
    (ContinuousLinearMap.adjoint (precondOp N F G)) ?_ w hm
  rw [adjoint_sub_id_pow, precondOp_sub_id_pow_eq_zero, map_zero]

/-- Operator norm bound on `precondOp N F G - ContinuousLinearMap.id ℝ (BlockHilbert H N)`:
when `‖G‖ ≤ 1` and `‖G - F‖ ≤ η` (`0 ≤ η`),
`‖precondOp N F G - ContinuousLinearMap.id ℝ (BlockHilbert H N)‖ ≤
  Real.sqrt ((N * (N - 1) : ℕ) / 2) * η`. -/
theorem norm_precondOp_sub_id_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (N : ℕ) (F G : H →L[ℝ] H) {η : ℝ}
    (hG : ‖G‖ ≤ 1) (hGF : ‖G - F‖ ≤ η) (hη : 0 ≤ η) :
    ‖precondOp N F G - ContinuousLinearMap.id ℝ (BlockHilbert H N)‖ ≤
      Real.sqrt ((N * (N - 1) : ℕ) / 2) * η := by
  rw [precondOp_sub_id_eq_precondDefectOp]
  exact NumericalAnalysis.MultipleShooting.norm_precondDefectOp_le N F G hG hGF hη

/-- Linear-in-`N` operator norm bound on
`precondOp N F G - ContinuousLinearMap.id ℝ (BlockHilbert H N)`: when `‖G‖ ≤ 1` and
`‖G - F‖ ≤ η` (`0 ≤ η`),
`‖precondOp N F G - ContinuousLinearMap.id ℝ (BlockHilbert H N)‖ ≤ (N : ℝ) * η`. -/
theorem norm_precondOp_sub_id_le_mul {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (N : ℕ) (F G : H →L[ℝ] H) {η : ℝ}
    (hG : ‖G‖ ≤ 1) (hGF : ‖G - F‖ ≤ η) (hη : 0 ≤ η) :
    ‖precondOp N F G - ContinuousLinearMap.id ℝ (BlockHilbert H N)‖ ≤ (N : ℝ) * η := by
  rw [precondOp_sub_id_eq_precondDefectOp]
  exact NumericalAnalysis.MultipleShooting.norm_precondDefectOp_le_mul N F G hG hGF hη

/-- Finite-step exactness of unrestarted BiCGSTAB on the left-preconditioned Parareal system:
under early-termination-guarded non-breakdown for all `j < N`, the `N`-th iterate produces zero
preconditioned residual and solves the unpreconditioned shooting system
`blockLowerBidiagOp N F x = b`. -/
theorem precond_bicgstabIterate_exact {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (N : ℕ) (F G : H →L[ℝ] H) (b x0 : BlockHilbert H N)
    (hnb : ∀ j < N,
      ((NumericalAnalysis.bicgstabIterate (precondOp N F G) (precondRHS N G b) x0 j).r ≠ 0 →
        ⟪(NumericalAnalysis.bicgstabIterate (precondOp N F G) (precondRHS N G b) x0 j).r,
          precondRHS N G b - precondOp N F G x0⟫_ℝ ≠ 0 ∧
        ⟪precondOp N F G
            (NumericalAnalysis.bicgstabIterate (precondOp N F G) (precondRHS N G b) x0 j).p,
          precondRHS N G b - precondOp N F G x0⟫_ℝ ≠ 0) ∧
      (NumericalAnalysis.bicgstabHalfVec (precondOp N F G)
          (NumericalAnalysis.bicgstabIterate (precondOp N F G) (precondRHS N G b) x0 j) ≠ 0 →
        ⟪precondOp N F G (NumericalAnalysis.bicgstabHalfVec (precondOp N F G)
            (NumericalAnalysis.bicgstabIterate (precondOp N F G) (precondRHS N G b) x0 j)),
          NumericalAnalysis.bicgstabHalfVec (precondOp N F G)
            (NumericalAnalysis.bicgstabIterate (precondOp N F G)
              (precondRHS N G b) x0 j)⟫_ℝ ≠ 0)) :
    (NumericalAnalysis.bicgstabIterate (precondOp N F G) (precondRHS N G b) x0 N).r = 0 ∧
      NumericalAnalysis.MultipleShooting.blockLowerBidiagOp N F
        (NumericalAnalysis.bicgstabIterate (precondOp N F G) (precondRHS N G b) x0 N).x = b := by
  obtain ⟨hres, hsol⟩ := NumericalAnalysis.bicgstabIterate_r_eq_zero_of_nilpotent_sub_id
    (precondOp N F G) (precondRHS N G b) x0 (precondOp_sub_id_pow_eq_zero N F G) hnb
  exact ⟨hres, (precondSystem_eq_iff N F G _ b).mp hsol⟩

end PreconditionedSystem

end Papers.arxiv_2203_10148
