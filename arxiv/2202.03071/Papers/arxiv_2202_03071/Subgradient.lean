module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hieu Vu, Toan Tran, Man-Chung Yue, Viet Anh
   Nguyen, "Distributionally Robust Fair Principal Components via Geodesic Descents",
   arXiv:2202.03071 (v1), https://arxiv.org/abs/2202.03071. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.KyFan
public import PaperLib.Analysis.Matrix.RayleighBound
public import PaperLib.Analysis.Matrix.StiefelCanonicalGrad
public import Papers.arxiv_2202_03071.Defs

import Mathlib.Analysis.Matrix.Order
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Frobenius

/-!
# Riemannian Subgradient and Lipschitz Continuity on the Complement Stiefel Manifold

This module formalizes Sections 4.1, 4.2 (`lem:Riemannian_subgradient`), 4.4 (`lem:F_Lip`), and
Appendix A.3 (`lem:Lip_constants`) of Hieu Vu, Toan Tran, Man-Chung Yue, and Viet Anh Nguyen,
"Distributionally Robust Fair Principal Components via Geodesic Descents" (`arXiv:2202.03071v1`):

* Reparametrized branch objectives `complementSubObj` ($F_a(U)$) and overall objective
  `complementObj` ($F(U) = \max\{F_0(U), F_1(U)\}$) on the complement Stiefel manifold
  $\mathcal{M} = \{U \in \mathbb{R}^{d \times (d-k)} : U^\top U = I_{d-k}\}$, equivalence with the
  complementary projection formulation `complProj V` when $V V^\top + U U^\top = I_d$, and
  continuity `continuousOn_complementObj`.
* Active maximizing branch `activeBranch`, Euclidean subgradient `euclideanSubgrad`, and
  Riemannian subgradient `riemannianSubgrad` (`lem:Riemannian_subgradient`), together with
  tangent space membership `riemannianSubgrad_mem_stiefelTangentSubspace`, equality with the
  Stiefel orthogonal tangent projection `riemannianSubgrad_eq_stiefelTangentProj`, and the
  Stiefel curvature-subgradient inequality `inner_riemannianSubgrad_sub_le`.
* Matrix trace and square-root Lipschitz bounds `abs_inner_mul_transpose_sub_le` and
  `abs_sqrt_inner_mul_transpose_sub_le` on the Stiefel manifold (`lem:Lip_constants`).
* Explicit Lipschitz constant `complementLipConst` (`eq:Lip_constant`), positivity
  `complementLipConst_pos`, Lipschitz continuity `complementObj_lipschitzOnWith` (`lem:F_Lip`),
  and Riemannian and Euclidean subgradient Frobenius norm bounds `norm_riemannianSubgrad_le` and
  `norm_euclideanSubgrad_le`.

## Main declarations

* `Papers.arxiv_2202_03071.complementSubObj`, `Papers.arxiv_2202_03071.complementObj`,
  `Papers.arxiv_2202_03071.complementSubObj_eq_complProj`,
  `Papers.arxiv_2202_03071.complementObj_eq_complProj`,
  `Papers.arxiv_2202_03071.continuousOn_complementObj`.
* `Papers.arxiv_2202_03071.activeBranch`, `Papers.arxiv_2202_03071.euclideanSubgrad`,
  `Papers.arxiv_2202_03071.riemannianSubgrad`,
  `Papers.arxiv_2202_03071.riemannianSubgrad_mem_stiefelTangentSubspace`,
  `Papers.arxiv_2202_03071.riemannianSubgrad_eq_stiefelTangentProj`,
  `Papers.arxiv_2202_03071.inner_euclideanSubgrad_sub_le_of_posSemidef`,
  `Papers.arxiv_2202_03071.inner_riemannianSubgrad_sub_le`.
* `Papers.arxiv_2202_03071.abs_inner_mul_transpose_sub_le`,
  `Papers.arxiv_2202_03071.abs_sqrt_inner_mul_transpose_sub_le`.
* `Papers.arxiv_2202_03071.complementLipConst`,
  `Papers.arxiv_2202_03071.complementLipConst_pos`,
  `Papers.arxiv_2202_03071.complementObj_lipschitzOnWith`,
  `Papers.arxiv_2202_03071.norm_riemannianSubgrad_le`,
  `Papers.arxiv_2202_03071.norm_euclideanSubgrad_le`.

## Source correspondence

* `iclr2022_conference.tex` Section 4.1 (lines 281–292): `complementSubObj`, `complementObj`,
  `complProj_eq_mul_transpose_of_add_eq_one`, `complementSubObj_eq_complProj`,
  `complementObj_eq_complProj`, `continuousOn_complementObj`.
* `iclr2022_conference.tex` Section 4.2, Lemma 4.1 `lem:Riemannian_subgradient` (lines 298–305,
  proof lines 580–603): `activeBranch`, `euclideanSubgrad`, `riemannianSubgrad`,
  `riemannianSubgrad_mem_stiefelTangentSubspace`, `riemannianSubgrad_eq_stiefelTangentProj`,
  `inner_euclideanSubgrad_sub_le_of_posSemidef`, `inner_riemannianSubgrad_sub_le`.
* `iclr2022_conference.tex` Appendix A.3, Lemma 6.1 `lem:Lip_constants` (lines 606–635):
  `abs_inner_mul_transpose_sub_le`, `abs_sqrt_inner_mul_transpose_sub_le` (using $M \in
  \mathbb{R}^{d\times d}$ as in the proof and Lemma 4.2, rather than the $M \in
  \mathbb{R}^{(d-k)\times(d-k)}$ dimension typo on line 607).
* `iclr2022_conference.tex` Section 4.4, Lemma 4.2 `lem:F_Lip` and equation `eq:Lip_constant`
  (lines 345–353, proof lines 638–647): `complementLipConst`, `complementLipConst_pos`,
  `complementObj_lipschitzOnWith`, `norm_riemannianSubgrad_le`, `norm_euclideanSubgrad_le`.
-/

public section

noncomputable section

open Matrix
open scoped Matrix.Norms.Frobenius MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2202_03071

/-! ### 1. Private Frobenius and Spectral Helpers -/

section Helpers

private lemma real_frobenius_inner_eq_trace {m n : Type*} [Fintype m] [Fintype n]
    (A B : Matrix m n ℝ) : ⟪A, B⟫ = (Aᵀ * B).trace := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.frobenius_inner_eq_trace_conjTranspose_mul A B

private lemma frobenius_norm_sq_eq_trace {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) : ‖A‖ ^ 2 = (Aᵀ * A).trace := by
  rw [← real_inner_self_eq_norm_sq, real_frobenius_inner_eq_trace]

private lemma isHermitian_transpose_eq {d : ℕ} {C : Matrix (Fin d) (Fin d) ℝ}
    (hC : C.IsHermitian) : Cᵀ = C := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hC.eq

private lemma isHermitian_iff_transpose_eq {d : ℕ} (C : Matrix (Fin d) (Fin d) ℝ) :
    C.IsHermitian ↔ Cᵀ = C := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]

private lemma frobenius_norm_mul_le {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    (A : Matrix m n ℝ) (B : Matrix n p ℝ) : ‖A * B‖ ≤ ‖A‖ * ‖B‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp ?_
  rw [mul_pow, frobenius_norm_sq_eq_trace, frobenius_norm_sq_eq_trace, frobenius_norm_sq_eq_trace]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
  have hcol : ∀ k : p, ∑ i : m, (∑ j : n, A i j * B j k) ^ 2 ≤
      (∑ i : m, ∑ j : n, A i j ^ 2) * (∑ j : n, B j k ^ 2) := fun k ↦ by
    calc ∑ i : m, (∑ j : n, A i j * B j k) ^ 2
        ≤ ∑ i : m, (∑ j : n, A i j ^ 2) * (∑ j : n, B j k ^ 2) :=
          Finset.sum_le_sum fun i _ ↦
            Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ A i j) (fun j ↦ B j k)
      _ = (∑ i : m, ∑ j : n, A i j ^ 2) * (∑ j : n, B j k ^ 2) := (Finset.sum_mul _ _ _).symm
  have h1 : ∑ k : p, ∑ i : m, (∑ j : n, A i j * B j k) * ∑ j : n, A i j * B j k =
      ∑ k : p, ∑ i : m, (∑ j : n, A i j * B j k) ^ 2 :=
    Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ (sq _).symm
  have h2 : ∑ j : n, ∑ i : m, A i j * A i j = ∑ i : m, ∑ j : n, A i j ^ 2 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ (sq _).symm
  have h3 : ∑ k : p, ∑ j : n, B j k * B j k = ∑ k : p, ∑ j : n, B j k ^ 2 :=
    Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ (sq _).symm
  rw [h1, h2, h3, Finset.mul_sum]
  exact Finset.sum_le_sum fun k _ ↦ hcol k

private lemma frobenius_norm_sq_eq_sum_col_norm_sq {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) :
    ‖A‖ ^ 2 = ∑ j : n, ‖(WithLp.toLp 2 (A.col j) : EuclideanSpace ℝ m)‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_trace]
  have hcol : ∀ j : n,
      ‖(WithLp.toLp 2 (A.col j) : EuclideanSpace ℝ m)‖ ^ 2 = ∑ i : m, A i j ^ 2 := fun j ↦ by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Matrix.col_apply, Real.norm_eq_abs, sq_abs]
  simp only [hcol, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, sq]

private lemma norm_mul_le_of_eigenbasis {d r : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (b : OrthonormalBasis (Fin (Fintype.card (Fin d))) ℝ (EuclideanSpace ℝ (Fin d)))
    (ev : Fin (Fintype.card (Fin d)) → ℝ)
    (hev : ∀ k, S.toEuclideanLin (b k) = ev k • b k)
    {R : ℝ} (hR_nn : 0 ≤ R) (hR : ∀ k, |ev k| ≤ R)
    (A : Matrix (Fin d) (Fin r) ℝ) : ‖S * A‖ ≤ R * ‖A‖ := by
  have hvec : ∀ x : EuclideanSpace ℝ (Fin d), ‖S.toEuclideanLin x‖ ^ 2 ≤ R ^ 2 * ‖x‖ ^ 2 := by
    intro x
    have hparseval : ∑ k : Fin (Fintype.card (Fin d)), ‖b.repr x k‖ ^ 2 = ‖x‖ ^ 2 := by
      simpa only [b.repr_apply_apply] using b.sum_sq_norm_inner_right x
    have hnormS : ‖S.toEuclideanLin x‖ ^ 2 =
        ∑ k : Fin (Fintype.card (Fin d)), (ev k) ^ 2 * ‖b.repr x k‖ ^ 2 := by
      have h := LinearMap.sq_norm_apply_eq_sum_of_eigenbasis S.toEuclideanLin b hev x
      simpa only [RCLike.norm_ofReal, Real.norm_eq_abs, sq_abs] using h
    rw [hnormS, ← hparseval, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have hsq := pow_le_pow_left₀ (abs_nonneg _) (hR k) 2
    simpa only [sq_abs] using hsq
  have hsq : ‖S * A‖ ^ 2 ≤ (R * ‖A‖) ^ 2 := by
    rw [mul_pow, frobenius_norm_sq_eq_sum_col_norm_sq, frobenius_norm_sq_eq_sum_col_norm_sq,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hcol : (WithLp.toLp 2 ((S * A).col j) : EuclideanSpace ℝ (Fin d)) =
        S.toEuclideanLin (WithLp.toLp 2 (A.col j)) := by
      ext i
      simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.col_apply]
    rw [hcol]
    exact hvec (WithLp.toLp 2 (A.col j))
  exact le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg hR_nn (norm_nonneg A)) hsq

private lemma norm_isHermitian_mul_le {d r : ℕ} (hd : 0 < d) {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.IsHermitian) (A : Matrix (Fin d) (Fin r) ℝ) :
    ‖S * A‖ ≤
      max |hS.eigenvalues₀ ⟨0, by rw [Fintype.card_fin]; exact hd⟩|
        |hS.eigenvalues₀ ⟨Fintype.card (Fin d) - 1,
          Nat.sub_lt (by rw [Fintype.card_fin]; exact hd) Nat.one_pos⟩| * ‖A‖ := by
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  let idxMax : Fin (Fintype.card (Fin d)) := ⟨0, Fintype.card_pos⟩
  let idxMin : Fin (Fintype.card (Fin d)) :=
    ⟨Fintype.card (Fin d) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  have hT := isSymmetric_toEuclideanLin_iff.mpr hS
  refine norm_mul_le_of_eigenbasis (hT.eigenvectorBasis finrank_euclideanSpace) hS.eigenvalues₀
    (hT.apply_eigenvectorBasis finrank_euclideanSpace)
    (le_trans (abs_nonneg _) (le_max_left _ _)) (fun k ↦ ?_) A
  have hlo : hS.eigenvalues₀ idxMin ≤ hS.eigenvalues₀ k :=
    hS.eigenvalues₀_antitone (by rw [Fin.le_def]; dsimp [idxMin]; have := k.isLt; omega)
  have hhi : hS.eigenvalues₀ k ≤ hS.eigenvalues₀ idxMax := hS.eigenvalues₀_antitone (Fin.zero_le k)
  rw [abs_le]
  exact ⟨by linarith [neg_abs_le (hS.eigenvalues₀ idxMin),
    (le_max_right |hS.eigenvalues₀ idxMax| |hS.eigenvalues₀ idxMin|)],
    hhi.trans ((le_abs_self _).trans (le_max_left _ _))⟩

private lemma norm_complProj_mul_le {d r : ℕ} {U : Matrix (Fin d) (Fin r) ℝ}
    (hU : U ∈ Matrix.stiefelMatrixSet (Fin d) (Fin r)) (A : Matrix (Fin d) (Fin r) ℝ) :
    ‖((1 : Matrix (Fin d) (Fin d) ℝ) - U * Uᵀ) * A‖ ≤ ‖A‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  linarith [Matrix.norm_sq_eq_norm_complProj_mul_sq_add_norm_transpose_mul_sq hU A,
    sq_nonneg ‖Uᵀ * A‖]

private lemma sqrt_mul_transpose_self_eq {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosSemidef) : CFC.sqrt S * (CFC.sqrt S)ᵀ = S := by
  rw [isHermitian_transpose_eq (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)).isHermitian]
  exact CFC.sqrt_mul_sqrt_self S hS.nonneg

end Helpers

/-! ### 2. Reparametrized Objective on the Complement Stiefel Manifold (Section 4.1) -/

section ComplementObjective

/-- Branch objective $F_a(U)$ on the complement Stiefel manifold (`iclr2022_conference.tex`
line 287). -/
@[expose] def complementSubObj {d r : ℕ} (p : Fin 2 → ℝ)
    (M : Fin 2 → Matrix (Fin d) (Fin d) ℝ) (eps : Fin 2 → ℝ) (lam : ℝ) (a : Fin 2)
    (U : Matrix (Fin d) (Fin r) ℝ) : ℝ :=
  ((p a + lam) * eps a + (p (1 - a) - lam) * eps (1 - a)) +
    (2 * |p a + lam| * Real.sqrt (eps a)) * Real.sqrt ⟪U * Uᵀ, M a⟫ +
    (2 * |p (1 - a) - lam| * Real.sqrt (eps (1 - a))) * Real.sqrt ⟪U * Uᵀ, M (1 - a)⟫ +
    ⟪U * Uᵀ, (p a + lam) • M a + (p (1 - a) - lam) • M (1 - a)⟫

/-- Definitional expansion of `complementSubObj`. -/
theorem complementSubObj_def {d r : ℕ} (p : Fin 2 → ℝ) (M : Fin 2 → Matrix (Fin d) (Fin d) ℝ)
    (eps : Fin 2 → ℝ) (lam : ℝ) (a : Fin 2) (U : Matrix (Fin d) (Fin r) ℝ) :
    complementSubObj p M eps lam a U =
      ((p a + lam) * eps a + (p (1 - a) - lam) * eps (1 - a)) +
        (2 * |p a + lam| * Real.sqrt (eps a)) * Real.sqrt ⟪U * Uᵀ, M a⟫ +
        (2 * |p (1 - a) - lam| * Real.sqrt (eps (1 - a))) * Real.sqrt ⟪U * Uᵀ, M (1 - a)⟫ +
        ⟪U * Uᵀ, (p a + lam) • M a + (p (1 - a) - lam) • M (1 - a)⟫ := rfl

/-- Evaluation lemma for `complementSubObj`. -/
@[simp, grind =]
theorem complementSubObj_apply {d r : ℕ} (p : Fin 2 → ℝ) (M : Fin 2 → Matrix (Fin d) (Fin d) ℝ)
    (eps : Fin 2 → ℝ) (lam : ℝ) (a : Fin 2) (U : Matrix (Fin d) (Fin r) ℝ) :
    complementSubObj p M eps lam a U =
      ((p a + lam) * eps a + (p (1 - a) - lam) * eps (1 - a)) +
        (2 * |p a + lam| * Real.sqrt (eps a)) * Real.sqrt ⟪U * Uᵀ, M a⟫ +
        (2 * |p (1 - a) - lam| * Real.sqrt (eps (1 - a))) * Real.sqrt ⟪U * Uᵀ, M (1 - a)⟫ +
        ⟪U * Uᵀ, (p a + lam) • M a + (p (1 - a) - lam) • M (1 - a)⟫ := rfl

/-- Reparametrized objective $F(U) = \max\{F_0(U), F_1(U)\}$ on the complement Stiefel manifold
(`iclr2022_conference.tex` line 283). -/
@[expose] def complementObj {d r : ℕ} (p : Fin 2 → ℝ)
    (M : Fin 2 → Matrix (Fin d) (Fin d) ℝ) (eps : Fin 2 → ℝ) (lam : ℝ)
    (U : Matrix (Fin d) (Fin r) ℝ) : ℝ :=
  max (complementSubObj p M eps lam 0 U) (complementSubObj p M eps lam 1 U)

/-- Definitional expansion of `complementObj`. -/
theorem complementObj_def {d r : ℕ} (p : Fin 2 → ℝ) (M : Fin 2 → Matrix (Fin d) (Fin d) ℝ)
    (eps : Fin 2 → ℝ) (lam : ℝ) (U : Matrix (Fin d) (Fin r) ℝ) :
    complementObj p M eps lam U =
      max (complementSubObj p M eps lam 0 U) (complementSubObj p M eps lam 1 U) := rfl

/-- Evaluation lemma for `complementObj`. -/
@[simp, grind =]
theorem complementObj_apply {d r : ℕ} (p : Fin 2 → ℝ) (M : Fin 2 → Matrix (Fin d) (Fin d) ℝ)
    (eps : Fin 2 → ℝ) (lam : ℝ) (U : Matrix (Fin d) (Fin r) ℝ) :
    complementObj p M eps lam U =
      max (complementSubObj p M eps lam 0 U) (complementSubObj p M eps lam 1 U) := rfl

/-- If $V V^\top + U U^\top = I_d$, then the complementary projection `complProj V` equals
$U U^\top$ (`iclr2022_conference.tex` line 281). -/
theorem complProj_eq_mul_transpose_of_add_eq_one {d k r : ℕ}
    {V : Matrix (Fin d) (Fin k) ℝ} {U : Matrix (Fin d) (Fin r) ℝ}
    (h : V * Vᵀ + U * Uᵀ = (1 : Matrix (Fin d) (Fin d) ℝ)) :
    complProj V = U * Uᵀ := by
  rw [complProj_apply, ← h, add_sub_cancel_left]

/-- Equivalence of the branch objective $F_a(U)$ with the `complProj V` branch objective $J_a(V)$
whenever $V V^\top + U U^\top = I_d$ (`iclr2022_conference.tex` lines 283–288). -/
theorem complementSubObj_eq_complProj {d k r : ℕ} (p : Fin 2 → ℝ)
    (M : Fin 2 → Matrix (Fin d) (Fin d) ℝ) (eps : Fin 2 → ℝ) (lam : ℝ) (a : Fin 2)
    {V : Matrix (Fin d) (Fin k) ℝ} {U : Matrix (Fin d) (Fin r) ℝ}
    (h : V * Vᵀ + U * Uᵀ = (1 : Matrix (Fin d) (Fin d) ℝ)) :
    complementSubObj p M eps lam a U =
      ((p a + lam) * eps a + (p (1 - a) - lam) * eps (1 - a)) +
        (2 * |p a + lam| * Real.sqrt (eps a)) * Real.sqrt ⟪complProj V, M a⟫ +
        (2 * |p (1 - a) - lam| * Real.sqrt (eps (1 - a))) * Real.sqrt ⟪complProj V, M (1 - a)⟫ +
        ⟪complProj V, (p a + lam) • M a + (p (1 - a) - lam) • M (1 - a)⟫ := by
  rw [complProj_eq_mul_transpose_of_add_eq_one h, complementSubObj_apply]

/-- Equivalence of $F(U)$ with the complementary projection objective $J(V)$ whenever
$V V^\top + U U^\top = I_d$ (`iclr2022_conference.tex` line 283). -/
theorem complementObj_eq_complProj {d k r : ℕ} (p : Fin 2 → ℝ)
    (M : Fin 2 → Matrix (Fin d) (Fin d) ℝ) (eps : Fin 2 → ℝ) (lam : ℝ)
    {V : Matrix (Fin d) (Fin k) ℝ} {U : Matrix (Fin d) (Fin r) ℝ}
    (h : V * Vᵀ + U * Uᵀ = (1 : Matrix (Fin d) (Fin d) ℝ)) :
    complementObj p M eps lam U =
      max
        (((p 0 + lam) * eps 0 + (p (1 - 0) - lam) * eps (1 - 0)) +
          (2 * |p 0 + lam| * Real.sqrt (eps 0)) * Real.sqrt ⟪complProj V, M 0⟫ +
          (2 * |p (1 - 0) - lam| * Real.sqrt (eps (1 - 0))) * Real.sqrt ⟪complProj V, M (1 - 0)⟫ +
          ⟪complProj V, (p 0 + lam) • M 0 + (p (1 - 0) - lam) • M (1 - 0)⟫)
        (((p 1 + lam) * eps 1 + (p (1 - 1) - lam) * eps (1 - 1)) +
          (2 * |p 1 + lam| * Real.sqrt (eps 1)) * Real.sqrt ⟪complProj V, M 1⟫ +
          (2 * |p (1 - 1) - lam| * Real.sqrt (eps (1 - 1))) * Real.sqrt ⟪complProj V, M (1 - 1)⟫ +
          ⟪complProj V, (p 1 + lam) • M 1 + (p (1 - 1) - lam) • M (1 - 1)⟫) := by
  rw [complementObj_apply, complementSubObj_eq_complProj p M eps lam 0 h,
    complementSubObj_eq_complProj p M eps lam 1 h]

/-- Each branch objective $F_a$ is globally continuous on `Matrix (Fin d) (Fin r) ℝ`. -/
theorem continuous_complementSubObj (d r : ℕ) (p : Fin 2 → ℝ)
    (M : Fin 2 → Matrix (Fin d) (Fin d) ℝ) (eps : Fin 2 → ℝ) (lam : ℝ) (a : Fin 2) :
    Continuous (complementSubObj (r := r) p M eps lam a) := by
  have hgram : Continuous (fun U : Matrix (Fin d) (Fin r) ℝ ↦ U * Uᵀ) :=
    continuous_id.matrix_mul continuous_id.matrix_transpose
  have h1 : Continuous (fun U : Matrix (Fin d) (Fin r) ℝ ↦
      (2 * |p a + lam| * Real.sqrt (eps a)) * Real.sqrt ⟪U * Uᵀ, M a⟫) :=
    continuous_const.mul ((hgram.inner continuous_const).sqrt)
  have h2 : Continuous (fun U : Matrix (Fin d) (Fin r) ℝ ↦
      (2 * |p (1 - a) - lam| * Real.sqrt (eps (1 - a))) * Real.sqrt ⟪U * Uᵀ, M (1 - a)⟫) :=
    continuous_const.mul ((hgram.inner continuous_const).sqrt)
  have h3 : Continuous (fun U : Matrix (Fin d) (Fin r) ℝ ↦
      ⟪U * Uᵀ, (p a + lam) • M a + (p (1 - a) - lam) • M (1 - a)⟫) :=
    hgram.inner continuous_const
  exact ((continuous_const.add h1).add h2).add h3

/-- The reparametrized objective $F$ is globally continuous on `Matrix (Fin d) (Fin r) ℝ`. -/
theorem continuous_complementObj (d r : ℕ) (p : Fin 2 → ℝ)
    (M : Fin 2 → Matrix (Fin d) (Fin d) ℝ) (eps : Fin 2 → ℝ) (lam : ℝ) :
    Continuous (complementObj (r := r) p M eps lam) :=
  (continuous_complementSubObj d r p M eps lam 0).max
    (continuous_complementSubObj d r p M eps lam 1)

/-- The reparametrized objective $F$ is continuous on `Matrix.stiefelMatrixSet (Fin d) (Fin r)`. -/
theorem continuousOn_complementObj {d r : ℕ} (p : Fin 2 → ℝ)
    (M : Fin 2 → Matrix (Fin d) (Fin d) ℝ) (eps : Fin 2 → ℝ) (lam : ℝ) :
    ContinuousOn (complementObj p M eps lam) (Matrix.stiefelMatrixSet (Fin d) (Fin r)) :=
  (continuous_complementObj d r p M eps lam).continuousOn

end ComplementObjective

/-! ### 3. Riemannian Subgradient on the Stiefel Manifold (`lem:Riemannian_subgradient`) -/

section RiemannianSubgradient

/-- Active maximizing branch $a_U \in \arg\max_{a \in \{0, 1\}} F_a(U)$
(`iclr2022_conference.tex` line 299). -/
@[expose] def activeBranch {d r : ℕ} (p : Fin 2 → ℝ) (M : Fin 2 → Matrix (Fin d) (Fin d) ℝ)
    (eps : Fin 2 → ℝ) (lam : ℝ) (U : Matrix (Fin d) (Fin r) ℝ) : Fin 2 :=
  if complementSubObj p M eps lam 1 U ≤ complementSubObj p M eps lam 0 U then 0 else 1

/-- Definitional expansion of `activeBranch`. -/
theorem activeBranch_def {d r : ℕ} (p : Fin 2 → ℝ) (M : Fin 2 → Matrix (Fin d) (Fin d) ℝ)
    (eps : Fin 2 → ℝ) (lam : ℝ) (U : Matrix (Fin d) (Fin r) ℝ) :
    activeBranch p M eps lam U =
      if complementSubObj p M eps lam 1 U ≤ complementSubObj p M eps lam 0 U then 0 else 1 := rfl

/-- Evaluation lemma for `activeBranch`. -/
@[simp, grind =]
theorem activeBranch_apply {d r : ℕ} (p : Fin 2 → ℝ) (M : Fin 2 → Matrix (Fin d) (Fin d) ℝ)
    (eps : Fin 2 → ℝ) (lam : ℝ) (U : Matrix (Fin d) (Fin r) ℝ) :
    activeBranch p M eps lam U =
      if complementSubObj p M eps lam 1 U ≤ complementSubObj p M eps lam 0 U then 0 else 1 := rfl

/-- `complementObj p M eps lam U` equals the branch objective at `activeBranch p M eps lam U`. -/
theorem complementObj_eq_activeBranch {d r : ℕ} (p : Fin 2 → ℝ)
    (M : Fin 2 → Matrix (Fin d) (Fin d) ℝ) (eps : Fin 2 → ℝ) (lam : ℝ)
    (U : Matrix (Fin d) (Fin r) ℝ) :
    complementObj p M eps lam U =
      complementSubObj p M eps lam (activeBranch p M eps lam U) U := by
  rw [complementObj_apply, activeBranch_apply]
  split_ifs with h
  · exact max_eq_left h
  · exact max_eq_right (le_of_not_ge h)

/-- Every branch objective is bounded above by the `activeBranch` evaluation. -/
theorem complementSubObj_le_activeBranch {d r : ℕ} (p : Fin 2 → ℝ)
    (M : Fin 2 → Matrix (Fin d) (Fin d) ℝ) (eps : Fin 2 → ℝ) (lam : ℝ) (a : Fin 2)
    (U : Matrix (Fin d) (Fin r) ℝ) :
    complementSubObj p M eps lam a U ≤
      complementSubObj p M eps lam (activeBranch p M eps lam U) U := by
  rw [← complementObj_eq_activeBranch, complementObj_apply]
  fin_cases a
  · exact le_max_left _ _
  · exact le_max_right _ _

/-- Euclidean subgradient $\nabla F(U)$ of the reparametrized objective $F$ at $U$
(`iclr2022_conference.tex` line 584). -/
@[expose] def euclideanSubgrad {d r : ℕ} (p : Fin 2 → ℝ)
    (M : Fin 2 → Matrix (Fin d) (Fin d) ℝ) (eps : Fin 2 → ℝ) (lam : ℝ)
    (U : Matrix (Fin d) (Fin r) ℝ) : Matrix (Fin d) (Fin r) ℝ :=
  let a := activeBranch p M eps lam U
  ((2 * |p a + lam| * Real.sqrt (eps a)) / Real.sqrt ⟪U * Uᵀ, M a⟫) • (M a * U) +
    ((2 * |p (1 - a) - lam| * Real.sqrt (eps (1 - a))) /
      Real.sqrt ⟪U * Uᵀ, M (1 - a)⟫) • (M (1 - a) * U) +
    (2 : ℝ) • (((p a + lam) • M a + (p (1 - a) - lam) • M (1 - a)) * U)

/-- Definitional expansion of `euclideanSubgrad`. -/
theorem euclideanSubgrad_def {d r : ℕ} (p : Fin 2 → ℝ) (M : Fin 2 → Matrix (Fin d) (Fin d) ℝ)
    (eps : Fin 2 → ℝ) (lam : ℝ) (U : Matrix (Fin d) (Fin r) ℝ) :
    euclideanSubgrad p M eps lam U =
      let a := activeBranch p M eps lam U
      ((2 * |p a + lam| * Real.sqrt (eps a)) / Real.sqrt ⟪U * Uᵀ, M a⟫) • (M a * U) +
        ((2 * |p (1 - a) - lam| * Real.sqrt (eps (1 - a))) /
          Real.sqrt ⟪U * Uᵀ, M (1 - a)⟫) • (M (1 - a) * U) +
        (2 : ℝ) • (((p a + lam) • M a + (p (1 - a) - lam) • M (1 - a)) * U) := rfl

/-- Evaluation lemma for `euclideanSubgrad`. -/
@[simp, grind =]
theorem euclideanSubgrad_apply {d r : ℕ} (p : Fin 2 → ℝ) (M : Fin 2 → Matrix (Fin d) (Fin d) ℝ)
    (eps : Fin 2 → ℝ) (lam : ℝ) (U : Matrix (Fin d) (Fin r) ℝ) :
    euclideanSubgrad p M eps lam U =
      let a := activeBranch p M eps lam U
      ((2 * |p a + lam| * Real.sqrt (eps a)) / Real.sqrt ⟪U * Uᵀ, M a⟫) • (M a * U) +
        ((2 * |p (1 - a) - lam| * Real.sqrt (eps (1 - a))) /
          Real.sqrt ⟪U * Uᵀ, M (1 - a)⟫) • (M (1 - a) * U) +
        (2 : ℝ) • (((p a + lam) • M a + (p (1 - a) - lam) • M (1 - a)) * U) := rfl

/-- Riemannian subgradient $\mathrm{grad}\, F(U)$ on the Stiefel manifold $\mathcal{M}$
(`lem:Riemannian_subgradient`, line 302). -/
@[expose] def riemannianSubgrad {d r : ℕ} (p : Fin 2 → ℝ)
    (M : Fin 2 → Matrix (Fin d) (Fin d) ℝ) (eps : Fin 2 → ℝ) (lam : ℝ)
    (U : Matrix (Fin d) (Fin r) ℝ) : Matrix (Fin d) (Fin r) ℝ :=
  (1 - U * Uᵀ) * euclideanSubgrad p M eps lam U

/-- Definitional expansion of `riemannianSubgrad`. -/
theorem riemannianSubgrad_def {d r : ℕ} (p : Fin 2 → ℝ) (M : Fin 2 → Matrix (Fin d) (Fin d) ℝ)
    (eps : Fin 2 → ℝ) (lam : ℝ) (U : Matrix (Fin d) (Fin r) ℝ) :
    riemannianSubgrad p M eps lam U = (1 - U * Uᵀ) * euclideanSubgrad p M eps lam U := rfl

/-- Evaluation lemma for `riemannianSubgrad`. -/
@[simp, grind =]
theorem riemannianSubgrad_apply {d r : ℕ} (p : Fin 2 → ℝ) (M : Fin 2 → Matrix (Fin d) (Fin d) ℝ)
    (eps : Fin 2 → ℝ) (lam : ℝ) (U : Matrix (Fin d) (Fin r) ℝ) :
    riemannianSubgrad p M eps lam U = (1 - U * Uᵀ) * euclideanSubgrad p M eps lam U := rfl

/-- For every $U \in \mathcal{M}$, `riemannianSubgrad p M eps lam U` lies in the Stiefel tangent
space `Matrix.stiefelTangentSubspace U` (`iclr2022_conference.tex` lines 587–598). -/
theorem riemannianSubgrad_mem_stiefelTangentSubspace {d r : ℕ} (p : Fin 2 → ℝ)
    (M : Fin 2 → Matrix (Fin d) (Fin d) ℝ) (eps : Fin 2 → ℝ) (lam : ℝ)
    {U : Matrix (Fin d) (Fin r) ℝ} (hU : U ∈ Matrix.stiefelMatrixSet (Fin d) (Fin r)) :
    riemannianSubgrad p M eps lam U ∈ Matrix.stiefelTangentSubspace U := by
  have hUtU : Uᵀ * U = 1 :=
    Matrix.isOrthonormalCols_iff.mp (Matrix.mem_stiefelMatrixSet_iff.mp hU)
  have hU_left : Uᵀ * ((1 : Matrix (Fin d) (Fin d) ℝ) - U * Uᵀ) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hUtU, Matrix.one_mul, sub_self]
  have hU_right : ((1 : Matrix (Fin d) (Fin d) ℝ) - U * Uᵀ) * U = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hUtU, Matrix.mul_one, sub_self]
  rw [Matrix.mem_stiefelTangentSubspace_iff, riemannianSubgrad_apply, transpose_mul, transpose_sub,
    transpose_one, transpose_mul, transpose_transpose, Matrix.mul_assoc, hU_right, Matrix.mul_zero,
    ← Matrix.mul_assoc Uᵀ, hU_left, Matrix.zero_mul, add_zero]

/-- When $M_0$ and $M_1$ are symmetric (`IsHermitian`), `riemannianSubgrad` equals the orthogonal
projection `Matrix.stiefelTangentProj U (euclideanSubgrad p M eps lam U)`
(`lem:Riemannian_subgradient`, lines 298–305, proof lines 595–602). -/
theorem riemannianSubgrad_eq_stiefelTangentProj {d r : ℕ} (p : Fin 2 → ℝ)
    (M : Fin 2 → Matrix (Fin d) (Fin d) ℝ) (eps : Fin 2 → ℝ) (lam : ℝ)
    (hM : ∀ a : Fin 2, (M a).IsHermitian) (U : Matrix (Fin d) (Fin r) ℝ) :
    riemannianSubgrad p M eps lam U =
      Matrix.stiefelTangentProj U (euclideanSubgrad p M eps lam U) := by
  set a := activeBranch p M eps lam U
  set c₁ : ℝ := (2 * |p a + lam| * Real.sqrt (eps a)) / Real.sqrt ⟪U * Uᵀ, M a⟫
  set c₂ : ℝ := (2 * |p (1 - a) - lam| * Real.sqrt (eps (1 - a))) / Real.sqrt ⟪U * Uᵀ, M (1 - a)⟫
  set S : Matrix (Fin d) (Fin d) ℝ :=
    c₁ • M a + c₂ • M (1 - a) + (2 : ℝ) • ((p a + lam) • M a + (p (1 - a) - lam) • M (1 - a))
  have hS : S.IsSymm := by
    rw [Matrix.IsSymm, transpose_add, transpose_add, transpose_smul, transpose_smul,
      transpose_smul, transpose_add, transpose_smul, transpose_smul,
      isHermitian_transpose_eq (hM a), isHermitian_transpose_eq (hM (1 - a))]
  have hG : euclideanSubgrad p M eps lam U = S * U := by
    rw [euclideanSubgrad_apply]
    dsimp only [a, c₁, c₂, S]
    simp only [Matrix.add_mul, Matrix.smul_mul]
  rw [riemannianSubgrad_apply, hG, Matrix.stiefelTangentProj_mul_of_isSymm U hS]

private lemma inner_sqrt_grad_sub_le {d r : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosSemidef) {U : Matrix (Fin d) (Fin r) ℝ} (hS_pos : 0 < ⟪U * Uᵀ, S⟫)
    (W : Matrix (Fin d) (Fin r) ℝ) {c : ℝ} (hc : 0 ≤ c) :
    ⟪(c / Real.sqrt ⟪U * Uᵀ, S⟫) • (S * U), W - U⟫ ≤
      c * Real.sqrt ⟪W * Wᵀ, S⟫ - c * Real.sqrt ⟪U * Uᵀ, S⟫ := by
  let L := CFC.sqrt S
  have hL : L * Lᵀ = S := sqrt_mul_transpose_self_eq hS
  have hS_sym : Sᵀ = S := isHermitian_transpose_eq hS.isHermitian
  have hnorm_U_sq : ‖Lᵀ * U‖ ^ 2 = ⟪U * Uᵀ, S⟫ := by
    rw [frobenius_norm_sq_eq_trace, real_frobenius_inner_eq_trace, transpose_mul,
      transpose_transpose, transpose_mul, transpose_transpose]
    calc (Uᵀ * L * (Lᵀ * U)).trace
        = (Uᵀ * (L * Lᵀ) * U).trace := by simp only [Matrix.mul_assoc]
      _ = (Uᵀ * S * U).trace := by rw [hL]
      _ = (U * (Uᵀ * S)).trace := Matrix.trace_mul_comm _ U
      _ = (U * Uᵀ * S).trace := by simp only [Matrix.mul_assoc]
  have hnorm_W_sq : ‖Lᵀ * W‖ ^ 2 = ⟪W * Wᵀ, S⟫ := by
    rw [frobenius_norm_sq_eq_trace, real_frobenius_inner_eq_trace, transpose_mul,
      transpose_transpose, transpose_mul, transpose_transpose]
    calc (Wᵀ * L * (Lᵀ * W)).trace
        = (Wᵀ * (L * Lᵀ) * W).trace := by simp only [Matrix.mul_assoc]
      _ = (Wᵀ * S * W).trace := by rw [hL]
      _ = (W * (Wᵀ * S)).trace := Matrix.trace_mul_comm _ W
      _ = (W * Wᵀ * S).trace := by simp only [Matrix.mul_assoc]
  have hnorm_U : Real.sqrt ⟪U * Uᵀ, S⟫ = ‖Lᵀ * U‖ := by
    rw [← hnorm_U_sq, Real.sqrt_sq (norm_nonneg _)]
  have hnorm_W : Real.sqrt ⟪W * Wᵀ, S⟫ = ‖Lᵀ * W‖ := by
    rw [← hnorm_W_sq, Real.sqrt_sq (norm_nonneg _)]
  have hnorm_U_pos : 0 < ‖Lᵀ * U‖ := by
    rw [← hnorm_U]
    exact Real.sqrt_pos.mpr hS_pos
  have hinner_UW : ⟪S * U, W⟫ = ⟪Lᵀ * U, Lᵀ * W⟫ := by
    rw [real_frobenius_inner_eq_trace, real_frobenius_inner_eq_trace, transpose_mul, hS_sym,
      transpose_mul, transpose_transpose, ← hL]
    simp only [Matrix.mul_assoc]
  have hinner_UU : ⟪S * U, U⟫ = ‖Lᵀ * U‖ ^ 2 := by
    rw [real_frobenius_inner_eq_trace, transpose_mul, hS_sym, hnorm_U_sq,
      real_frobenius_inner_eq_trace, transpose_mul, transpose_transpose]
    calc (Uᵀ * S * U).trace
        = (U * (Uᵀ * S)).trace := Matrix.trace_mul_comm (Uᵀ * S) U
      _ = (U * Uᵀ * S).trace := by simp only [Matrix.mul_assoc]
  have hcs : ⟪Lᵀ * U, Lᵀ * W⟫ ≤ ‖Lᵀ * U‖ * ‖Lᵀ * W‖ := real_inner_le_norm _ _
  have hsmul_in : ⟪(c / Real.sqrt ⟪U * Uᵀ, S⟫) • (S * U), W - U⟫ =
      (c / Real.sqrt ⟪U * Uᵀ, S⟫) * ⟪S * U, W - U⟫ := by
    rw [real_frobenius_inner_eq_trace ((c / Real.sqrt ⟪U * Uᵀ, S⟫) • (S * U)),
      real_frobenius_inner_eq_trace (S * U), transpose_smul,
      Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  rw [hsmul_in, inner_sub_right, hinner_UW, hinner_UU, hnorm_U, hnorm_W]
  have hdiv_nn : 0 ≤ c / ‖Lᵀ * U‖ := div_nonneg hc hnorm_U_pos.le
  calc (c / ‖Lᵀ * U‖) * (⟪Lᵀ * U, Lᵀ * W⟫ - ‖Lᵀ * U‖ ^ 2)
      ≤ (c / ‖Lᵀ * U‖) * (‖Lᵀ * U‖ * ‖Lᵀ * W‖ - ‖Lᵀ * U‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (by linarith) hdiv_nn
    _ = c * ‖Lᵀ * W‖ - c * ‖Lᵀ * U‖ := by field_simp [hnorm_U_pos.ne']

private lemma inner_quad_sub_eq {d r : ℕ} {C : Matrix (Fin d) (Fin d) ℝ} (hC : C.IsSymm)
    (U W : Matrix (Fin d) (Fin r) ℝ) :
    ⟪W * Wᵀ, C⟫ - ⟪U * Uᵀ, C⟫ - ⟪(2 : ℝ) • (C * U), W - U⟫ = ⟪C * (W - U), W - U⟫ := by
  have hsmul_in : ⟪(2 : ℝ) • (C * U), W - U⟫ = 2 * ⟪C * U, W - U⟫ := by
    rw [real_frobenius_inner_eq_trace ((2 : ℝ) • (C * U)),
      real_frobenius_inner_eq_trace (C * U), transpose_smul,
      Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  rw [hsmul_in, inner_sub_right,
    real_frobenius_inner_eq_trace, real_frobenius_inner_eq_trace,
    real_frobenius_inner_eq_trace, real_frobenius_inner_eq_trace,
    real_frobenius_inner_eq_trace, transpose_mul, transpose_transpose, transpose_mul,
    transpose_transpose, transpose_mul, hC.eq, transpose_mul, hC.eq]
  have htr_W : (W * Wᵀ * C).trace = (Wᵀ * C * W).trace := by
    rw [Matrix.mul_assoc W Wᵀ C, Matrix.trace_mul_comm W (Wᵀ * C)]
  have htr_U : (U * Uᵀ * C).trace = (Uᵀ * C * U).trace := by
    rw [Matrix.mul_assoc U Uᵀ C, Matrix.trace_mul_comm U (Uᵀ * C)]
  have htr_UW : (Uᵀ * C * W).trace = (Wᵀ * C * U).trace := by
    calc (Uᵀ * C * W).trace = ((Uᵀ * C * W)ᵀ).trace := (Matrix.trace_transpose _).symm
      _ = (Wᵀ * C * U).trace := by
        rw [transpose_mul, transpose_mul, transpose_transpose, hC.eq, Matrix.mul_assoc]
  have hquad : ((W - U)ᵀ * C * (W - U)).trace =
      (Wᵀ * C * W).trace - (Wᵀ * C * U).trace - (Uᵀ * C * W).trace + (Uᵀ * C * U).trace := by
    rw [transpose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul,
      Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub]
    ring
  rw [htr_W, htr_U, hquad, htr_UW]
  ring

/-- **Euclidean subgradient inequality (convex regime $0 \le \lambda \le p_b$)**: when each $M_b$
is positive semidefinite with $0 < \langle U U^\top, M_b \rangle$ and $0 \le \lambda \le p_b$,
`euclideanSubgrad p M eps lam U` is a Euclidean subgradient of $F$ at $U$
(`iclr2022_conference.tex` lines 293, 584). -/
theorem inner_euclideanSubgrad_sub_le_of_posSemidef {d r : ℕ} (p : Fin 2 → ℝ)
    (M : Fin 2 → Matrix (Fin d) (Fin d) ℝ) (eps : Fin 2 → ℝ) (lam : ℝ)
    (hM : ∀ b : Fin 2, (M b).PosSemidef) (_heps : ∀ b : Fin 2, 0 ≤ eps b)
    (hlam_nn : 0 ≤ lam) (hlam_le : ∀ b : Fin 2, lam ≤ p b)
    {U : Matrix (Fin d) (Fin r) ℝ} (hM_pos : ∀ b : Fin 2, 0 < ⟪U * Uᵀ, M b⟫)
    (W : Matrix (Fin d) (Fin r) ℝ) :
    ⟪euclideanSubgrad p M eps lam U, W - U⟫ ≤
      complementObj p M eps lam W - complementObj p M eps lam U := by
  set a := activeBranch p M eps lam U
  set C := (p a + lam) • M a + (p (1 - a) - lam) • M (1 - a)
  have hC_psd : C.PosSemidef := by
    have hc1 : 0 ≤ p a + lam := by linarith [hlam_nn, hlam_le a]
    have hc2 : 0 ≤ p (1 - a) - lam := by linarith [hlam_le (1 - a)]
    exact ((hM a).smul hc1).add ((hM (1 - a)).smul hc2)
  have h1 := inner_sqrt_grad_sub_le (hM a) (hM_pos a) W
    (c := 2 * |p a + lam| * Real.sqrt (eps a)) (by positivity)
  have h2 := inner_sqrt_grad_sub_le (hM (1 - a)) (hM_pos (1 - a)) W
    (c := 2 * |p (1 - a) - lam| * Real.sqrt (eps (1 - a))) (by positivity)
  have h3_eq := inner_quad_sub_eq hC_psd.isHermitian.isSymm U W
  have h3_nn : 0 ≤ ⟪C * (W - U), W - U⟫ := by
    rw [real_frobenius_inner_eq_trace, transpose_mul, isHermitian_transpose_eq hC_psd.isHermitian]
    have hpsd_gram : ((W - U)ᵀ * C * (W - U)).PosSemidef := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        hC_psd.conjTranspose_mul_mul_same (W - U)
    exact hpsd_gram.trace_nonneg
  have h3 : ⟪(2 : ℝ) • (C * U), W - U⟫ ≤ ⟪W * Wᵀ, C⟫ - ⟪U * Uᵀ, C⟫ := by linarith
  have hsub : ⟪euclideanSubgrad p M eps lam U, W - U⟫ ≤
      complementSubObj p M eps lam a W - complementSubObj p M eps lam a U := by
    rw [euclideanSubgrad_apply, inner_add_left, inner_add_left, complementSubObj_apply,
      complementSubObj_apply]
    dsimp only [a, C] at h1 h2 h3 ⊢
    linarith
  have hW_le := complementSubObj_le_activeBranch p M eps lam a W
  rw [complementObj_eq_activeBranch p M eps lam W, complementObj_eq_activeBranch p M eps lam U]
  dsimp only [a] at hsub hW_le
  linarith

/-- **General Euclidean subgradient inequality**: for every $\lambda \in \mathbb{R}$, when each
$M_b$ is positive semidefinite with $0 < \langle U U^\top, M_b \rangle$, the Euclidean subgradient
satisfies the quadratic lower bound with curvature constant $\|C_{a_U}\|_F$. -/
theorem inner_euclideanSubgrad_sub_le {d r : ℕ} (p : Fin 2 → ℝ)
    (M : Fin 2 → Matrix (Fin d) (Fin d) ℝ) (eps : Fin 2 → ℝ) (lam : ℝ)
    (hM : ∀ b : Fin 2, (M b).PosSemidef) (_heps : ∀ b : Fin 2, 0 ≤ eps b)
    {U : Matrix (Fin d) (Fin r) ℝ} (hM_pos : ∀ b : Fin 2, 0 < ⟪U * Uᵀ, M b⟫)
    (W : Matrix (Fin d) (Fin r) ℝ) :
    let a := activeBranch p M eps lam U
    let C := (p a + lam) • M a + (p (1 - a) - lam) • M (1 - a)
    ⟪euclideanSubgrad p M eps lam U, W - U⟫ ≤
      complementObj p M eps lam W - complementObj p M eps lam U + ‖C‖ * ‖W - U‖ ^ 2 := by
  intro a C
  have hC_sym : C.IsSymm := by
    rw [Matrix.IsSymm, transpose_add, transpose_smul, transpose_smul,
      isHermitian_transpose_eq (hM a).isHermitian,
      isHermitian_transpose_eq (hM (1 - a)).isHermitian]
  have h1 := inner_sqrt_grad_sub_le (hM a) (hM_pos a) W
    (c := 2 * |p a + lam| * Real.sqrt (eps a)) (by positivity)
  have h2 := inner_sqrt_grad_sub_le (hM (1 - a)) (hM_pos (1 - a)) W
    (c := 2 * |p (1 - a) - lam| * Real.sqrt (eps (1 - a))) (by positivity)
  have h3_eq := inner_quad_sub_eq hC_sym U W
  have h3_bnd : -⟪C * (W - U), W - U⟫ ≤ ‖C‖ * ‖W - U‖ ^ 2 := by
    calc -⟪C * (W - U), W - U⟫
        ≤ |⟪C * (W - U), W - U⟫| := neg_le_abs _
      _ ≤ ‖C * (W - U)‖ * ‖W - U‖ := abs_real_inner_le_norm _ _
      _ ≤ (‖C‖ * ‖W - U‖) * ‖W - U‖ :=
          mul_le_mul_of_nonneg_right (frobenius_norm_mul_le C (W - U)) (norm_nonneg _)
      _ = ‖C‖ * ‖W - U‖ ^ 2 := by ring
  have hsub : ⟪euclideanSubgrad p M eps lam U, W - U⟫ ≤
      complementSubObj p M eps lam a W - complementSubObj p M eps lam a U + ‖C‖ * ‖W - U‖ ^ 2 := by
    rw [euclideanSubgrad_apply, inner_add_left, inner_add_left, complementSubObj_apply,
      complementSubObj_apply]
    dsimp only [a, C] at h1 h2 h3_eq h3_bnd ⊢
    linarith
  have hW_le := complementSubObj_le_activeBranch p M eps lam a W
  rw [complementObj_eq_activeBranch p M eps lam W, complementObj_eq_activeBranch p M eps lam U]
  dsimp only [a] at hsub hW_le
  linarith

private lemma inner_mul_isSymm_sub_eq_of_mem_stiefel {d r : ℕ}
    {U W : Matrix (Fin d) (Fin r) ℝ}
    (hU : U ∈ Matrix.stiefelMatrixSet (Fin d) (Fin r))
    (hW : W ∈ Matrix.stiefelMatrixSet (Fin d) (Fin r))
    {S : Matrix (Fin r) (Fin r) ℝ} (hS : S.IsSymm) :
    ⟪U * S, W - U⟫ = -(1 / 2 : ℝ) * ⟪(W - U) * S, W - U⟫ := by
  have hUtU : Uᵀ * U = 1 :=
    Matrix.isOrthonormalCols_iff.mp (Matrix.mem_stiefelMatrixSet_iff.mp hU)
  have hWtW : Wᵀ * W = 1 :=
    Matrix.isOrthonormalCols_iff.mp (Matrix.mem_stiefelMatrixSet_iff.mp hW)
  have hgram : Uᵀ * (W - U) + (W - U)ᵀ * U = -((W - U)ᵀ * (W - U)) := by
    have hlhs : Uᵀ * (W - U) + (W - U)ᵀ * U = Uᵀ * W - 1 + (Wᵀ * U - 1) := by
      rw [Matrix.mul_sub, transpose_sub, Matrix.sub_mul, hUtU]
    have hrhs : -((W - U)ᵀ * (W - U)) = -(1 - Wᵀ * U - Uᵀ * W + 1) := by
      rw [transpose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hWtW, hUtU]
      abel
    rw [hlhs, hrhs]
    abel
  have htr1 : (S * (Uᵀ * (W - U))).trace = ⟪U * S, W - U⟫ := by
    rw [real_frobenius_inner_eq_trace, transpose_mul, hS.eq, Matrix.mul_assoc]
  have htr2 : (S * ((W - U)ᵀ * U)).trace = ⟪U * S, W - U⟫ := by
    calc (S * ((W - U)ᵀ * U)).trace
        = ((S * ((W - U)ᵀ * U))ᵀ).trace := (Matrix.trace_transpose _).symm
      _ = (Uᵀ * (W - U) * S).trace := by
        rw [transpose_mul, transpose_mul, transpose_transpose, hS.eq, Matrix.mul_assoc]
      _ = (S * (Uᵀ * (W - U))).trace := Matrix.trace_mul_comm _ S
      _ = ⟪U * S, W - U⟫ := htr1
  have htr3 : (S * ((W - U)ᵀ * (W - U))).trace = ⟪(W - U) * S, W - U⟫ := by
    rw [real_frobenius_inner_eq_trace, transpose_mul, hS.eq, Matrix.mul_assoc]
  have hsum : 2 * ⟪U * S, W - U⟫ = -⟪(W - U) * S, W - U⟫ := by
    calc 2 * ⟪U * S, W - U⟫
        = (S * (Uᵀ * (W - U))).trace + (S * ((W - U)ᵀ * U)).trace := by rw [htr1, htr2]; ring
      _ = (S * (Uᵀ * (W - U) + (W - U)ᵀ * U)).trace := by
        rw [← Matrix.trace_add, ← Matrix.mul_add]
      _ = -(S * ((W - U)ᵀ * (W - U))).trace := by
        rw [hgram, Matrix.mul_neg, Matrix.trace_neg]
      _ = -⟪(W - U) * S, W - U⟫ := by rw [htr3]
  linarith

/-- **Stiefel curvature-subgradient inequality**: for $U, W \in \mathcal{M}$, $M_b \succeq 0$ with
$\langle U U^\top, M_b \rangle > 0$, $0 \le \lambda \le p_b$, and any $L$ bounding the symmetric
radial part $\|(1/2)(U^\top \nabla F(U) + \nabla F(U)^\top U)\|_F \le L$,
$$\langle \mathrm{grad}\, F(U), W - U \rangle \le F(W) - F(U) + \frac{L}{2} \|W - U\|_F^2.$$ -/
theorem inner_riemannianSubgrad_sub_le {d r : ℕ} (p : Fin 2 → ℝ)
    (M : Fin 2 → Matrix (Fin d) (Fin d) ℝ) (eps : Fin 2 → ℝ) (lam : ℝ)
    (hM : ∀ b : Fin 2, (M b).PosSemidef) (heps : ∀ b : Fin 2, 0 ≤ eps b)
    (hlam_nn : 0 ≤ lam) (hlam_le : ∀ b : Fin 2, lam ≤ p b)
    {U W : Matrix (Fin d) (Fin r) ℝ}
    (hU : U ∈ Matrix.stiefelMatrixSet (Fin d) (Fin r))
    (hW : W ∈ Matrix.stiefelMatrixSet (Fin d) (Fin r))
    (hM_pos : ∀ b : Fin 2, 0 < ⟪U * Uᵀ, M b⟫) {L : ℝ}
    (hL : ‖(1 / 2 : ℝ) •
      (Uᵀ * euclideanSubgrad p M eps lam U + (euclideanSubgrad p M eps lam U)ᵀ * U)‖ ≤ L) :
    ⟪riemannianSubgrad p M eps lam U, W - U⟫ ≤
      complementObj p M eps lam W - complementObj p M eps lam U +
        (1 / 2 : ℝ) * L * ‖W - U‖ ^ 2 := by
  set G := euclideanSubgrad p M eps lam U
  set S_sym : Matrix (Fin r) (Fin r) ℝ := (1 / 2 : ℝ) • (Uᵀ * G + Gᵀ * U)
  have hS_sym : S_sym.IsSymm := by
    rw [Matrix.IsSymm, transpose_smul, transpose_add, transpose_mul, transpose_mul,
      transpose_transpose, transpose_transpose, add_comm]
  have hproj : riemannianSubgrad p M eps lam U = G - U * S_sym := by
    rw [riemannianSubgrad_eq_stiefelTangentProj p M eps lam (fun b ↦ (hM b).isHermitian) U,
      Matrix.stiefelTangentProj_eq_sub_symm]
  have heucl := inner_euclideanSubgrad_sub_le_of_posSemidef p M eps lam hM heps hlam_nn hlam_le
    hM_pos W
  have hcurv := inner_mul_isSymm_sub_eq_of_mem_stiefel hU hW hS_sym
  have hbnd : -⟪U * S_sym, W - U⟫ ≤ (1 / 2 : ℝ) * L * ‖W - U‖ ^ 2 := by
    rw [hcurv, neg_mul, neg_neg]
    have h1 : ⟪(W - U) * S_sym, W - U⟫ ≤ ‖(W - U) * S_sym‖ * ‖W - U‖ :=
      le_trans (le_abs_self _) (abs_real_inner_le_norm _ _)
    have h2 : ‖(W - U) * S_sym‖ ≤ ‖W - U‖ * L :=
      (frobenius_norm_mul_le (W - U) S_sym).trans
        (mul_le_mul_of_nonneg_left hL (norm_nonneg _))
    have h3 : ⟪(W - U) * S_sym, W - U⟫ ≤ L * ‖W - U‖ ^ 2 := by
      calc ⟪(W - U) * S_sym, W - U⟫
          ≤ ‖(W - U) * S_sym‖ * ‖W - U‖ := h1
        _ ≤ (‖W - U‖ * L) * ‖W - U‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
        _ = L * ‖W - U‖ ^ 2 := by ring
    linarith
  rw [hproj, inner_sub_left]
  exact sub_le_iff_le_add'.mpr (by linarith)

/-- Corollary of `inner_riemannianSubgrad_sub_le` using any bound `‖euclideanSubgrad ... U‖ ≤ L`. -/
theorem inner_riemannianSubgrad_sub_le_of_norm_le {d r : ℕ} (p : Fin 2 → ℝ)
    (M : Fin 2 → Matrix (Fin d) (Fin d) ℝ) (eps : Fin 2 → ℝ) (lam : ℝ)
    (hM : ∀ b : Fin 2, (M b).PosSemidef) (heps : ∀ b : Fin 2, 0 ≤ eps b)
    (hlam_nn : 0 ≤ lam) (hlam_le : ∀ b : Fin 2, lam ≤ p b)
    {U W : Matrix (Fin d) (Fin r) ℝ}
    (hU : U ∈ Matrix.stiefelMatrixSet (Fin d) (Fin r))
    (hW : W ∈ Matrix.stiefelMatrixSet (Fin d) (Fin r))
    (hM_pos : ∀ b : Fin 2, 0 < ⟪U * Uᵀ, M b⟫) {L : ℝ}
    (hG : ‖euclideanSubgrad p M eps lam U‖ ≤ L) :
    ⟪riemannianSubgrad p M eps lam U, W - U⟫ ≤
      complementObj p M eps lam W - complementObj p M eps lam U +
        (1 / 2 : ℝ) * L * ‖W - U‖ ^ 2 := by
  set G := euclideanSubgrad p M eps lam U
  have h1 : ‖Uᵀ * G‖ ≤ L := (Matrix.norm_transpose_mul_le_of_mem_stiefelMatrixSet hU G).trans hG
  have h2 : ‖Gᵀ * U‖ ≤ L := by
    rw [← Matrix.frobenius_norm_transpose (Gᵀ * U), transpose_mul, transpose_transpose]
    exact h1
  have hsym : ‖(1 / 2 : ℝ) • (Uᵀ * G + Gᵀ * U)‖ ≤ L := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    linarith [norm_add_le (Uᵀ * G) (Gᵀ * U)]
  exact inner_riemannianSubgrad_sub_le p M eps lam hM heps hlam_nn hlam_le hU hW hM_pos hsym

end RiemannianSubgradient

/-! ### 4. Trace and Square-Root Lipschitz Bounds on the Stiefel Manifold (`lem:Lip_constants`) -/

section TraceAndSqrtLipschitz

/-- Symmetry (`IsHermitian`) of the branch cost matrix $C_a = (p_a + \lambda) M_a +
(p_{1-a} - \lambda) M_{1-a}$. -/
theorem isHermitian_reparamCost {d : ℕ} (p : Fin 2 → ℝ)
    (M : Fin 2 → Matrix (Fin d) (Fin d) ℝ) (lam : ℝ) (a : Fin 2)
    (hM : ∀ b : Fin 2, (M b).IsHermitian) :
    ((p a + lam) • M a + (p (1 - a) - lam) • M (1 - a)).IsHermitian := by
  rw [isHermitian_iff_transpose_eq, transpose_add, transpose_smul, transpose_smul,
    isHermitian_transpose_eq (hM a), isHermitian_transpose_eq (hM (1 - a))]

/-- Trace inner-product Lipschitz bound on `Matrix.stiefelMatrixSet (Fin d) (Fin r)` for any
real symmetric matrix $S$:
$|\langle U U^\top, S \rangle - \langle U' U'^\top, S \rangle| \le
2\sqrt{r}\,\max(|\lambda_{\max}(S)|, |\lambda_{\min}(S)|)\,\|U - U'\|_F$. -/
theorem abs_inner_mul_transpose_sub_le_of_isHermitian {d r : ℕ} (hd : 0 < d)
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.IsHermitian)
    {U U' : Matrix (Fin d) (Fin r) ℝ}
    (hU : U ∈ Matrix.stiefelMatrixSet (Fin d) (Fin r))
    (hU' : U' ∈ Matrix.stiefelMatrixSet (Fin d) (Fin r)) :
    |⟪U * Uᵀ, S⟫ - ⟪U' * U'ᵀ, S⟫| ≤
      2 * Real.sqrt r *
        max |hS.eigenvalues₀ ⟨0, by rw [Fintype.card_fin]; exact hd⟩|
          |hS.eigenvalues₀ ⟨Fintype.card (Fin d) - 1,
            Nat.sub_lt (by rw [Fintype.card_fin]; exact hd) Nat.one_pos⟩| * ‖U - U'‖ := by
  have hS_sym : Sᵀ = S := isHermitian_transpose_eq hS
  have hinner_eq : ⟪U * Uᵀ, S⟫ - ⟪U' * U'ᵀ, S⟫ = ⟪U, S * (U - U')⟫ + ⟪U', S * (U - U')⟫ := by
    rw [Matrix.mul_sub, inner_sub_right, inner_sub_right,
      real_frobenius_inner_eq_trace, real_frobenius_inner_eq_trace,
      real_frobenius_inner_eq_trace, real_frobenius_inner_eq_trace,
      real_frobenius_inner_eq_trace, real_frobenius_inner_eq_trace,
      transpose_mul, transpose_transpose, transpose_mul, transpose_transpose]
    have htr_U : (U * Uᵀ * S).trace = (Uᵀ * (S * U)).trace := by
      rw [Matrix.mul_assoc U Uᵀ S, Matrix.trace_mul_comm U (Uᵀ * S), Matrix.mul_assoc]
    have htr_U' : (U' * U'ᵀ * S).trace = (U'ᵀ * (S * U')).trace := by
      rw [Matrix.mul_assoc U' U'ᵀ S, Matrix.trace_mul_comm U' (U'ᵀ * S), Matrix.mul_assoc]
    have htr_cross : (Uᵀ * (S * U')).trace = (U'ᵀ * (S * U)).trace := by
      calc (Uᵀ * (S * U')).trace = ((Uᵀ * (S * U'))ᵀ).trace := (Matrix.trace_transpose _).symm
        _ = (U'ᵀ * (S * U)).trace := by
          rw [transpose_mul, transpose_mul, transpose_transpose, hS_sym, Matrix.mul_assoc]
    rw [htr_U, htr_U', htr_cross]; ring
  have hnorm_U : ‖U‖ = Real.sqrt r := by
    simpa only [Fintype.card_fin] using Matrix.frobenius_norm_of_mem_stiefelMatrixSet hU
  have hnorm_U' : ‖U'‖ = Real.sqrt r := by
    simpa only [Fintype.card_fin] using Matrix.frobenius_norm_of_mem_stiefelMatrixSet hU'
  have hSA := norm_isHermitian_mul_le hd hS (U - U')
  set R := max |hS.eigenvalues₀ ⟨0, by rw [Fintype.card_fin]; exact hd⟩|
    |hS.eigenvalues₀ ⟨Fintype.card (Fin d) - 1,
      Nat.sub_lt (by rw [Fintype.card_fin]; exact hd) Nat.one_pos⟩|
  calc |⟪U * Uᵀ, S⟫ - ⟪U' * U'ᵀ, S⟫|
      = |⟪U, S * (U - U')⟫ + ⟪U', S * (U - U')⟫| := by rw [hinner_eq]
    _ ≤ |⟪U, S * (U - U')⟫| + |⟪U', S * (U - U')⟫| := abs_add_le _ _
    _ ≤ ‖U‖ * ‖S * (U - U')‖ + ‖U'‖ * ‖S * (U - U')‖ :=
        add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
    _ ≤ Real.sqrt r * (R * ‖U - U'‖) + Real.sqrt r * (R * ‖U - U'‖) := by
        rw [hnorm_U, hnorm_U']
        exact add_le_add (mul_le_mul_of_nonneg_left hSA (Real.sqrt_nonneg _))
          (mul_le_mul_of_nonneg_left hSA (Real.sqrt_nonneg _))
    _ = 2 * Real.sqrt r * R * ‖U - U'‖ := by ring

/-- **Trace inner-product Lipschitz bound (`lem:Lip_constants`, inequality (19))**: for any positive
semidefinite matrix $M \in \mathbb{R}^{d \times d}$ ($0 < d$) and $U, U' \in \mathcal{M}$,
$$|\langle U U^\top, M \rangle - \langle U' U'^\top, M \rangle| \le
2\sqrt{r}\,\sigma_{\max}(M)\,\|U - U'\|_F.$$ -/
theorem abs_inner_mul_transpose_sub_le {d r : ℕ} (hd : 0 < d)
    {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.PosSemidef)
    {U U' : Matrix (Fin d) (Fin r) ℝ}
    (hU : U ∈ Matrix.stiefelMatrixSet (Fin d) (Fin r))
    (hU' : U' ∈ Matrix.stiefelMatrixSet (Fin d) (Fin r)) :
    |⟪U * Uᵀ, M⟫ - ⟪U' * U'ᵀ, M⟫| ≤
      2 * Real.sqrt r *
        (hM.isHermitian.eigenvalues₀ ⟨0, by rw [Fintype.card_fin]; exact hd⟩) * ‖U - U'‖ := by
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  let idxMax : Fin (Fintype.card (Fin d)) := ⟨0, Fintype.card_pos⟩
  let idxMin : Fin (Fintype.card (Fin d)) :=
    ⟨Fintype.card (Fin d) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  have hR : max |hM.isHermitian.eigenvalues₀ idxMax| |hM.isHermitian.eigenvalues₀ idxMin| =
      hM.isHermitian.eigenvalues₀ idxMax := by
    rw [abs_of_nonneg (hM.eigenvalues₀_nonneg idxMax),
      abs_of_nonneg (hM.eigenvalues₀_nonneg idxMin)]
    exact max_eq_left (hM.isHermitian.eigenvalues₀_antitone (Fin.zero_le idxMin))
  calc |⟪U * Uᵀ, M⟫ - ⟪U' * U'ᵀ, M⟫|
      ≤ 2 * Real.sqrt r *
          max |hM.isHermitian.eigenvalues₀ idxMax| |hM.isHermitian.eigenvalues₀ idxMin| *
          ‖U - U'‖ := abs_inner_mul_transpose_sub_le_of_isHermitian hd hM.isHermitian hU hU'
    _ = 2 * Real.sqrt r * (hM.isHermitian.eigenvalues₀ idxMax) * ‖U - U'‖ := by rw [hR]

/-- Lower Rayleigh-trace bound on the Stiefel manifold (`iclr2022_conference.tex` line 627):
$r\,\lambda_{\min}(M) \le \langle U U^\top, M \rangle$ for every $U \in \mathcal{M}$. -/
theorem mul_eigenvalues₀_last_le_inner_mul_transpose {d r : ℕ} (hd : 0 < d)
    {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsHermitian)
    {U : Matrix (Fin d) (Fin r) ℝ} (hU : U ∈ Matrix.stiefelMatrixSet (Fin d) (Fin r)) :
    (r : ℝ) * hM.eigenvalues₀
        ⟨Fintype.card (Fin d) - 1,
          Nat.sub_lt (by rw [Fintype.card_fin]; exact hd) Nat.one_pos⟩ ≤
      ⟪U * Uᵀ, M⟫ := by
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  have hcol_norm : ∀ j : Fin r, ‖(WithLp.toLp 2 (U.col j) : EuclideanSpace ℝ (Fin d))‖ = 1 :=
    fun j ↦ (Matrix.mem_unitColNormSet_iff_norm_col.mp
      (Matrix.stiefelMatrixSet_subset_unitColNormSet (Fin d) (Fin r) hU)) j
  have htr : ⟪U * Uᵀ, M⟫ = ∑ j : Fin r,
      ⟪(WithLp.toLp 2 (U.col j) : EuclideanSpace ℝ (Fin d)),
        M.toEuclideanLin (WithLp.toLp 2 (U.col j))⟫ := by
    rw [real_frobenius_inner_eq_trace, transpose_mul, transpose_transpose,
      Matrix.mul_assoc U Uᵀ M, Matrix.trace_mul_comm U (Uᵀ * M)]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
      PiLp.inner_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.col_apply,
      RCLike.inner_apply, conj_trivial]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
  rw [htr]
  calc (r : ℝ) * hM.eigenvalues₀
          ⟨Fintype.card (Fin d) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
      = ∑ _j : Fin r, hM.eigenvalues₀
          ⟨Fintype.card (Fin d) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ * 1 ^ 2 := by
        simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, one_pow, mul_one]
    _ ≤ ∑ j : Fin r, ⟪(WithLp.toLp 2 (U.col j) : EuclideanSpace ℝ (Fin d)),
          M.toEuclideanLin (WithLp.toLp 2 (U.col j))⟫ := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [← hcol_norm j]
        exact hM.eigenvalues₀_last_mul_norm_sq_le_inner_toEuclideanLin _

/-- **Square-root trace Lipschitz bound (`lem:Lip_constants`, inequality (20))**: for any positive
semidefinite matrix $M \in \mathbb{R}^{d \times d}$ with $\sigma_{\min}(M) > 0$, $0 < r$, and
$U, U' \in \mathcal{M}$,
$$\left|\sqrt{\langle U U^\top, M \rangle} - \sqrt{\langle U' U'^\top, M \rangle}\right| \le
\frac{\sigma_{\max}(M)}{\sqrt{\sigma_{\min}(M)}}\,\|U - U'\|_F.$$ -/
theorem abs_sqrt_inner_mul_transpose_sub_le {d r : ℕ} (hd : 0 < d) (hr : 0 < r)
    {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.PosSemidef)
    (hmin_pos : 0 < hM.isHermitian.eigenvalues₀
      ⟨Fintype.card (Fin d) - 1,
        Nat.sub_lt (by rw [Fintype.card_fin]; exact hd) Nat.one_pos⟩)
    {U U' : Matrix (Fin d) (Fin r) ℝ}
    (hU : U ∈ Matrix.stiefelMatrixSet (Fin d) (Fin r))
    (hU' : U' ∈ Matrix.stiefelMatrixSet (Fin d) (Fin r)) :
    |Real.sqrt ⟪U * Uᵀ, M⟫ - Real.sqrt ⟪U' * U'ᵀ, M⟫| ≤
      ((hM.isHermitian.eigenvalues₀ ⟨0, by rw [Fintype.card_fin]; exact hd⟩) /
        Real.sqrt (hM.isHermitian.eigenvalues₀
          ⟨Fintype.card (Fin d) - 1,
            Nat.sub_lt (by rw [Fintype.card_fin]; exact hd) Nat.one_pos⟩)) * ‖U - U'‖ := by
  set lamMax := hM.isHermitian.eigenvalues₀ ⟨0, by rw [Fintype.card_fin]; exact hd⟩
  set lamMin := hM.isHermitian.eigenvalues₀
    ⟨Fintype.card (Fin d) - 1, Nat.sub_lt (by rw [Fintype.card_fin]; exact hd) Nat.one_pos⟩
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have ha_pos : 0 < (r : ℝ) * lamMin := mul_pos hr_pos hmin_pos
  have hx_ge : (r : ℝ) * lamMin ≤ ⟪U * Uᵀ, M⟫ :=
    mul_eigenvalues₀_last_le_inner_mul_transpose hd hM.isHermitian hU
  have hy_ge : (r : ℝ) * lamMin ≤ ⟪U' * U'ᵀ, M⟫ :=
    mul_eigenvalues₀_last_le_inner_mul_transpose hd hM.isHermitian hU'
  have hsx : Real.sqrt ((r : ℝ) * lamMin) ≤ Real.sqrt ⟪U * Uᵀ, M⟫ := Real.sqrt_le_sqrt hx_ge
  have hsy : Real.sqrt ((r : ℝ) * lamMin) ≤ Real.sqrt ⟪U' * U'ᵀ, M⟫ := Real.sqrt_le_sqrt hy_ge
  have hdenom_pos : 0 < Real.sqrt ⟪U * Uᵀ, M⟫ + Real.sqrt ⟪U' * U'ᵀ, M⟫ := by
    linarith [Real.sqrt_pos.mpr ha_pos]
  have hsq_diff : (Real.sqrt ⟪U * Uᵀ, M⟫ - Real.sqrt ⟪U' * U'ᵀ, M⟫) *
      (Real.sqrt ⟪U * Uᵀ, M⟫ + Real.sqrt ⟪U' * U'ᵀ, M⟫) = ⟪U * Uᵀ, M⟫ - ⟪U' * U'ᵀ, M⟫ := by
    calc (Real.sqrt ⟪U * Uᵀ, M⟫ - Real.sqrt ⟪U' * U'ᵀ, M⟫) *
          (Real.sqrt ⟪U * Uᵀ, M⟫ + Real.sqrt ⟪U' * U'ᵀ, M⟫)
        = Real.sqrt ⟪U * Uᵀ, M⟫ ^ 2 - Real.sqrt ⟪U' * U'ᵀ, M⟫ ^ 2 := by ring
      _ = ⟪U * Uᵀ, M⟫ - ⟪U' * U'ᵀ, M⟫ := by
        rw [Real.sq_sqrt (ha_pos.le.trans hx_ge), Real.sq_sqrt (ha_pos.le.trans hy_ge)]
  have habs_div : |Real.sqrt ⟪U * Uᵀ, M⟫ - Real.sqrt ⟪U' * U'ᵀ, M⟫| ≤
      |⟪U * Uᵀ, M⟫ - ⟪U' * U'ᵀ, M⟫| / (2 * Real.sqrt ((r : ℝ) * lamMin)) := by
    have h2 : 2 * Real.sqrt ((r : ℝ) * lamMin) ≤
        Real.sqrt ⟪U * Uᵀ, M⟫ + Real.sqrt ⟪U' * U'ᵀ, M⟫ := by linarith
    have hdiv_ge : 1 ≤ (Real.sqrt ⟪U * Uᵀ, M⟫ + Real.sqrt ⟪U' * U'ᵀ, M⟫) /
        (2 * Real.sqrt ((r : ℝ) * lamMin)) :=
      (one_le_div (by positivity)).mpr h2
    calc |Real.sqrt ⟪U * Uᵀ, M⟫ - Real.sqrt ⟪U' * U'ᵀ, M⟫|
        ≤ |Real.sqrt ⟪U * Uᵀ, M⟫ - Real.sqrt ⟪U' * U'ᵀ, M⟫| *
            ((Real.sqrt ⟪U * Uᵀ, M⟫ + Real.sqrt ⟪U' * U'ᵀ, M⟫) /
              (2 * Real.sqrt ((r : ℝ) * lamMin))) :=
          le_mul_of_one_le_right (abs_nonneg _) hdiv_ge
      _ = |⟪U * Uᵀ, M⟫ - ⟪U' * U'ᵀ, M⟫| / (2 * Real.sqrt ((r : ℝ) * lamMin)) := by
          rw [mul_div_assoc', ← abs_of_pos hdenom_pos, ← abs_mul, hsq_diff]
  have htr_lip := abs_inner_mul_transpose_sub_le hd hM hU hU'
  have hsqrt_prod : Real.sqrt ((r : ℝ) * lamMin) = Real.sqrt r * Real.sqrt lamMin :=
    Real.sqrt_mul hr_pos.le lamMin
  have hsqr_ne : Real.sqrt r ≠ 0 := (Real.sqrt_pos.mpr hr_pos).ne'
  have hsqmin_ne : Real.sqrt lamMin ≠ 0 := (Real.sqrt_pos.mpr hmin_pos).ne'
  calc |Real.sqrt ⟪U * Uᵀ, M⟫ - Real.sqrt ⟪U' * U'ᵀ, M⟫|
      ≤ |⟪U * Uᵀ, M⟫ - ⟪U' * U'ᵀ, M⟫| / (2 * Real.sqrt ((r : ℝ) * lamMin)) := habs_div
    _ ≤ (2 * Real.sqrt r * lamMax * ‖U - U'‖) / (2 * Real.sqrt ((r : ℝ) * lamMin)) :=
        div_le_div_of_nonneg_right htr_lip (by positivity)
    _ = (lamMax / Real.sqrt lamMin) * ‖U - U'‖ := by
        rw [hsqrt_prod]
        field_simp [hsqr_ne, hsqmin_ne]

end TraceAndSqrtLipschitz

/-! ### 5. Explicit Lipschitz Constant and Subgradient Norm Bounds (`lem:F_Lip`) -/

section LipschitzConstant

/-- Maximum eigenvalue $\lambda_{\max}(S)$ of a real symmetric matrix
$S \in \mathbb{R}^{d\times d}$. -/
@[expose] def symmEigMax {d : ℕ} (hd : 0 < d) {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.IsHermitian) : ℝ :=
  hS.eigenvalues₀ ⟨0, by rw [Fintype.card_fin]; exact hd⟩

/-- Definitional expansion of `symmEigMax`. -/
theorem symmEigMax_def {d : ℕ} (hd : 0 < d) {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.IsHermitian) :
    symmEigMax hd hS = hS.eigenvalues₀ ⟨0, by rw [Fintype.card_fin]; exact hd⟩ := rfl

/-- Evaluation lemma for `symmEigMax`. -/
@[simp, grind =]
theorem symmEigMax_apply {d : ℕ} (hd : 0 < d) {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.IsHermitian) :
    symmEigMax hd hS = hS.eigenvalues₀ ⟨0, by rw [Fintype.card_fin]; exact hd⟩ := rfl

/-- Minimum eigenvalue $\lambda_{\min}(S)$ of a real symmetric matrix
$S \in \mathbb{R}^{d\times d}$. -/
@[expose] def symmEigMin {d : ℕ} (hd : 0 < d) {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.IsHermitian) : ℝ :=
  hS.eigenvalues₀ ⟨Fintype.card (Fin d) - 1,
    Nat.sub_lt (by rw [Fintype.card_fin]; exact hd) Nat.one_pos⟩

/-- Definitional expansion of `symmEigMin`. -/
theorem symmEigMin_def {d : ℕ} (hd : 0 < d) {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.IsHermitian) :
    symmEigMin hd hS = hS.eigenvalues₀ ⟨Fintype.card (Fin d) - 1,
      Nat.sub_lt (by rw [Fintype.card_fin]; exact hd) Nat.one_pos⟩ := rfl

/-- Evaluation lemma for `symmEigMin`. -/
@[simp, grind =]
theorem symmEigMin_apply {d : ℕ} (hd : 0 < d) {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.IsHermitian) :
    symmEigMin hd hS = hS.eigenvalues₀ ⟨Fintype.card (Fin d) - 1,
      Nat.sub_lt (by rw [Fintype.card_fin]; exact hd) Nat.one_pos⟩ := rfl

/-- Explicit Lipschitz constant $L$ for the reparametrized objective $F$ on the complement Stiefel
manifold $\mathcal{M} = \mathrm{St}(d, d - k)$ (`eq:Lip_constant`, lines 349–350). -/
@[expose] def complementLipConst {d : ℕ} (hd : 0 < d) (k : ℕ) (p : Fin 2 → ℝ)
    (M : Fin 2 → Matrix (Fin d) (Fin d) ℝ) (eps : Fin 2 → ℝ) (lam : ℝ)
    (hM : ∀ a : Fin 2, (M a).IsHermitian) : ℝ :=
  let t0 := (2 * |p 0 + lam| * Real.sqrt (eps 0)) *
    (symmEigMax hd (hM 0) / Real.sqrt (symmEigMin hd (hM 0)))
  let t1 := (2 * |p 1 + lam| * Real.sqrt (eps 1)) *
    (symmEigMax hd (hM 1) / Real.sqrt (symmEigMin hd (hM 1)))
  let v0 := (2 * |p 0 - lam| * Real.sqrt (eps 0)) *
    (symmEigMax hd (hM 0) / Real.sqrt (symmEigMin hd (hM 0)))
  let v1 := (2 * |p 1 - lam| * Real.sqrt (eps 1)) *
    (symmEigMax hd (hM 1) / Real.sqrt (symmEigMin hd (hM 1)))
  let hC0 := isHermitian_reparamCost p M lam 0 hM
  let hC1 := isHermitian_reparamCost p M lam 1 hM
  let c0 := 2 * Real.sqrt (d - k) * max |symmEigMax hd hC0| |symmEigMin hd hC0|
  let c1 := 2 * Real.sqrt (d - k) * max |symmEigMax hd hC1| |symmEigMin hd hC1|
  max (max (max t0 t1) (max v0 v1)) (max c0 c1)

/-- Definitional expansion of `complementLipConst`. -/
theorem complementLipConst_def {d : ℕ} (hd : 0 < d) (k : ℕ) (p : Fin 2 → ℝ)
    (M : Fin 2 → Matrix (Fin d) (Fin d) ℝ) (eps : Fin 2 → ℝ) (lam : ℝ)
    (hM : ∀ a : Fin 2, (M a).IsHermitian) :
    complementLipConst hd k p M eps lam hM =
      max (max
        (max ((2 * |p 0 + lam| * Real.sqrt (eps 0)) *
              (symmEigMax hd (hM 0) / Real.sqrt (symmEigMin hd (hM 0))))
            ((2 * |p 1 + lam| * Real.sqrt (eps 1)) *
              (symmEigMax hd (hM 1) / Real.sqrt (symmEigMin hd (hM 1)))))
        (max ((2 * |p 0 - lam| * Real.sqrt (eps 0)) *
              (symmEigMax hd (hM 0) / Real.sqrt (symmEigMin hd (hM 0))))
            ((2 * |p 1 - lam| * Real.sqrt (eps 1)) *
              (symmEigMax hd (hM 1) / Real.sqrt (symmEigMin hd (hM 1))))))
        (max (2 * Real.sqrt (d - k) *
              max |symmEigMax hd (isHermitian_reparamCost p M lam 0 hM)|
                |symmEigMin hd (isHermitian_reparamCost p M lam 0 hM)|)
            (2 * Real.sqrt (d - k) *
              max |symmEigMax hd (isHermitian_reparamCost p M lam 1 hM)|
                |symmEigMin hd (isHermitian_reparamCost p M lam 1 hM)|)) := rfl

/-- Evaluation lemma for `complementLipConst`. -/
@[simp, grind =]
theorem complementLipConst_apply {d : ℕ} (hd : 0 < d) (k : ℕ) (p : Fin 2 → ℝ)
    (M : Fin 2 → Matrix (Fin d) (Fin d) ℝ) (eps : Fin 2 → ℝ) (lam : ℝ)
    (hM : ∀ a : Fin 2, (M a).IsHermitian) :
    complementLipConst hd k p M eps lam hM =
      max (max
        (max ((2 * |p 0 + lam| * Real.sqrt (eps 0)) *
              (symmEigMax hd (hM 0) / Real.sqrt (symmEigMin hd (hM 0))))
            ((2 * |p 1 + lam| * Real.sqrt (eps 1)) *
              (symmEigMax hd (hM 1) / Real.sqrt (symmEigMin hd (hM 1)))))
        (max ((2 * |p 0 - lam| * Real.sqrt (eps 0)) *
              (symmEigMax hd (hM 0) / Real.sqrt (symmEigMin hd (hM 0))))
            ((2 * |p 1 - lam| * Real.sqrt (eps 1)) *
              (symmEigMax hd (hM 1) / Real.sqrt (symmEigMin hd (hM 1))))))
        (max (2 * Real.sqrt (d - k) *
              max |symmEigMax hd (isHermitian_reparamCost p M lam 0 hM)|
                |symmEigMin hd (isHermitian_reparamCost p M lam 0 hM)|)
            (2 * Real.sqrt (d - k) *
              max |symmEigMax hd (isHermitian_reparamCost p M lam 1 hM)|
                |symmEigMin hd (isHermitian_reparamCost p M lam 1 hM)|)) := rfl

private lemma theta_term_le_complementLipConst {d : ℕ} (hd : 0 < d) (k : ℕ) (p : Fin 2 → ℝ)
    (M : Fin 2 → Matrix (Fin d) (Fin d) ℝ) (eps : Fin 2 → ℝ) (lam : ℝ)
    (hM : ∀ b : Fin 2, (M b).IsHermitian) (a : Fin 2) :
    (2 * |p a + lam| * Real.sqrt (eps a)) *
        (symmEigMax hd (hM a) / Real.sqrt (symmEigMin hd (hM a))) ≤
      complementLipConst hd k p M eps lam hM := by
  rw [complementLipConst_apply]
  fin_cases a
  · exact le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
  · exact le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))

private lemma vartheta_term_le_complementLipConst {d : ℕ} (hd : 0 < d) (k : ℕ) (p : Fin 2 → ℝ)
    (M : Fin 2 → Matrix (Fin d) (Fin d) ℝ) (eps : Fin 2 → ℝ) (lam : ℝ)
    (hM : ∀ b : Fin 2, (M b).IsHermitian) (a : Fin 2) :
    (2 * |p a - lam| * Real.sqrt (eps a)) *
        (symmEigMax hd (hM a) / Real.sqrt (symmEigMin hd (hM a))) ≤
      complementLipConst hd k p M eps lam hM := by
  rw [complementLipConst_apply]
  fin_cases a
  · exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))
  · exact le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))

private lemma cost_term_le_complementLipConst {d : ℕ} (hd : 0 < d) (k : ℕ) (p : Fin 2 → ℝ)
    (M : Fin 2 → Matrix (Fin d) (Fin d) ℝ) (eps : Fin 2 → ℝ) (lam : ℝ)
    (hM : ∀ b : Fin 2, (M b).IsHermitian) (a : Fin 2) :
    2 * Real.sqrt (d - k) *
        max |symmEigMax hd (isHermitian_reparamCost p M lam a hM)|
          |symmEigMin hd (isHermitian_reparamCost p M lam a hM)| ≤
      complementLipConst hd k p M eps lam hM := by
  rw [complementLipConst_apply]
  fin_cases a
  · exact le_trans (le_max_left _ _) (le_max_right _ _)
  · exact le_trans (le_max_right _ _) (le_max_right _ _)

/-- Nonnegativity of `complementLipConst`. -/
theorem complementLipConst_nonneg {d : ℕ} (hd : 0 < d) (k : ℕ) (p : Fin 2 → ℝ)
    (M : Fin 2 → Matrix (Fin d) (Fin d) ℝ) (eps : Fin 2 → ℝ) (lam : ℝ)
    (hM : ∀ a : Fin 2, (M a).IsHermitian) :
    0 ≤ complementLipConst hd k p M eps lam hM := by
  rw [complementLipConst_apply]
  refine le_trans ?_ (le_max_right _ _)
  refine le_trans ?_ (le_max_left _ _)
  exact mul_nonneg (by positivity) (le_trans (abs_nonneg _) (le_max_left _ _))

/-- Strict positivity $L > 0$ of `complementLipConst` whenever $k < d$, $M_0, M_1 \succ 0$, and
$p \in \Delta_1$ ($p_0, p_1 \ge 0$ with $p_0 + p_1 > 0$) (`lem:F_Lip`, line 346). -/
theorem complementLipConst_pos {d k : ℕ} (hkd : k < d) (p : Fin 2 → ℝ)
    (M : Fin 2 → Matrix (Fin d) (Fin d) ℝ) (eps : Fin 2 → ℝ) (lam : ℝ)
    (hM_pd : ∀ a : Fin 2, (M a).PosDef)
    (hp_nonneg : ∀ a : Fin 2, 0 ≤ p a) (hp_pos : 0 < p 0 + p 1)
    (hM : ∀ a : Fin 2, (M a).IsHermitian := fun a ↦ (hM_pd a).isHermitian) :
    0 < complementLipConst (Nat.zero_lt_of_lt hkd) k p M eps lam hM := by
  have hd : 0 < d := Nat.zero_lt_of_lt hkd
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  let idxMax : Fin (Fintype.card (Fin d)) := ⟨0, Fintype.card_pos⟩
  let idxMin : Fin (Fintype.card (Fin d)) :=
    ⟨Fintype.card (Fin d) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  let C0 := (p 0 + lam) • M 0 + (p (1 - 0) - lam) • M (1 - 0)
  let C1 := (p 1 + lam) • M 1 + (p (1 - 1) - lam) • M (1 - 1)
  have hsum_ne : C0 + C1 ≠ 0 := by
    have hsum_eq : C0 + C1 = (2 * p 0) • M 0 + (2 * p 1) • M 1 := by
      change ((p 0 + lam) • M 0 + (p (1 - 0) - lam) • M (1 - 0)) +
        ((p 1 + lam) • M 1 + (p (1 - 1) - lam) • M (1 - 1)) = (2 * p 0) • M 0 + (2 * p 1) • M 1
      have h10 : (1 : Fin 2) - 0 = 1 := rfl
      have h11 : (1 : Fin 2) - 1 = 0 := rfl
      rw [h10, h11]
      ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [hsum_eq]
    intro h0
    have hq0 : 0 < M 0 ⟨0, hd⟩ ⟨0, hd⟩ := by
      have hx : Finsupp.single (⟨0, hd⟩ : Fin d) (1 : ℝ) ≠ 0 :=
        Finsupp.single_ne_zero.mpr one_ne_zero
      have h := (hM_pd 0).2 hx
      simpa [Finsupp.sum_single_index] using h
    have hq1 : 0 < M 1 ⟨0, hd⟩ ⟨0, hd⟩ := by
      have hx : Finsupp.single (⟨0, hd⟩ : Fin d) (1 : ℝ) ≠ 0 :=
        Finsupp.single_ne_zero.mpr one_ne_zero
      have h := (hM_pd 1).2 hx
      simpa [Finsupp.sum_single_index] using h
    have hentry : (2 * p 0) * M 0 ⟨0, hd⟩ ⟨0, hd⟩ + (2 * p 1) * M 1 ⟨0, hd⟩ ⟨0, hd⟩ = 0 := by
      have h := congr_fun (congr_fun h0 ⟨0, hd⟩) ⟨0, hd⟩
      simpa only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul] using h
    have hp0_or_1 : 0 < p 0 ∨ 0 < p 1 := by
      by_contra hnot; push Not at hnot; linarith
    rcases hp0_or_1 with hp0 | hp1
    · nlinarith [hp_nonneg 1]
    · nlinarith [hp_nonneg 0]
  have hC_ne : C0 ≠ 0 ∨ C1 ≠ 0 := by
    by_contra hboth; push Not at hboth; exact hsum_ne (by rw [hboth.1, hboth.2, add_zero])
  have hspec_pos : ∀ a : Fin 2,
      ((p a + lam) • M a + (p (1 - a) - lam) • M (1 - a)) ≠ 0 →
      0 < max |symmEigMax hd (isHermitian_reparamCost p M lam a hM)|
        |symmEigMin hd (isHermitian_reparamCost p M lam a hM)| := by
    intro a hCa_ne
    set Ca := (p a + lam) • M a + (p (1 - a) - lam) • M (1 - a)
    set hCa := isHermitian_reparamCost p M lam a hM
    by_contra hle
    have hle' : max |symmEigMax hd hCa| |symmEigMin hd hCa| ≤ 0 := not_lt.mp hle
    have hmax0 : hCa.eigenvalues₀ idxMax = 0 :=
      abs_eq_zero.mp (le_antisymm ((le_max_left _ _).trans hle') (abs_nonneg _))
    have hmin0 : hCa.eigenvalues₀ idxMin = 0 :=
      abs_eq_zero.mp (le_antisymm ((le_max_right _ _).trans hle') (abs_nonneg _))
    have hall0 : ∀ i : Fin (Fintype.card (Fin d)), hCa.eigenvalues₀ i = 0 := fun i ↦ by
      have h1 : hCa.eigenvalues₀ i ≤ hCa.eigenvalues₀ idxMax :=
        hCa.eigenvalues₀_antitone (Fin.zero_le i)
      have h2 : hCa.eigenvalues₀ idxMin ≤ hCa.eigenvalues₀ i :=
        hCa.eigenvalues₀_antitone
          (show i ≤ idxMin by rw [Fin.le_def]; dsimp [idxMin]; have := i.isLt; omega)
      linarith
    have hT := isSymmetric_toEuclideanLin_iff.mpr hCa
    let eigB := hT.eigenvectorBasis finrank_euclideanSpace
    refine hCa_ne ?_
    ext i j
    let ej : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single j 1
    have hlin0 : Ca.toEuclideanLin ej = 0 := by
      rw [← eigB.sum_repr ej, map_sum]
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      rw [map_smul, hT.apply_eigenvectorBasis finrank_euclideanSpace m]
      have hm0 : hT.eigenvalues finrank_euclideanSpace m = 0 := hall0 m
      simp only [hm0, map_zero, zero_smul, smul_zero]
    have hi := congr_arg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) hlin0
    simpa [Ca, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, ej,
      EuclideanSpace.single] using hi
  have hr_pos : 0 < Real.sqrt (d - k) := Real.sqrt_pos.mpr (sub_pos.mpr (Nat.cast_lt.mpr hkd))
  rw [complementLipConst_apply]
  refine lt_of_lt_of_le ?_ (le_max_right _ _)
  rcases hC_ne with hC0 | hC1
  · exact lt_of_lt_of_le (mul_pos (mul_pos two_pos hr_pos) (hspec_pos 0 hC0)) (le_max_left _ _)
  · exact lt_of_lt_of_le (mul_pos (mul_pos two_pos hr_pos) (hspec_pos 1 hC1)) (le_max_right _ _)

private lemma abs_max_sub_max_le (a b c d : ℝ) : |max a b - max c d| ≤ max |a - c| |b - d| := by
  rw [abs_le]
  have ha := abs_le.mp (le_max_left |a - c| |b - d|)
  have hb := abs_le.mp (le_max_right |a - c| |b - d|)
  refine ⟨?_, ?_⟩
  · have : max c d ≤ max a b + max |a - c| |b - d| :=
      max_le (by linarith [le_max_left a b]) (by linarith [le_max_right a b])
    linarith
  · have : max a b ≤ max c d + max |a - c| |b - d| :=
      max_le (by linarith [le_max_left c d]) (by linarith [le_max_right c d])
    linarith

private lemma mul_abs_sub_le_of_mul_le {c x y q d L : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hxy : |x - y| ≤ q * d) (hL : c * q ≤ L) : c * |x - y| ≤ L * d := by
  calc c * |x - y| ≤ c * (q * d) := mul_le_mul_of_nonneg_left hxy hc
    _ = (c * q) * d := by ring
    _ ≤ L * d := mul_le_mul_of_nonneg_right hL hd

/-- **Lipschitz continuity of $F$ on the complement Stiefel manifold (`lem:F_Lip`, lines 345–353,
proof lines 638–647)**: for $k < d$, $M_0, M_1 \succ 0$, and $\varepsilon_0, \varepsilon_1 \ge 0$,
$F$ is Lipschitz continuous on $\mathcal{M} = \mathrm{St}(d, d - k)$ with Lipschitz constant
$3 L$, where $L = \text{complementLipConst}$. -/
theorem complementObj_lipschitzOnWith {d k : ℕ} (hkd : k < d) (p : Fin 2 → ℝ)
    (M : Fin 2 → Matrix (Fin d) (Fin d) ℝ) (eps : Fin 2 → ℝ) (lam : ℝ)
    (hM_pd : ∀ a : Fin 2, (M a).PosDef) (_heps : ∀ a : Fin 2, 0 ≤ eps a)
    (hM : ∀ a : Fin 2, (M a).IsHermitian := fun a ↦ (hM_pd a).isHermitian) :
    LipschitzOnWith
      (Real.toNNReal (3 * complementLipConst (Nat.zero_lt_of_lt hkd) k p M eps lam hM))
      (complementObj p M eps lam) (Matrix.stiefelMatrixSet (Fin d) (Fin (d - k))) := by
  have hd : 0 < d := Nat.zero_lt_of_lt hkd
  have hr : 0 < d - k := Nat.sub_pos_of_lt hkd
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  let idxMin : Fin (Fintype.card (Fin d)) :=
    ⟨Fintype.card (Fin d) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  have hmin_pos : ∀ a : Fin 2, 0 < (hM a).eigenvalues₀ idxMin := fun a ↦ by
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin d)))
    rw [← (hM a).eigenvalues_apply_equivOfCardEq idxMin]
    exact (hM_pd a).eigenvalues_pos (e idxMin)
  set L := complementLipConst hd k p M eps lam hM
  have hL_nn : 0 ≤ 3 * L :=
    mul_nonneg (by positivity) (complementLipConst_nonneg hd k p M eps lam hM)
  have hbranch : ∀ a : Fin 2, ∀ U ∈ Matrix.stiefelMatrixSet (Fin d) (Fin (d - k)),
      ∀ U' ∈ Matrix.stiefelMatrixSet (Fin d) (Fin (d - k)),
      |complementSubObj p M eps lam a U - complementSubObj p M eps lam a U'| ≤
        (3 * L) * ‖U - U'‖ := by
    intro a U hU U' hU'
    have hs1 := abs_sqrt_inner_mul_transpose_sub_le hd hr (hM_pd a).posSemidef (hmin_pos a) hU hU'
    have hs2 := abs_sqrt_inner_mul_transpose_sub_le hd hr (hM_pd (1 - a)).posSemidef
      (hmin_pos (1 - a)) hU hU'
    have htr := abs_inner_mul_transpose_sub_le_of_isHermitian hd
      (isHermitian_reparamCost p M lam a hM) hU hU'
    have hdiff : complementSubObj p M eps lam a U - complementSubObj p M eps lam a U' =
        (2 * |p a + lam| * Real.sqrt (eps a)) *
          (Real.sqrt ⟪U * Uᵀ, M a⟫ - Real.sqrt ⟪U' * U'ᵀ, M a⟫) +
        (2 * |p (1 - a) - lam| * Real.sqrt (eps (1 - a))) *
          (Real.sqrt ⟪U * Uᵀ, M (1 - a)⟫ - Real.sqrt ⟪U' * U'ᵀ, M (1 - a)⟫) +
        (⟪U * Uᵀ, (p a + lam) • M a + (p (1 - a) - lam) • M (1 - a)⟫ -
          ⟪U' * U'ᵀ, (p a + lam) • M a + (p (1 - a) - lam) • M (1 - a)⟫) := by
      rw [complementSubObj_apply, complementSubObj_apply]; ring
    have hnn1 : |2 * |p a + lam| * Real.sqrt (eps a)| = 2 * |p a + lam| * Real.sqrt (eps a) :=
      abs_of_nonneg (by positivity)
    have hnn2 : |2 * |p (1 - a) - lam| * Real.sqrt (eps (1 - a))| =
        2 * |p (1 - a) - lam| * Real.sqrt (eps (1 - a)) := abs_of_nonneg (by positivity)
    have habs : |complementSubObj p M eps lam a U - complementSubObj p M eps lam a U'| ≤
        (2 * |p a + lam| * Real.sqrt (eps a)) *
          |Real.sqrt ⟪U * Uᵀ, M a⟫ - Real.sqrt ⟪U' * U'ᵀ, M a⟫| +
        (2 * |p (1 - a) - lam| * Real.sqrt (eps (1 - a))) *
          |Real.sqrt ⟪U * Uᵀ, M (1 - a)⟫ - Real.sqrt ⟪U' * U'ᵀ, M (1 - a)⟫| +
        |⟪U * Uᵀ, (p a + lam) • M a + (p (1 - a) - lam) • M (1 - a)⟫ -
          ⟪U' * U'ᵀ, (p a + lam) • M a + (p (1 - a) - lam) • M (1 - a)⟫| := by
      rw [hdiff]
      have htri := (abs_add_le
        ((2 * |p a + lam| * Real.sqrt (eps a)) *
            (Real.sqrt ⟪U * Uᵀ, M a⟫ - Real.sqrt ⟪U' * U'ᵀ, M a⟫) +
          (2 * |p (1 - a) - lam| * Real.sqrt (eps (1 - a))) *
            (Real.sqrt ⟪U * Uᵀ, M (1 - a)⟫ - Real.sqrt ⟪U' * U'ᵀ, M (1 - a)⟫))
        (⟪U * Uᵀ, (p a + lam) • M a + (p (1 - a) - lam) • M (1 - a)⟫ -
          ⟪U' * U'ᵀ, (p a + lam) • M a + (p (1 - a) - lam) • M (1 - a)⟫)).trans
        (add_le_add (abs_add_le _ _) le_rfl)
      rwa [abs_mul (2 * |p a + lam| * Real.sqrt (eps a)),
        abs_mul (2 * |p (1 - a) - lam| * Real.sqrt (eps (1 - a))), hnn1, hnn2] at htri
    have hb1 := mul_abs_sub_le_of_mul_le (by positivity) (norm_nonneg _) hs1
      (theta_term_le_complementLipConst hd k p M eps lam hM a)
    have hb2 := mul_abs_sub_le_of_mul_le (by positivity) (norm_nonneg _) hs2
      (vartheta_term_le_complementLipConst hd k p M eps lam hM (1 - a))
    have hb3 : |⟪U * Uᵀ, (p a + lam) • M a + (p (1 - a) - lam) • M (1 - a)⟫ -
        ⟪U' * U'ᵀ, (p a + lam) • M a + (p (1 - a) - lam) • M (1 - a)⟫| ≤ L * ‖U - U'‖ := by
      have htr' : |⟪U * Uᵀ, (p a + lam) • M a + (p (1 - a) - lam) • M (1 - a)⟫ -
          ⟪U' * U'ᵀ, (p a + lam) • M a + (p (1 - a) - lam) • M (1 - a)⟫| ≤
          2 * Real.sqrt (d - k) *
            max |symmEigMax hd (isHermitian_reparamCost p M lam a hM)|
              |symmEigMin hd (isHermitian_reparamCost p M lam a hM)| * ‖U - U'‖ := by
        simpa only [symmEigMax_apply, symmEigMin_apply, Fintype.card_fin,
          Nat.cast_sub hkd.le] using htr
      exact htr'.trans (mul_le_mul_of_nonneg_right
        (cost_term_le_complementLipConst hd k p M eps lam hM a) (norm_nonneg _))
    linarith
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro U hU U' hU'
  rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ hL_nn, complementObj_apply,
    complementObj_apply]
  exact (abs_max_sub_max_le _ _ _ _).trans
    (max_le (hbranch 0 U hU U' hU') (hbranch 1 U hU U' hU'))

private lemma symmEigMin_pos_of_posDef {d : ℕ} (hd : 0 < d) {B : Matrix (Fin d) (Fin d) ℝ}
    (hB : B.PosDef) : 0 < symmEigMin hd hB.isHermitian := by
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  let idxMin : Fin (Fintype.card (Fin d)) :=
    ⟨Fintype.card (Fin d) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin d)))
  rw [symmEigMin_apply, ← hB.isHermitian.eigenvalues_apply_equivOfCardEq idxMin]
  exact hB.eigenvalues_pos (e idxMin)

private lemma div_sqrt_inner_le_of_norm_le {d k : ℕ} (hkd : k < d) {B : Matrix (Fin d) (Fin d) ℝ}
    (hB : B.PosDef) {U : Matrix (Fin d) (Fin (d - k)) ℝ}
    (hU : U ∈ Matrix.stiefelMatrixSet (Fin d) (Fin (d - k)))
    {A : Matrix (Fin d) (Fin (d - k)) ℝ} {r : ℝ} (hr0 : 0 ≤ r)
    (hA : ‖A‖ ≤ r * Real.sqrt (d - k)) :
    ‖A‖ / Real.sqrt ⟪U * Uᵀ, B⟫ ≤
      r / Real.sqrt (symmEigMin (Nat.zero_lt_of_lt hkd) hB.isHermitian) := by
  have hd : 0 < d := Nat.zero_lt_of_lt hkd
  have hmin_pos := symmEigMin_pos_of_posDef hd hB
  have hr_pos : (0 : ℝ) < (d - k : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr hkd)
  have hlow := mul_eigenvalues₀_last_le_inner_mul_transpose hd hB.isHermitian hU
  dsimp only [symmEigMin] at hlow ⊢
  rw [Nat.cast_sub hkd.le] at hlow
  have hsq_low : Real.sqrt (d - k) * Real.sqrt (symmEigMin hd hB.isHermitian) ≤
      Real.sqrt ⟪U * Uᵀ, B⟫ := by
    rw [← Real.sqrt_mul hr_pos.le]; exact Real.sqrt_le_sqrt hlow
  have hsq_low_pos : 0 < Real.sqrt (d - k) * Real.sqrt (symmEigMin hd hB.isHermitian) :=
    mul_pos (Real.sqrt_pos.mpr hr_pos) (Real.sqrt_pos.mpr hmin_pos)
  have hsqr_ne : Real.sqrt (d - k) ≠ 0 := (Real.sqrt_pos.mpr hr_pos).ne'
  calc ‖A‖ / Real.sqrt ⟪U * Uᵀ, B⟫
      ≤ (r * Real.sqrt (d - k)) / Real.sqrt ⟪U * Uᵀ, B⟫ :=
        div_le_div_of_nonneg_right hA (Real.sqrt_nonneg _)
    _ ≤ (r * Real.sqrt (d - k)) / (Real.sqrt (d - k) * Real.sqrt (symmEigMin hd hB.isHermitian)) :=
        div_le_div_of_nonneg_left (mul_nonneg hr0 (Real.sqrt_nonneg _)) hsq_low_pos hsq_low
    _ = r / Real.sqrt (symmEigMin hd hB.isHermitian) := by field_simp [hsqr_ne]

private lemma norm_mul_div_sqrt_inner_le {d k : ℕ} (hkd : k < d) {B : Matrix (Fin d) (Fin d) ℝ}
    (hB : B.PosDef) {U : Matrix (Fin d) (Fin (d - k)) ℝ}
    (hU : U ∈ Matrix.stiefelMatrixSet (Fin d) (Fin (d - k))) :
    ‖B * U‖ / Real.sqrt ⟪U * Uᵀ, B⟫ ≤
      symmEigMax (Nat.zero_lt_of_lt hkd) hB.isHermitian /
        Real.sqrt (symmEigMin (Nat.zero_lt_of_lt hkd) hB.isHermitian) := by
  have hd : 0 < d := Nat.zero_lt_of_lt hkd
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  have hnorm_U : ‖U‖ = Real.sqrt (d - k) := by
    simpa only [Fintype.card_fin, Nat.cast_sub hkd.le] using
      Matrix.frobenius_norm_of_mem_stiefelMatrixSet hU
  have hR : max |symmEigMax hd hB.isHermitian| |symmEigMin hd hB.isHermitian| =
      symmEigMax hd hB.isHermitian := by
    rw [symmEigMax_apply, symmEigMin_apply,
      abs_of_nonneg (hB.posSemidef.eigenvalues₀_nonneg _),
      abs_of_nonneg (hB.posSemidef.eigenvalues₀_nonneg _)]
    exact max_eq_left (hB.isHermitian.eigenvalues₀_antitone (Fin.zero_le _))
  have hmul := norm_isHermitian_mul_le hd hB.isHermitian U
  dsimp only [symmEigMax, symmEigMin] at hR ⊢
  rw [hR, hnorm_U] at hmul
  exact div_sqrt_inner_le_of_norm_le hkd hB hU (hB.posSemidef.eigenvalues₀_nonneg _) hmul

private lemma norm_complProj_mul_div_sqrt_inner_le {d k : ℕ} (hkd : k < d)
    {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.PosDef) {U : Matrix (Fin d) (Fin (d - k)) ℝ}
    (hU : U ∈ Matrix.stiefelMatrixSet (Fin d) (Fin (d - k))) :
    ‖((1 : Matrix (Fin d) (Fin d) ℝ) - U * Uᵀ) * (B * U)‖ / Real.sqrt ⟪U * Uᵀ, B⟫ ≤
      (1 / 2 : ℝ) * (symmEigMax (Nat.zero_lt_of_lt hkd) hB.isHermitian /
        Real.sqrt (symmEigMin (Nat.zero_lt_of_lt hkd) hB.isHermitian)) := by
  have hd : 0 < d := Nat.zero_lt_of_lt hkd
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  let idxMin : Fin (Fintype.card (Fin d)) :=
    ⟨Fintype.card (Fin d) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  have hmin_pos := symmEigMin_pos_of_posDef hd hB
  have hnorm_U : ‖U‖ = Real.sqrt (d - k) := by
    simpa only [Fintype.card_fin, Nat.cast_sub hkd.le] using
      Matrix.frobenius_norm_of_mem_stiefelMatrixSet hU
  have hUtU : Uᵀ * U = 1 :=
    Matrix.isOrthonormalCols_iff.mp (Matrix.mem_stiefelMatrixSet_iff.mp hU)
  have hproj_U : ((1 : Matrix (Fin d) (Fin d) ℝ) - U * Uᵀ) * U = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hUtU, Matrix.mul_one, sub_self]
  set lamMax := symmEigMax hd hB.isHermitian
  set lamMin := symmEigMin hd hB.isHermitian
  let c : ℝ := (lamMax + lamMin) / 2
  let rad : ℝ := (lamMax - lamMin) / 2
  have hlam_le : lamMin ≤ lamMax := hB.isHermitian.eigenvalues₀_antitone (Fin.zero_le _)
  have hrad_nn : 0 ≤ rad := by dsimp only [rad]; linarith
  have hshift_U_mat : (B - c • (1 : Matrix (Fin d) (Fin d) ℝ)) * U = B * U - c • U := by
    rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul]
  have hshift_eq : ((1 : Matrix (Fin d) (Fin d) ℝ) - U * Uᵀ) * (B * U) =
      ((1 : Matrix (Fin d) (Fin d) ℝ) - U * Uᵀ) *
        ((B - c • (1 : Matrix (Fin d) (Fin d) ℝ)) * U) := by
    rw [hshift_U_mat, Matrix.mul_sub, Matrix.mul_smul, hproj_U, smul_zero, sub_zero]
  have hshift_U : ‖(B - c • (1 : Matrix (Fin d) (Fin d) ℝ)) * U‖ ≤ rad * Real.sqrt (d - k) := by
    have hT := isSymmetric_toEuclideanLin_iff.mpr hB.isHermitian
    let eigB := hT.eigenvectorBasis finrank_euclideanSpace
    have hmul := norm_mul_le_of_eigenbasis (S := B - c • (1 : Matrix (Fin d) (Fin d) ℝ))
      eigB (fun j ↦ hB.isHermitian.eigenvalues₀ j - c)
      (fun j ↦ by
        rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply c _ (eigB j),
          Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply,
          hT.apply_eigenvectorBasis finrank_euclideanSpace j, sub_smul]; rfl)
      hrad_nn (fun j ↦ by
        have hlo : lamMin ≤ hB.isHermitian.eigenvalues₀ j :=
          hB.isHermitian.eigenvalues₀_antitone
            (by rw [Fin.le_def]; dsimp [idxMin]; have := j.isLt; omega)
        have hhi : hB.isHermitian.eigenvalues₀ j ≤ lamMax :=
          hB.isHermitian.eigenvalues₀_antitone (Fin.zero_le j)
        rw [abs_le]; dsimp only [c, rad]; constructor <;> linarith) U
    rwa [hnorm_U] at hmul
  have hnum : ‖((1 : Matrix (Fin d) (Fin d) ℝ) - U * Uᵀ) * (B * U)‖ ≤
      rad * Real.sqrt (d - k) := by
    rw [hshift_eq]; exact (norm_complProj_mul_le hU _).trans hshift_U
  calc ‖((1 : Matrix (Fin d) (Fin d) ℝ) - U * Uᵀ) * (B * U)‖ / Real.sqrt ⟪U * Uᵀ, B⟫
      ≤ rad / Real.sqrt lamMin := div_sqrt_inner_le_of_norm_le hkd hB hU hrad_nn hnum
    _ ≤ (1 / 2 : ℝ) * (lamMax / Real.sqrt lamMin) := by
        dsimp only [rad]
        have hdiv := div_le_div_of_nonneg_right (show lamMax - lamMin ≤ lamMax by linarith)
          (Real.sqrt_nonneg lamMin)
        linarith [div_right_comm (lamMax - lamMin) 2 (Real.sqrt lamMin)]

private lemma norm_cost_mul_le {d k : ℕ} (hkd : k < d) (p : Fin 2 → ℝ)
    (M : Fin 2 → Matrix (Fin d) (Fin d) ℝ) (eps : Fin 2 → ℝ) (lam : ℝ)
    (hM : ∀ b : Fin 2, (M b).IsHermitian) {U : Matrix (Fin d) (Fin (d - k)) ℝ}
    (hU : U ∈ Matrix.stiefelMatrixSet (Fin d) (Fin (d - k))) (a : Fin 2) :
    ‖(2 : ℝ) • (((p a + lam) • M a + (p (1 - a) - lam) • M (1 - a)) * U)‖ ≤
      complementLipConst (Nat.zero_lt_of_lt hkd) k p M eps lam hM := by
  have hd : 0 < d := Nat.zero_lt_of_lt hkd
  have hnorm_U : ‖U‖ = Real.sqrt (d - k) := by
    simpa only [Fintype.card_fin, Nat.cast_sub hkd.le] using
      Matrix.frobenius_norm_of_mem_stiefelMatrixSet hU
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  have hmul := norm_isHermitian_mul_le hd (isHermitian_reparamCost p M lam a hM) U
  rw [hnorm_U] at hmul
  calc 2 * ‖((p a + lam) • M a + (p (1 - a) - lam) • M (1 - a)) * U‖
      ≤ 2 * (max |symmEigMax hd (isHermitian_reparamCost p M lam a hM)|
          |symmEigMin hd (isHermitian_reparamCost p M lam a hM)| * Real.sqrt (d - k)) :=
        mul_le_mul_of_nonneg_left hmul (by positivity)
    _ = 2 * Real.sqrt (d - k) *
          max |symmEigMax hd (isHermitian_reparamCost p M lam a hM)|
            |symmEigMin hd (isHermitian_reparamCost p M lam a hM)| := by ring
    _ ≤ complementLipConst hd k p M eps lam hM :=
        cost_term_le_complementLipConst hd k p M eps lam hM a

private lemma norm_sqrt_term_le {d k : ℕ} (hkd : k < d) {B : Matrix (Fin d) (Fin d) ℝ}
    (hB : B.PosDef) {U : Matrix (Fin d) (Fin (d - k)) ℝ}
    (hU : U ∈ Matrix.stiefelMatrixSet (Fin d) (Fin (d - k))) {c L : ℝ} (hc : 0 ≤ c)
    (hL : c * (symmEigMax (Nat.zero_lt_of_lt hkd) hB.isHermitian /
      Real.sqrt (symmEigMin (Nat.zero_lt_of_lt hkd) hB.isHermitian)) ≤ L) :
    ‖(c / Real.sqrt ⟪U * Uᵀ, B⟫) • (B * U)‖ ≤ L := by
  rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div, mul_div_assoc]
  exact (mul_le_mul_of_nonneg_left (norm_mul_div_sqrt_inner_le hkd hB hU) hc).trans hL

private lemma norm_complProj_sqrt_term_le {d k : ℕ} (hkd : k < d) {B : Matrix (Fin d) (Fin d) ℝ}
    (hB : B.PosDef) {U : Matrix (Fin d) (Fin (d - k)) ℝ}
    (hU : U ∈ Matrix.stiefelMatrixSet (Fin d) (Fin (d - k))) {c L : ℝ} (hc : 0 ≤ c)
    (hL : c * (symmEigMax (Nat.zero_lt_of_lt hkd) hB.isHermitian /
      Real.sqrt (symmEigMin (Nat.zero_lt_of_lt hkd) hB.isHermitian)) ≤ L) :
    ‖((1 : Matrix (Fin d) (Fin d) ℝ) - U * Uᵀ) * ((c / Real.sqrt ⟪U * Uᵀ, B⟫) • (B * U))‖ ≤
      (1 / 2 : ℝ) * L := by
  rw [Matrix.mul_smul, norm_smul, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div,
    mul_div_assoc]
  have h1 := mul_le_mul_of_nonneg_left (norm_complProj_mul_div_sqrt_inner_le hkd hB hU) hc
  have h2 := mul_le_mul_of_nonneg_left hL (show (0 : ℝ) ≤ 1 / 2 by positivity)
  linarith

/-- Frobenius norm bound for `euclideanSubgrad` on `Matrix.stiefelMatrixSet (Fin d) (Fin (d - k))`:
`‖euclideanSubgrad p M eps lam U‖ ≤ 3 * complementLipConst ...`. -/
theorem norm_euclideanSubgrad_le {d k : ℕ} (hkd : k < d) (p : Fin 2 → ℝ)
    (M : Fin 2 → Matrix (Fin d) (Fin d) ℝ) (eps : Fin 2 → ℝ) (lam : ℝ)
    (hM_pd : ∀ a : Fin 2, (M a).PosDef) {U : Matrix (Fin d) (Fin (d - k)) ℝ}
    (hU : U ∈ Matrix.stiefelMatrixSet (Fin d) (Fin (d - k)))
    (hM : ∀ a : Fin 2, (M a).IsHermitian := fun a ↦ (hM_pd a).isHermitian) :
    ‖euclideanSubgrad p M eps lam U‖ ≤
      3 * complementLipConst (Nat.zero_lt_of_lt hkd) k p M eps lam hM := by
  have hd : 0 < d := Nat.zero_lt_of_lt hkd
  set L := complementLipConst hd k p M eps lam hM
  set a := activeBranch p M eps lam U
  have hb1 := norm_sqrt_term_le hkd (hM_pd a) hU (by positivity)
    (theta_term_le_complementLipConst hd k p M eps lam hM a)
  have hb2 := norm_sqrt_term_le hkd (hM_pd (1 - a)) hU (by positivity)
    (vartheta_term_le_complementLipConst hd k p M eps lam hM (1 - a))
  have hb3 := norm_cost_mul_le hkd p M eps lam hM hU a
  rw [euclideanSubgrad_apply]
  dsimp only [a] at hb1 hb2 hb3 ⊢
  calc ‖_ + _ + _‖ ≤ ‖_ + _‖ + ‖_‖ := norm_add_le _ _
    _ ≤ (‖_‖ + ‖_‖) + ‖_‖ := add_le_add (norm_add_le _ _) le_rfl
    _ ≤ (L + L) + L := add_le_add (add_le_add hb1 hb2) hb3
    _ = 3 * L := by ring

/-- Sharp Frobenius norm bound for `riemannianSubgrad` on
`Matrix.stiefelMatrixSet (Fin d) (Fin (d - k))`:
`‖riemannianSubgrad p M eps lam U‖ ≤ 2 * complementLipConst ...`. -/
theorem norm_riemannianSubgrad_le {d k : ℕ} (hkd : k < d) (p : Fin 2 → ℝ)
    (M : Fin 2 → Matrix (Fin d) (Fin d) ℝ) (eps : Fin 2 → ℝ) (lam : ℝ)
    (hM_pd : ∀ a : Fin 2, (M a).PosDef) {U : Matrix (Fin d) (Fin (d - k)) ℝ}
    (hU : U ∈ Matrix.stiefelMatrixSet (Fin d) (Fin (d - k)))
    (hM : ∀ a : Fin 2, (M a).IsHermitian := fun a ↦ (hM_pd a).isHermitian) :
    ‖riemannianSubgrad p M eps lam U‖ ≤
      2 * complementLipConst (Nat.zero_lt_of_lt hkd) k p M eps lam hM := by
  have hd : 0 < d := Nat.zero_lt_of_lt hkd
  set L := complementLipConst hd k p M eps lam hM
  set a := activeBranch p M eps lam U
  have hb1 := norm_complProj_sqrt_term_le hkd (hM_pd a) hU (by positivity)
    (theta_term_le_complementLipConst hd k p M eps lam hM a)
  have hb2 := norm_complProj_sqrt_term_le hkd (hM_pd (1 - a)) hU (by positivity)
    (vartheta_term_le_complementLipConst hd k p M eps lam hM (1 - a))
  have hb3 : ‖((1 : Matrix (Fin d) (Fin d) ℝ) - U * Uᵀ) *
      ((2 : ℝ) • (((p a + lam) • M a + (p (1 - a) - lam) • M (1 - a)) * U))‖ ≤ L :=
    (norm_complProj_mul_le hU _).trans (norm_cost_mul_le hkd p M eps lam hM hU a)
  rw [riemannianSubgrad_apply, euclideanSubgrad_apply, Matrix.mul_add, Matrix.mul_add]
  dsimp only [a] at hb1 hb2 hb3 ⊢
  calc ‖_ + _ + _‖ ≤ ‖_ + _‖ + ‖_‖ := norm_add_le _ _
    _ ≤ (‖_‖ + ‖_‖) + ‖_‖ := add_le_add (norm_add_le _ _) le_rfl
    _ ≤ ((1 / 2 : ℝ) * L + (1 / 2 : ℝ) * L) + L := add_le_add (add_le_add hb1 hb2) hb3
    _ = 2 * L := by ring

end LipschitzConstant

end Papers.arxiv_2202_03071
