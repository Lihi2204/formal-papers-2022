module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Casey Garner, Gilad Lerman, Shuzhong Zhang,
   "Cubic-Regularized Newton for Spectral Constrained Matrix Optimization and its Application to
   Fairness", arXiv:2209.01229 (v1), https://arxiv.org/abs/2209.01229. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_01229.MatrixCalculus
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.PosDef
public import TauCeti.Analysis.Matrix.Eigenvalues.Basic
public import TauCeti.Analysis.Matrix.L2OpNorm

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Vectorized Subspace Bases and Minimum Eigenvalue Theory

This module formalizes under standard Lean axioms the second-order $\epsilon$-stationarity
criterion, minimum eigenvalue theory for real symmetric matrices, the orthonormal-basis
implementation reduction of the cubic-regularized Newton matrix subproblem, and the
vectorized subspace basis theorem together with the explicit $3 \times 3$ symmetric basis
example.

## Main declarations

- `Papers.arxiv_2209_01229.IsSecondOrderStationary`: second-order $\epsilon$-stationarity.
- `Papers.arxiv_2209_01229.minSymmEigenvalue`,
  `Papers.arxiv_2209_01229.forall_mul_norm_sq_le_dotProduct_iff_le_minSymmEigenvalue`,
  `Papers.arxiv_2209_01229.abs_minSymmEigenvalue_sub_le`,
  `Papers.arxiv_2209_01229.minSymmEigenvalue_pos_iff_posDef`: minimum symmetric eigenvalue,
  Rayleigh characterization, Weyl Lipschitz bound, and positive definiteness equivalence.
- `Papers.arxiv_2209_01229.matCubicSubproblemObj`,
  `Papers.arxiv_2209_01229.vecCubicSubproblemObj`,
  `Papers.arxiv_2209_01229.matCubicSubproblemObj_eq_vecCubicSubproblemObj`,
  `Papers.arxiv_2209_01229.isMinOn_matCubicSubproblemObj_iff`: orthonormal-basis reduction of
  the matrix cubic subproblem to $\mathbb{R}^d$.
- `Papers.arxiv_2209_01229.IsSubspaceVecBasis`,
  `Papers.arxiv_2209_01229.finrank_submodule_matrix_le`,
  `Papers.arxiv_2209_01229.exists_subspaceVecBasis`,
  `Papers.arxiv_2209_01229.subspaceVecBasis`,
  `Papers.arxiv_2209_01229.exampleSymm3BasisMatrix`: vectorized subspace basis theorem and
  explicit $9 \times 6$ orthonormal basis matrix for $\mathcal{S}^{3 \times 3}$.

## Source correspondence

Anchored to `arxiv_main.tex` (`arXiv:2209.01229v1`):

- Section 4 (lines 359–361): `IsSecondOrderStationary`.
- Section 5 (lines 400–421, Equations (15)–(16) and (18)): `matCubicSubproblemObj`,
  `vecCubicSubproblemObj`, `matCubicSubproblemObj_eq_vecCubicSubproblemObj`,
  `isMinOn_matCubicSubproblemObj_iff`.
- Appendix C (Theorem 13, Example 1, lines 1110–1205): `exists_subspaceVecBasis`,
  `exampleSymm3BasisMatrix`, `exampleSymm3BasisMatrix_spec`.
-/

public section

noncomputable section

open Filter Set Topology Metric
open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace

namespace Papers.arxiv_2209_01229

/-! ### Second-Order Stationarity and Minimum Eigenvalue of Symmetric Matrices -/

/-- Second-order $\epsilon$-stationarity of $X^* \in V$ for $F : V \to \mathbb{R}$:
$\epsilon > 0$, $\|\nabla F(X^*)\|_F \leq \epsilon$, and
$\langle \nabla^2 F(X^*)[H], H \rangle \geq -\sqrt{\epsilon} \|H\|_F^2$ for all $H \in V$. -/
@[expose, nolint defsWithUnderscore]
def IsSecondOrderStationary {n : ℕ} {V : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ)}
    (F : V → ℝ) (ε : ℝ) (X_star : V) : Prop :=
  0 < ε ∧ ‖matGrad F X_star‖ ≤ ε ∧
    ∀ H : V, -Real.sqrt ε * ‖H‖ ^ 2 ≤ ⟪matHessian F X_star H, H⟫_ℝ

/-- Unfolding identity for `IsSecondOrderStationary`. -/
theorem isSecondOrderStationary_def {n : ℕ} {V : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ)}
    (F : V → ℝ) (ε : ℝ) (X_star : V) :
    IsSecondOrderStationary F ε X_star =
      (0 < ε ∧ ‖matGrad F X_star‖ ≤ ε ∧
        ∀ H : V, -Real.sqrt ε * ‖H‖ ^ 2 ≤ ⟪matHessian F X_star H, H⟫_ℝ) := rfl

/-- Logical characterization of `IsSecondOrderStationary`. -/
@[simp, grind =]
theorem isSecondOrderStationary_iff {n : ℕ} {V : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ)}
    (F : V → ℝ) (ε : ℝ) (X_star : V) :
    IsSecondOrderStationary F ε X_star ↔
      0 < ε ∧ ‖matGrad F X_star‖ ≤ ε ∧
        ∀ H : V, -Real.sqrt ε * ‖H‖ ^ 2 ≤ ⟪matHessian F X_star H, H⟫_ℝ := Iff.rfl

lemma isHermitian_of_isSymm {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsSymm) : A.IsHermitian :=
  Matrix.isHermitian_iff_isSelfAdjoint.mpr <| by
    rw [IsSelfAdjoint, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hA

/-- Minimum eigenvalue $\lambda_{\min}(A)$ of a real symmetric $d \times d$ matrix ($d > 0$),
extracted as the last entry of Mathlib's decreasingly sorted eigenvalue list `eigenvalues₀`. -/
@[expose, nolint defsWithUnderscore]
def minSymmEigenvalue {d : ℕ} [NeZero d] (A : Matrix (Fin d) (Fin d) ℝ) (hA : A.IsSymm) : ℝ :=
  (isHermitian_of_isSymm hA).eigenvalues₀
    ⟨d - 1, by simpa only [Fintype.card_fin] using Nat.sub_lt (NeZero.pos d) one_pos⟩

/-- Unfolding identity for `minSymmEigenvalue`. -/
theorem minSymmEigenvalue_def {d : ℕ} [NeZero d] (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : A.IsSymm) :
    minSymmEigenvalue A hA =
      (isHermitian_of_isSymm hA).eigenvalues₀
        ⟨d - 1, by simpa only [Fintype.card_fin] using Nat.sub_lt (NeZero.pos d) one_pos⟩ := rfl

private theorem minSymmEigenvalue_le_eigenvalues₀ {d : ℕ} [NeZero d]
    (A : Matrix (Fin d) (Fin d) ℝ) (hA : A.IsSymm) (i : Fin (Fintype.card (Fin d))) :
    minSymmEigenvalue A hA ≤ (isHermitian_of_isSymm hA).eigenvalues₀ i := by
  rw [minSymmEigenvalue_def]
  apply (isHermitian_of_isSymm hA).eigenvalues₀_antitone
  change (i : ℕ) ≤ d - 1
  have hi : (i : ℕ) < d := by simpa only [Fintype.card_fin] using i.isLt
  omega

/-- Every eigenvalue $\lambda_i(A)$ of a real symmetric matrix satisfies
$\lambda_{\min}(A) \leq \lambda_i(A)$. -/
theorem minSymmEigenvalue_le_eigenvalues {d : ℕ} [NeZero d]
    (A : Matrix (Fin d) (Fin d) ℝ) (hA : A.IsSymm) (i : Fin d) :
    minSymmEigenvalue A hA ≤ (isHermitian_of_isSymm hA).eigenvalues i :=
  minSymmEigenvalue_le_eigenvalues₀ A hA _

private lemma minSymmEigenvalue_eq_eigenvalues_last {d : ℕ} [NeZero d]
    (A : Matrix (Fin d) (Fin d) ℝ) (hA : A.IsSymm) :
    minSymmEigenvalue A hA =
      (isHermitian_of_isSymm hA).eigenvalues
        (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin d)))
          ⟨d - 1, by simpa only [Fintype.card_fin] using Nat.sub_lt (NeZero.pos d) one_pos⟩) := by
  rw [minSymmEigenvalue_def, Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq]

/-- There exists a unit vector $z \in \mathbb{R}^d$ attaining the minimum Rayleigh quotient
$z^\top A z = \lambda_{\min}(A)$. -/
theorem exists_unit_dotProduct_mulVec_eq_minSymmEigenvalue {d : ℕ} [NeZero d]
    (A : Matrix (Fin d) (Fin d) ℝ) (hA : A.IsSymm) :
    ∃ z : EuclideanSpace ℝ (Fin d), ‖z‖ = 1 ∧
      z.ofLp ⬝ᵥ (A *ᵥ z.ofLp) = minSymmEigenvalue A hA := by
  let hH := isHermitian_of_isSymm hA
  let k : Fin d := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin d)))
    ⟨d - 1, by simpa only [Fintype.card_fin] using Nat.sub_lt (NeZero.pos d) one_pos⟩
  let z : EuclideanSpace ℝ (Fin d) := hH.eigenvectorBasis k
  refine ⟨z, hH.eigenvectorBasis.norm_eq_one k, ?_⟩
  have hmul : A *ᵥ z.ofLp = hH.eigenvalues k • z.ofLp := hH.mulVec_eigenvectorBasis k
  have hnorm : z.ofLp ⬝ᵥ z.ofLp = 1 := by
    have hn : ‖z‖ = 1 := hH.eigenvectorBasis.norm_eq_one k
    have hsq : z.ofLp ⬝ᵥ z.ofLp = ‖z‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    rw [hsq, hn, one_pow]
  rw [hmul, dotProduct_smul, smul_eq_mul, hnorm, mul_one]
  exact (minSymmEigenvalue_eq_eigenvalues_last A hA).symm

/-- Rayleigh-quotient characterization of the minimum eigenvalue:
$(\forall z \in \mathbb{R}^d,\, c \|z\|^2 \leq z^\top A z) \iff c \leq \lambda_{\min}(A)$. -/
theorem forall_mul_norm_sq_le_dotProduct_iff_le_minSymmEigenvalue {d : ℕ} [NeZero d]
    (A : Matrix (Fin d) (Fin d) ℝ) (hA : A.IsSymm) (c : ℝ) :
    (∀ z : EuclideanSpace ℝ (Fin d), c * ‖z‖ ^ 2 ≤ z.ofLp ⬝ᵥ (A *ᵥ z.ofLp)) ↔
      c ≤ minSymmEigenvalue A hA := by
  constructor
  · intro h
    obtain ⟨z, hz1, hz_eq⟩ := exists_unit_dotProduct_mulVec_eq_minSymmEigenvalue A hA
    simpa only [hz1, one_pow, mul_one, hz_eq] using h z
  · intro hc z
    let hH := isHermitian_of_isSymm hA
    let b := hH.eigenvectorBasis
    have hquad : z.ofLp ⬝ᵥ (A *ᵥ z.ofLp) =
        ∑ i : Fin d, hH.eigenvalues i * ‖b.repr z i‖ ^ 2 := by
      have hinner : z.ofLp ⬝ᵥ (A *ᵥ z.ofLp) = RCLike.re ⟪A.toEuclideanLin z, z⟫_ℝ := by
        rw [RCLike.re_to_real, real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct,
          star_trivial]
        change z.ofLp ⬝ᵥ (A *ᵥ z.ofLp) = (A.toEuclideanLin z).ofLp ⬝ᵥ z.ofLp
        rw [Matrix.toLpLin_apply, dotProduct_comm]
      rw [hinner]
      refine LinearMap.re_inner_apply_self_eq_sum_of_eigenbasis A.toEuclideanLin b (fun i ↦ ?_) z
      apply WithLp.ofLp_injective 2
      change (A.toEuclideanLin (b i)).ofLp = (hH.eigenvalues i • b i).ofLp
      rw [Matrix.toLpLin_apply, WithLp.ofLp_smul]
      exact hH.mulVec_eigenvectorBasis i
    have hsum_norm : ∑ i : Fin d, ‖b.repr z i‖ ^ 2 = ‖z‖ ^ 2 := by
      simp_rw [b.repr_apply_apply]
      exact b.sum_sq_norm_inner_right z
    rw [hquad, ← hsum_norm, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    exact mul_le_mul_of_nonneg_right (hc.trans (minSymmEigenvalue_le_eigenvalues A hA i))
      (sq_nonneg _)

/-- Lower Rayleigh bound at `minSymmEigenvalue`:
$\lambda_{\min}(A) \|z\|^2 \leq z^\top A z$ for all $z \in \mathbb{R}^d$. -/
theorem minSymmEigenvalue_mul_norm_sq_le_dotProduct {d : ℕ} [NeZero d]
    (A : Matrix (Fin d) (Fin d) ℝ) (hA : A.IsSymm) (z : EuclideanSpace ℝ (Fin d)) :
    minSymmEigenvalue A hA * ‖z‖ ^ 2 ≤ z.ofLp ⬝ᵥ (A *ᵥ z.ofLp) :=
  (forall_mul_norm_sq_le_dotProduct_iff_le_minSymmEigenvalue A hA
    (minSymmEigenvalue A hA)).mpr le_rfl z

/-- Weyl perturbation bound for `minSymmEigenvalue`:
$|\lambda_{\min}(A) - \lambda_{\min}(B)| \leq \|A - B\|_2$. -/
theorem abs_minSymmEigenvalue_sub_le {d : ℕ} [NeZero d]
    (A B : Matrix (Fin d) (Fin d) ℝ) (hA : A.IsSymm) (hB : B.IsSymm) :
    |minSymmEigenvalue A hA - minSymmEigenvalue B hB| ≤
      ‖(A - B).toEuclideanLin.toContinuousLinearMap‖ := by
  have hweyl := open scoped Matrix.Norms.L2Operator in
    (isHermitian_of_isSymm hA).abs_eigenvalues₀_sub_le_norm (isHermitian_of_isSymm hB)
      ⟨d - 1, by simpa only [Fintype.card_fin] using Nat.sub_lt (NeZero.pos d) one_pos⟩
  have hnorm : open scoped Matrix.Norms.L2Operator in
      ‖A - B‖ = ‖(A - B).toEuclideanLin.toContinuousLinearMap‖ := by
    rw [← Matrix.l2_opNorm_toEuclideanCLM]; rfl
  change |minSymmEigenvalue A hA - minSymmEigenvalue B hB| ≤
    ‖(A - B).toEuclideanLin.toContinuousLinearMap‖
  rw [← hnorm]; exact hweyl

/-- `0 < minSymmEigenvalue A hA` iff $A$ is positive definite. -/
theorem minSymmEigenvalue_pos_iff_posDef {d : ℕ} [NeZero d]
    (A : Matrix (Fin d) (Fin d) ℝ) (hA : A.IsSymm) :
    0 < minSymmEigenvalue A hA ↔ A.PosDef := by
  let hH := isHermitian_of_isSymm hA
  rw [hH.posDef_iff_eigenvalues_pos]
  constructor
  · intro hpos i
    exact hpos.trans_le (minSymmEigenvalue_le_eigenvalues A hA i)
  · intro hpos
    rw [minSymmEigenvalue_eq_eigenvalues_last]
    exact hpos _

/-- `0 ≤ minSymmEigenvalue A hA` iff $A$ is positive semidefinite. -/
theorem minSymmEigenvalue_nonneg_iff_posSemidef {d : ℕ} [NeZero d]
    (A : Matrix (Fin d) (Fin d) ℝ) (hA : A.IsSymm) :
    0 ≤ minSymmEigenvalue A hA ↔ A.PosSemidef := by
  let hH := isHermitian_of_isSymm hA
  rw [hH.posSemidef_iff_eigenvalues_nonneg]
  constructor
  · intro hnn i
    exact hnn.trans (minSymmEigenvalue_le_eigenvalues A hA i)
  · intro hnn
    rw [minSymmEigenvalue_eq_eigenvalues_last]
    exact hnn _

/-- Loewner monotonicity of `minSymmEigenvalue` under operator-norm perturbations:
if $\|A - B\|_2 \leq r$, then $\lambda_{\min}(A) \geq \lambda_{\min}(B) - r$. -/
theorem minSymmEigenvalue_sub_le_of_norm_sub_le {d : ℕ} [NeZero d]
    (A B : Matrix (Fin d) (Fin d) ℝ) (hA : A.IsSymm) (hB : B.IsSymm)
    {r : ℝ} (hr : ‖(B - A).toEuclideanLin.toContinuousLinearMap‖ ≤ r) :
    minSymmEigenvalue B hB - r ≤ minSymmEigenvalue A hA := by
  have habs := abs_minSymmEigenvalue_sub_le B A hB hA
  linarith [(abs_le.mp habs).2]

/-! ### Section 5 Orthonormal-Basis Implementation Reduction -/

/-- Objective function of the matrix cubic-regularized subproblem on a subspace $V$:
$\langle G, H \rangle + \frac{1}{2}\langle \mathcal{L}(H), H \rangle + \frac{M}{6}\|H\|_F^3$. -/
@[expose, nolint defsWithUnderscore]
def matCubicSubproblemObj {n : ℕ} {V : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ)}
    (G : V) (L_op : V →ₗ[ℝ] V) (M : ℝ) (H : V) : ℝ :=
  ⟪G, H⟫_ℝ + (1 / 2) * ⟪L_op H, H⟫_ℝ + (M / 6) * ‖H‖ ^ 3

/-- Unfolding identity for `matCubicSubproblemObj`. -/
theorem matCubicSubproblemObj_def {n : ℕ} {V : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ)}
    (G : V) (L_op : V →ₗ[ℝ] V) (M : ℝ) (H : V) :
    matCubicSubproblemObj G L_op M H =
      ⟪G, H⟫_ℝ + (1 / 2) * ⟪L_op H, H⟫_ℝ + (M / 6) * ‖H‖ ^ 3 := rfl

/-- Objective function of the vectorized cubic-regularized subproblem on $\mathbb{R}^d$:
$b^\top z + \frac{1}{2} z^\top A z + \frac{M}{6}\|z\|_2^3$. -/
@[expose, nolint defsWithUnderscore]
def vecCubicSubproblemObj {d : ℕ} (b : EuclideanSpace ℝ (Fin d))
    (A : Matrix (Fin d) (Fin d) ℝ) (M : ℝ) (z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  b.ofLp ⬝ᵥ z.ofLp + (1 / 2) * (z.ofLp ⬝ᵥ (A *ᵥ z.ofLp)) + (M / 6) * ‖z‖ ^ 3

/-- Unfolding identity for `vecCubicSubproblemObj`. -/
theorem vecCubicSubproblemObj_def {d : ℕ} (b : EuclideanSpace ℝ (Fin d))
    (A : Matrix (Fin d) (Fin d) ℝ) (M : ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    vecCubicSubproblemObj b A M z =
      b.ofLp ⬝ᵥ z.ofLp + (1 / 2) * (z.ofLp ⬝ᵥ (A *ᵥ z.ofLp)) + (M / 6) * ‖z‖ ^ 3 := rfl

/-- Coordinate vector $b \in \mathbb{R}^d$ with $b_i = \langle G, E_i \rangle$ relative to an
orthonormal basis $E$ of $V$. -/
@[expose, nolint defsWithUnderscore]
def basisSubproblemVec {n d : ℕ} {V : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ)}
    (E : OrthonormalBasis (Fin d) ℝ V) (G : V) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦ ⟪G, E i⟫_ℝ

/-- Unfolding identity for `basisSubproblemVec`. -/
theorem basisSubproblemVec_apply {n d : ℕ} {V : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ)}
    (E : OrthonormalBasis (Fin d) ℝ V) (G : V) (i : Fin d) :
    (basisSubproblemVec E G).ofLp i = ⟪G, E i⟫_ℝ := rfl

/-- Matrix $A \in \mathbb{R}^{d \times d}$ with $A_{ij} = \langle \mathcal{L}(E_i), E_j \rangle$
relative to an orthonormal basis $E$ of $V$. -/
@[expose, nolint defsWithUnderscore]
def basisSubproblemMat {n d : ℕ} {V : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ)}
    (E : OrthonormalBasis (Fin d) ℝ V) (L_op : V →ₗ[ℝ] V) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ ⟪L_op (E i), E j⟫_ℝ

/-- Unfolding identity for `basisSubproblemMat`. -/
@[simp, grind =]
theorem basisSubproblemMat_apply {n d : ℕ} {V : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ)}
    (E : OrthonormalBasis (Fin d) ℝ V) (L_op : V →ₗ[ℝ] V) (i j : Fin d) :
    basisSubproblemMat E L_op i j = ⟪L_op (E i), E j⟫_ℝ := rfl

private lemma norm_orthonormalBasis_repr_symm {n d : ℕ} {V : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ)}
    (E : OrthonormalBasis (Fin d) ℝ V) (z : EuclideanSpace ℝ (Fin d)) :
    ‖E.repr.symm z‖ = ‖z‖ := E.repr.symm.norm_map z

/-- Basis expansion of the linear term:
$\langle G, \sum_i z_i E_i \rangle = \sum_i z_i \langle G, E_i \rangle$. -/
theorem inner_orthonormalBasis_repr_symm {n d : ℕ} {V : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ)}
    (E : OrthonormalBasis (Fin d) ℝ V) (G : V) (z : EuclideanSpace ℝ (Fin d)) :
    ⟪G, E.repr.symm z⟫_ℝ = (basisSubproblemVec E G).ofLp ⬝ᵥ z.ofLp := by
  have hsum : E.repr.symm z = ∑ i : Fin d, z.ofLp i • E i := E.sum_repr_symm z |>.symm
  rw [hsum, inner_sum]
  simp only [dotProduct, basisSubproblemVec_apply, inner_smul_right, mul_comm]

/-- Basis expansion of the quadratic term:
$\langle \mathcal{L}(H), H \rangle = z^\top A z$ where
$A_{ij} = \langle \mathcal{L}(E_i), E_j \rangle$. -/
theorem inner_linear_orthonormalBasis_repr_symm {n d : ℕ}
    {V : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ)} (E : OrthonormalBasis (Fin d) ℝ V)
    (L_op : V →ₗ[ℝ] V) (z : EuclideanSpace ℝ (Fin d)) :
    ⟪L_op (E.repr.symm z), E.repr.symm z⟫_ℝ =
      z.ofLp ⬝ᵥ (basisSubproblemMat E L_op *ᵥ z.ofLp) := by
  have hsum : E.repr.symm z = ∑ i : Fin d, z.ofLp i • E i := E.sum_repr_symm z |>.symm
  rw [hsum, map_sum, sum_inner]
  simp only [map_smul, inner_sum, real_inner_smul_left, real_inner_smul_right, dotProduct,
    Matrix.mulVec, basisSubproblemMat_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Equality between the matrix cubic objective evaluated at $H = \sum_i z_i E_i$ and the
vectorized cubic objective on $\mathbb{R}^d$. -/
theorem matCubicSubproblemObj_eq_vecCubicSubproblemObj {n d : ℕ}
    {V : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ)} (E : OrthonormalBasis (Fin d) ℝ V)
    (G : V) (L_op : V →ₗ[ℝ] V) (M : ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    matCubicSubproblemObj G L_op M (E.repr.symm z) =
      vecCubicSubproblemObj (basisSubproblemVec E G) (basisSubproblemMat E L_op) M z := by
  rw [matCubicSubproblemObj_def, vecCubicSubproblemObj_def,
    inner_orthonormalBasis_repr_symm, inner_linear_orthonormalBasis_repr_symm,
    norm_orthonormalBasis_repr_symm]

/-- Global minimizer equivalence: $H = \sum_i z_i E_i$ globally minimizes the
matrix cubic subproblem iff $z$ globally minimizes the vectorized subproblem on $\mathbb{R}^d$. -/
theorem isMinOn_matCubicSubproblemObj_iff {n d : ℕ}
    {V : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ)} (E : OrthonormalBasis (Fin d) ℝ V)
    (G : V) (L_op : V →ₗ[ℝ] V) (M : ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    IsMinOn (matCubicSubproblemObj G L_op M) Set.univ (E.repr.symm z) ↔
      IsMinOn (vecCubicSubproblemObj (basisSubproblemVec E G) (basisSubproblemMat E L_op) M)
        Set.univ z := by
  simp only [isMinOn_univ_iff]
  constructor
  · intro h y
    rw [← matCubicSubproblemObj_eq_vecCubicSubproblemObj E G L_op M z,
      ← matCubicSubproblemObj_eq_vecCubicSubproblemObj E G L_op M y]
    exact h (E.repr.symm y)
  · intro h H
    rw [matCubicSubproblemObj_eq_vecCubicSubproblemObj E G L_op M z,
      ← E.repr.symm_apply_apply H, matCubicSubproblemObj_eq_vecCubicSubproblemObj E G L_op M]
    exact h (E.repr H)

/-! ### Vectorized Subspace Basis Theorem and $3 \times 3$ Symmetric Example -/

/-- Predicate asserting that $B \in \mathbb{R}^{n^2 \times d}$ has orthonormal columns
($B^\top B = I_d$) and column space equal to $\mathrm{vec}(V) \subseteq \mathbb{R}^{n^2}$. -/
@[expose, nolint defsWithUnderscore]
def IsSubspaceVecBasis {n d : ℕ} (V : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ))
    (B : Matrix (Fin n × Fin n) (Fin d) ℝ) : Prop :=
  Bᵀ * B = 1 ∧
    {v : Fin n × Fin n → ℝ | ∃ z : Fin d → ℝ, B *ᵥ z = v} =
      {v : Fin n × Fin n → ℝ | ∃ H : V, Matrix.vec (H : Matrix (Fin n) (Fin n) ℝ) = v}

/-- Unfolding identity for `IsSubspaceVecBasis`. -/
theorem isSubspaceVecBasis_def {n d : ℕ} (V : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ))
    (B : Matrix (Fin n × Fin n) (Fin d) ℝ) :
    IsSubspaceVecBasis V B =
      (Bᵀ * B = 1 ∧
        {v : Fin n × Fin n → ℝ | ∃ z : Fin d → ℝ, B *ᵥ z = v} =
          {v : Fin n × Fin n → ℝ | ∃ H : V, Matrix.vec (H : Matrix (Fin n) (Fin n) ℝ) = v}) :=
  rfl

/-- Dimension bound $\dim(V) \leq n^2$ for any matrix subspace
$V \subseteq \mathbb{R}^{n \times n}$. -/
theorem finrank_submodule_matrix_le {n : ℕ} (V : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ)) :
    Module.finrank ℝ V ≤ n ^ 2 := by
  have hle : Module.finrank ℝ V ≤ Module.finrank ℝ (Matrix (Fin n) (Fin n) ℝ) :=
    Submodule.finrank_le V
  have hfull : Module.finrank ℝ (Matrix (Fin n) (Fin n) ℝ) = n ^ 2 := by
    rw [Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one, sq]
  exact hle.trans_eq hfull

/-- Given any orthonormal basis $E$ of $V$, its vectorized columns form a matrix $B$ satisfying
`IsSubspaceVecBasis V B`. -/
@[expose, nolint defsWithUnderscore]
def subspaceVecBasisOfOrthonormalBasis {n d : ℕ}
    {V : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ)} (E : OrthonormalBasis (Fin d) ℝ V) :
    Matrix (Fin n × Fin n) (Fin d) ℝ :=
  Matrix.of fun ij k ↦ Matrix.vec (E k : Matrix (Fin n) (Fin n) ℝ) ij

/-- Unfolding identity for `subspaceVecBasisOfOrthonormalBasis`. -/
theorem subspaceVecBasisOfOrthonormalBasis_apply {n d : ℕ}
    {V : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ)} (E : OrthonormalBasis (Fin d) ℝ V)
    (ij : Fin n × Fin n) (k : Fin d) :
    subspaceVecBasisOfOrthonormalBasis E ij k = Matrix.vec (E k : Matrix (Fin n) (Fin n) ℝ) ij :=
  rfl

/-- Column-vector multiplication identity for `subspaceVecBasisOfOrthonormalBasis`:
$B z = \mathrm{vec}(\sum_k z_k E_k)$. -/
theorem subspaceVecBasisOfOrthonormalBasis_mulVec {n d : ℕ}
    {V : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ)} (E : OrthonormalBasis (Fin d) ℝ V)
    (z : Fin d → ℝ) :
    subspaceVecBasisOfOrthonormalBasis E *ᵥ z =
      Matrix.vec ((∑ k : Fin d, z k • E k : V) : Matrix (Fin n) (Fin n) ℝ) := by
  ext ij
  simp only [Matrix.mulVec, dotProduct, subspaceVecBasisOfOrthonormalBasis_apply,
    Submodule.coe_sum, SetLike.val_smul, Matrix.vec_sum, Matrix.vec_smul,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]

/-- Any orthonormal basis $E$ of $V$ induces an `IsSubspaceVecBasis V` matrix. -/
theorem isSubspaceVecBasis_of_orthonormalBasis {n d : ℕ}
    {V : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ)} (E : OrthonormalBasis (Fin d) ℝ V) :
    IsSubspaceVecBasis V (subspaceVecBasisOfOrthonormalBasis E) := by
  refine ⟨?_, ?_⟩
  · ext j k
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.transpose_apply, subspaceVecBasisOfOrthonormalBasis_apply]
    have hdot : (∑ ij : Fin n × Fin n,
        Matrix.vec (E j : Matrix (Fin n) (Fin n) ℝ) ij *
          Matrix.vec (E k : Matrix (Fin n) (Fin n) ℝ) ij) = ⟪E j, E k⟫_ℝ := by
      change Matrix.vec (E j : Matrix (Fin n) (Fin n) ℝ) ⬝ᵥ
          Matrix.vec (E k : Matrix (Fin n) (Fin n) ℝ) = ⟪E j, E k⟫_ℝ
      rw [Matrix.vec_dotProduct_vec, ← frobenius_real_inner_eq_trace, ← Submodule.coe_inner]
    rw [hdot, orthonormal_iff_ite.mp E.orthonormal j k]
  · ext v
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨∑ k : Fin d, z k • E k, (subspaceVecBasisOfOrthonormalBasis_mulVec E z).symm⟩
    · rintro ⟨H, rfl⟩
      refine ⟨fun k ↦ (E.repr H).ofLp k, ?_⟩
      rw [subspaceVecBasisOfOrthonormalBasis_mulVec]
      exact congrArg (fun M : V ↦ Matrix.vec (M : Matrix (Fin n) (Fin n) ℝ)) (E.sum_repr H)

/-- Canonical vectorized orthonormal basis matrix $B \in \mathbb{R}^{n^2 \times d}$ for
a matrix subspace $V \subseteq \mathbb{R}^{n \times n}$ of dimension $d = \mathrm{finrank}\, V$. -/
@[expose, nolint defsWithUnderscore]
def subspaceVecBasis {n : ℕ} (V : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ)) :
    Matrix (Fin n × Fin n) (Fin (Module.finrank ℝ V)) ℝ :=
  subspaceVecBasisOfOrthonormalBasis (stdOrthonormalBasis ℝ V)

/-- `subspaceVecBasis V` satisfies `IsSubspaceVecBasis V`. -/
theorem subspaceVecBasis_spec {n : ℕ} (V : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ)) :
    IsSubspaceVecBasis V (subspaceVecBasis V) :=
  isSubspaceVecBasis_of_orthonormalBasis (stdOrthonormalBasis ℝ V)

/-- Vectorized subspace basis theorem: for every matrix subspace
$V \subseteq \mathbb{R}^{n \times n}$ with $d = \dim(V)$, we have $d \leq n^2$ and there exists
$B \in \mathbb{R}^{n^2 \times d}$ with $B^\top B = I_d$ and
$\{B z : z \in \mathbb{R}^d\} = \{\mathrm{vec}(H) : H \in V\}$. -/
theorem exists_subspaceVecBasis {n : ℕ} (V : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ)) :
    Module.finrank ℝ V ≤ n ^ 2 ∧
      ∃ B : Matrix (Fin n × Fin n) (Fin (Module.finrank ℝ V)) ℝ, IsSubspaceVecBasis V B :=
  ⟨finrank_submodule_matrix_le V, subspaceVecBasis V, subspaceVecBasis_spec V⟩

/-- For any `B` satisfying `IsSubspaceVecBasis V B` and any $H \in V$, $\mathrm{vec}(H)$ is the
unique image $B z$ with $z = B^\top \mathrm{vec}(H)$. -/
theorem IsSubspaceVecBasis.existsUnique_coord {n d : ℕ}
    {V : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ)} {B : Matrix (Fin n × Fin n) (Fin d) ℝ}
    (hB : IsSubspaceVecBasis V B) (H : V) :
    ∃! z : Fin d → ℝ, B *ᵥ z = Matrix.vec (H : Matrix (Fin n) (Fin n) ℝ) := by
  have hmem : Matrix.vec (H : Matrix (Fin n) (Fin n) ℝ) ∈
      {v : Fin n × Fin n → ℝ | ∃ z : Fin d → ℝ, B *ᵥ z = v} := by
    rw [hB.2]
    exact ⟨H, rfl⟩
  obtain ⟨z, hz⟩ := hmem
  refine ⟨z, hz, fun y hy ↦ ?_⟩
  have hmul : Bᵀ *ᵥ (B *ᵥ y) = Bᵀ *ᵥ (B *ᵥ z) := by rw [hy, hz]
  simpa only [Matrix.mulVec_mulVec, hB.1, Matrix.one_mulVec] using hmul

/-- When $\mathrm{vec}(H) = B z$ with $B^\top B = I_d$, then $z = B^\top \mathrm{vec}(H)$. -/
theorem IsSubspaceVecBasis.coord_eq_transpose_mulVec {n d : ℕ}
    {V : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ)} {B : Matrix (Fin n × Fin n) (Fin d) ℝ}
    (hB : IsSubspaceVecBasis V B) {H : V} {z : Fin d → ℝ}
    (hz : B *ᵥ z = Matrix.vec (H : Matrix (Fin n) (Fin n) ℝ)) :
    z = Bᵀ *ᵥ Matrix.vec (H : Matrix (Fin n) (Fin n) ℝ) := by
  rw [← hz, Matrix.mulVec_mulVec, hB.1, Matrix.one_mulVec]

/-- Norm preservation $\|H\|_F = \|z\|_2$ whenever $\mathrm{vec}(H) = B z$ and
$B^\top B = I_d$. -/
theorem IsSubspaceVecBasis.norm_sub_eq_norm_of_mulVec {n d : ℕ}
    {V : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ)} {B : Matrix (Fin n × Fin n) (Fin d) ℝ}
    (hB : IsSubspaceVecBasis V B) {H : V} {z : EuclideanSpace ℝ (Fin d)}
    (hz : B *ᵥ z.ofLp = Matrix.vec (H : Matrix (Fin n) (Fin n) ℝ)) :
    ‖H‖ = ‖z‖ := by
  have hnormH : ‖H‖ ^ 2 = ‖z‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, submodule_inner_eq_trace,
      ← Matrix.vec_dotProduct_vec, ← hz, ← Matrix.dotProduct_transpose_mulVec,
      Matrix.mulVec_mulVec, hB.1, Matrix.one_mulVec]
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  exact (sq_eq_sq₀ (norm_nonneg H) (norm_nonneg z)).mp hnormH

/-- Orthonormal basis vectors $E_k \in V$ induced by the columns of a matrix $B$ satisfying
`IsSubspaceVecBasis V B`. -/
@[nolint defsWithUnderscore]
def IsSubspaceVecBasis.orthonormalBasis {n d : ℕ}
    {V : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ)} {B : Matrix (Fin n × Fin n) (Fin d) ℝ}
    (hB : IsSubspaceVecBasis V B) : OrthonormalBasis (Fin d) ℝ V := by
  classical
  let colVec (k : Fin d) : V :=
    Classical.choose ((hB.2 ▸ Set.mem_ofPred_eq.mpr ⟨Pi.single k (1 : ℝ), rfl⟩ :
      B *ᵥ Pi.single k (1 : ℝ) ∈ {v | ∃ H : V, Matrix.vec (H : Matrix (Fin n) (Fin n) ℝ) = v}))
  have hcol (k : Fin d) :
      Matrix.vec (colVec k : Matrix (Fin n) (Fin n) ℝ) = B *ᵥ Pi.single k 1 :=
    Classical.choose_spec
      ((hB.2 ▸ Set.mem_ofPred_eq.mpr ⟨Pi.single k (1 : ℝ), rfl⟩ :
        B *ᵥ Pi.single k (1 : ℝ) ∈
          {v | ∃ H : V, Matrix.vec (H : Matrix (Fin n) (Fin n) ℝ) = v}))
  have horth : Orthonormal ℝ colVec := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [submodule_inner_eq_trace, ← Matrix.vec_dotProduct_vec, hcol i, hcol j,
      ← Matrix.dotProduct_transpose_mulVec, Matrix.mulVec_mulVec, hB.1, Matrix.one_mulVec]
    simp only [dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, eq_comm]
  have hspan : ⊤ ≤ Submodule.span ℝ (Set.range colVec) := by
    intro H _
    obtain ⟨z, hz, -⟩ := hB.existsUnique_coord H
    have hH : H = ∑ k : Fin d, z k • colVec k := by
      apply Subtype.ext
      apply Matrix.vec_bijective.1
      rw [Submodule.coe_sum, Matrix.vec_sum]
      simp_rw [SetLike.val_smul, Matrix.vec_smul, hcol]
      rw [← hz]
      ext ij
      simp [Matrix.mulVec, dotProduct, mul_comm]
    rw [hH]
    exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  exact OrthonormalBasis.mk horth hspan

/-- The column matrix of `hB.orthonormalBasis` satisfies `B *ᵥ Pi.single k 1 = vec (E k)`. -/
theorem IsSubspaceVecBasis.vec_orthonormalBasis {n d : ℕ}
    {V : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ)} {B : Matrix (Fin n × Fin n) (Fin d) ℝ}
    (hB : IsSubspaceVecBasis V B) (k : Fin d) :
    Matrix.vec (hB.orthonormalBasis k : Matrix (Fin n) (Fin n) ℝ) = B *ᵥ Pi.single k 1 := by
  classical
  have hspec := Classical.choose_spec
    ((hB.2 ▸ Set.mem_ofPred_eq.mpr ⟨Pi.single k (1 : ℝ), rfl⟩ :
      B *ᵥ Pi.single k (1 : ℝ) ∈
        {v | ∃ H : V, Matrix.vec (H : Matrix (Fin n) (Fin n) ℝ) = v}))
  simpa only [IsSubspaceVecBasis.orthonormalBasis, OrthonormalBasis.coe_mk] using hspec

/-- Explicit $9 \times 6$ orthonormal basis matrix $B$ for the $6$-dimensional symmetric subspace
$\mathcal{S}^{3 \times 3}$. -/
@[nolint defsWithUnderscore]
def exampleSymm3BasisMatrix : Matrix (Fin 9) (Fin 6) ℝ :=
  let s : ℝ := Real.sqrt 2 / 2
  Matrix.of ![
    ![1, 0, 0, 0, 0, 0],
    ![0, s, 0, 0, 0, 0],
    ![0, 0, s, 0, 0, 0],
    ![0, s, 0, 0, 0, 0],
    ![0, 0, 0, 1, 0, 0],
    ![0, 0, 0, 0, s, 0],
    ![0, 0, s, 0, 0, 0],
    ![0, 0, 0, 0, s, 0],
    ![0, 0, 0, 0, 0, 1]]

private lemma sqrt2_half_sq_add :
    (Real.sqrt 2 / 2) * (Real.sqrt 2 / 2) + (Real.sqrt 2 / 2) * (Real.sqrt 2 / 2) = 1 := by
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  linarith

private lemma exampleSymm3BasisMatrix_mulVec_apply (z : Fin 6 → ℝ) (k : Fin 9) :
    (exampleSymm3BasisMatrix *ᵥ z) k =
      match k.val with
      | 0 => z 0
      | 1 => (Real.sqrt 2 / 2) * z 1
      | 2 => (Real.sqrt 2 / 2) * z 2
      | 3 => (Real.sqrt 2 / 2) * z 1
      | 4 => z 3
      | 5 => (Real.sqrt 2 / 2) * z 4
      | 6 => (Real.sqrt 2 / 2) * z 2
      | 7 => (Real.sqrt 2 / 2) * z 4
      | 8 => z 5
      | _ => 0 := by
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_six]
  fin_cases k <;> simp [exampleSymm3BasisMatrix, mul_comm]

private lemma exampleSymm3BasisMatrix_mul_transpose :
    exampleSymm3BasisMatrixᵀ * exampleSymm3BasisMatrix = 1 := by
  have hs : (Real.sqrt 2 / 2) * (Real.sqrt 2 / 2) + (Real.sqrt 2 / 2) * (Real.sqrt 2 / 2) = 1 :=
    sqrt2_half_sq_add
  have hsum : ∀ f : Fin 9 → ℝ, (∑ x : Fin 9, f x) =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 := fun f ↦ by
    rw [Fin.sum_univ_succ, Fin.sum_univ_eight]
    dsimp [Fin.succ]
    ring
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply, hsum]
  fin_cases i <;> fin_cases j <;> simp [exampleSymm3BasisMatrix, hs]

private def symm3BasisMat (k : Fin 6) : symmSubmodule 3 :=
  let s : ℝ := Real.sqrt 2 / 2
  match k with
  | 0 => ⟨Matrix.of ![![1, 0, 0], ![0, 0, 0], ![0, 0, 0]], by
      rw [mem_symmSubmodule_iff]; ext i j; fin_cases i <;> fin_cases j <;> rfl⟩
  | 1 => ⟨Matrix.of ![![0, s, 0], ![s, 0, 0], ![0, 0, 0]], by
      rw [mem_symmSubmodule_iff]; ext i j; fin_cases i <;> fin_cases j <;> rfl⟩
  | 2 => ⟨Matrix.of ![![0, 0, s], ![0, 0, 0], ![s, 0, 0]], by
      rw [mem_symmSubmodule_iff]; ext i j; fin_cases i <;> fin_cases j <;> rfl⟩
  | 3 => ⟨Matrix.of ![![0, 0, 0], ![0, 1, 0], ![0, 0, 0]], by
      rw [mem_symmSubmodule_iff]; ext i j; fin_cases i <;> fin_cases j <;> rfl⟩
  | 4 => ⟨Matrix.of ![![0, 0, 0], ![0, 0, s], ![0, s, 0]], by
      rw [mem_symmSubmodule_iff]; ext i j; fin_cases i <;> fin_cases j <;> rfl⟩
  | 5 => ⟨Matrix.of ![![0, 0, 0], ![0, 0, 0], ![0, 0, 1]], by
      rw [mem_symmSubmodule_iff]; ext i j; fin_cases i <;> fin_cases j <;> rfl⟩

private lemma symm3BasisMat_orthonormal : Orthonormal ℝ symm3BasisMat := by
  have hs : (Real.sqrt 2 / 2) * (Real.sqrt 2 / 2) + (Real.sqrt 2 / 2) * (Real.sqrt 2 / 2) = 1 :=
    sqrt2_half_sq_add
  rw [orthonormal_iff_ite]
  intro i j
  rw [submodule_inner_eq_trace, Matrix.trace_fin_three, Matrix.mul_apply, Matrix.mul_apply,
    Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> simp [symm3BasisMat, hs]

private lemma symm3BasisMat_span (H : symmSubmodule 3) :
    H ∈ Submodule.span ℝ (Set.range symm3BasisMat) := by
  have hmem := mem_symmSubmodule_iff.mp H.2
  have h10 : (H : Matrix (Fin 3) (Fin 3) ℝ) 1 0 = (H : Matrix (Fin 3) (Fin 3) ℝ) 0 1 := by
    simpa only [Matrix.transpose_apply] using congrFun (congrFun hmem 0) 1
  have h20 : (H : Matrix (Fin 3) (Fin 3) ℝ) 2 0 = (H : Matrix (Fin 3) (Fin 3) ℝ) 0 2 := by
    simpa only [Matrix.transpose_apply] using congrFun (congrFun hmem 0) 2
  have h21 : (H : Matrix (Fin 3) (Fin 3) ℝ) 2 1 = (H : Matrix (Fin 3) (Fin 3) ℝ) 1 2 := by
    simpa only [Matrix.transpose_apply] using congrFun (congrFun hmem 1) 2
  have hsum : H = (H.1 0 0) • symm3BasisMat 0 + (Real.sqrt 2 * H.1 0 1) • symm3BasisMat 1 +
      (Real.sqrt 2 * H.1 0 2) • symm3BasisMat 2 + (H.1 1 1) • symm3BasisMat 3 +
      (Real.sqrt 2 * H.1 1 2) • symm3BasisMat 4 + (H.1 2 2) • symm3BasisMat 5 := by
    apply Subtype.ext; ext i j
    have hmul : ∀ a : ℝ, Real.sqrt 2 * a * (Real.sqrt 2 / 2) = a := fun a ↦ by
      have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      calc Real.sqrt 2 * a * (Real.sqrt 2 / 2)
          = a * (Real.sqrt 2 * Real.sqrt 2) / 2 := by ring
        _ = a * 2 / 2 := by rw [hsq]
        _ = a := by ring
    fin_cases i <;> fin_cases j <;>
      simp [symm3BasisMat, h10, h20, h21, hmul]
  rw [hsum]
  refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
    (Submodule.add_mem _ ?_ ?_) ?_) ?_) ?_) ?_ <;>
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

/-- Verification of the $3 \times 3$ symmetric basis matrix:
$\dim(\mathcal{S}^{3 \times 3}) = 6$, `exampleSymm3BasisMatrixᵀ * exampleSymm3BasisMatrix = 1`,
its column space equals `{vec(H) : H ∈ symmSubmodule 3}` (reindexed by `finProdFinEquiv`), and its
entries agree with the column-stacked vectors of the $6$ basis matrices. -/
theorem exampleSymm3BasisMatrix_spec :
    Module.finrank ℝ (symmSubmodule 3) = 6 ∧
      exampleSymm3BasisMatrixᵀ * exampleSymm3BasisMatrix = 1 ∧
      {v : Fin 9 → ℝ | ∃ z : Fin 6 → ℝ, exampleSymm3BasisMatrix *ᵥ z = v} =
        {v : Fin 9 → ℝ | ∃ H : symmSubmodule 3,
          Matrix.vec (H : Matrix (Fin 3) (Fin 3) ℝ) ∘ finProdFinEquiv.symm = v} ∧
      (∀ i : Fin 9, exampleSymm3BasisMatrix i 1 =
        (Matrix.vec (Matrix.of ![![0, Real.sqrt 2 / 2, 0],
          ![Real.sqrt 2 / 2, 0, 0], ![0, 0, 0]]) ∘ finProdFinEquiv.symm) i) ∧
      (∀ i : Fin 9, exampleSymm3BasisMatrix i 2 =
        (Matrix.vec (Matrix.of ![![0, 0, Real.sqrt 2 / 2],
          ![0, 0, 0], ![Real.sqrt 2 / 2, 0, 0]]) ∘ finProdFinEquiv.symm) i) := by
  let E : OrthonormalBasis (Fin 6) ℝ (symmSubmodule 3) :=
    OrthonormalBasis.mk symm3BasisMat_orthonormal fun H _ ↦ symm3BasisMat_span H
  have hfin : Module.finrank ℝ (symmSubmodule 3) = 6 := by
    rw [Module.finrank_eq_card_basis E.toBasis, Fintype.card_fin]
  have hcol_eq : ∀ z : Fin 6 → ℝ, exampleSymm3BasisMatrix *ᵥ z =
      Matrix.vec ((∑ k : Fin 6, z k • symm3BasisMat k : symmSubmodule 3) :
        Matrix (Fin 3) (Fin 3) ℝ) ∘ finProdFinEquiv.symm := by
    intro z; ext k
    rw [exampleSymm3BasisMatrix_mulVec_apply, Function.comp_apply,
      finProdFinEquiv_symm_apply, Submodule.coe_sum, Matrix.vec_sum]
    simp only [SetLike.val_smul, Matrix.vec_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Fin.sum_univ_six]
    fin_cases k <;> simp [symm3BasisMat, Fin.divNat, Fin.modNat, mul_comm]
  have hrange : {v : Fin 9 → ℝ | ∃ z : Fin 6 → ℝ, exampleSymm3BasisMatrix *ᵥ z = v} =
      {v : Fin 9 → ℝ | ∃ H : symmSubmodule 3,
        Matrix.vec (H : Matrix (Fin 3) (Fin 3) ℝ) ∘ finProdFinEquiv.symm = v} := by
    ext v; simp only [Set.mem_ofPred_eq]; constructor
    · rintro ⟨z, rfl⟩
      exact ⟨∑ k : Fin 6, z k • symm3BasisMat k, (hcol_eq z).symm⟩
    · rintro ⟨H, rfl⟩
      refine ⟨fun k ↦ (E.repr H).ofLp k, ?_⟩
      rw [hcol_eq]; congr 2
      have hrepr : ∑ k : Fin 6, (E.repr H).ofLp k • symm3BasisMat k = H := by
        simpa only [E, OrthonormalBasis.coe_mk] using E.sum_repr H
      exact congrArg Subtype.val hrepr
  refine ⟨hfin, exampleSymm3BasisMatrix_mul_transpose, hrange, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [exampleSymm3BasisMatrix, finProdFinEquiv, Fin.divNat, Fin.modNat, flip]
  · intro i
    fin_cases i <;> simp [exampleSymm3BasisMatrix, finProdFinEquiv, Fin.divNat, Fin.modNat, flip]

end Papers.arxiv_2209_01229
