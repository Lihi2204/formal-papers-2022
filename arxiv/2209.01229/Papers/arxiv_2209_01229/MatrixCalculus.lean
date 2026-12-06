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

public import TauCeti.Analysis.Matrix.Frobenius
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.InnerProductSpace.Subspace
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.LinearAlgebra.Matrix.Vec

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Matrix Subspace Calculus and Second-Order Chain Rule

This module formalizes under standard Lean axioms the differential calculus on real matrix
subspaces, Lipschitz-Hessian gradient and quadratic Taylor bounds, cubic Taylor remainder
asymptotics, Hessian vectorization, and the first- and second-order chain rule identities for
compositions of scalar- and matrix-valued functions.

## Main declarations

- `Papers.arxiv_2209_01229.symmSubmodule`, `Papers.arxiv_2209_01229.mem_symmSubmodule_iff`,
  `Papers.arxiv_2209_01229.frobenius_real_inner_eq_trace`,
  `Papers.arxiv_2209_01229.submodule_inner_eq_trace`,
  `Papers.arxiv_2209_01229.frobenius_inner_mul_left_right`: real symmetric $n \times n$ matrix
  subspace and Frobenius trace inner-product identities.
- `Papers.arxiv_2209_01229.matGrad`, `Papers.arxiv_2209_01229.ambientMatGrad`,
  `Papers.arxiv_2209_01229.ambientMatGrad_apply`, `Papers.arxiv_2209_01229.matDirDeriv`,
  `Papers.arxiv_2209_01229.matDirDeriv_eq_fderiv`,
  `Papers.arxiv_2209_01229.matDirDeriv_eq_inner_matGrad`,
  `Papers.arxiv_2209_01229.matDirDeriv_eq_inner_ambientMatGrad`,
  `Papers.arxiv_2209_01229.tendsto_frechet_remainder_matDirDeriv`: subspace and ambient matrix
  gradients, directional derivatives, and Fréchet remainder limit.
- `Papers.arxiv_2209_01229.matHessian`, `Papers.arxiv_2209_01229.ambientMatHessian`,
  `Papers.arxiv_2209_01229.contDiff_one_matGrad`,
  `Papers.arxiv_2209_01229.differentiableAt_matGrad_of_contDiff`,
  `Papers.arxiv_2209_01229.matHessian_eq_fderiv_of_contDiff`,
  `Papers.arxiv_2209_01229.matDirDeriv2`, `Papers.arxiv_2209_01229.matDirDeriv2_eq_fderiv2`,
  `Papers.arxiv_2209_01229.matDirDeriv2_eq_iteratedFDeriv`,
  `Papers.arxiv_2209_01229.matDirDeriv2_symm`,
  `Papers.arxiv_2209_01229.inner_matHessian_left_eq_right`,
  `Papers.arxiv_2209_01229.matDirDeriv2Bilin`, `Papers.arxiv_2209_01229.vecDirDeriv2`,
  `Papers.arxiv_2209_01229.vecDirDeriv2_eq_deriv_matDirDeriv`,
  `Papers.arxiv_2209_01229.vecDirDeriv2_eq_iteratedFDeriv`,
  `Papers.arxiv_2209_01229.vecDirDeriv2_eq_matDirDeriv2`,
  `Papers.arxiv_2209_01229.matDirDeriv2_self_eq_iteratedDeriv`: matrix Hessian and second-order
  directional derivatives.
- `Papers.arxiv_2209_01229.bilinSphereNorm`, `Papers.arxiv_2209_01229.hessianOpNorm`,
  `Papers.arxiv_2209_01229.exists_unit_eq_hessianOpNorm`,
  `Papers.arxiv_2209_01229.bilinSphereNorm_inner_clm`,
  `Papers.arxiv_2209_01229.hessianOpNorm_eq_norm_fderiv_matGrad`,
  `Papers.arxiv_2209_01229.bilinSphereNorm_matDirDeriv2_sub`,
  `Papers.arxiv_2209_01229.HasLipschitzHessian`,
  `Papers.arxiv_2209_01229.hasLipschitzHessian_iff_fderiv_matGrad`,
  `Papers.arxiv_2209_01229.HasLipschitzHessian.norm_matHessian_sub_le`: Hessian operator norm
  and Lipschitz-Hessian characterization.
- `Papers.arxiv_2209_01229.hess_lip_bounds`,
  `Papers.arxiv_2209_01229.norm_matGrad_sub_matHessian_le`,
  `Papers.arxiv_2209_01229.abs_sub_taylor_quad_le`,
  `Papers.arxiv_2209_01229.abs_taylor_remainder_le_of_hasLipschitzHessian`,
  `Papers.arxiv_2209_01229.taylor_remainder_isBigO_cube`,
  `Papers.arxiv_2209_01229.hess_lip_printed_sign_counterexample`: Lipschitz-Hessian bounds,
  cubic Taylor remainder asymptotics, and $2 \times 2$ symmetric-matrix counterexample for the
  swapped gradient difference order.
- `Papers.arxiv_2209_01229.ambientHessianCLM`, `Papers.arxiv_2209_01229.hessianVecMatrix`,
  `Papers.arxiv_2209_01229.hessianVecMatrix_mulVec_vec`,
  `Papers.arxiv_2209_01229.vec_matHessian_eq_hessianVecMatrix_mulVec`,
  `Papers.arxiv_2209_01229.exists_hessian_vec_matrix`,
  `Papers.arxiv_2209_01229.vec_dotProduct_hessianVecMatrix_mulVec`,
  `Papers.arxiv_2209_01229.hessianVecMatrix_isSymm`: vectorized Hessian representation.
- `Papers.arxiv_2209_01229.matDirDeriv_comp_normed`,
  `Papers.arxiv_2209_01229.matDirDeriv_comp`, `Papers.arxiv_2209_01229.matDirDeriv2_comp`,
  `Papers.arxiv_2209_01229.chain_rule_first_and_second_order`: first- and second-order chain
  rule identities.

## Source correspondence

Anchored to `arxiv_main.tex` (`arXiv:2209.01229v1`):

- Section 3 (Definitions 2–6, Equations (4)–(7) and (10)): `matGrad`, `ambientMatGrad_apply`,
  `matDirDeriv`, `tendsto_frechet_remainder_matDirDeriv`, `matHessian`, `matDirDeriv2`,
  `vecDirDeriv2`, `taylor_remainder_isBigO_cube`, `hessianOpNorm`, `HasLipschitzHessian`,
  `hessianVecMatrix`.
- Lemma 3 (Equations (8)–(9)) & Appendix A (Lemma 7, Equations (27)–(28)):
  `norm_matGrad_sub_matHessian_le`, `abs_sub_taylor_quad_le`, `hess_lip_bounds`.
- Theorem 4 (Equations (11)–(12)) & Appendix B (Theorem 8, Equations (29)–(30)):
  `matDirDeriv_comp_normed`, `matDirDeriv_comp`, `matDirDeriv2_comp`,
  `chain_rule_first_and_second_order`.

## Formalization Notes

- In Lemma 3 (Equation (8), line 323 of `arxiv_main.tex` in `arXiv:2209.01229v1`), the left-hand
  side prints $\nabla F(X) - \nabla F(Y) - \nabla^2 F(X)[Y - X]$, whereas Appendix A Lemma 7
  (Equation (27), line 896) and Appendix C (line 1250) write
  $\nabla F(Y) - \nabla F(X) - \nabla^2 F(X)[Y - X]$. See `hess_lip_printed_sign_counterexample`
  on $\mathcal{S}^{2 \times 2}$.
-/

public section

noncomputable section

open Filter Set Topology Asymptotics
open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace ContDiff

namespace Papers.arxiv_2209_01229

/-! ### Matrix Subspaces and Trace Inner Product -/

/-- Exposed product topology instance on `Matrix m n α` matching `PiLp` Frobenius norms. -/
@[nolint defsWithUnderscore]
instance (priority := 2000) instTopologicalSpaceMatrixExposed {m n α : Type*}
    [TopologicalSpace α] : TopologicalSpace (Matrix m n α) :=
  Pi.topologicalSpace

/-- Exposed product uniform structure on `Matrix m n α` matching `PiLp` Frobenius norms. -/
@[nolint defsWithUnderscore]
instance (priority := 2000) instUniformSpaceMatrixExposed {m n α : Type*}
    [UniformSpace α] : UniformSpace (Matrix m n α) :=
  Pi.uniformSpace _

/-- Exposed real Frobenius inner product space instance on `Matrix m n ℝ` with
`toNormedSpace := Matrix.frobeniusNormedSpace` to avoid `NormedSpace` diamonds. -/
@[nolint defsWithUnderscore]
instance (priority := 2000) instFrobeniusInnerProductSpaceReal {m n : Type*}
    [Fintype m] [Fintype n] : InnerProductSpace ℝ (Matrix m n ℝ) where
  toNormedSpace := Matrix.frobeniusNormedSpace
  toInner := Matrix.frobeniusInnerProductSpace.toInner
  norm_sq_eq_re_inner A :=
    @norm_sq_eq_re_inner ℝ (Matrix m n ℝ) _ _ Matrix.frobeniusInnerProductSpace A
  conj_inner_symm A B :=
    @inner_conj_symm ℝ (Matrix m n ℝ) _ _ Matrix.frobeniusInnerProductSpace A B
  add_left A B C :=
    @inner_add_left ℝ (Matrix m n ℝ) _ _ Matrix.frobeniusInnerProductSpace A B C
  smul_left A B r := Matrix.frobenius_inner_smul_left r A B

/-- Exposed real normed space instance on subspaces `V : Submodule ℝ (Matrix m n ℝ)` with
`toModule := V.module` for direct `Module` alignment. -/
@[nolint defsWithUnderscore]
instance (priority := 2000) instNormedSpaceMatrixSubmodule {m n : Type*}
    [Fintype m] [Fintype n] (V : Submodule ℝ (Matrix m n ℝ)) : NormedSpace ℝ V where
  toModule := V.module
  norm_smul_le r X := norm_smul_le r (X : Matrix m n ℝ)

/-- Exposed inner product space instance on subspaces `V : Submodule ℝ (Matrix m n ℝ)` with
`toNormedSpace := instNormedSpaceMatrixSubmodule V` to avoid `NormedSpace.induced` diamonds. -/
@[nolint defsWithUnderscore]
instance (priority := 2000) instInnerProductSpaceMatrixSubmodule {m n : Type*}
    [Fintype m] [Fintype n] (V : Submodule ℝ (Matrix m n ℝ)) : InnerProductSpace ℝ V where
  toNormedSpace := instNormedSpaceMatrixSubmodule V
  toInner := (Submodule.innerProductSpace V).toInner
  norm_sq_eq_re_inner X := norm_sq_eq_re_inner (𝕜 := ℝ) (X : Matrix m n ℝ)
  conj_inner_symm X Y := inner_conj_symm (X : Matrix m n ℝ) (Y : Matrix m n ℝ)
  add_left X Y Z := inner_add_left (X : Matrix m n ℝ) (Y : Matrix m n ℝ) (Z : Matrix m n ℝ)
  smul_left X Y r := Matrix.frobenius_inner_smul_left r (X : Matrix m n ℝ) (Y : Matrix m n ℝ)

/-- The real vector subspace $\mathcal{S}^{n \times n} \subseteq \mathbb{R}^{n \times n}$ of
$n \times n$ real symmetric matrices. -/
@[expose, nolint defsWithUnderscore]
def symmSubmodule (n : ℕ) : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ) :=
  selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ)

/-- Unfolding identity for `symmSubmodule`. -/
theorem symmSubmodule_def (n : ℕ) :
    symmSubmodule n = selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ) := rfl

/-- Membership in `symmSubmodule n` is matrix symmetry. -/
@[simp, grind =]
theorem mem_symmSubmodule_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} :
    A ∈ symmSubmodule n ↔ A.IsSymm := by
  change IsSelfAdjoint A ↔ Aᵀ = A
  rw [IsSelfAdjoint, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]

/-- On $\mathbb{R}^{n \times n}$, the Frobenius inner product equals $\mathrm{Tr}(A^\top B)$. -/
theorem frobenius_real_inner_eq_trace {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    ⟪A, B⟫_ℝ = (Aᵀ * B).trace := by
  rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial]

/-- On any matrix subspace $V$, the induced inner product equals $\mathrm{Tr}(X^\top Y)$. -/
theorem submodule_inner_eq_trace {n : ℕ} {V : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ)} (X Y : V) :
    ⟪X, Y⟫_ℝ = ((X : Matrix (Fin n) (Fin n) ℝ)ᵀ * (Y : Matrix (Fin n) (Fin n) ℝ)).trace := by
  rw [Submodule.coe_inner, frobenius_real_inner_eq_trace]

private theorem inner_single_one {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    ⟪A, Matrix.single i j (1 : ℝ)⟫_ℝ = A i j := by
  rw [Matrix.frobenius_real_inner_eq_sum_mul, Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro l _ hl; simp only [Matrix.single_apply]; split_ifs <;> simp_all
    · simp
  · intro k _ hk; refine Finset.sum_eq_zero fun l _ ↦ ?_
    simp only [Matrix.single_apply]; split_ifs <;> simp_all
  · simp

/-- Trace inner-product adjointness:
$\langle A, B H C \rangle = \langle B^\top A C^\top, H \rangle$. -/
theorem frobenius_inner_mul_left_right {n : ℕ} (A B C H : Matrix (Fin n) (Fin n) ℝ) :
    ⟪A, B * H * C⟫_ℝ = ⟪Bᵀ * A * Cᵀ, H⟫_ℝ := by
  rw [frobenius_real_inner_eq_trace, frobenius_real_inner_eq_trace]
  have htr : (Bᵀ * A * Cᵀ)ᵀ = C * (Aᵀ * B) := by simp [Matrix.transpose_mul, Matrix.mul_assoc]
  rw [htr]
  calc
    (Aᵀ * (B * H * C)).trace = ((Aᵀ * B * H) * C).trace := by simp [Matrix.mul_assoc]
    _ = (C * (Aᵀ * B * H)).trace := Matrix.trace_mul_comm _ C
    _ = (C * (Aᵀ * B) * H).trace := by simp [Matrix.mul_assoc]

/-! ### Matrix Gradient and Directional Derivatives -/

/-- Matrix gradient $\nabla F(X) \in V$ of $F : V \to \mathbb{R}$ on a matrix subspace $V$. -/
@[expose, nolint defsWithUnderscore]
def matGrad {n : ℕ} {V : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ)} (F : V → ℝ) (X : V) : V :=
  gradient F X

/-- Unfolding identity for `matGrad`. -/
theorem matGrad_def {n : ℕ} {V : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ)} (F : V → ℝ) (X : V) :
    matGrad F X = gradient F X := rfl

/-- Ambient matrix gradient $\nabla F(X) \in \mathbb{R}^{n \times n}$ of
$F : \mathbb{R}^{n \times n} \to \mathbb{R}$. -/
@[expose, nolint defsWithUnderscore]
def ambientMatGrad {n : ℕ} (F : Matrix (Fin n) (Fin n) ℝ → ℝ)
    (X : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ := gradient F X

/-- Unfolding identity for `ambientMatGrad`. -/
theorem ambientMatGrad_def {n : ℕ} (F : Matrix (Fin n) (Fin n) ℝ → ℝ)
    (X : Matrix (Fin n) (Fin n) ℝ) : ambientMatGrad F X = gradient F X := rfl

private theorem hasDerivAt_line_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (X H : E) (t : ℝ) : HasDerivAt (fun s : ℝ ↦ X + s • H) H t := by
  simpa only [one_smul] using ((hasDerivAt_id' t).smul_const H).const_add X

private theorem hasDerivAt_comp_line_zero {E F' : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F'] [NormedSpace ℝ F']
    {f : E → F'} {X : E} (hf : DifferentiableAt ℝ f X) (H : E) :
    HasDerivAt (fun t : ℝ ↦ f (X + t • H)) (fderiv ℝ f X H) 0 := by
  have hf0 : HasFDerivAt f (fderiv ℝ f X) (X + (0 : ℝ) • H) := by simpa using hf.hasFDerivAt
  exact hf0.comp_hasDerivAt 0 (hasDerivAt_line_add X H 0)

/-- Entrywise partial-derivative formula for `ambientMatGrad` when $F$ is differentiable at $X$. -/
theorem ambientMatGrad_apply {n : ℕ} {F : Matrix (Fin n) (Fin n) ℝ → ℝ}
    {X : Matrix (Fin n) (Fin n) ℝ} (hF : DifferentiableAt ℝ F X) (i j : Fin n) :
    ambientMatGrad F X i j = deriv (fun t : ℝ ↦ F (X + t • Matrix.single i j 1)) 0 := by
  rw [(hasDerivAt_comp_line_zero hF (Matrix.single i j 1)).deriv,
    ← inner_gradient_left, ← ambientMatGrad_def, inner_single_one]

/-- Directional derivative $Df(X)[H] := \left.\frac{d}{dt} f(X + t H)\right|_{t=0}$. -/
@[expose, nolint defsWithUnderscore]
def matDirDeriv {E F' : Type*} [AddCommGroup E] [Module ℝ E]
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] (f : E → F') (X H : E) : F' :=
  deriv (fun t : ℝ ↦ f (X + t • H)) 0

/-- Unfolding identity for `matDirDeriv`. -/
theorem matDirDeriv_def {E F' : Type*} [AddCommGroup E] [Module ℝ E]
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] (f : E → F') (X H : E) :
    matDirDeriv f X H = deriv (fun t : ℝ ↦ f (X + t • H)) 0 := rfl

/-- At zero direction, the directional derivative vanishes. -/
@[simp, grind =]
theorem matDirDeriv_zero_right {E F' : Type*} [AddCommGroup E] [Module ℝ E]
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] (f : E → F') (X : E) :
    matDirDeriv f X 0 = 0 := by simp [matDirDeriv_def, deriv_const]

/-- When $f$ is Fréchet differentiable at $X$, $Df(X)[H]$ coincides with `fderiv ℝ f X H`. -/
theorem matDirDeriv_eq_fderiv {E F' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] {f : E → F'} {X : E}
    (hf : DifferentiableAt ℝ f X) (H : E) : matDirDeriv f X H = fderiv ℝ f X H :=
  (hasDerivAt_comp_line_zero hf H).deriv

/-- Inner-product representation $DF(X)[H] = \langle \nabla F(X), H \rangle$ on $V$. -/
theorem matDirDeriv_eq_inner_matGrad {n : ℕ} {V : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ)}
    {F : V → ℝ} {X : V} (hF : DifferentiableAt ℝ F X) (H : V) :
    matDirDeriv F X H = ⟪matGrad F X, H⟫_ℝ := by
  rw [matDirDeriv_eq_fderiv hF, matGrad_def, inner_gradient_left]

/-- Inner-product representation $DF(X)[H] = \langle \nabla F(X), H \rangle$ on
$\mathbb{R}^{n \times n}$. -/
theorem matDirDeriv_eq_inner_ambientMatGrad {n : ℕ} {F : Matrix (Fin n) (Fin n) ℝ → ℝ}
    {X : Matrix (Fin n) (Fin n) ℝ} (hF : DifferentiableAt ℝ F X) (H : Matrix (Fin n) (Fin n) ℝ) :
    matDirDeriv F X H = ⟪ambientMatGrad F X, H⟫_ℝ := by
  rw [matDirDeriv_eq_fderiv hF, ambientMatGrad_def, inner_gradient_left]

/-- Fréchet remainder limit $\lim_{H \to 0,\, H \neq 0}
\frac{|F(X + H) - F(X) - DF(X)[H]|}{\|H\|_F} = 0$. -/
theorem tendsto_frechet_remainder_matDirDeriv {n : ℕ} {V : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ)}
    {F : V → ℝ} {X : V} (hF : DifferentiableAt ℝ F X) :
    Tendsto (fun H : V ↦ |F (X + H) - F X - matDirDeriv F X H| / ‖H‖)
      (nhdsWithin 0 {0}ᶜ) (𝓝 0) := by
  have ho := (hasFDerivAt_iff_isLittleO_nhds_zero.mp hF.hasFDerivAt).norm_norm
  have hfun : (fun H : V ↦ ‖F (X + H) - F X - (fderiv ℝ F X) H‖ / ‖H‖) =
      fun H : V ↦ |F (X + H) - F X - matDirDeriv F X H| / ‖H‖ := by
    ext H; rw [Real.norm_eq_abs, matDirDeriv_eq_fderiv hF]
  rw [← hfun]
  exact ho.tendsto_div_nhds_zero.mono_left nhdsWithin_le_nhds

/-! ### Matrix Hessian and Second-Order Directional Derivatives -/

/-- Matrix Hessian $\nabla^2 F(X)[H] := \left.\frac{d}{dt} \nabla F(X + t H)\right|_{t=0}$ on
$V$. -/
@[expose, nolint defsWithUnderscore]
def matHessian {n : ℕ} {V : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ)} (F : V → ℝ) (X H : V) : V :=
  deriv (fun t : ℝ ↦ matGrad F (X + t • H)) 0

/-- Unfolding identity for `matHessian`. -/
theorem matHessian_def {n : ℕ} {V : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ)}
    (F : V → ℝ) (X H : V) : matHessian F X H = deriv (fun t : ℝ ↦ matGrad F (X + t • H)) 0 := rfl

/-- Ambient matrix Hessian
$\nabla^2 F(X)[H] := \left.\frac{d}{dt} \nabla F(X + t H)\right|_{t=0}$. -/
@[expose, nolint defsWithUnderscore]
def ambientMatHessian {n : ℕ} (F : Matrix (Fin n) (Fin n) ℝ → ℝ)
    (X H : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  deriv (fun t : ℝ ↦ ambientMatGrad F (X + t • H)) 0

/-- Unfolding identity for `ambientMatHessian`. -/
theorem ambientMatHessian_def {n : ℕ} (F : Matrix (Fin n) (Fin n) ℝ → ℝ)
    (X H : Matrix (Fin n) (Fin n) ℝ) :
    ambientMatHessian F X H = deriv (fun t : ℝ ↦ ambientMatGrad F (X + t • H)) 0 := rfl

/-- At zero direction, `matHessian` vanishes. -/
@[simp, grind =]
theorem matHessian_zero_right {n : ℕ} {V : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ)}
    (F : V → ℝ) (X : V) : matHessian F X 0 = 0 := by
  simp only [matHessian_def, smul_zero, add_zero]
  exact (hasDerivAt_const (0 : ℝ) (matGrad F X)).deriv

/-- When `matGrad F` is differentiable at $X$, `matHessian F X H = fderiv ℝ (matGrad F) X H`. -/
theorem matHessian_eq_fderiv_matGrad {n : ℕ} {V : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ)}
    {F : V → ℝ} {X : V} (hG : DifferentiableAt ℝ (matGrad F) X) (H : V) :
    matHessian F X H = fderiv ℝ (matGrad F) X H := matDirDeriv_eq_fderiv hG H

/-- When `ambientMatGrad F` is differentiable at $X$,
`ambientMatHessian F X H = fderiv ℝ (ambientMatGrad F) X H`. -/
theorem ambientMatHessian_eq_fderiv {n : ℕ} {F : Matrix (Fin n) (Fin n) ℝ → ℝ}
    {X : Matrix (Fin n) (Fin n) ℝ} (hG : DifferentiableAt ℝ (ambientMatGrad F) X)
    (H : Matrix (Fin n) (Fin n) ℝ) :
    ambientMatHessian F X H = fderiv ℝ (ambientMatGrad F) X H := matDirDeriv_eq_fderiv hG H

private theorem contDiff_one_gradient {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {F : E → ℝ} (hF : ContDiff ℝ 2 F) : ContDiff ℝ 1 (gradient F) :=
  (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.contDiff.comp
    (hF.fderiv_right (m := 1) (by norm_num))

/-- If $F \in C^2(V)$, then `matGrad F` is $C^1$. -/
theorem contDiff_one_matGrad {n : ℕ} {V : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ)} {F : V → ℝ}
    (hF : ContDiff ℝ 2 F) : ContDiff ℝ 1 (matGrad F) := contDiff_one_gradient hF

/-- If $F \in C^2(V)$, then `matGrad F` is differentiable at every $X \in V$. -/
theorem differentiableAt_matGrad_of_contDiff {n : ℕ} {V : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ)}
    {F : V → ℝ} (hF : ContDiff ℝ 2 F) (X : V) : DifferentiableAt ℝ (matGrad F) X :=
  (contDiff_one_matGrad hF).differentiable one_ne_zero X

/-- If $F \in C^2(V)$, then `matHessian F X H = fderiv ℝ (matGrad F) X H`. -/
theorem matHessian_eq_fderiv_of_contDiff {n : ℕ} {V : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ)}
    {F : V → ℝ} (hF : ContDiff ℝ 2 F) (X H : V) : matHessian F X H = fderiv ℝ (matGrad F) X H :=
  matHessian_eq_fderiv_matGrad (differentiableAt_matGrad_of_contDiff hF X) H

/-- Additivity of `matHessian F X` in the direction argument. -/
theorem matHessian_add {n : ℕ} {V : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ)}
    {F : V → ℝ} {X : V} (hG : DifferentiableAt ℝ (matGrad F) X) (H₁ H₂ : V) :
    matHessian F X (H₁ + H₂) = matHessian F X H₁ + matHessian F X H₂ := by
  simp [matHessian_eq_fderiv_matGrad hG]

/-- Homogeneity of `matHessian F X` in the direction argument. -/
theorem matHessian_smul {n : ℕ} {V : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ)}
    {F : V → ℝ} {X : V} (hG : DifferentiableAt ℝ (matGrad F) X) (c : ℝ) (H : V) :
    matHessian F X (c • H) = c • matHessian F X H := by
  simp [matHessian_eq_fderiv_matGrad hG]

/-- Second-order directional derivative
$D^2 F(X)[H_1, H_2] := \langle \nabla^2 F(X)[H_1], H_2 \rangle$ on $V$. -/
@[expose, nolint defsWithUnderscore]
def matDirDeriv2 {n : ℕ} {V : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ)}
    (F : V → ℝ) (X H₁ H₂ : V) : ℝ := ⟪matHessian F X H₁, H₂⟫_ℝ

/-- Unfolding identity for `matDirDeriv2`. -/
theorem matDirDeriv2_def {n : ℕ} {V : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ)}
    (F : V → ℝ) (X H₁ H₂ : V) : matDirDeriv2 F X H₁ H₂ = ⟪matHessian F X H₁, H₂⟫_ℝ := rfl

/-- At $H_2 = 0$, `matDirDeriv2 F X H₁ 0 = 0`. -/
@[simp, grind =]
theorem matDirDeriv2_zero_right {n : ℕ} {V : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ)}
    (F : V → ℝ) (X H₁ : V) : matDirDeriv2 F X H₁ 0 = 0 := by simp [matDirDeriv2_def]

/-- At $H_1 = 0$, `matDirDeriv2 F X 0 H₂ = 0`. -/
@[simp, grind =]
theorem matDirDeriv2_zero_left {n : ℕ} {V : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ)}
    (F : V → ℝ) (X H₂ : V) : matDirDeriv2 F X 0 H₂ = 0 := by simp [matDirDeriv2_def]

private theorem inner_fderiv_gradient_eq_fderiv_fderiv {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (F : E → ℝ) (X H₁ H₂ : E) :
    ⟪fderiv ℝ (gradient F) X H₁, H₂⟫_ℝ = fderiv ℝ (fderiv ℝ F) X H₁ H₂ := by
  let e : StrongDual ℝ E ≃L[ℝ] E := (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv
  have hcomp : fderiv ℝ (gradient F) X = e.toContinuousLinearMap.comp (fderiv ℝ (fderiv ℝ F) X) :=
    e.comp_fderiv
  rw [hcomp, ContinuousLinearMap.comp_apply]
  exact InnerProductSpace.toDual_symm_apply

/-- For $F \in C^2(V)$, `matDirDeriv2 F X H₁ H₂ = fderiv ℝ (fderiv ℝ F) X H₁ H₂`. -/
theorem matDirDeriv2_eq_fderiv2 {n : ℕ} {V : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ)}
    {F : V → ℝ} (hF : ContDiff ℝ 2 F) (X H₁ H₂ : V) :
    matDirDeriv2 F X H₁ H₂ = fderiv ℝ (fderiv ℝ F) X H₁ H₂ := by
  have hmg : matGrad F = gradient F := rfl
  rw [matDirDeriv2_def, matHessian_eq_fderiv_of_contDiff hF, hmg,
    inner_fderiv_gradient_eq_fderiv_fderiv]

/-- For $F \in C^2(V)$, `matDirDeriv2 F X H₁ H₂ = iteratedFDeriv ℝ 2 F X ![H₁, H₂]`. -/
theorem matDirDeriv2_eq_iteratedFDeriv {n : ℕ} {V : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ)}
    {F : V → ℝ} (hF : ContDiff ℝ 2 F) (X H₁ H₂ : V) :
    matDirDeriv2 F X H₁ H₂ = iteratedFDeriv ℝ 2 F X ![H₁, H₂] := by
  rw [matDirDeriv2_eq_fderiv2 hF, iteratedFDeriv_two_apply]; rfl

/-- Symmetry of the second-order directional derivative for $F \in C^2(V)$. -/
theorem matDirDeriv2_symm {n : ℕ} {V : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ)}
    {F : V → ℝ} (hF : ContDiff ℝ 2 F) (X H₁ H₂ : V) :
    matDirDeriv2 F X H₁ H₂ = matDirDeriv2 F X H₂ H₁ := by
  rw [matDirDeriv2_eq_fderiv2 hF, matDirDeriv2_eq_fderiv2 hF]
  exact (hF.contDiffAt (x := X)).isSymmSndFDerivAt (by simp) H₁ H₂

/-- Self-adjointness of `matHessian F X` with respect to the trace inner product on $V$. -/
theorem inner_matHessian_left_eq_right {n : ℕ} {V : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ)}
    {F : V → ℝ} (hF : ContDiff ℝ 2 F) (X H₁ H₂ : V) :
    ⟪matHessian F X H₁, H₂⟫_ℝ = ⟪H₁, matHessian F X H₂⟫_ℝ := by
  rw [← matDirDeriv2_def, matDirDeriv2_symm hF, matDirDeriv2_def, real_inner_comm]

/-- Bilinearity of `matDirDeriv2 F X` for $F \in C^2(V)$, bundled as a bilinear form on $V$. -/
@[expose, nolint defsWithUnderscore]
def matDirDeriv2Bilin {n : ℕ} {V : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ)}
    {F : V → ℝ} (hF : ContDiff ℝ 2 F) (X : V) : LinearMap.BilinForm ℝ V where
  toFun H₁ :=
    { toFun := fun H₂ ↦ matDirDeriv2 F X H₁ H₂
      map_add' := fun _ _ ↦ by simp [matDirDeriv2_def, inner_add_right]
      map_smul' := fun _ _ ↦ by simp [matDirDeriv2_def, inner_smul_right] }
  map_add' _ _ := by
    ext; simp [matDirDeriv2_def, matHessian_eq_fderiv_of_contDiff hF, inner_add_left]
  map_smul' _ _ := by
    ext; simp [matDirDeriv2_def, matHessian_eq_fderiv_of_contDiff hF, inner_smul_left]

/-- Evaluation of `matDirDeriv2Bilin` agrees with `matDirDeriv2`. -/
@[simp, grind =]
theorem matDirDeriv2Bilin_apply {n : ℕ} {V : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ)}
    {F : V → ℝ} (hF : ContDiff ℝ 2 F) (X H₁ H₂ : V) :
    matDirDeriv2Bilin hF X H₁ H₂ = matDirDeriv2 F X H₁ H₂ := rfl

/-- Diagonal second-order directional derivative
$D^2 G(X)[H, H] := \left.\frac{d^2}{dt^2} G(X + t H)\right|_{t=0}$ for maps $G : E \to F'$. -/
@[expose, nolint defsWithUnderscore]
def vecDirDeriv2 {E F' : Type*} [AddCommGroup E] [Module ℝ E]
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] (G : E → F') (X H : E) : F' :=
  iteratedDeriv 2 (fun t : ℝ ↦ G (X + t • H)) 0

/-- Unfolding identity for `vecDirDeriv2`. -/
theorem vecDirDeriv2_def {E F' : Type*} [AddCommGroup E] [Module ℝ E]
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] (G : E → F') (X H : E) :
    vecDirDeriv2 G X H = iteratedDeriv 2 (fun t : ℝ ↦ G (X + t • H)) 0 := rfl

/-- At zero direction, `vecDirDeriv2` vanishes. -/
@[simp, grind =]
theorem vecDirDeriv2_zero_right {E F' : Type*} [AddCommGroup E] [Module ℝ E]
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] (G : E → F') (X : E) :
    vecDirDeriv2 G X 0 = 0 := by simp [vecDirDeriv2_def, iteratedDeriv_succ, deriv_const]

/-- `vecDirDeriv2 G X H` equals $\left.\frac{d}{dt} DG(X + t H)[H]\right|_{t=0}$. -/
theorem vecDirDeriv2_eq_deriv_matDirDeriv {E F' : Type*} [AddCommGroup E] [Module ℝ E]
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] (G : E → F') (X H : E) :
    vecDirDeriv2 G X H = deriv (fun t : ℝ ↦ matDirDeriv G (X + t • H) H) 0 := by
  rw [vecDirDeriv2_def, iteratedDeriv_succ, iteratedDeriv_one]
  congr 1 with t; rw [matDirDeriv_def]
  have hshift : (fun s : ℝ ↦ G (X + t • H + s • H)) = (fun s : ℝ ↦ G (X + (t + s) • H)) := by
    ext s; rw [add_assoc, ← add_smul]
  rw [hshift, deriv_comp_const_add (fun u : ℝ ↦ G (X + u • H)) t 0, add_zero]

/-- For $C^2$ maps $G : E \to F'$, `vecDirDeriv2 G X H = iteratedFDeriv ℝ 2 G X ![H, H]`. -/
theorem vecDirDeriv2_eq_iteratedFDeriv {E F' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] {G : E → F'} (hG : ContDiff ℝ 2 G) (X H : E) :
    vecDirDeriv2 G X H = iteratedFDeriv ℝ 2 G X ![H, H] := by
  let γ : ℝ → E := fun t ↦ X + t • H
  have hγ : ContDiff ℝ 2 γ := contDiff_const.add (contDiff_id.smul contDiff_const)
  have hγ0 : γ 0 = X := by simp [γ]
  have hd1 : deriv γ 0 = H := (hasDerivAt_line_add X H 0).deriv
  have hd2 : iteratedDeriv 2 γ 0 = 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hfun : deriv γ = fun _ : ℝ ↦ H := funext fun t ↦ (hasDerivAt_line_add X H t).deriv
    simp [hfun, deriv_const]
  have hvcomp := iteratedDeriv_vcomp_two (g := G) (f := γ) (x := 0)
    (hγ0.symm ▸ hG.contDiffAt) hγ.contDiffAt
  have hfin : (fun _ : Fin 2 ↦ deriv γ 0) = ![H, H] :=
    funext <| Fin.forall_fin_two.mpr ⟨hd1, hd1⟩
  rw [vecDirDeriv2_def]; change iteratedDeriv 2 (G ∘ γ) 0 = _
  rw [hvcomp, hγ0, hd2, map_zero, add_zero]
  exact congrArg (fun m ↦ iteratedFDeriv ℝ 2 G X m) hfin

/-- For $F \in C^2(V)$, `vecDirDeriv2 F X H = matDirDeriv2 F X H H`. -/
theorem vecDirDeriv2_eq_matDirDeriv2 {n : ℕ} {V : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ)}
    {F : V → ℝ} (hF : ContDiff ℝ 2 F) (X H : V) : vecDirDeriv2 F X H = matDirDeriv2 F X H H := by
  rw [vecDirDeriv2_eq_iteratedFDeriv hF, matDirDeriv2_eq_iteratedFDeriv hF]

/-- Diagonal second-order directional derivative equals the scalar second derivative at $t = 0$. -/
theorem matDirDeriv2_self_eq_iteratedDeriv {n : ℕ} {V : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ)}
    {F : V → ℝ} (hF : ContDiff ℝ 2 F) (X H : V) :
    matDirDeriv2 F X H H = iteratedDeriv 2 (fun t : ℝ ↦ F (X + t • H)) 0 :=
  (vecDirDeriv2_eq_matDirDeriv2 hF X H).symm

/-! ### Operator Norm of the Hessian and Lipschitz-Hessian Predicate -/

/-- Unit-sphere bilinear supremum norm
$\sup \{ |B(H_1, H_2)| : \|H_1\|_F = \|H_2\|_F = 1,\, H_1, H_2 \in V \}$. -/
@[expose, nolint defsWithUnderscore]
def bilinSphereNorm {n : ℕ} {V : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ)}
    (B : V → V → ℝ) : ℝ :=
  sSup {r : ℝ | ∃ H₁ H₂ : V, ‖H₁‖ = 1 ∧ ‖H₂‖ = 1 ∧ r = |B H₁ H₂|}

/-- Unfolding identity for `bilinSphereNorm`. -/
theorem bilinSphereNorm_def {n : ℕ} {V : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ)}
    (B : V → V → ℝ) :
    bilinSphereNorm B = sSup {r : ℝ | ∃ H₁ H₂ : V, ‖H₁‖ = 1 ∧ ‖H₂‖ = 1 ∧ r = |B H₁ H₂|} := rfl

/-- Operator norm $\|D^2 F(X)\|$ of the second-order directional derivative over $V$. -/
@[expose, nolint defsWithUnderscore]
def hessianOpNorm {n : ℕ} {V : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ)} (F : V → ℝ) (X : V) : ℝ :=
  bilinSphereNorm (matDirDeriv2 F X)

/-- Unfolding identity for `hessianOpNorm`. -/
theorem hessianOpNorm_def {n : ℕ} {V : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ)}
    (F : V → ℝ) (X : V) : hessianOpNorm F X = bilinSphereNorm (matDirDeriv2 F X) := rfl

private theorem exists_norm_eq_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] : ∃ u : E, ‖u‖ = 1 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  refine ⟨‖v‖⁻¹ • v, ?_⟩
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']

/-- When $V$ is nontrivial and $F \in C^2(V)$, the supremum defining `hessianOpNorm F X` is
attained at unit vectors $H_1, H_2 \in V$. -/
theorem exists_unit_eq_hessianOpNorm {n : ℕ} {V : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ)}
    [Nontrivial V] {F : V → ℝ} (hF : ContDiff ℝ 2 F) (X : V) :
    ∃ H₁ H₂ : V, ‖H₁‖ = 1 ∧ ‖H₂‖ = 1 ∧ |matDirDeriv2 F X H₁ H₂| = hessianOpNorm F X := by
  let S : Set (V × V) := Metric.sphere (0 : V) 1 ×ˢ Metric.sphere (0 : V) 1
  let φ : V × V → ℝ := fun p ↦ |matDirDeriv2 F X p.1 p.2|
  have hS_comp : IsCompact S := (isCompact_sphere (0 : V) 1).prod (isCompact_sphere (0 : V) 1)
  obtain ⟨u, hu⟩ := exists_norm_eq_one (E := V)
  have hS_ne : S.Nonempty := ⟨(u, u), by simp [S, hu]⟩
  have hφ_cont : Continuous φ := by
    have heq : φ = fun p : V × V ↦ |⟪fderiv ℝ (matGrad F) X p.1, p.2⟫_ℝ| := by
      ext p; exact congrArg abs (by rw [matDirDeriv2_def, matHessian_eq_fderiv_of_contDiff hF])
    rw [heq]
    exact Continuous.abs <| Continuous.inner
      ((fderiv ℝ (matGrad F) X).continuous.comp continuous_fst) continuous_snd
  have himg_eq : φ '' S =
      {r : ℝ | ∃ H₁ H₂ : V, ‖H₁‖ = 1 ∧ ‖H₂‖ = 1 ∧ r = |matDirDeriv2 F X H₁ H₂|} := by
    ext r
    simp only [Set.mem_image, Prod.exists, S, Metric.mem_sphere, dist_zero_right,
      Set.mem_prod, Set.mem_ofPred_eq, φ]; tauto
  have hmem : sSup (φ '' S) ∈ φ '' S := (hS_comp.image hφ_cont).sSup_mem (hS_ne.image φ)
  rw [himg_eq] at hmem
  obtain ⟨H₁, H₂, h1, h2, hr⟩ := hmem
  exact ⟨H₁, H₂, h1, h2, hr.symm⟩

/-- For every matrix subspace $V$ (including `Subsingleton V`) and every $L : V \to_L V$,
`bilinSphereNorm (fun H₁ H₂ ↦ ⟪L H₁, H₂⟫_ℝ) = ‖L‖`. -/
theorem bilinSphereNorm_inner_clm {n : ℕ} {V : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ)}
    (L : V →L[ℝ] V) : bilinSphereNorm (fun H₁ H₂ ↦ ⟪L H₁, H₂⟫_ℝ) = ‖L‖ := by
  let A : Set ℝ := {r : ℝ | ∃ H₁ H₂ : V, ‖H₁‖ = 1 ∧ ‖H₂‖ = 1 ∧ r = |⟪L H₁, H₂⟫_ℝ|}
  change sSup A = ‖L‖
  by_cases hV : Nontrivial V
  · obtain ⟨u, hu⟩ := exists_norm_eq_one (E := V)
    have hA_ne : A.Nonempty := ⟨|⟪L u, u⟫_ℝ|, u, u, hu, hu, rfl⟩
    have hA_ub : ∀ r ∈ A, r ≤ ‖L‖ := by
      rintro r ⟨H₁, H₂, h1, h2, rfl⟩
      calc
        |⟪L H₁, H₂⟫_ℝ| ≤ ‖L H₁‖ * ‖H₂‖ := abs_real_inner_le_norm (L H₁) H₂
        _ ≤ (‖L‖ * ‖H₁‖) * ‖H₂‖ :=
          mul_le_mul_of_nonneg_right (L.le_opNorm H₁) (norm_nonneg H₂)
        _ = ‖L‖ := by rw [h1, h2, mul_one, mul_one]
    have hA_bdd : BddAbove A := ⟨‖L‖, hA_ub⟩
    have hsSup_nonneg : 0 ≤ sSup A :=
      le_trans (abs_nonneg _) (le_csSup hA_bdd ⟨u, u, hu, hu, rfl⟩)
    refine le_antisymm (csSup_le hA_ne hA_ub) (L.opNorm_le_bound hsSup_nonneg fun H ↦ ?_)
    by_cases hH : H = 0
    · simp [hH]
    · by_cases hLH : L H = 0
      · rw [hLH, norm_zero]; exact mul_nonneg hsSup_nonneg (norm_nonneg H)
      · have hHp : 0 < ‖H‖ := norm_pos_iff.mpr hH
        have hLHp : 0 < ‖L H‖ := norm_pos_iff.mpr hLH
        let H₁ : V := ‖H‖⁻¹ • H
        let H₂ : V := ‖L H‖⁻¹ • L H
        have h1 : ‖H₁‖ = 1 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hHp), inv_mul_cancel₀ hHp.ne']
        have h2 : ‖H₂‖ = 1 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hLHp), inv_mul_cancel₀ hLHp.ne']
        have hval : |⟪L H₁, H₂⟫_ℝ| = ‖L H‖ / ‖H‖ := by
          have hinner : ⟪L H₁, H₂⟫_ℝ = ‖L H‖ / ‖H‖ := by
            simp only [H₁, H₂, map_smul, real_inner_smul_left, real_inner_smul_right,
              real_inner_self_eq_norm_sq]
            field_simp [hHp.ne', hLHp.ne']
          rw [hinner, abs_of_pos (div_pos hLHp hHp)]
        exact (div_le_iff₀ hHp).mp (le_csSup hA_bdd ⟨H₁, H₂, h1, h2, hval.symm⟩)
  · rw [not_nontrivial_iff_subsingleton] at hV
    have hL0 : L = 0 := Subsingleton.elim L 0
    have hA_emp : A = ∅ := Set.eq_empty_of_forall_notMem fun r ⟨H₁, _, h1, _⟩ ↦ by
      rw [Subsingleton.elim H₁ 0, norm_zero] at h1; norm_num at h1
    rw [hA_emp, Real.sSup_empty, hL0, norm_zero]

/-- For $F \in C^2(V)$, `hessianOpNorm F X = ‖fderiv ℝ (matGrad F) X‖`. -/
theorem hessianOpNorm_eq_norm_fderiv_matGrad {n : ℕ} {V : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ)}
    {F : V → ℝ} (hF : ContDiff ℝ 2 F) (X : V) :
    hessianOpNorm F X = ‖fderiv ℝ (matGrad F) X‖ := by
  have hfun : matDirDeriv2 F X = fun H₁ H₂ ↦ ⟪fderiv ℝ (matGrad F) X H₁, H₂⟫_ℝ := by
    ext H₁ H₂; rw [matDirDeriv2_def, matHessian_eq_fderiv_of_contDiff hF]
  rw [hessianOpNorm_def, hfun, bilinSphereNorm_inner_clm]

/-- For $F \in C^2(V)$, the unit-sphere norm of $D^2 F(X) - D^2 F(Y)$ equals
`‖fderiv ℝ (matGrad F) X - fderiv ℝ (matGrad F) Y‖`. -/
theorem bilinSphereNorm_matDirDeriv2_sub {n : ℕ} {V : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ)}
    {F : V → ℝ} (hF : ContDiff ℝ 2 F) (X Y : V) :
    bilinSphereNorm (fun H₁ H₂ ↦ matDirDeriv2 F X H₁ H₂ - matDirDeriv2 F Y H₁ H₂) =
      ‖fderiv ℝ (matGrad F) X - fderiv ℝ (matGrad F) Y‖ := by
  have hfun : (fun H₁ H₂ ↦ matDirDeriv2 F X H₁ H₂ - matDirDeriv2 F Y H₁ H₂) =
      fun H₁ H₂ ↦ ⟪(fderiv ℝ (matGrad F) X - fderiv ℝ (matGrad F) Y) H₁, H₂⟫_ℝ := by
    ext H₁ H₂
    simp [matDirDeriv2_def, matHessian_eq_fderiv_of_contDiff hF, inner_sub_left]
  rw [hfun, bilinSphereNorm_inner_clm]

/-- Predicate stating that $F : V \to \mathbb{R}$ has $L$-Lipschitz Hessian ($L > 0$). -/
@[expose, nolint defsWithUnderscore]
def HasLipschitzHessian {n : ℕ} {V : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ)}
    (F : V → ℝ) (L : ℝ) : Prop :=
  0 < L ∧ ∀ X Y : V,
    bilinSphereNorm (fun H₁ H₂ ↦ matDirDeriv2 F X H₁ H₂ - matDirDeriv2 F Y H₁ H₂) ≤ L * ‖X - Y‖

/-- Unfolding identity for `HasLipschitzHessian`. -/
theorem hasLipschitzHessian_def {n : ℕ} {V : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ)}
    (F : V → ℝ) (L : ℝ) :
    HasLipschitzHessian F L =
      (0 < L ∧ ∀ X Y : V,
        bilinSphereNorm (fun H₁ H₂ ↦ matDirDeriv2 F X H₁ H₂ - matDirDeriv2 F Y H₁ H₂) ≤
          L * ‖X - Y‖) := rfl

/-- Logical characterization of `HasLipschitzHessian`. -/
@[simp, grind =]
theorem hasLipschitzHessian_iff {n : ℕ} {V : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ)}
    (F : V → ℝ) (L : ℝ) :
    HasLipschitzHessian F L ↔
      0 < L ∧ ∀ X Y : V,
        bilinSphereNorm (fun H₁ H₂ ↦ matDirDeriv2 F X H₁ H₂ - matDirDeriv2 F Y H₁ H₂) ≤
          L * ‖X - Y‖ := Iff.rfl

/-- Under $F \in C^2(V)$, `HasLipschitzHessian F L` is equivalent to operator-norm Lipschitzness of
`fderiv ℝ (matGrad F)`. -/
theorem hasLipschitzHessian_iff_fderiv_matGrad {n : ℕ} {V : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ)}
    {F : V → ℝ} (hF : ContDiff ℝ 2 F) (L : ℝ) :
    HasLipschitzHessian F L ↔
      0 < L ∧ ∀ X Y : V, ‖fderiv ℝ (matGrad F) X - fderiv ℝ (matGrad F) Y‖ ≤ L * ‖X - Y‖ := by
  simp_rw [hasLipschitzHessian_iff, bilinSphereNorm_matDirDeriv2_sub hF]

/-- Pointwise bound on $\|\nabla^2 F(X)[H] - \nabla^2 F(Y)[H]\|_F$ under `HasLipschitzHessian`. -/
theorem HasLipschitzHessian.norm_matHessian_sub_le {n : ℕ}
    {V : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ)} {F : V → ℝ} {L : ℝ}
    (hF : ContDiff ℝ 2 F) (hLip : HasLipschitzHessian F L) (X Y H : V) :
    ‖matHessian F X H - matHessian F Y H‖ ≤ L * ‖X - Y‖ * ‖H‖ := by
  have hbound := ((hasLipschitzHessian_iff_fderiv_matGrad hF L).mp hLip).2 X Y
  rw [matHessian_eq_fderiv_of_contDiff hF, matHessian_eq_fderiv_of_contDiff hF]
  change ‖(fderiv ℝ (matGrad F) X - fderiv ℝ (matGrad F) Y) H‖ ≤ _
  exact ((fderiv ℝ (matGrad F) X - fderiv ℝ (matGrad F) Y).le_opNorm H).trans
    (mul_le_mul_of_nonneg_right hbound (norm_nonneg H))

/-! ### Lipschitz-Hessian Inequalities, Taylor Remainder, and Sign-Swap Counterexample -/

private theorem segment_hess_lip_bounds {n : ℕ} {V : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ)}
    {F : V → ℝ} {M : ℝ} (hF : ContDiff ℝ 2 F) (hM : 0 ≤ M) {X Y : V}
    (hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖fderiv ℝ (matGrad F) (X + t • (Y - X)) - fderiv ℝ (matGrad F) X‖ ≤
        M * ‖(X + t • (Y - X)) - X‖) :
    ‖matGrad F Y - matGrad F X - matHessian F X (Y - X)‖ ≤ (M / 2) * ‖X - Y‖ ^ 2 ∧
      |F Y - F X - ⟪matGrad F X, Y - X⟫_ℝ - (1 / 2) * ⟪matHessian F X (Y - X), Y - X⟫_ℝ| ≤
        (M / 6) * ‖X - Y‖ ^ 3 := by
  have hgrad_seg : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ‖matGrad F (X + s • (Y - X)) - matGrad F X - matHessian F X (s • (Y - X))‖ ≤
        (M / 2) * (s * ‖X - Y‖) ^ 2 := by
    intro s hs
    let H : V := s • (Y - X)
    let u : V := matGrad F (X + H) - matGrad F X - matHessian F X H
    change ‖u‖ ≤ (M / 2) * (s * ‖X - Y‖) ^ 2
    by_cases hu : u = 0
    · rw [hu, norm_zero]; exact mul_nonneg (div_nonneg hM (by norm_num)) (sq_nonneg _)
    · have hupos : 0 < ‖u‖ := norm_pos_iff.mpr hu
      let φ : ℝ → V := fun r ↦ matGrad F (X + r • H) - r • matHessian F X H
      let C : ℝ := M * (s * ‖X - Y‖) ^ 2 * ‖u‖
      let g : ℝ → ℝ := fun r ↦ C * (r ^ 2 / 2) - ⟪φ r, u⟫_ℝ
      have hderiv_g : ∀ r : ℝ, HasDerivAt g
          (C * r - ⟪matHessian F (X + r • H) H - matHessian F X H, u⟫_ℝ) r := by
        intro r
        have hd1 : HasDerivAt (fun τ ↦ matGrad F (X + τ • H)) (matHessian F (X + r • H) H) r := by
          rw [matHessian_eq_fderiv_of_contDiff hF]
          exact (differentiableAt_matGrad_of_contDiff hF _).hasFDerivAt.comp_hasDerivAt
            r (hasDerivAt_line_add X H r)
        have hdφ := (hd1.sub ((hasDerivAt_id' r).smul_const (matHessian F X H))).congr_deriv
          (by rw [one_smul])
        have hdu : HasDerivAt (fun τ ↦ ⟪φ τ, u⟫_ℝ)
            ⟪matHessian F (X + r • H) H - matHessian F X H, u⟫_ℝ r := by
          have hd_clm := (innerSL ℝ u).hasFDerivAt.comp_hasDerivAt r hdφ
          have hfn : ((innerSL ℝ u) ∘ ((fun τ ↦ matGrad F (X + τ • H)) -
              fun τ ↦ τ • matHessian F X H)) = fun τ ↦ ⟪φ τ, u⟫_ℝ := by
            ext τ
            simp only [Function.comp_apply, Pi.sub_apply, innerSL_apply_apply, real_inner_comm u, φ]
          rw [← hfn, real_inner_comm]
          exact hd_clm
        have hdq : HasDerivAt (fun τ : ℝ ↦ C * (τ ^ 2 / 2)) (C * r) r := by
          convert (((hasDerivAt_pow 2 r).div_const 2).const_mul C) using 1; ring
        exact hdq.sub hdu
      have hmono : MonotoneOn g (Set.Icc 0 1) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
          (Differentiable.continuous fun r ↦ (hderiv_g r).differentiableAt).continuousOn
          (fun r _ ↦ (hderiv_g r).differentiableAt.differentiableWithinAt) fun r hr ↦ ?_
        rw [interior_Icc] at hr
        rw [(hderiv_g r).deriv, sub_nonneg]
        have hrs : r * s ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨mul_nonneg hr.1.le hs.1, (mul_le_mul hr.2.le hs.2 hs.1 zero_le_one).trans_eq (one_mul 1)⟩
        have hop : ‖fderiv ℝ (matGrad F) (X + r • H) - fderiv ℝ (matGrad F) X‖ ≤
            M * ‖(X + r • H) - X‖ := by simpa only [H, smul_smul] using hseg (r * s) hrs
        have h2 : ‖matHessian F (X + r • H) H - matHessian F X H‖ ≤
            (M * ‖(X + r • H) - X‖) * ‖H‖ := by
          rw [matHessian_eq_fderiv_of_contDiff hF, matHessian_eq_fderiv_of_contDiff hF]
          exact ((fderiv ℝ (matGrad F) (X + r • H) - fderiv ℝ (matGrad F) X).le_opNorm H).trans
            (mul_le_mul_of_nonneg_right hop (norm_nonneg H))
        have hH : ‖H‖ = s * ‖X - Y‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1, norm_sub_rev]
        have hrH : ‖(X + r • H) - X‖ = r * (s * ‖X - Y‖) := by
          rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hr.1, hH]
        rw [hH, hrH] at h2
        exact ((real_inner_le_norm _ u).trans
          (mul_le_mul_of_nonneg_right h2 (norm_nonneg u))).trans_eq (by dsimp only [C]; ring)
      have hg01 : C * ((0 : ℝ) ^ 2 / 2) - ⟪φ 0, u⟫_ℝ ≤ C * ((1 : ℝ) ^ 2 / 2) - ⟪φ 1, u⟫_ℝ :=
        hmono ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
      have hφ10 : ⟪φ 1, u⟫_ℝ - ⟪φ 0, u⟫_ℝ = ‖u‖ ^ 2 := by
        rw [← inner_sub_left]
        have hsub : φ 1 - φ 0 = u := by simp only [φ, u, one_smul, zero_smul, add_zero]; abel
        rw [hsub, real_inner_self_eq_norm_sq]
      have hC1 : C * ((1 : ℝ) ^ 2 / 2) = (M / 2) * (s * ‖X - Y‖) ^ 2 * ‖u‖ := by
        dsimp only [C]; ring
      have hC0 : C * ((0 : ℝ) ^ 2 / 2) = 0 := by ring
      rw [hC0, hC1] at hg01
      have hmul : ‖u‖ * ‖u‖ ≤ ((M / 2) * (s * ‖X - Y‖) ^ 2) * ‖u‖ := by
        have hsq : ‖u‖ ^ 2 ≤ (M / 2) * (s * ‖X - Y‖) ^ 2 * ‖u‖ := by linarith
        rwa [← sq]
      exact le_of_mul_le_mul_right hmul hupos
  have hgrad1 := hgrad_seg 1 ⟨zero_le_one, le_rfl⟩
  rw [one_smul, add_sub_cancel, one_mul] at hgrad1
  refine ⟨hgrad1, ?_⟩
  let H : V := Y - X
  let ψ : ℝ → ℝ := fun t ↦
    F (X + t • H) - F X - t * ⟪matGrad F X, H⟫_ℝ - (t ^ 2 / 2) * ⟪matHessian F X H, H⟫_ℝ
  have hderiv_ψ : ∀ t : ℝ, HasDerivAt ψ
      ⟪matGrad F (X + t • H) - matGrad F X - matHessian F X (t • H), H⟫_ℝ t := by
    intro t
    have hdiff : DifferentiableAt ℝ F (X + t • H) := (hF.differentiable (by decide)) (X + t • H)
    have hdF : HasDerivAt (fun s ↦ F (X + s • H)) ⟪matGrad F (X + t • H), H⟫_ℝ t := by
      rw [matGrad_def, inner_gradient_left]
      exact hdiff.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_line_add X H t)
    have hd1 : HasDerivAt (fun s : ℝ ↦ s * ⟪matGrad F X, H⟫_ℝ) ⟪matGrad F X, H⟫_ℝ t := by
      simpa only [one_mul] using (hasDerivAt_id' t).mul_const ⟪matGrad F X, H⟫_ℝ
    have hd2 : HasDerivAt (fun s : ℝ ↦ (s ^ 2 / 2) * ⟪matHessian F X H, H⟫_ℝ)
        (t * ⟪matHessian F X H, H⟫_ℝ) t := by
      convert (((hasDerivAt_pow 2 t).div_const 2).mul_const ⟪matHessian F X H, H⟫_ℝ) using 1; ring
    refine (((hdF.sub_const (F X)).sub hd1).sub hd2).congr_deriv ?_
    rw [matHessian_smul (differentiableAt_matGrad_of_contDiff hF X),
      inner_sub_left, inner_sub_left, real_inner_smul_left]
  let K : ℝ := M * ‖X - Y‖ ^ 3
  have hbound_ψ : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      |⟪matGrad F (X + t • H) - matGrad F X - matHessian F X (t • H), H⟫_ℝ| ≤ (K / 2) * t ^ 2 := by
    intro t ht
    calc
      |⟪matGrad F (X + t • H) - matGrad F X - matHessian F X (t • H), H⟫_ℝ|
        ≤ ‖matGrad F (X + t • H) - matGrad F X - matHessian F X (t • H)‖ * ‖H‖ :=
          abs_real_inner_le_norm _ H
      _ ≤ ((M / 2) * (t * ‖X - Y‖) ^ 2) * ‖X - Y‖ := by
          have hH_norm : ‖H‖ = ‖X - Y‖ := norm_sub_rev Y X
          rw [hH_norm]
          exact mul_le_mul_of_nonneg_right (hgrad_seg t ⟨ht.1.le, ht.2.le⟩) (norm_nonneg _)
      _ = (K / 2) * t ^ 2 := by dsimp only [K]; ring
  have hd_cub : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ (K / 6) * s ^ 3) ((K / 2) * t ^ 2) t := fun t ↦ by
    convert ((hasDerivAt_pow 3 t).const_mul (K / 6)) using 1; ring
  have hmono_pos : MonotoneOn (fun t : ℝ ↦ (K / 6) * t ^ 3 - ψ t) (Set.Icc 0 1) := by
    have hd_sub := fun t ↦ (hd_cub t).sub (hderiv_ψ t)
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (Differentiable.continuous fun t ↦ (hd_sub t).differentiableAt).continuousOn
      (fun t _ ↦ (hd_sub t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
    rw [interior_Icc] at ht
    change 0 ≤ deriv ((fun s : ℝ ↦ (K / 6) * s ^ 3) - ψ) t
    rw [(hd_sub t).deriv, sub_nonneg]
    exact (le_abs_self _).trans (hbound_ψ t ht)
  have hmono_neg : MonotoneOn (fun t : ℝ ↦ (K / 6) * t ^ 3 + ψ t) (Set.Icc 0 1) := by
    have hd_add := fun t ↦ (hd_cub t).add (hderiv_ψ t)
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (Differentiable.continuous fun t ↦ (hd_add t).differentiableAt).continuousOn
      (fun t _ ↦ (hd_add t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
    rw [interior_Icc] at ht
    change 0 ≤ deriv ((fun s : ℝ ↦ (K / 6) * s ^ 3) + ψ) t
    rw [(hd_add t).deriv]
    linarith [neg_le_of_abs_le (hbound_ψ t ht)]
  have hle1 : (K / 6) * (0 : ℝ) ^ 3 - ψ 0 ≤ (K / 6) * (1 : ℝ) ^ 3 - ψ 1 :=
    hmono_pos ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  have hle2 : (K / 6) * (0 : ℝ) ^ 3 + ψ 0 ≤ (K / 6) * (1 : ℝ) ^ 3 + ψ 1 :=
    hmono_neg ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  have hψ0 : ψ 0 = 0 := by dsimp only [ψ]; rw [zero_smul, add_zero]; ring
  have hψ1 : ψ 1 =
      F Y - F X - ⟪matGrad F X, Y - X⟫_ℝ - (1 / 2) * ⟪matHessian F X (Y - X), Y - X⟫_ℝ := by
    simp only [ψ, H, one_smul, add_sub_cancel, one_mul, one_pow]
  have hK1 : (K / 6) * (1 : ℝ) ^ 3 = (M / 6) * ‖X - Y‖ ^ 3 := by dsimp only [K]; ring
  have hK0 : (K / 6) * (0 : ℝ) ^ 3 = 0 := by ring
  rw [hK0, hK1, hψ0] at hle1 hle2
  rw [← hψ1, abs_le]
  constructor <;> linarith

/-- Combined Lipschitz-Hessian gradient and cubic Taylor bounds for $F \in C^2(V)$. -/
theorem hess_lip_bounds {n : ℕ} {V : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ)}
    {F : V → ℝ} {L : ℝ} (hF : ContDiff ℝ 2 F) (hLip : HasLipschitzHessian F L) (X Y : V) :
    ‖matGrad F Y - matGrad F X - matHessian F X (Y - X)‖ ≤ (L / 2) * ‖X - Y‖ ^ 2 ∧
      |F Y - F X - ⟪matGrad F X, Y - X⟫_ℝ - (1 / 2) * ⟪matHessian F X (Y - X), Y - X⟫_ℝ| ≤
        (L / 6) * ‖X - Y‖ ^ 3 :=
  segment_hess_lip_bounds hF hLip.1.le fun t _ ↦
    ((hasLipschitzHessian_iff_fderiv_matGrad hF L).mp hLip).2 (X + t • (Y - X)) X

/-- First Lipschitz-Hessian inequality:
$\|\nabla F(Y) - \nabla F(X) - \nabla^2 F(X)[Y - X]\|_F \leq \frac{L}{2} \|X - Y\|_F^2$. -/
theorem norm_matGrad_sub_matHessian_le {n : ℕ} {V : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ)}
    {F : V → ℝ} {L : ℝ} (hF : ContDiff ℝ 2 F) (hLip : HasLipschitzHessian F L) (X Y : V) :
    ‖matGrad F Y - matGrad F X - matHessian F X (Y - X)‖ ≤ (L / 2) * ‖X - Y‖ ^ 2 :=
  (hess_lip_bounds hF hLip X Y).1

/-- Second Lipschitz-Hessian inequality:
$|F(Y) - F(X) - \langle \nabla F(X), Y - X \rangle -
\frac{1}{2}\langle \nabla^2 F(X)[Y - X], Y - X \rangle| \leq \frac{L}{6} \|X - Y\|_F^3$. -/
theorem abs_sub_taylor_quad_le {n : ℕ} {V : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ)}
    {F : V → ℝ} {L : ℝ} (hF : ContDiff ℝ 2 F) (hLip : HasLipschitzHessian F L) (X Y : V) :
    |F Y - F X - ⟪matGrad F X, Y - X⟫_ℝ - (1 / 2) * ⟪matHessian F X (Y - X), Y - X⟫_ℝ| ≤
      (L / 6) * ‖X - Y‖ ^ 3 :=
  (hess_lip_bounds hF hLip X Y).2

/-- Explicit cubic Taylor bound $|F(X + H) - F(X) - DF(X)[H] - \frac{1}{2} D^2 F(X)[H, H]| \leq
\frac{L}{6} \|H\|_F^3$ for $F \in C^2(V)$ with $L$-Lipschitz Hessian. -/
theorem abs_taylor_remainder_le_of_hasLipschitzHessian {n : ℕ}
    {V : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ)} {F : V → ℝ} {L : ℝ}
    (hF : ContDiff ℝ 2 F) (hLip : HasLipschitzHessian F L) (X H : V) :
    |F (X + H) - F X - matDirDeriv F X H - (1 / 2) * matDirDeriv2 F X H H| ≤
      (L / 6) * ‖H‖ ^ 3 := by
  rw [matDirDeriv_eq_inner_matGrad ((hF.differentiable (by decide)) X), matDirDeriv2_def]
  have h := abs_sub_taylor_quad_le hF hLip X (X + H)
  have hsub1 : (X + H) - X = H := add_sub_cancel_left X H
  have hsub2 : ‖X - (X + H)‖ = ‖H‖ := by rw [sub_add_cancel_left, norm_neg]
  rwa [hsub1, hsub2] at h

/-- Matrix Taylor expansion with $\mathcal{O}(\|H\|_F^3)$ remainder for any $C^3$ function
$F : V \to \mathbb{R}$ on a matrix subspace $V \subseteq \mathbb{R}^{n \times n}$. -/
theorem taylor_remainder_isBigO_cube {n : ℕ} {V : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ)}
    {F : V → ℝ} (hF : ContDiff ℝ 3 F) (X : V) :
    (fun H : V ↦ F (X + H) - F X - matDirDeriv F X H - (1 / 2) * matDirDeriv2 F X H H) =O[𝓝 0]
      (fun H : V ↦ ‖H‖ ^ 3) := by
  have hF2 : ContDiff ℝ 2 F := hF.of_le (by norm_num)
  have hG2 : ContDiff ℝ 2 (matGrad F) :=
    (InnerProductSpace.toDual ℝ V).symm.toContinuousLinearEquiv.contDiff.comp
      (hF.fderiv_right (m := 2) (by norm_num))
  have hDG1 : ContDiff ℝ 1 (fderiv ℝ (matGrad F)) := hG2.fderiv_right (m := 1) (by norm_num)
  obtain ⟨K, U, hU_nhds, hLipU⟩ := (hDG1.contDiffAt (x := X)).exists_lipschitzOnWith
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hU_nhds
  refine Asymptotics.IsBigO.of_bound ((K : ℝ) / 6) ?_
  filter_upwards [Metric.ball_mem_nhds (0 : V) hr_pos] with H hH
  rw [Metric.mem_ball, dist_zero_right] at hH
  rw [matDirDeriv_eq_inner_matGrad ((hF2.differentiable (by decide)) X), matDirDeriv2_def]
  have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖fderiv ℝ (matGrad F) (X + t • ((X + H) - X)) - fderiv ℝ (matGrad F) X‖ ≤
        (K : ℝ) * ‖(X + t • ((X + H) - X)) - X‖ := by
    intro t ht
    have hmem : X + t • ((X + H) - X) ∈ U := hr_sub (by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, add_sub_cancel_left,
        norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg H) ht.2).trans_lt hH)
    simpa only [dist_eq_norm] using
      hLipU.dist_le_mul _ hmem X (hr_sub (Metric.mem_ball_self hr_pos))
  have hb := (segment_hess_lip_bounds hF2 K.coe_nonneg hseg).2
  have hsub1 : (X + H) - X = H := add_sub_cancel_left X H
  have hsub2 : ‖X - (X + H)‖ = ‖H‖ := by rw [sub_add_cancel_left, norm_neg]
  rw [hsub1, hsub2] at hb
  simpa only [Real.norm_eq_abs, abs_pow, abs_norm] using hb

/-- Counterexample on $2 \times 2$ real symmetric matrices (`symmSubmodule 2`): the quadratic
objective $F(X) = \frac{1}{2}\|X\|_F^2$ is $C^2$ and has $1$-Lipschitz Hessian, yet at $X = 0$ and
$Y = I_2$ the swapped gradient difference exceeds $\frac{1}{2}\|X - Y\|_F^2$. -/
theorem hess_lip_printed_sign_counterexample :
    let F : symmSubmodule 2 → ℝ := fun X ↦ (1 / 2 : ℝ) * ‖X‖ ^ 2
    let X : symmSubmodule 2 := 0
    let Y : symmSubmodule 2 := ⟨1, mem_symmSubmodule_iff.mpr Matrix.isSymm_one⟩
    ContDiff ℝ 2 F ∧ HasLipschitzHessian F 1 ∧
      ¬ (‖matGrad F X - matGrad F Y - matHessian F X (Y - X)‖ ≤ (1 / 2) * ‖X - Y‖ ^ 2) := by
  intro F X Y
  have hF_smooth : ContDiff ℝ 2 F :=
    contDiff_const.mul ((contDiff_id (𝕜 := ℝ) (E := symmSubmodule 2)).norm_sq ℝ)
  have hgrad : matGrad F = id := by
    ext Z : 1; rw [matGrad_def]; refine HasGradientAt.gradient ?_
    rw [hasGradientAt_iff_hasFDerivAt]
    have hd : HasFDerivAt (fun W : symmSubmodule 2 ↦ ‖W‖ ^ 2)
        ((2 : ℕ) • (innerSL ℝ Z).comp (ContinuousLinearMap.id ℝ (symmSubmodule 2))) Z :=
      (hasFDerivAt_id Z).norm_sq
    refine (hd.const_mul (1 / 2 : ℝ)).congr_fderiv ?_
    ext U
    simp only [smul_apply, two_smul, add_apply, ContinuousLinearMap.comp_id, smul_eq_mul,
      innerSL_apply_apply, InnerProductSpace.toDual_apply_apply, id_eq]
    ring
  have hhess : ∀ Z H : symmSubmodule 2, matHessian F Z H = H := fun Z H ↦ by
    rw [matHessian_def, hgrad]; exact (hasDerivAt_line_add Z H 0).deriv
  have hLip : HasLipschitzHessian F 1 := by
    refine ⟨one_pos, fun Z₁ Z₂ ↦ ?_⟩
    have hzero : (fun H₁ H₂ : symmSubmodule 2 ↦ matDirDeriv2 F Z₁ H₁ H₂ - matDirDeriv2 F Z₂ H₁ H₂) =
        fun H₁ H₂ ↦ ⟪(0 : symmSubmodule 2 →L[ℝ] symmSubmodule 2) H₁, H₂⟫_ℝ := by
      ext H₁ H₂
      rw [matDirDeriv2_def, matDirDeriv2_def, hhess, hhess, sub_self, zero_apply, inner_zero_left]
    rw [hzero, bilinSphereNorm_inner_clm, norm_zero, one_mul]
    exact norm_nonneg _
  refine ⟨hF_smooth, hLip, ?_⟩
  have hY_sq : ‖Y‖ ^ 2 = 2 := by
    rw [← real_inner_self_eq_norm_sq, submodule_inner_eq_trace]
    change ((1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * 1).trace = 2
    rw [Matrix.transpose_one, one_mul, Matrix.trace_one, Fintype.card_fin]
    norm_num
  have hlhs : matGrad F X - matGrad F Y - matHessian F X (Y - X) = (-2 : ℝ) • Y := by
    rw [hgrad, hhess]; dsimp [X]; module
  have hlen : ‖(-2 : ℝ) • Y‖ = 2 * ‖Y‖ := by
    have habs : |(-2 : ℝ)| = 2 := by norm_num
    rw [norm_smul, Real.norm_eq_abs, habs]
  intro hbad
  have hrhs : (1 / 2 : ℝ) * ‖X - Y‖ ^ 2 = 1 := by
    have hXY : X - Y = -Y := zero_sub Y
    rw [hXY, norm_neg, hY_sq]
    norm_num
  rw [hlhs, hlen, hrhs] at hbad
  have hsq : (2 * ‖Y‖) ^ 2 ≤ 1 ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg two_pos.le (norm_nonneg Y)) hbad 2
  have h8 : (2 * ‖Y‖) ^ 2 = 8 := by linear_combination 4 * hY_sq
  linarith

/-! ### Vectorization of the Hessian -/

private theorem matrix_eq_sum_vec_single {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    M = ∑ pq : Fin n × Fin n, (Matrix.vec M pq) • Matrix.single pq.2 pq.1 (1 : ℝ) := by
  ext r c
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.vec, smul_eq_mul]
  rw [Finset.sum_eq_single (c, r)]
  · simp
  · intro pq _ hpq; simp only [Matrix.single_apply]; split_ifs with h
    · exact absurd (Prod.ext h.2 h.1) hpq
    · ring
  · simp

/-- Ambient self-adjoint extension of `fderiv ℝ (matGrad F) X` via orthogonal projection. -/
@[expose, nolint defsWithUnderscore]
def ambientHessianCLM {n : ℕ} {V : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ)} (F : V → ℝ) (X : V) :
    Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
  V.subtypeL ∘L fderiv ℝ (matGrad F) X ∘L V.orthogonalProjectionOnto

/-- Unfolding identity for `ambientHessianCLM`. -/
theorem ambientHessianCLM_def {n : ℕ} {V : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ)}
    (F : V → ℝ) (X : V) :
    ambientHessianCLM F X = V.subtypeL ∘L fderiv ℝ (matGrad F) X ∘L V.orthogonalProjectionOnto :=
  rfl

/-- `ambientHessianCLM F X` factors through `V.starProjection`. -/
theorem ambientHessianCLM_comp_starProjection {n : ℕ} {V : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ)}
    (F : V → ℝ) (X : V) (M : Matrix (Fin n) (Fin n) ℝ) :
    ambientHessianCLM F X (V.starProjection M) = ambientHessianCLM F X M := by
  have hproj : V.orthogonalProjectionOnto (V.starProjection M) = V.orthogonalProjectionOnto M := by
    apply Subtype.ext
    rw [Submodule.coe_orthogonalProjectionOnto_apply, Submodule.coe_orthogonalProjectionOnto_apply]
    exact DFunLike.congr_fun V.isIdempotentElem_starProjection M
  rw [ambientHessianCLM_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    hproj, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]

/-- On $H \in V$, `ambientHessianCLM F X` agrees with `matHessian F X H` when $F \in C^2(V)$. -/
theorem ambientHessianCLM_coe_apply {n : ℕ} {V : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ)}
    {F : V → ℝ} (hF : ContDiff ℝ 2 F) (X H : V) :
    ambientHessianCLM F X (H : Matrix (Fin n) (Fin n) ℝ) =
      (matHessian F X H : Matrix (Fin n) (Fin n) ℝ) := by
  have hproj : V.orthogonalProjectionOnto (H : Matrix (Fin n) (Fin n) ℝ) = H := by
    apply Subtype.ext
    rw [Submodule.coe_orthogonalProjectionOnto_apply, Submodule.starProjection_eq_self_iff]
    exact H.2
  rw [ambientHessianCLM_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    hproj, matHessian_eq_fderiv_of_contDiff hF, Submodule.subtypeL_apply]

/-- Canonical symmetric $(n^2 \times n^2)$ matrix `hessianVecMatrix F X` representing the
vectorized Hessian via orthogonal projection onto $V$. -/
@[expose, nolint defsWithUnderscore]
def hessianVecMatrix {n : ℕ} {V : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ)} (F : V → ℝ) (X : V) :
    Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ :=
  Matrix.of fun rs pq ↦
    Matrix.vec (ambientHessianCLM F X (Matrix.single pq.2 pq.1 (1 : ℝ))) rs

/-- Unfolding identity for `hessianVecMatrix`. -/
theorem hessianVecMatrix_def {n : ℕ} {V : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ)}
    (F : V → ℝ) (X : V) :
    hessianVecMatrix F X = Matrix.of fun rs pq ↦
      Matrix.vec (ambientHessianCLM F X (Matrix.single pq.2 pq.1 (1 : ℝ))) rs := rfl

/-- Action of `hessianVecMatrix F X` on any vectorized ambient matrix $M$. -/
theorem hessianVecMatrix_mulVec_vec {n : ℕ} {V : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ)}
    (F : V → ℝ) (X : V) (M : Matrix (Fin n) (Fin n) ℝ) :
    hessianVecMatrix F X *ᵥ Matrix.vec M = Matrix.vec (ambientHessianCLM F X M) := by
  ext rs
  simp only [Matrix.mulVec, dotProduct, hessianVecMatrix_def, Matrix.of_apply]
  conv_rhs => rw [matrix_eq_sum_vec_single M, map_sum, Matrix.vec_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun pq _ ↦ ?_
  rw [map_smul, Matrix.vec_smul, Pi.smul_apply, smul_eq_mul, mul_comm]

/-- Vectorization identity $\mathrm{vec}(\nabla^2 F(X)[H]) = A(X)\,\mathrm{vec}(H)$ for
$H \in V$. -/
theorem vec_matHessian_eq_hessianVecMatrix_mulVec {n : ℕ}
    {V : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ)} {F : V → ℝ} (hF : ContDiff ℝ 2 F) (X H : V) :
    Matrix.vec (matHessian F X H : Matrix (Fin n) (Fin n) ℝ) =
      hessianVecMatrix F X *ᵥ Matrix.vec (H : Matrix (Fin n) (Fin n) ℝ) := by
  rw [hessianVecMatrix_mulVec_vec, ambientHessianCLM_coe_apply hF]

/-- Existence of a matrix $A(X) \in \mathbb{R}^{n^2 \times n^2}$ satisfying
$\mathrm{vec}(\nabla^2 F(X)[H]) = A(X)\,\mathrm{vec}(H)$ for all $H \in V$. -/
theorem exists_hessian_vec_matrix {n : ℕ} {V : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ)}
    {F : V → ℝ} (hF : ContDiff ℝ 2 F) (X : V) :
    ∃ A_mat : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ, ∀ H : V,
      Matrix.vec (matHessian F X H : Matrix (Fin n) (Fin n) ℝ) =
        A_mat *ᵥ Matrix.vec (H : Matrix (Fin n) (Fin n) ℝ) :=
  ⟨hessianVecMatrix F X, vec_matHessian_eq_hessianVecMatrix_mulVec hF X⟩

/-- Bilinear form identity $\mathrm{vec}(H_1)^\top A(X)\,\mathrm{vec}(H_2) = D^2 F(X)[H_1, H_2]$. -/
theorem vec_dotProduct_hessianVecMatrix_mulVec {n : ℕ}
    {V : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ)} {F : V → ℝ} (hF : ContDiff ℝ 2 F)
    (X H₁ H₂ : V) :
    Matrix.vec (H₁ : Matrix (Fin n) (Fin n) ℝ) ⬝ᵥ
        (hessianVecMatrix F X *ᵥ Matrix.vec (H₂ : Matrix (Fin n) (Fin n) ℝ)) =
      matDirDeriv2 F X H₁ H₂ := by
  rw [← vec_matHessian_eq_hessianVecMatrix_mulVec hF, Matrix.vec_dotProduct_vec,
    ← frobenius_real_inner_eq_trace, ← Submodule.coe_inner, real_inner_comm, ← matDirDeriv2_def,
    matDirDeriv2_symm hF]

/-- Symmetry of `hessianVecMatrix F X` when $F \in C^2(V)$. -/
theorem hessianVecMatrix_isSymm {n : ℕ} {V : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ)}
    {F : V → ℝ} (hF : ContDiff ℝ 2 F) (X : V) : (hessianVecMatrix F X).IsSymm := by
  ext rs pq
  simp only [Matrix.transpose_apply, hessianVecMatrix_def, Matrix.of_apply, Matrix.vec]
  let E₁ : Matrix (Fin n) (Fin n) ℝ := Matrix.single rs.2 rs.1 1
  let E₂ : Matrix (Fin n) (Fin n) ℝ := Matrix.single pq.2 pq.1 1
  rw [← inner_single_one (ambientHessianCLM F X E₁) pq.2 pq.1,
    ← inner_single_one (ambientHessianCLM F X E₂) rs.2 rs.1]
  let P₁ : V := V.orthogonalProjectionOnto E₁
  let P₂ : V := V.orthogonalProjectionOnto E₂
  let W₁ : V := fderiv ℝ (matGrad F) X P₁
  let W₂ : V := fderiv ℝ (matGrad F) X P₂
  change ⟪(W₁ : Matrix (Fin n) (Fin n) ℝ), E₂⟫_ℝ = ⟪(W₂ : Matrix (Fin n) (Fin n) ℝ), E₁⟫_ℝ
  have ho2 : ⟪(W₁ : Matrix (Fin n) (Fin n) ℝ), E₂ - V.starProjection E₂⟫_ℝ = 0 := by
    rw [real_inner_comm, Submodule.starProjection_inner_eq_zero _ _ W₁.2]
  have ho1 : ⟪(W₂ : Matrix (Fin n) (Fin n) ℝ), E₁ - V.starProjection E₁⟫_ℝ = 0 := by
    rw [real_inner_comm, Submodule.starProjection_inner_eq_zero _ _ W₂.2]
  have heq2 : ⟪(W₁ : Matrix (Fin n) (Fin n) ℝ), E₂⟫_ℝ = ⟪W₁, P₂⟫_ℝ :=
    sub_eq_zero.mp ((inner_sub_right (W₁ : Matrix (Fin n) (Fin n) ℝ) E₂
      (V.starProjection E₂)).symm.trans ho2)
  have heq1 : ⟪(W₂ : Matrix (Fin n) (Fin n) ℝ), E₁⟫_ℝ = ⟪W₂, P₁⟫_ℝ :=
    sub_eq_zero.mp ((inner_sub_right (W₂ : Matrix (Fin n) (Fin n) ℝ) E₁
      (V.starProjection E₁)).symm.trans ho1)
  rw [heq2, heq1]
  change ⟪fderiv ℝ (matGrad F) X P₁, P₂⟫_ℝ = ⟪fderiv ℝ (matGrad F) X P₂, P₁⟫_ℝ
  rw [← matHessian_eq_fderiv_of_contDiff hF, ← matHessian_eq_fderiv_of_contDiff hF,
    ← matDirDeriv2_def, ← matDirDeriv2_def, matDirDeriv2_symm hF]

/-! ### First- and Second-Order Chain Rule Identities -/

/-- First-order directional chain rule on normed spaces:
$D(F \circ G)(X)[H] = DF(G(X))[DG(X)[H]]$. -/
theorem matDirDeriv_comp_normed {E₁ E₂ E₃ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup E₃] [NormedSpace ℝ E₃]
    {F : E₂ → E₃} {G : E₁ → E₂} {X : E₁}
    (hF : DifferentiableAt ℝ F (G X)) (hG : DifferentiableAt ℝ G X) (H : E₁) :
    matDirDeriv (F ∘ G) X H = matDirDeriv F (G X) (matDirDeriv G X H) := by
  rw [matDirDeriv_eq_fderiv (hF.comp X hG), fderiv_comp X hF hG,
    ContinuousLinearMap.comp_apply, ← matDirDeriv_eq_fderiv hG, ← matDirDeriv_eq_fderiv hF]

/-- First-order directional chain rule on a matrix subspace $V \subseteq \mathbb{R}^{n \times n}$:
$D(F \circ G)(X)[H] = DF(G(X))[DG(X)[H]]$. -/
theorem matDirDeriv_comp {n : ℕ} {V : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ)}
    {F : V → ℝ} {G : V → V} {X : V}
    (hF : DifferentiableAt ℝ F (G X)) (hG : DifferentiableAt ℝ G X) (H : V) :
    matDirDeriv (F ∘ G) X H = matDirDeriv F (G X) (matDirDeriv G X H) :=
  matDirDeriv_comp_normed hF hG H

/-- Second-order directional chain rule on a matrix subspace $V \subseteq \mathbb{R}^{n \times n}$:
for any $C^2$ scalar function $F : V \to \mathbb{R}$ and any $C^2$ map $G : V \to V$,
$D^2(F \circ G)(X)[H, H] = D^2 F(G(X))[DG(X)[H], DG(X)[H]] + DF(G(X))[D^2 G(X)[H, H]]$. -/
theorem matDirDeriv2_comp {n : ℕ} {V : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ)}
    {F : V → ℝ} {G : V → V} (hF : ContDiff ℝ 2 F) (hG : ContDiff ℝ 2 G) (X H : V) :
    matDirDeriv2 (F ∘ G) X H H =
      matDirDeriv2 F (G X) (matDirDeriv G X H) (matDirDeriv G X H) +
        matDirDeriv F (G X) (vecDirDeriv2 G X H) := by
  have hFG : ContDiff ℝ 2 (F ∘ G) := hF.comp hG
  rw [matDirDeriv2_self_eq_iteratedDeriv hFG]
  let γ : ℝ → V := fun t ↦ G (X + t • H)
  have hγ : ContDiff ℝ 2 γ := hG.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  have hγ0 : γ 0 = G X := by simp [γ]
  have hvcomp := iteratedDeriv_vcomp_two (g := F) (f := γ) (x := 0)
    (hγ0.symm ▸ hF.contDiffAt) hγ.contDiffAt
  change iteratedDeriv 2 (F ∘ γ) 0 = _
  rw [hvcomp, hγ0]
  congr 1
  · have hfin : (fun _ : Fin 2 ↦ deriv γ 0) = ![matDirDeriv G X H, matDirDeriv G X H] :=
      funext <| Fin.forall_fin_two.mpr ⟨rfl, rfl⟩
    rw [hfin, ← matDirDeriv2_eq_iteratedFDeriv hF]
  · exact
      (matDirDeriv_eq_fderiv ((hF.differentiable (by decide)) (G X)) (vecDirDeriv2 G X H)).symm

/-- Combined first- and second-order chain rule theorem on a matrix subspace $V$ for
$F \in C^2(V)$ and $G \in C^2(V, V)$. -/
theorem chain_rule_first_and_second_order {n : ℕ} {V : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ)}
    {F : V → ℝ} {G : V → V} (hF : ContDiff ℝ 2 F) (hG : ContDiff ℝ 2 G) (X H : V) :
    matDirDeriv (F ∘ G) X H = matDirDeriv F (G X) (matDirDeriv G X H) ∧
      matDirDeriv2 (F ∘ G) X H H =
        matDirDeriv2 F (G X) (matDirDeriv G X H) (matDirDeriv G X H) +
          matDirDeriv F (G X) (vecDirDeriv2 G X H) :=
  ⟨matDirDeriv_comp ((hF.differentiable (by decide)) (G X))
    ((hG.differentiable (by decide)) X) H,
   matDirDeriv2_comp hF hG X H⟩

end Papers.arxiv_2209_01229
