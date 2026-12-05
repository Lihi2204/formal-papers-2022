module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Liwei Zhang, Haoyang Liu, and Xiantao Xiao, "Regrets of Proximal Method of Multipliers for Online
Non-convex Optimization with Long Term Constraints", arXiv:2204.10986 (v2),
https://arxiv.org/abs/2204.10986. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.Topology.MetricSpace.Bounded

import PaperLib.Optimization.NonlinearProgramming.MeritFunction
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions and Variational Helpers for Online Proximal Method of Multipliers (OPMM)

This module defines the Euclidean carriers, quadratic approximations, augmented Lagrangian,
proximal subproblem objective, algorithm trajectory predicate, paper constants, and variational
and calculus helper lemmas used to formalize the online proximal method of multipliers (OPMM)
for non-convex online optimization with long-term constraints.

## Main declarations

- **Euclidean vector operators and feasibility**: `posPartVec`, `constraintVec`,
  `feasibleSet`, with `_def` and `@[simp, grind =]` APIs and nonexpansiveness /
  monotonicity bounds.
- **Quadratic approximations and augmented Lagrangian**: `quadApprox`,
  `quadApproxVec`, `augLagrangian`, `opmmSubproblemObj`, with exact
  gradient (`HasGradientAt`) and global convexity (`ConvexOn`) theorems.
- **Algorithm trajectory**: `IsOPMMTrajectory` (0-based indexing corresponding to paper
  rounds $t = 1, 2, \ldots$), with feasibility (`IsOPMMTrajectory.mem_C`) and dual nonnegativity
  (`IsOPMMTrajectory.lam_nonneg`).
- **Paper constants**: `beta0`, `vartheta`, `psi`,
  `kappa0`, `kappa1`, `kappa2`, `kappa3`, and the linear
  decomposition `psi_eq_kappa_linear`.
- **Variational and calculus helpers**: `norm_sub_le_diam_of_isCompact`,
  `norm_toEuclideanLin_le`, `abs_inner_toEuclideanLin_le`,
  `neg_grad_mem_normalCone_of_isMinOn`, `prox_isMinOn_ineq`,
  `abs_inner_grad_sub_le_of_lipschitzOn`,
  `mem_normalCone_of_mem_orthogonal_vectorSpan`,
  `norm_starProjection_vectorSpan_grad_le_of_lipschitzOn`,
  `abs_sub_sub_inner_le_of_lipschitzGradOn`.

## Source correspondence

Anchored to `arXiv:2204.10986v2` (`PMM_Nonconvex_Online_v2.tex`):
- Section 1 (Eqs. (1), (5), (6), and Algorithm 1):
  `feasibleSet`, `quadApprox`, `quadApproxVec`, `augLagrangian`, `opmmSubproblemObj`,
  `IsOPMMTrajectory`.
- Section 2 (Eqs. (7), (8), and (15)):
  `beta0`, `vartheta`, `psi`, `kappa0`, `kappa1`, `kappa2`, `kappa3`, `psi_eq_kappa_linear`.
-/

namespace Papers.arxiv_2204_10986

open scoped BigOperators InnerProductSpace Matrix.Norms.L2Operator

@[expose] public section

/-! ### Positive-part vector operator, constraint vector, and feasible set -/

/-- Coordinatewise nonnegative projection `[v]_+ = (max 0 (v_i))_i` on
`EuclideanSpace ℝ (Fin p)`. -/
def posPartVec {p : ℕ} (v : EuclideanSpace ℝ (Fin p)) : EuclideanSpace ℝ (Fin p) :=
  WithLp.toLp 2 (fun i ↦ max 0 (v i))

/-- Definitional unfolding of `posPartVec`. -/
theorem posPartVec_def {p : ℕ} (v : EuclideanSpace ℝ (Fin p)) :
    posPartVec v = WithLp.toLp 2 (fun i ↦ max 0 (v i)) := rfl

@[simp, grind =]
theorem posPartVec_apply {p : ℕ} (v : EuclideanSpace ℝ (Fin p)) (i : Fin p) :
    posPartVec v i = max 0 (v i) := rfl

/-- Every coordinate of `posPartVec v` is nonnegative. -/
theorem posPartVec_nonneg {p : ℕ} (v : EuclideanSpace ℝ (Fin p)) (i : Fin p) :
    0 ≤ posPartVec v i := le_max_left 0 (v i)

/-- Every coordinate of `v` is bounded above by the corresponding coordinate of `posPartVec v`. -/
theorem le_posPartVec {p : ℕ} (v : EuclideanSpace ℝ (Fin p)) (i : Fin p) :
    v i ≤ posPartVec v i := le_max_right 0 (v i)

/-- If every coordinate of `v` is nonnegative, then `posPartVec v = v`. -/
theorem posPartVec_eq_self_of_nonneg {p : ℕ} {v : EuclideanSpace ℝ (Fin p)}
    (hv : ∀ i : Fin p, 0 ≤ v i) : posPartVec v = v := by
  ext i; exact max_eq_right (hv i)

/-- Squared Euclidean norm of `posPartVec v` as the sum of squared positive parts. -/
theorem norm_posPartVec_sq {p : ℕ} (v : EuclideanSpace ℝ (Fin p)) :
    ‖posPartVec v‖ ^ 2 = ∑ i : Fin p, max 0 (v i) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [posPartVec_apply, Real.norm_eq_abs, sq_abs]

/-- Taking coordinatewise positive parts does not increase the Euclidean norm. -/
theorem norm_posPartVec_le {p : ℕ} (v : EuclideanSpace ℝ (Fin p)) :
    ‖posPartVec v‖ ≤ ‖v‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_posPartVec_sq, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs]
  rcases le_total 0 (v i) with h | h <;> simp [h, sq_nonneg]

/-- `posPartVec` is `1`-Lipschitz (nonexpansive) in the Euclidean norm. -/
theorem norm_posPartVec_sub_posPartVec_le {p : ℕ} (u v : EuclideanSpace ℝ (Fin p)) :
    ‖posPartVec u - posPartVec v‖ ≤ ‖u - v‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simp only [PiLp.sub_apply, posPartVec_apply, Real.norm_eq_abs, sq_abs]
  refine sq_le_sq.mpr ?_
  rcases le_total 0 (u i) with hu | hu <;> rcases le_total 0 (v i) with hv | hv
  · rw [max_eq_right hu, max_eq_right hv]
  · rw [max_eq_right hu, max_eq_left hv, sub_zero, abs_of_nonneg hu, abs_of_nonneg (by linarith)]
    linarith
  · rw [max_eq_left hu, max_eq_right hv, zero_sub, abs_neg, abs_of_nonneg hv,
      abs_of_nonpos (by linarith)]
    linarith
  · rw [max_eq_left hu, max_eq_left hv, sub_self, abs_zero]
    exact abs_nonneg _

/-- Coordinatewise monotonicity of `‖posPartVec ·‖`: if `u i ≤ v i` for all `i`, then
`‖posPartVec u‖ ≤ ‖posPartVec v‖`. -/
theorem norm_posPartVec_le_norm_posPartVec_of_le {p : ℕ} {u v : EuclideanSpace ℝ (Fin p)}
    (huv : ∀ i : Fin p, u i ≤ v i) : ‖posPartVec u‖ ≤ ‖posPartVec v‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_posPartVec_sq, norm_posPartVec_sq]
  exact Finset.sum_le_sum fun i _ ↦
    pow_le_pow_left₀ (le_max_left 0 (u i)) (max_le_max_left 0 (huv i)) 2

/-- Constraint vector `g(x) = (g_1(x), ..., g_p(x))` in `EuclideanSpace ℝ (Fin p)`. -/
def constraintVec {n p : ℕ} (g : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin p) :=
  WithLp.toLp 2 (fun i ↦ g i x)

/-- Definitional unfolding of `constraintVec`. -/
theorem constraintVec_def {n p : ℕ} (g : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    constraintVec g x = WithLp.toLp 2 (fun i ↦ g i x) := rfl

@[simp, grind =]
theorem constraintVec_apply {n p : ℕ} (g : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin p) :
    constraintVec g x i = g i x := rfl

/-- Squared Euclidean norm of `constraintVec g x`. -/
theorem norm_constraintVec_sq {n p : ℕ} (g : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖constraintVec g x‖ ^ 2 = ∑ i : Fin p, g i x ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [constraintVec_apply, Real.norm_eq_abs, sq_abs]

/-- Feasible set `Φ = {x ∈ C | ∀ i, g i x ≤ 0}` of the constrained optimization problem. -/
def feasibleSet {n p : ℕ} (C : Set (EuclideanSpace ℝ (Fin n)))
    (g : Fin p → EuclideanSpace ℝ (Fin n) → ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x ∈ C | ∀ i : Fin p, g i x ≤ 0}

/-- Definitional unfolding of `feasibleSet`. -/
theorem feasibleSet_def {n p : ℕ} (C : Set (EuclideanSpace ℝ (Fin n)))
    (g : Fin p → EuclideanSpace ℝ (Fin n) → ℝ) :
    feasibleSet C g = {x ∈ C | ∀ i : Fin p, g i x ≤ 0} := rfl

@[simp, grind =]
theorem mem_feasibleSet_iff {n p : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    {g : Fin p → EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ feasibleSet C g ↔ x ∈ C ∧ ∀ i : Fin p, g i x ≤ 0 := Iff.rfl

/-! ### Quadratic approximations, augmented Lagrangian, and subproblem objective -/

/-- Quadratic approximation of `h` at `x₀` with symmetric matrix `Θ`:
`q(x) = h(x₀) + ⟪∇ h(x₀), x - x₀⟫ + (1 / 2) * ⟪Θ (x - x₀), x - x₀⟫`. -/
noncomputable def quadApprox {n : ℕ} (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (Θ : Matrix (Fin n) (Fin n) ℝ) (x₀ x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  h x₀ + ⟪gradient h x₀, x - x₀⟫_ℝ + (1 / 2 : ℝ) * ⟪Θ.toEuclideanLin (x - x₀), x - x₀⟫_ℝ

/-- Definitional unfolding of `quadApprox`. -/
theorem quadApprox_def {n : ℕ} (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (Θ : Matrix (Fin n) (Fin n) ℝ) (x₀ x : EuclideanSpace ℝ (Fin n)) :
    quadApprox h Θ x₀ x =
      h x₀ + ⟪gradient h x₀, x - x₀⟫_ℝ +
        (1 / 2 : ℝ) * ⟪Θ.toEuclideanLin (x - x₀), x - x₀⟫_ℝ := rfl

@[simp, grind =]
theorem quadApprox_self {n : ℕ} (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (Θ : Matrix (Fin n) (Fin n) ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    quadApprox h Θ x₀ x₀ = h x₀ := by simp [quadApprox_def]

private lemma toEuclideanLin_inner_comm_of_isSymm {n : ℕ} {Θ : Matrix (Fin n) (Fin n) ℝ}
    (hΘ : Θ.IsSymm) (u v : EuclideanSpace ℝ (Fin n)) :
    ⟪Θ.toEuclideanLin u, v⟫_ℝ = ⟪u, Θ.toEuclideanLin v⟫_ℝ := by
  have hHerm : Θ.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]; exact hΘ
  exact (Matrix.isSymmetric_toEuclideanLin_iff.mpr hHerm) u v

private lemma hasGradientAt_add {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f₁ f₂ : E → ℝ} {g₁ g₂ x : E}
    (hf₁ : HasGradientAt f₁ g₁ x) (hf₂ : HasGradientAt f₂ g₂ x) :
    HasGradientAt (fun y ↦ f₁ y + f₂ y) (g₁ + g₂) x := by
  rw [hasGradientAt_iff_hasFDerivAt] at hf₁ hf₂ ⊢; rw [map_add]; exact hf₁.fun_add hf₂

private lemma hasGradientAt_quadForm {n : ℕ} {Θ : Matrix (Fin n) (Fin n) ℝ}
    (hΘ : Θ.IsSymm) (x₀ x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (fun y ↦ (1 / 2 : ℝ) * ⟪Θ.toEuclideanLin (y - x₀), y - x₀⟫_ℝ)
      (Θ.toEuclideanLin (x - x₀)) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  set T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) Θ
  have hsub : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ y - x₀)
      (ContinuousLinearMap.id ℝ _) x := (hasFDerivAt_id x).sub_const x₀
  have hTsub : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ T (y - x₀)) T x := by
    simpa [Function.comp_def, ContinuousLinearMap.comp_id] using T.hasFDerivAt.comp x hsub
  have hL : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (Θ.toEuclideanLin (x - x₀)) =
      (1 / 2 : ℝ) •
        (fderivInnerCLM ℝ (T (x - x₀), x - x₀) ∘L T.prod (ContinuousLinearMap.id ℝ _)) := by
    ext v
    simp only [InnerProductSpace.toDual_apply_apply, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply,
      fderivInnerCLM_apply, smul_eq_mul]
    have hT_apply : ∀ u, T u = Θ.toEuclideanLin u := fun _ ↦ rfl
    rw [hT_apply, hT_apply, toEuclideanLin_inner_comm_of_isSymm hΘ v (x - x₀),
      real_inner_comm v (Θ.toEuclideanLin (x - x₀))]
    ring
  exact hL ▸ (hTsub.inner ℝ hsub).const_mul (1 / 2 : ℝ)

/-- Exact gradient of `quadApprox h Θ x₀` at `x` when `Θ` is symmetric:
`∇(quadApprox h Θ x₀)(x) = ∇ h(x₀) + Θ (x - x₀)`. -/
theorem hasGradientAt_quadApprox {n : ℕ} (h : EuclideanSpace ℝ (Fin n) → ℝ)
    {Θ : Matrix (Fin n) (Fin n) ℝ} (hΘ : Θ.IsSymm) (x₀ x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (quadApprox h Θ x₀) (gradient h x₀ + Θ.toEuclideanLin (x - x₀)) x := by
  have hlin : HasGradientAt (fun y ↦ h x₀ + ⟪gradient h x₀, y - x₀⟫_ℝ) (gradient h x₀) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ y - x₀)
        (ContinuousLinearMap.id ℝ _) x := (hasFDerivAt_id x).sub_const x₀
    have h2 := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
      (gradient h x₀)).hasFDerivAt.comp x h1
    simpa [ContinuousLinearMap.comp_id] using h2.const_add (h x₀)
  exact hasGradientAt_add hlin (hasGradientAt_quadForm hΘ x₀ x)

private lemma inner_toEuclideanLin_nonneg_of_posSemidef {n : ℕ} {Θ : Matrix (Fin n) (Fin n) ℝ}
    (hΘ : Θ.PosSemidef) (u : EuclideanSpace ℝ (Fin n)) :
    0 ≤ ⟪Θ.toEuclideanLin u, u⟫_ℝ := by
  rw [real_inner_comm]
  change 0 ≤ ⟪u, Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) Θ u⟫_ℝ
  rw [Matrix.inner_toEuclideanCLM]
  simpa using hΘ.dotProduct_mulVec_nonneg u.ofLp

/-- If `Θ` is positive semidefinite, then `quadApprox h Θ x₀` is convex on `Set.univ`. -/
theorem convexOn_quadApprox_of_posSemidef {n : ℕ} (h : EuclideanSpace ℝ (Fin n) → ℝ)
    {Θ : Matrix (Fin n) (Fin n) ℝ} (hΘ : Θ.PosSemidef) (x₀ : EuclideanSpace ℝ (Fin n)) :
    ConvexOn ℝ Set.univ (quadApprox h Θ x₀) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hsym : Θ.IsSymm := by
    have hh := hΘ.1
    rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at hh
  set u := x - x₀; set v := y - x₀
  have hcomb : a • x + b • y - x₀ = a • u + b • v := by
    calc a • x + b • y - x₀ = a • x + b • y - (a + b) • x₀ := by rw [hab, one_smul]
      _ = a • (x - x₀) + b • (y - x₀) := by rw [add_smul, smul_sub, smul_sub]; abel
  have hlin : ⟪gradient h x₀, a • u + b • v⟫_ℝ =
      a * ⟪gradient h x₀, u⟫_ℝ + b * ⟪gradient h x₀, v⟫_ℝ := by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have hquad_diff :
      a * ⟪Θ.toEuclideanLin u, u⟫_ℝ + b * ⟪Θ.toEuclideanLin v, v⟫_ℝ -
        ⟪Θ.toEuclideanLin (a • u + b • v), a • u + b • v⟫_ℝ =
      a * b * ⟪Θ.toEuclideanLin (u - v), u - v⟫_ℝ := by
    simp only [map_add, map_sub, map_smul, inner_add_left, inner_add_right, inner_sub_left,
      inner_sub_right, real_inner_smul_left, real_inner_smul_right]
    have hcross : ⟪Θ.toEuclideanLin v, u⟫_ℝ = ⟪Θ.toEuclideanLin u, v⟫_ℝ := by
      rw [toEuclideanLin_inner_comm_of_isSymm hsym v u, real_inner_comm]
    rw [hcross]
    have h1 : a = a * a + a * b := by nlinarith
    have h2 : b = a * b + b * b := by nlinarith
    set uu : ℝ := ⟪Θ.toEuclideanLin u, u⟫_ℝ
    set uv : ℝ := ⟪Θ.toEuclideanLin u, v⟫_ℝ
    set vv : ℝ := ⟪Θ.toEuclideanLin v, v⟫_ℝ
    have h1' : a * uu = (a * a + a * b) * uu := by rw [← h1]
    have h2' : b * vv = (a * b + b * b) * vv := by rw [← h2]
    calc a * uu + b * vv - (a * (a * uu) + a * (b * uv) + (b * (a * uv) + b * (b * vv)))
        = (a * a + a * b) * uu + (a * b + b * b) * vv -
            (a * (a * uu) + a * (b * uv) + (b * (a * uv) + b * (b * vv))) := by rw [← h1', ← h2']
      _ = a * b * (uu - uv - (uv - vv)) := by ring
  have hquad_le : ⟪Θ.toEuclideanLin (a • u + b • v), a • u + b • v⟫_ℝ ≤
      a * ⟪Θ.toEuclideanLin u, u⟫_ℝ + b * ⟪Θ.toEuclideanLin v, v⟫_ℝ := by
    have hnn := mul_nonneg (mul_nonneg ha hb) (inner_toEuclideanLin_nonneg_of_posSemidef hΘ (u - v))
    linarith
  simp only [quadApprox_def, smul_eq_mul]; rw [hcomb, hlin]
  change h x₀ + (a * ⟪gradient h x₀, u⟫_ℝ + b * ⟪gradient h x₀, v⟫_ℝ) +
      1 / 2 * ⟪Θ.toEuclideanLin (a • u + b • v), a • u + b • v⟫_ℝ ≤
    a * (h x₀ + ⟪gradient h x₀, u⟫_ℝ + 1 / 2 * ⟪Θ.toEuclideanLin u, u⟫_ℝ) +
      b * (h x₀ + ⟪gradient h x₀, v⟫_ℝ + 1 / 2 * ⟪Θ.toEuclideanLin v, v⟫_ℝ)
  have hconst : h x₀ = a * h x₀ + b * h x₀ := by
    calc h x₀ = (a + b) * h x₀ := by rw [hab, one_mul]
      _ = a * h x₀ + b * h x₀ := by ring
  linarith

/-- Vector of quadratic approximations `q(x) = (q_1(x), ..., q_p(x))` in
`EuclideanSpace ℝ (Fin p)`. -/
noncomputable def quadApproxVec {n p : ℕ} (g : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    (Θ : Fin p → Matrix (Fin n) (Fin n) ℝ) (x₀ x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin p) :=
  WithLp.toLp 2 (fun i ↦ quadApprox (g i) (Θ i) x₀ x)

/-- Definitional unfolding of `quadApproxVec`. -/
theorem quadApproxVec_def {n p : ℕ} (g : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    (Θ : Fin p → Matrix (Fin n) (Fin n) ℝ) (x₀ x : EuclideanSpace ℝ (Fin n)) :
    quadApproxVec g Θ x₀ x = WithLp.toLp 2 (fun i ↦ quadApprox (g i) (Θ i) x₀ x) := rfl

@[simp, grind =]
theorem quadApproxVec_apply {n p : ℕ} (g : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    (Θ : Fin p → Matrix (Fin n) (Fin n) ℝ) (x₀ x : EuclideanSpace ℝ (Fin n)) (i : Fin p) :
    quadApproxVec g Θ x₀ x i = quadApprox (g i) (Θ i) x₀ x := rfl

@[simp]
theorem quadApproxVec_self {n p : ℕ} (g : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    (Θ : Fin p → Matrix (Fin n) (Fin n) ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    quadApproxVec g Θ x₀ x₀ = constraintVec g x₀ := by ext i; simp

/-- Quadratic-approximation augmented Lagrangian
`L_σ(x, λ) = q_0(x) + (1 / (2σ)) (‖[λ + σ q(x)]_+‖^2 - ‖λ‖^2)`. -/
noncomputable def augLagrangian {n p : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : Fin p → EuclideanSpace ℝ (Fin n) → ℝ) (Θ₀ : Matrix (Fin n) (Fin n) ℝ)
    (Θ : Fin p → Matrix (Fin n) (Fin n) ℝ)
    (σ : ℝ) (x₀ x : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin p)) : ℝ :=
  quadApprox f Θ₀ x₀ x +
    (1 / (2 * σ)) * (‖posPartVec (lam + σ • quadApproxVec g Θ x₀ x)‖ ^ 2 - ‖lam‖ ^ 2)

/-- Definitional unfolding of `augLagrangian`. -/
theorem augLagrangian_def {n p : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : Fin p → EuclideanSpace ℝ (Fin n) → ℝ) (Θ₀ : Matrix (Fin n) (Fin n) ℝ)
    (Θ : Fin p → Matrix (Fin n) (Fin n) ℝ)
    (σ : ℝ) (x₀ x : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin p)) :
    augLagrangian f g Θ₀ Θ σ x₀ x lam =
      quadApprox f Θ₀ x₀ x +
        (1 / (2 * σ)) * (‖posPartVec (lam + σ • quadApproxVec g Θ x₀ x)‖ ^ 2 - ‖lam‖ ^ 2) := rfl

/-- Coordinatewise sum expansion of `augLagrangian`. -/
theorem augLagrangian_eq_sum {n p : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : Fin p → EuclideanSpace ℝ (Fin n) → ℝ) (Θ₀ : Matrix (Fin n) (Fin n) ℝ)
    (Θ : Fin p → Matrix (Fin n) (Fin n) ℝ)
    (σ : ℝ) (x₀ x : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin p)) :
    augLagrangian f g Θ₀ Θ σ x₀ x lam =
      quadApprox f Θ₀ x₀ x +
        (1 / (2 * σ)) *
          ((∑ i : Fin p, max 0 (lam i + σ * quadApprox (g i) (Θ i) x₀ x) ^ 2) - ‖lam‖ ^ 2) := by
  rw [augLagrangian_def, norm_posPartVec_sq]; rfl

private lemma hasDerivAt_max_zero_sq (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ max (0 : ℝ) u ^ 2) (2 * max 0 t) t := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  have hbound : ∀ h : ℝ, |max (0 : ℝ) (t + h) ^ 2 - max 0 t ^ 2 - 2 * max 0 t * h| ≤ h ^ 2 := by
    intro h
    rcases le_total 0 t with ht | ht <;> rcases le_total 0 (t + h) with hth | hth
    · rw [max_eq_right ht, max_eq_right hth, show (t + h) ^ 2 - t ^ 2 - 2 * t * h = h ^ 2 by ring,
        abs_of_nonneg (sq_nonneg h)]
    · rw [max_eq_right ht, max_eq_left hth,
        show (0 : ℝ) ^ 2 - t ^ 2 - 2 * t * h = h ^ 2 - (t + h) ^ 2 by ring, abs_le]
      constructor <;> nlinarith
    · rw [max_eq_left ht, max_eq_right hth,
        show (t + h) ^ 2 - 0 ^ 2 - 2 * 0 * h = (t + h) ^ 2 by ring, abs_of_nonneg (sq_nonneg _)]
      nlinarith
    · rw [max_eq_left ht, max_eq_left hth]; norm_num; exact sq_nonneg h
  rw [Asymptotics.isLittleO_iff]; intro c hc
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hc] with h hh
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh
  rw [Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul,
    show h * (2 * max 0 t) = 2 * max 0 t * h by ring]
  calc |max (0 : ℝ) (t + h) ^ 2 - max 0 t ^ 2 - 2 * max 0 t * h| ≤ h ^ 2 := hbound h
    _ = |h| * |h| := by rw [← sq_abs, sq]
    _ ≤ c * |h| := mul_le_mul_of_nonneg_right hh.le (abs_nonneg h)

private lemma hasGradientAt_sum {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {ι : Type*} (s : Finset ι) (F : ι → E → ℝ) (G : ι → E) (x : E)
    (hF : ∀ i ∈ s, HasGradientAt (F i) (G i) x) :
    HasGradientAt (fun y ↦ ∑ i ∈ s, F i y) (∑ i ∈ s, G i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasGradientAt_const (𝕜 := ℝ) (F := E) (c := (0 : ℝ)) (x := x)
  | insert a s ha ih =>
    simpa [Finset.sum_insert ha] using hasGradientAt_add (hF a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))

/-- Exact gradient of the augmented Lagrangian `augLagrangian f g Θ₀ Θ σ x₀ · lam` at `x` when
`0 < σ` and `Θ₀, Θ i` are symmetric:
`∇_x L_σ(x, λ) = ∇ f(x₀) + Θ₀(x - x₀) + ∑ i, [λ_i + σ q_i(x)]_+ • (∇ g_i(x₀) + Θ_i(x - x₀))`. -/
theorem hasGradientAt_augLagrangian {n p : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    {Θ₀ : Matrix (Fin n) (Fin n) ℝ} {Θ : Fin p → Matrix (Fin n) (Fin n) ℝ}
    {σ : ℝ} (hσ : 0 < σ) (hΘ₀ : Θ₀.IsSymm) (hΘ : ∀ i : Fin p, (Θ i).IsSymm)
    (x₀ x : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin p)) :
    HasGradientAt (fun y ↦ augLagrangian f g Θ₀ Θ σ x₀ y lam)
      (gradient f x₀ + Θ₀.toEuclideanLin (x - x₀) +
        ∑ i : Fin p,
          max 0 (lam i + σ * quadApprox (g i) (Θ i) x₀ x) •
            (gradient (g i) x₀ + (Θ i).toEuclideanLin (x - x₀))) x := by
  have hq0 := hasGradientAt_quadApprox f hΘ₀ x₀ x
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin p)),
      HasGradientAt (fun y ↦ max 0 (lam i + σ * quadApprox (g i) (Θ i) x₀ y) ^ 2)
        ((2 * σ * max 0 (lam i + σ * quadApprox (g i) (Θ i) x₀ x)) •
          (gradient (g i) x₀ + (Θ i).toEuclideanLin (x - x₀))) x := by
    intro i _
    have hqi := (hasGradientAt_quadApprox (g i) (hΘ i) x₀ x).hasFDerivAt
    have hcomp :=
      (hasDerivAt_max_zero_sq (lam i + σ * quadApprox (g i) (Θ i) x₀ x)).comp_hasFDerivAt x
        ((hqi.const_mul σ).const_add (lam i))
    rw [hasGradientAt_iff_hasFDerivAt]
    have hL : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
          ((2 * σ * max 0 (lam i + σ * quadApprox (g i) (Θ i) x₀ x)) •
            (gradient (g i) x₀ + (Θ i).toEuclideanLin (x - x₀))) =
        (2 * max 0 (lam i + σ * quadApprox (g i) (Θ i) x₀ x)) •
          (σ • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
            (gradient (g i) x₀ + (Θ i).toEuclideanLin (x - x₀))) := by
      ext v
      simp only [InnerProductSpace.toDual_apply_apply, FunLike.coe_smul, Pi.smul_apply,
        real_inner_smul_left, smul_eq_mul]
      ring
    exact hL ▸ hcomp
  have hsum := hasGradientAt_sum Finset.univ _ _ x hterm
  have hpen : HasGradientAt
      (fun y ↦ (1 / (2 * σ)) *
        ((∑ i : Fin p, max 0 (lam i + σ * quadApprox (g i) (Θ i) x₀ y) ^ 2) - ‖lam‖ ^ 2))
      (∑ i : Fin p, max 0 (lam i + σ * quadApprox (g i) (Θ i) x₀ x) •
        (gradient (g i) x₀ + (Θ i).toEuclideanLin (x - x₀))) x := by
    rw [hasGradientAt_iff_hasFDerivAt] at hsum ⊢
    have hscaled := (hsum.sub_const (‖lam‖ ^ 2)).const_mul (1 / (2 * σ))
    have hL : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
          (∑ i : Fin p, max 0 (lam i + σ * quadApprox (g i) (Θ i) x₀ x) •
            (gradient (g i) x₀ + (Θ i).toEuclideanLin (x - x₀))) =
        (1 / (2 * σ)) • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
          (∑ i : Fin p, (2 * σ * max 0 (lam i + σ * quadApprox (g i) (Θ i) x₀ x)) •
            (gradient (g i) x₀ + (Θ i).toEuclideanLin (x - x₀))) := by
      ext v
      simp only [InnerProductSpace.toDual_apply_apply, FunLike.coe_smul, Pi.smul_apply,
        smul_eq_mul, sum_inner, real_inner_smul_left, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; have hσne : σ ≠ 0 := hσ.ne'; field_simp [hσne]
    exact hL ▸ hscaled
  have heq : (fun y ↦ augLagrangian f g Θ₀ Θ σ x₀ y lam) =
      fun y ↦ quadApprox f Θ₀ x₀ y +
        (1 / (2 * σ)) *
          ((∑ i : Fin p, max 0 (lam i + σ * quadApprox (g i) (Θ i) x₀ y) ^ 2) - ‖lam‖ ^ 2) :=
    funext fun y ↦ augLagrangian_eq_sum f g Θ₀ Θ σ x₀ y lam
  exact heq ▸ hasGradientAt_add hq0 hpen

private lemma convexOn_max_zero_sq : ConvexOn ℝ Set.univ (fun t : ℝ ↦ max (0 : ℝ) t ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hle : max (0 : ℝ) (a * x + b * y) ≤ a * max 0 x + b * max 0 y := max_le
    (add_nonneg (mul_nonneg ha (le_max_left 0 x)) (mul_nonneg hb (le_max_left 0 y)))
    (add_le_add (mul_le_mul_of_nonneg_left (le_max_right 0 x) ha)
      (mul_le_mul_of_nonneg_left (le_max_right 0 y) hb))
  have hsq := pow_le_pow_left₀ (le_max_left 0 (a * x + b * y)) hle 2
  have hconv : (a * max 0 x + b * max 0 y) ^ 2 ≤ a * max 0 x ^ 2 + b * max 0 y ^ 2 := by
    have ha1 : a - a ^ 2 = a * b := by nlinarith
    have hb1 : b - b ^ 2 = a * b := by nlinarith
    have hdiff : a * max 0 x ^ 2 + b * max 0 y ^ 2 - (a * max 0 x + b * max 0 y) ^ 2 =
        a * b * (max 0 x - max 0 y) ^ 2 := by nlinarith
    linarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (max 0 x - max 0 y))]
  simpa [smul_eq_mul] using hsq.trans hconv

private lemma convexOn_finset_sum {E : Type*} [AddCommMonoid E] [Module ℝ E] {ι : Type*}
    {s : Set E} (hs : Convex ℝ s) (t : Finset ι) (F : ι → E → ℝ)
    (hF : ∀ i ∈ t, ConvexOn ℝ s (F i)) :
    ConvexOn ℝ s (fun x ↦ ∑ i ∈ t, F i x) := by
  refine ⟨hs, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i hi ↦ by simpa [smul_eq_mul] using (hF i hi).2 hx hy ha hb hab

/-- If `0 < σ` and `Θ₀`, `Θ i` are positive semidefinite for all `i`, then
`x ↦ augLagrangian f g Θ₀ Θ σ x₀ x lam` is convex on `Set.univ`. -/
theorem convexOn_augLagrangian_of_posSemidef {n p : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    {Θ₀ : Matrix (Fin n) (Fin n) ℝ} {Θ : Fin p → Matrix (Fin n) (Fin n) ℝ}
    {σ : ℝ} (hσ : 0 < σ) (hΘ₀ : Θ₀.PosSemidef) (hΘ : ∀ i : Fin p, (Θ i).PosSemidef)
    (x₀ : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin p)) :
    ConvexOn ℝ Set.univ (fun x ↦ augLagrangian f g Θ₀ Θ σ x₀ x lam) := by
  have heq : (fun x ↦ augLagrangian f g Θ₀ Θ σ x₀ x lam) =
      fun x ↦ quadApprox f Θ₀ x₀ x +
        (1 / (2 * σ)) *
          ((∑ i : Fin p, max 0 (lam i + σ * quadApprox (g i) (Θ i) x₀ x) ^ 2) - ‖lam‖ ^ 2) :=
    funext fun x ↦ augLagrangian_eq_sum f g Θ₀ Θ σ x₀ x lam
  rw [heq]
  have hterm : ∀ i : Fin p,
      ConvexOn ℝ Set.univ (fun x ↦ max 0 (lam i + σ * quadApprox (g i) (Θ i) x₀ x) ^ 2) := by
    intro i
    have hqi := (convexOn_const (lam i) convex_univ).add
      ((convexOn_quadApprox_of_posSemidef (g i) (hΘ i) x₀).smul hσ.le)
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    set r₁ : ℝ := lam i + σ * quadApprox (g i) (Θ i) x₀ x
    set r₂ : ℝ := lam i + σ * quadApprox (g i) (Θ i) x₀ y
    have h1 : lam i + σ * quadApprox (g i) (Θ i) x₀ (a • x + b • y) ≤ a * r₁ + b * r₂ := by
      simpa [r₁, r₂, smul_eq_mul] using hqi.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
    have h2 : max 0 (lam i + σ * quadApprox (g i) (Θ i) x₀ (a • x + b • y)) ^ 2 ≤
        max 0 (a * r₁ + b * r₂) ^ 2 :=
      pow_le_pow_left₀ (le_max_left 0 _) (max_le_max_left 0 h1) 2
    have h3 : max 0 (a * r₁ + b * r₂) ^ 2 ≤ a * max 0 r₁ ^ 2 + b * max 0 r₂ ^ 2 := by
      simpa [smul_eq_mul] using
        convexOn_max_zero_sq.2 (Set.mem_univ r₁) (Set.mem_univ r₂) ha hb hab
    simpa [r₁, r₂, smul_eq_mul] using h2.trans h3
  have hsum := convexOn_finset_sum convex_univ Finset.univ _ (fun i _ ↦ hterm i)
  have hpen : ConvexOn ℝ Set.univ
      (fun x ↦ (1 / (2 * σ)) *
        ((∑ i : Fin p, max 0 (lam i + σ * quadApprox (g i) (Θ i) x₀ x) ^ 2) - ‖lam‖ ^ 2)) := by
    have hpos : (0 : ℝ) ≤ 1 / (2 * σ) := by positivity
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have hs := hsum.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
    simp only [smul_eq_mul] at hs ⊢
    have hnorm : ‖lam‖ ^ 2 = a * ‖lam‖ ^ 2 + b * ‖lam‖ ^ 2 := by
      calc ‖lam‖ ^ 2 = (a + b) * ‖lam‖ ^ 2 := by rw [hab, one_mul]
        _ = a * ‖lam‖ ^ 2 + b * ‖lam‖ ^ 2 := by ring
    nlinarith
  exact (convexOn_quadApprox_of_posSemidef f hΘ₀ x₀).add hpen

/-- Proximal augmented Lagrangian subproblem objective:
`x ↦ augLagrangian f g Θ₀ Θ σ x₀ x lam + (α / 2) * ‖x - x₀‖ ^ 2`. -/
noncomputable def opmmSubproblemObj {n p : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : Fin p → EuclideanSpace ℝ (Fin n) → ℝ) (Θ₀ : Matrix (Fin n) (Fin n) ℝ)
    (Θ : Fin p → Matrix (Fin n) (Fin n) ℝ)
    (σ α : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin p))
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  augLagrangian f g Θ₀ Θ σ x₀ x lam + (α / 2) * ‖x - x₀‖ ^ 2

/-- Definitional unfolding of `opmmSubproblemObj`. -/
theorem opmmSubproblemObj_def {n p : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : Fin p → EuclideanSpace ℝ (Fin n) → ℝ) (Θ₀ : Matrix (Fin n) (Fin n) ℝ)
    (Θ : Fin p → Matrix (Fin n) (Fin n) ℝ)
    (σ α : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin p))
    (x : EuclideanSpace ℝ (Fin n)) :
    opmmSubproblemObj f g Θ₀ Θ σ α x₀ lam x =
      augLagrangian f g Θ₀ Θ σ x₀ x lam + (α / 2) * ‖x - x₀‖ ^ 2 := rfl

private lemma hasGradientAt_half_norm_sub_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (α : ℝ) (x₀ x : E) :
    HasGradientAt (fun y ↦ (α / 2) * ‖y - x₀‖ ^ 2) (α • (x - x₀)) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hscaled := ((hasFDerivAt_id x).sub_const x₀).norm_sq.const_mul (α / 2)
  have hL : InnerProductSpace.toDual ℝ E (α • (x - x₀)) =
      (α / 2) • ((2 : ℕ) • ((innerSL ℝ (x - x₀)).comp (ContinuousLinearMap.id ℝ E))) := by
    ext v
    simp only [InnerProductSpace.toDual_apply_apply, FunLike.coe_smul, Pi.smul_apply,
      real_inner_smul_left, smul_eq_mul]
    change α * ⟪x - x₀, v⟫_ℝ = (α / 2) * ((2 : ℕ) • ⟪x - x₀, v⟫_ℝ)
    simp only [nsmul_eq_mul, Nat.cast_ofNat]; ring
  exact hL ▸ hscaled

/-- Exact gradient of the OPMM proximal subproblem objective `opmmSubproblemObj` at `x`. -/
theorem hasGradientAt_opmmSubproblemObj {n p : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    {Θ₀ : Matrix (Fin n) (Fin n) ℝ} {Θ : Fin p → Matrix (Fin n) (Fin n) ℝ}
    {σ : ℝ} (hσ : 0 < σ) (hΘ₀ : Θ₀.IsSymm) (hΘ : ∀ i : Fin p, (Θ i).IsSymm)
    (α : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin p))
    (x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (opmmSubproblemObj f g Θ₀ Θ σ α x₀ lam)
      (gradient f x₀ + Θ₀.toEuclideanLin (x - x₀) +
        (∑ i : Fin p,
          max 0 (lam i + σ * quadApprox (g i) (Θ i) x₀ x) •
            (gradient (g i) x₀ + (Θ i).toEuclideanLin (x - x₀))) +
        α • (x - x₀)) x :=
  hasGradientAt_add (hasGradientAt_augLagrangian f g hσ hΘ₀ hΘ x₀ x lam)
    (hasGradientAt_half_norm_sub_sq α x₀ x)

/-! ### OPMM algorithm trajectory predicate -/

/-- Trajectory predicate for Algorithm 1 (Online Proximal Method of Multipliers with quadratic
approximations), using 0-based indexing (`t = 0` corresponds to paper round `t = 1`):
`lam 0 = 0`, `x 0 ∈ C`, and at every step `t`, `x (t + 1)` minimizes `opmmSubproblemObj` over `C`
and `lam (t + 1) = posPartVec (lam t + σ • quadApproxVec g (Θ t) (x t) (x (t + 1)))`. -/
def IsOPMMTrajectory {n p : ℕ} (C : Set (EuclideanSpace ℝ (Fin n)))
    (f : ℕ → EuclideanSpace ℝ (Fin n) → ℝ) (g : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    (Θ₀ : ℕ → Matrix (Fin n) (Fin n) ℝ) (Θ : ℕ → Fin p → Matrix (Fin n) (Fin n) ℝ)
    (σ α : ℝ) (x : ℕ → EuclideanSpace ℝ (Fin n)) (lam : ℕ → EuclideanSpace ℝ (Fin p)) : Prop :=
  lam 0 = 0 ∧ x 0 ∈ C ∧
  ∀ t : ℕ, x (t + 1) ∈ C ∧
    IsMinOn (opmmSubproblemObj (f t) g (Θ₀ t) (Θ t) σ α (x t) (lam t)) C (x (t + 1)) ∧
    lam (t + 1) = posPartVec (lam t + σ • quadApproxVec g (Θ t) (x t) (x (t + 1)))

/-- Definitional unfolding of `IsOPMMTrajectory`. -/
theorem isOPMMTrajectory_def {n p : ℕ} (C : Set (EuclideanSpace ℝ (Fin n)))
    (f : ℕ → EuclideanSpace ℝ (Fin n) → ℝ) (g : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    (Θ₀ : ℕ → Matrix (Fin n) (Fin n) ℝ) (Θ : ℕ → Fin p → Matrix (Fin n) (Fin n) ℝ)
    (σ α : ℝ) (x : ℕ → EuclideanSpace ℝ (Fin n)) (lam : ℕ → EuclideanSpace ℝ (Fin p)) :
    IsOPMMTrajectory C f g Θ₀ Θ σ α x lam ↔
      lam 0 = 0 ∧ x 0 ∈ C ∧
      ∀ t : ℕ, x (t + 1) ∈ C ∧
        IsMinOn (opmmSubproblemObj (f t) g (Θ₀ t) (Θ t) σ α (x t) (lam t)) C (x (t + 1)) ∧
        lam (t + 1) = posPartVec (lam t + σ • quadApproxVec g (Θ t) (x t) (x (t + 1))) :=
  Iff.rfl

/-- Every primal iterate `x t` of an OPMM trajectory lies in `C`. -/
theorem IsOPMMTrajectory.mem_C {n p : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    {f : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} {g : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    {Θ₀ : ℕ → Matrix (Fin n) (Fin n) ℝ} {Θ : ℕ → Fin p → Matrix (Fin n) (Fin n) ℝ}
    {σ α : ℝ} {x : ℕ → EuclideanSpace ℝ (Fin n)} {lam : ℕ → EuclideanSpace ℝ (Fin p)}
    (htraj : IsOPMMTrajectory C f g Θ₀ Θ σ α x lam) (t : ℕ) : x t ∈ C := by
  cases t with | zero => exact htraj.2.1 | succ k => exact (htraj.2.2 k).1

/-- Every dual multiplier coordinate `lam t i` of an OPMM trajectory is nonnegative. -/
theorem IsOPMMTrajectory.lam_nonneg {n p : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    {f : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} {g : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    {Θ₀ : ℕ → Matrix (Fin n) (Fin n) ℝ} {Θ : ℕ → Fin p → Matrix (Fin n) (Fin n) ℝ}
    {σ α : ℝ} {x : ℕ → EuclideanSpace ℝ (Fin n)} {lam : ℕ → EuclideanSpace ℝ (Fin p)}
    (htraj : IsOPMMTrajectory C f g Θ₀ Θ σ α x lam) (t : ℕ) (i : Fin p) : 0 ≤ lam t i := by
  cases t with
  | zero => rw [htraj.1]; simp
  | succ k => rw [(htraj.2.2 k).2.2]; exact posPartVec_nonneg _ i

/-! ### Paper constants -/

/-- Dual one-step increment constant `β₀ = ν_g + √p (κ_g D₀ + (1 / 2) κ_q D₀^2)`. -/
noncomputable def beta0 (p : ℕ) (ν_g κ_g κ_q D₀ : ℝ) : ℝ :=
  ν_g + Real.sqrt p * (κ_g * D₀ + (1 / 2) * κ_q * D₀ ^ 2)

/-- Definitional unfolding of `beta0`. -/
theorem beta0_def (p : ℕ) (ν_g κ_g κ_q D₀ : ℝ) :
    beta0 p ν_g κ_g κ_q D₀ = ν_g + Real.sqrt p * (κ_g * D₀ + (1 / 2) * κ_q * D₀ ^ 2) := rfl

/-- Drift threshold constant `ϑ(σ, α, s)` for the dual-multiplier norm drift lemma. -/
noncomputable def vartheta (p : ℕ) (ε₀ ν_g κ_f κ_g κ_q D₀ σ α : ℝ) (s : ℕ) : ℝ :=
  ε₀ * σ * s / 2 + beta0 p ν_g κ_g κ_q D₀ * σ * ((s : ℝ) - 1) + α * D₀ ^ 2 / (ε₀ * s) +
    (2 * κ_f * D₀ + κ_q * D₀ ^ 2) / ε₀ + σ * ν_g ^ 2 / ε₀

/-- Definitional unfolding of `vartheta`. -/
theorem vartheta_def (p : ℕ) (ε₀ ν_g κ_f κ_g κ_q D₀ σ α : ℝ) (s : ℕ) :
    vartheta p ε₀ ν_g κ_f κ_g κ_q D₀ σ α s =
      ε₀ * σ * s / 2 + beta0 p ν_g κ_g κ_q D₀ * σ * ((s : ℝ) - 1) + α * D₀ ^ 2 / (ε₀ * s) +
        (2 * κ_f * D₀ + κ_q * D₀ ^ 2) / ε₀ + σ * ν_g ^ 2 / ε₀ := rfl

/-- Uniform dual-multiplier norm upper bound constant `ψ(σ, α, s)`. -/
noncomputable def psi (p : ℕ) (ε₀ ν_g κ_f κ_g κ_q D₀ σ α : ℝ) (s : ℕ) : ℝ :=
  vartheta p ε₀ ν_g κ_f κ_g κ_q D₀ σ α s +
    (beta0 p ν_g κ_g κ_q D₀ +
      8 * beta0 p ν_g κ_g κ_q D₀ ^ 2 / ε₀ *
        Real.log (32 * beta0 p ν_g κ_g κ_q D₀ ^ 2 / ε₀ ^ 2)) * σ * s

/-- Definitional unfolding of `psi`. -/
theorem psi_def (p : ℕ) (ε₀ ν_g κ_f κ_g κ_q D₀ σ α : ℝ) (s : ℕ) :
    psi p ε₀ ν_g κ_f κ_g κ_q D₀ σ α s =
      vartheta p ε₀ ν_g κ_f κ_g κ_q D₀ σ α s +
        (beta0 p ν_g κ_g κ_q D₀ +
          8 * beta0 p ν_g κ_g κ_q D₀ ^ 2 / ε₀ *
            Real.log (32 * beta0 p ν_g κ_g κ_q D₀ ^ 2 / ε₀ ^ 2)) * σ * s := rfl

/-- Constant term `κ₀ = (2 κ_f D₀ + κ_q D₀^2) / ε₀` in `ψ(σ, α, s)`. -/
noncomputable def kappa0 (ε₀ κ_f κ_q D₀ : ℝ) : ℝ := (2 * κ_f * D₀ + κ_q * D₀ ^ 2) / ε₀

/-- Definitional unfolding of `kappa0`. -/
theorem kappa0_def (ε₀ κ_f κ_q D₀ : ℝ) :
    kappa0 ε₀ κ_f κ_q D₀ = (2 * κ_f * D₀ + κ_q * D₀ ^ 2) / ε₀ := rfl

/-- Coefficient `κ₁ = D₀^2 / ε₀` of `α / s` in `ψ(σ, α, s)`. -/
noncomputable def kappa1 (ε₀ D₀ : ℝ) : ℝ := D₀ ^ 2 / ε₀

/-- Definitional unfolding of `kappa1`. -/
theorem kappa1_def (ε₀ D₀ : ℝ) : kappa1 ε₀ D₀ = D₀ ^ 2 / ε₀ := rfl

/-- Coefficient `κ₂ = ν_g^2 / ε₀ - β₀` of `σ` in `ψ(σ, α, s)`. -/
noncomputable def kappa2 (p : ℕ) (ε₀ ν_g κ_g κ_q D₀ : ℝ) : ℝ :=
  ν_g ^ 2 / ε₀ - beta0 p ν_g κ_g κ_q D₀

/-- Definitional unfolding of `kappa2`. -/
theorem kappa2_def (p : ℕ) (ε₀ ν_g κ_g κ_q D₀ : ℝ) :
    kappa2 p ε₀ ν_g κ_g κ_q D₀ = ν_g ^ 2 / ε₀ - beta0 p ν_g κ_g κ_q D₀ := rfl

/-- Coefficient `κ₃ = 2 β₀ + ε₀ / 2 + (8 β₀^2 / ε₀) log(32 β₀^2 / ε₀^2)` of `σ s`
in `ψ(σ, α, s)`. -/
noncomputable def kappa3 (p : ℕ) (ε₀ ν_g κ_g κ_q D₀ : ℝ) : ℝ :=
  2 * beta0 p ν_g κ_g κ_q D₀ + ε₀ / 2 +
    8 * beta0 p ν_g κ_g κ_q D₀ ^ 2 / ε₀ *
      Real.log (32 * beta0 p ν_g κ_g κ_q D₀ ^ 2 / ε₀ ^ 2)

/-- Definitional unfolding of `kappa3`. -/
theorem kappa3_def (p : ℕ) (ε₀ ν_g κ_g κ_q D₀ : ℝ) :
    kappa3 p ε₀ ν_g κ_g κ_q D₀ =
      2 * beta0 p ν_g κ_g κ_q D₀ + ε₀ / 2 +
        8 * beta0 p ν_g κ_g κ_q D₀ ^ 2 / ε₀ *
          Real.log (32 * beta0 p ν_g κ_g κ_q D₀ ^ 2 / ε₀ ^ 2) := rfl

/-- Linear decomposition of `ψ(σ, α, s)` in terms of `κ₀, κ₁, κ₂, κ₃`:
`ψ(σ, α, s) = κ₀ + κ₁ (α / s) + κ₂ σ + κ₃ σ s`. -/
theorem psi_eq_kappa_linear (p : ℕ) {ε₀ : ℝ} (hε₀ : ε₀ ≠ 0) (ν_g κ_f κ_g κ_q D₀ σ α : ℝ)
    {s : ℕ} (hs : s ≠ 0) :
    psi p ε₀ ν_g κ_f κ_g κ_q D₀ σ α s =
      kappa0 ε₀ κ_f κ_q D₀ + kappa1 ε₀ D₀ * (α / s) +
        kappa2 p ε₀ ν_g κ_g κ_q D₀ * σ + kappa3 p ε₀ ν_g κ_g κ_q D₀ * σ * s := by
  have hs' : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs
  rw [psi_def, vartheta_def, kappa0_def, kappa1_def, kappa2_def, kappa3_def]
  field_simp [hε₀, hs']; ring

/-! ### Variational and calculus helper lemmas -/

/-- Distance between any two points of a compact set `C` is at most `Metric.diam C`. -/
theorem norm_sub_le_diam_of_isCompact {E : Type*} [NormedAddCommGroup E] {C : Set E}
    (hC : IsCompact C) {x y : E} (hx : x ∈ C) (hy : y ∈ C) :
    ‖x - y‖ ≤ Metric.diam C := by
  rw [← dist_eq_norm]; exact Metric.dist_le_diam_of_mem hC.isBounded hx hy

/-- Operator-norm bound for `Matrix.toEuclideanLin` under the L2 operator norm. -/
theorem norm_toEuclideanLin_le {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (u : EuclideanSpace ℝ (Fin n)) : ‖M.toEuclideanLin u‖ ≤ ‖M‖ * ‖u‖ := by
  change ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) M u‖ ≤ ‖M‖ * ‖u‖
  simpa [Matrix.l2_opNorm_toEuclideanCLM] using
    (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) M).le_opNorm u

/-- Bilinear Cauchy–Schwarz / operator-norm bound for `Matrix.toEuclideanLin`:
`|⟪M.toEuclideanLin u, v⟫_ℝ| ≤ ‖M‖ * ‖u‖ * ‖v‖`. -/
theorem abs_inner_toEuclideanLin_le {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (u v : EuclideanSpace ℝ (Fin n)) :
    |⟪M.toEuclideanLin u, v⟫_ℝ| ≤ ‖M‖ * ‖u‖ * ‖v‖ :=
  (abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right (norm_toEuclideanLin_le M u) (norm_nonneg v))

private lemma hasDerivAt_ray_comp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {φ : E → ℝ} {x d v : E} (hgrad : HasGradientAt φ v x) :
    HasDerivAt (fun t : ℝ ↦ φ (x + t • d)) ⟪v, d⟫_ℝ 0 := by
  have hγ : HasDerivAt (fun t : ℝ ↦ x + t • d) d (0 : ℝ) := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add x
  have hcomp := ((show x + (0 : ℝ) • d = x by simp) ▸ hgrad.hasFDerivAt).comp_hasDerivAt 0 hγ
  simpa [Function.comp_def, InnerProductSpace.toDual_apply_apply] using hcomp

/-- First-order necessary optimality condition on a convex set `C`: if `xStar ∈ C` minimizes `φ`
on `C` and `φ` has gradient `v` at `xStar`, then `-v ∈ Optimization.normalCone C xStar`. -/
theorem neg_grad_mem_normalCone_of_isMinOn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {C : Set E} {φ : E → ℝ} {xStar v : E}
    (hC : Convex ℝ C) (hx : xStar ∈ C) (hmin : IsMinOn φ C xStar)
    (hgrad : HasGradientAt φ v xStar) :
    -v ∈ Optimization.normalCone C xStar := by
  rw [Optimization.mem_normalCone_iff]
  refine ⟨hx, fun y hy ↦ ?_⟩
  rw [inner_neg_left, neg_nonpos]
  let γ : ℝ → E := fun t ↦ xStar + t • (y - xStar)
  have hcomp := hasDerivAt_ray_comp (d := y - xStar) hgrad
  have hmem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ C := fun t ht ↦ by
    have h1 : γ t = (1 - t) • xStar + t • y := by simp only [γ, sub_smul, one_smul, smul_sub]; abel
    exact h1 ▸ hC hx hy (by linarith [ht.2]) ht.1 (by ring)
  have hmin0 : IsLocalMinOn (fun t : ℝ ↦ φ (γ t)) (Set.Ici 0) 0 := by
    rw [IsLocalMinOn, IsMinFilter]
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1)),
      self_mem_nhdsWithin] with t ht1 ht0
    simpa [γ] using hmin (hmem t ⟨ht0, ht1.le⟩)
  by_contra hlt; push Not at hlt
  have htend : Filter.Tendsto (fun t : ℝ ↦ (φ (γ t) - φ (γ 0)) / t)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ⟪v, y - xStar⟫_ℝ) := by
    have hd := (hasDerivWithinAt_iff_tendsto_slope' Set.self_notMem_Ioi).mp
      (hcomp.hasDerivWithinAt (s := Set.Ioi 0))
    exact (show slope (fun t : ℝ ↦ φ (γ t)) 0 = fun t : ℝ ↦ (φ (γ t) - φ (γ 0)) / t by
      ext t; rw [slope_def_field, sub_zero]) ▸ hd
  have hev_neg := htend.eventually (gt_mem_nhds hlt)
  have hmin_gt := Filter.Eventually.filter_mono (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self) hmin0
  have hpos : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), (0 : ℝ) < t := self_mem_nhdsWithin
  obtain ⟨t, ⟨ht_neg, ht_min⟩, ht_pos⟩ := ((hev_neg.and hmin_gt).and hpos).exists
  linarith [div_nonneg (sub_nonneg.mpr ht_min) ht_pos.le]

/-- Three-point proximal optimality inequality: if `ψ` is convex on a convex set `C`, `0 ≤ α`, and
`xStar ∈ C` minimizes `x ↦ ψ x + (α / 2) * ‖x - x₀‖ ^ 2` over `C`, then for every `x ∈ C`,
`ψ xStar + (α / 2) * ‖xStar - x₀‖ ^ 2 ≤ ψ x + (α / 2) * (‖x - x₀‖ ^ 2 - ‖x - xStar‖ ^ 2)`. -/
theorem prox_isMinOn_ineq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {C : Set E} {ψ : E → ℝ} {α : ℝ} {x₀ xStar : E}
    (hC : Convex ℝ C) (hψ : ConvexOn ℝ C ψ) (hα : 0 ≤ α) (hxStar : xStar ∈ C)
    (hmin : IsMinOn (fun x ↦ ψ x + (α / 2) * ‖x - x₀‖ ^ 2) C xStar)
    {x : E} (hx : x ∈ C) :
    ψ xStar + (α / 2) * ‖xStar - x₀‖ ^ 2 ≤
      ψ x + (α / 2) * (‖x - x₀‖ ^ 2 - ‖x - xStar‖ ^ 2) := by
  have hstep : ∀ t : ℝ, 0 < t → t ≤ 1 →
      ψ xStar + (α / 2) * ‖xStar - x₀‖ ^ 2 ≤
        ψ x + (α / 2) * (‖x - x₀‖ ^ 2 - (1 - t) * ‖x - xStar‖ ^ 2) := by
    intro t ht0 ht1
    set z : E := (1 - t) • xStar + t • x
    have hmin_z : ψ xStar + (α / 2) * ‖xStar - x₀‖ ^ 2 ≤ ψ z + (α / 2) * ‖z - x₀‖ ^ 2 :=
      hmin (hC hxStar hx (by linarith : 0 ≤ 1 - t) ht0.le (by ring))
    have hψ_z : ψ z ≤ (1 - t) * ψ xStar + t * ψ x := by
      simpa [z, smul_eq_mul] using hψ.2 hxStar hx (by linarith : 0 ≤ 1 - t) ht0.le (by ring)
    have hnorm_z : ‖z - x₀‖ ^ 2 =
        (1 - t) * ‖xStar - x₀‖ ^ 2 + t * ‖x - x₀‖ ^ 2 - t * (1 - t) * ‖x - xStar‖ ^ 2 := by
      set a : E := xStar - x₀; set b : E := x - x₀
      have hz_sub : z - x₀ = (1 - t) • a + t • b := by
        simp only [z, a, b, smul_sub]
        have h1 : (1 - t) • x₀ + t • x₀ = x₀ := by rw [← add_smul]; norm_num
        calc (1 - t) • xStar + t • x - x₀
            = (1 - t) • xStar + t • x - ((1 - t) • x₀ + t • x₀) := by rw [h1]
          _ = (1 - t) • xStar - (1 - t) • x₀ + (t • x - t • x₀) := by abel
      have hba_sq : ‖x - xStar‖ ^ 2 = ‖b‖ ^ 2 - 2 * ⟪b, a⟫_ℝ + ‖a‖ ^ 2 := by
        rw [show x - xStar = b - a by simp only [a, b]; abel, norm_sub_sq_real]
      set na : ℝ := ‖a‖ ^ 2; set nb : ℝ := ‖b‖ ^ 2; set nba : ℝ := ‖x - xStar‖ ^ 2
      have hinner_ab : ⟪a, b⟫_ℝ = (na + nb - nba) / 2 := by rw [real_inner_comm]; linarith
      rw [hz_sub, norm_add_sq_real, norm_smul, norm_smul,
        Real.norm_of_nonneg (by linarith : 0 ≤ 1 - t), Real.norm_of_nonneg ht0.le,
        real_inner_smul_left, real_inner_smul_right, hinner_ab]
      have hna : ‖a‖ ^ 2 = na := rfl; have hnb : ‖b‖ ^ 2 = nb := rfl
      calc ((1 - t) * ‖a‖) ^ 2 + 2 * ((1 - t) * (t * ((na + nb - nba) / 2))) + (t * ‖b‖) ^ 2
          = (1 - t) ^ 2 * na + 2 * ((1 - t) * (t * ((na + nb - nba) / 2))) + t ^ 2 * nb := by
            rw [← hna, ← hnb]; ring
        _ = (1 - t) * na + t * nb - t * (1 - t) * nba := by ring
    exact le_of_mul_le_mul_left (by nlinarith : t * (ψ xStar + (α / 2) * ‖xStar - x₀‖ ^ 2) ≤
      t * (ψ x + (α / 2) * (‖x - x₀‖ ^ 2 - (1 - t) * ‖x - xStar‖ ^ 2))) ht0
  by_contra hlt; push Not at hlt
  set c : ℝ := (α / 2) * ‖x - xStar‖ ^ 2
  set δ : ℝ := (ψ xStar + (α / 2) * ‖xStar - x₀‖ ^ 2) -
    (ψ x + (α / 2) * (‖x - x₀‖ ^ 2 - ‖x - xStar‖ ^ 2))
  have hδ : 0 < δ := sub_pos.mpr hlt
  by_cases hc0 : c = 0
  · have h1 := hstep 1 zero_lt_one le_rfl; have : (α / 2) * ‖x - xStar‖ ^ 2 = 0 := hc0; linarith
  · have hc_pos : 0 < c := lt_of_le_of_ne (mul_nonneg (by linarith) (sq_nonneg _)) (Ne.symm hc0)
    set t : ℝ := min 1 (δ / (2 * c))
    have ht0 : 0 < t := lt_min zero_lt_one (div_pos hδ (by linarith))
    have ht_bound : t * c ≤ δ / 2 := calc
      t * c ≤ (δ / (2 * c)) * c := mul_le_mul_of_nonneg_right (min_le_right _ _) hc_pos.le
      _ = δ / 2 := by field_simp [hc_pos.ne']
    have hmain := hstep t ht0 (min_le_left _ _)
    have hrearr : ψ x + (α / 2) * (‖x - x₀‖ ^ 2 - (1 - t) * ‖x - xStar‖ ^ 2) =
        ψ x + (α / 2) * (‖x - x₀‖ ^ 2 - ‖x - xStar‖ ^ 2) + t * c := by dsimp [c]; ring
    rw [hrearr] at hmain; dsimp [δ] at hδ ht_bound; linarith

/-- Directional derivative bound for a `κ`-Lipschitz function on a convex set `C`: if `x, y, z ∈ C`
and `h` has gradient `v` at `x` with `|h a - h b| ≤ κ * ‖a - b‖` on `C`, then
`|⟪v, y - z⟫_ℝ| ≤ κ * ‖y - z‖`. -/
theorem abs_inner_grad_sub_le_of_lipschitzOn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {C : Set E} {h : E → ℝ} {x y z v : E} {κ : ℝ}
    (hC : Convex ℝ C) (hx : x ∈ C) (hy : y ∈ C) (hz : z ∈ C)
    (hgrad : HasGradientAt h v x) (hlip : ∀ a ∈ C, ∀ b ∈ C, |h a - h b| ≤ κ * ‖a - b‖) :
    |⟪v, y - z⟫_ℝ| ≤ κ * ‖y - z‖ := by
  have hstep : ∀ s : ℝ, 0 < s → s ≤ 1 → ∀ w ∈ C, ∀ u ∈ C,
      (h ((1 - s) • x + s • w) - h ((1 - s) • x + s • u)) / s ≤ κ * ‖w - u‖ := by
    intro s hs0 hs1 w hw u hu
    have hbound := hlip _ (hC hx hw (by linarith : 0 ≤ 1 - s) hs0.le (by ring)) _
      (hC hx hu (by linarith : 0 ≤ 1 - s) hs0.le (by ring))
    have hsub : ((1 - s) • x + s • w) - ((1 - s) • x + s • u) = s • (w - u) := by
      rw [smul_sub]; abel
    rw [hsub, norm_smul, Real.norm_of_nonneg hs0.le] at hbound
    exact (div_le_iff₀ hs0).mpr ((le_abs_self _).trans (by linarith))
  have hupper : ∀ w ∈ C, ∀ u ∈ C, ⟪v, w - u⟫_ℝ ≤ κ * ‖w - u‖ := by
    intro w hw u hu
    let γw : ℝ → E := fun t ↦ x + t • (w - x); let γu : ℝ → E := fun t ↦ x + t • (u - x)
    have hsub_deriv : HasDerivAt (fun t : ℝ ↦ h (γw t) - h (γu t)) ⟪v, w - u⟫_ℝ 0 := by
      have h2 : ⟪v, w - x⟫_ℝ - ⟪v, u - x⟫_ℝ = ⟪v, w - u⟫_ℝ := by
        rw [← inner_sub_right]; congr 1; abel
      exact h2 ▸ (hasDerivAt_ray_comp hgrad).sub (hasDerivAt_ray_comp hgrad)
    have htend : Filter.Tendsto (fun t : ℝ ↦ (h (γw t) - h (γu t)) / t)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds ⟪v, w - u⟫_ℝ) := by
      have hd := (hasDerivWithinAt_iff_tendsto_slope' Set.self_notMem_Ioi).mp
        (hsub_deriv.hasDerivWithinAt (s := Set.Ioi 0))
      have h0 : h (γw 0) - h (γu 0) = 0 := by simp [γw, γu]
      exact (show slope (fun t : ℝ ↦ h (γw t) - h (γu t)) 0 =
        fun t : ℝ ↦ (h (γw t) - h (γu t)) / t by
          ext t; rw [slope_def_field, h0, sub_zero, sub_zero]) ▸ hd
    have hev : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0),
        (h (γw t) - h (γu t)) / t ≤ κ * ‖w - u‖ := by
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1)),
        self_mem_nhdsWithin] with t ht1 ht0
      have hγw_eq : γw t = (1 - t) • x + t • w := by
        simp only [γw, sub_smul, one_smul, smul_sub]; abel
      have hγu_eq : γu t = (1 - t) • x + t • u := by
        simp only [γu, sub_smul, one_smul, smul_sub]; abel
      exact hγw_eq ▸ hγu_eq ▸ hstep t ht0 ht1.le w hw u hu
    exact le_of_tendsto htend hev
  rw [abs_le]; refine ⟨?_, hupper y hy z hz⟩
  have hrev := hupper z hz y hy
  rw [norm_sub_rev] at hrev
  have hneg : ⟪v, z - y⟫_ℝ = -⟪v, y - z⟫_ℝ := by rw [← inner_neg_right, neg_sub]
  linarith

/-- Any vector orthogonal to `vectorSpan ℝ C` lies in `Optimization.normalCone C x` for every
`x ∈ C`. -/
theorem mem_normalCone_of_mem_orthogonal_vectorSpan {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {C : Set E} {x u : E} (hx : x ∈ C)
    (hu : u ∈ (vectorSpan ℝ C)ᗮ) :
    u ∈ Optimization.normalCone C x := by
  rw [Optimization.mem_normalCone_iff]
  refine ⟨hx, fun y hy ↦ ?_⟩
  rw [real_inner_comm]
  exact ((Submodule.mem_orthogonal (vectorSpan ℝ C) u).mp hu (y - x)
    (vsub_mem_vectorSpan ℝ hy hx)).le

/-- Norm bound for the tangential projection of the gradient onto `vectorSpan ℝ C`: if `C` is
convex, `x ∈ C`, `0 ≤ κ`, `h` has continuous gradient `grad` on `C`, and `h` is `κ`-Lipschitz on
`C`, then `‖(vectorSpan ℝ C).starProjection (grad x)‖ ≤ κ`. -/
theorem norm_starProjection_vectorSpan_grad_le_of_lipschitzOn {n : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin n))} {h : EuclideanSpace ℝ (Fin n) → ℝ}
    {grad : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)}
    {κ : ℝ} (hC : Convex ℝ C) (hx : x ∈ C) (hκ : 0 ≤ κ)
    (hgrad : ∀ a ∈ C, HasGradientAt h (grad a) a) (hcont : ContinuousOn grad C)
    (hlip : ∀ a ∈ C, ∀ b ∈ C, |h a - h b| ≤ κ * ‖a - b‖) :
    ‖(vectorSpan ℝ C).starProjection (grad x)‖ ≤ κ := by
  have hri_bound : ∀ y ∈ intrinsicInterior ℝ C,
      ‖(vectorSpan ℝ C).starProjection (grad y)‖ ≤ κ := by
    intro y hy
    obtain ⟨⟨yA, hyA_span⟩, hy_int, hy_eq⟩ := mem_intrinsicInterior.mp hy
    change yA = y at hy_eq; subst hy_eq
    have hyC : yA ∈ C := intrinsicInterior_subset hy
    set w : EuclideanSpace ℝ (Fin n) := (vectorSpan ℝ C).starProjection (grad yA)
    have hw_mem : w ∈ vectorSpan ℝ C := Submodule.starProjection_apply_mem _ _
    have hinner_w : ⟪grad yA, w⟫_ℝ = ‖w‖ ^ 2 := by
      have horth := Submodule.sub_starProjection_mem_orthogonal (K := vectorSpan ℝ C) (grad yA)
      have hzero : ⟪grad yA - w, w⟫_ℝ = 0 := by
        rw [real_inner_comm]; exact (Submodule.mem_orthogonal (vectorSpan ℝ C) _).mp horth w hw_mem
      calc ⟪grad yA, w⟫_ℝ = ⟪w + (grad yA - w), w⟫_ℝ := by rw [add_sub_cancel]
        _ = ‖w‖ ^ 2 := by rw [inner_add_left, hzero, add_zero, real_inner_self_eq_norm_sq]
    have hray_mem : ∀ t : ℝ, yA + t • w ∈ affineSpan ℝ C := fun t ↦ by
      have hmem_aff := AffineSubspace.vadd_mem_of_mem_direction
        (by rw [direction_affineSpan]; exact Submodule.smul_mem _ t hw_mem) hyA_span
      simpa [vadd_eq_add, add_comm] using hmem_aff
    have hpre_nhds : (fun t : ℝ ↦ (⟨yA + t • w, hray_mem t⟩ : affineSpan ℝ C)) ⁻¹'
        interior ((↑) ⁻¹' C : Set (affineSpan ℝ C)) ∈ nhds (0 : ℝ) := by
      refine (isOpen_interior.preimage (Continuous.subtype_mk
        (continuous_const.add (continuous_id.smul continuous_const)) _)).mem_nhds ?_
      simpa using hy_int
    obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.mem_nhds_iff.mp hpre_nhds
    have hy_step : yA + (δ / 2) • w ∈ C := by
      have ht_mem : (δ / 2) ∈ Metric.ball (0 : ℝ) δ := by
        rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos (by linarith)]; linarith
      simpa using interior_subset (hδ_ball ht_mem)
    have hbound := abs_inner_grad_sub_le_of_lipschitzOn hC hyC hy_step hyC (hgrad yA hyC) hlip
    rw [add_sub_cancel_left, real_inner_smul_right, hinner_w, norm_smul,
      Real.norm_of_nonneg (by linarith),
      abs_of_nonneg (mul_nonneg (by linarith : 0 ≤ δ / 2) (sq_nonneg _))] at hbound
    have hsq_le : ‖w‖ ^ 2 ≤ κ * ‖w‖ := by nlinarith
    by_cases hw0 : ‖w‖ = 0
    · simpa [hw0] using hκ
    · exact le_of_mul_le_mul_right (by linarith) (lt_of_le_of_ne (norm_nonneg w) (Ne.symm hw0))
  obtain ⟨z, hz_ri⟩ := (intrinsicInterior_nonempty hC).mpr ⟨x, hx⟩
  let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ (1 - t) • x + t • z
  have hγ_ri : ∀ t ∈ Set.Ioo (0 : ℝ) 1, γ t ∈ intrinsicInterior ℝ C := fun t ht ↦ by
    refine hC.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior
      hz_ri (subset_intrinsicClosure hx) ⟨t, 1 - t, ht.1, by linarith [ht.2], by ring, ?_⟩
    simp only [γ]; abel
  have hγ_tend : Filter.Tendsto γ (nhdsWithin 0 (Set.Ioo 0 1)) (nhdsWithin x C) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hcont_γ : Continuous γ :=
        ((continuous_const.sub continuous_id).smul continuous_const).add
          (continuous_id.smul continuous_const)
      exact (show γ 0 = x by simp [γ]) ▸ hcont_γ.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht; exact intrinsicInterior_subset (hγ_ri t ht)
  have hcont_proj := continuous_norm.comp (vectorSpan ℝ C).starProjection.continuous
  have htend_norm := (hcont_proj.continuousAt.tendsto.comp (hcont x hx)).comp hγ_tend
  have hev_le : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioo 0 1),
      ‖(vectorSpan ℝ C).starProjection (grad (γ t))‖ ≤ κ := by
    filter_upwards [self_mem_nhdsWithin] with t ht; exact hri_bound (γ t) (hγ_ri t ht)
  have hnebot : Filter.NeBot (nhdsWithin (0 : ℝ) (Set.Ioo 0 1)) :=
    mem_closure_iff_nhdsWithin_neBot.mp
      (closure_Ioo (zero_ne_one : (0 : ℝ) ≠ 1) ▸ Set.left_mem_Icc.mpr zero_le_one)
  exact le_of_tendsto htend_norm hev_le

/-- Quadratic smoothness descent sandwich on a convex set `C`: if `x, y ∈ C`, `h` has gradient
`grad z` at every `z ∈ C`, and `grad` is `L`-Lipschitz on `C`, then
`|h y - h x - ⟪grad x, y - x⟫_ℝ| ≤ (L / 2) * ‖y - x‖ ^ 2`. -/
theorem abs_sub_sub_inner_le_of_lipschitzGradOn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {C : Set E} {h : E → ℝ} {grad : E → E}
    {x y : E} {L : ℝ} (hC : Convex ℝ C) (hx : x ∈ C) (hy : y ∈ C)
    (hgrad : ∀ z ∈ C, HasGradientAt h (grad z) z)
    (hlip : ∀ a ∈ C, ∀ b ∈ C, ‖grad a - grad b‖ ≤ L * ‖a - b‖) :
    |h y - h x - ⟪grad x, y - x⟫_ℝ| ≤ (L / 2) * ‖y - x‖ ^ 2 := by
  have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, x + t • (y - x) ∈ C := fun t ht ↦ by
    have h1 : x + t • (y - x) = (1 - t) • x + t • y := by
      simp only [sub_smul, one_smul, smul_sub]; abel
    exact h1 ▸ hC hx hy (by linarith [ht.2]) ht.1 (by ring)
  have hfderiv_lip : ∀ a ∈ C, ∀ b ∈ C, ‖fderiv ℝ h a - fderiv ℝ h b‖ ≤ L * ‖a - b‖ := by
    intro a ha b hb
    rw [(hgrad a ha).hasFDerivAt.fderiv, (hgrad b hb).hasFDerivAt.fderiv, ← map_sub,
      LinearIsometryEquiv.norm_map]
    exact hlip a ha b hb
  have hmain := Optimization.abs_sub_fderiv_le_of_fderiv_lipschitzOn_segment
    (E := E) (f := h) (S := C) (x := x) (d := y - x) (α := 1) (L := L)
    zero_le_one hseg (fun z hz ↦ (hgrad z hz).differentiableAt) hfderiv_lip
  simpa [(hgrad x hx).fderiv_apply] using hmain

end

end Papers.arxiv_2204_10986
