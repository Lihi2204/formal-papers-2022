module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kwangjun Ahn, Zakaria Mhammedi, Horia Mania, Zhang-Wei Hong, Ali Jadbabaie,
"Model Predictive Control via On-Policy Imitation Learning", arXiv:2210.09206 (v1),
https://arxiv.org/abs/2210.09206. Original paper copyright (c) 2022 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
public import PaperLib.Optimization.Control.InvariantSet
public import PaperLib.Optimization.Control.Riccati.FiniteHorizon
public import PaperLib.Optimization.Control.Riccati.InfiniteHorizon
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.Order
import TauCeti.Analysis.Matrix.QuadraticBounds

/-!
# Linear Dynamics, MPC Feasible Domain, LQR Positive Invariance, and CLF Decrease

Formalization of the linear-quadratic background in Section 3 of
`arXiv:2210.09206v1` over `EuclideanSpace ℝ` and `Matrix` carriers: matrix operators `matCLM`,
unconstrained LQR gain , stage cost, nominal linear trajectory, finite-horizon MPC
cost , backwards-recursive feasible domain , LQR positive
invariance , interior nonemptiness under Schur stability, and the Control
Lyapunov Function identity .

## Main declarations

- `Papers.arxiv_2210_09206.matCLM`, `matCLM_def`, `ofLp_matCLM`, `matCLM_apply`, `matCLM_zero`,
  `matCLM_one`, `matCLM_add`, `matCLM_neg`, `matCLM_smul`, `matCLM_mul`, `matCLM_mul_apply`.
- `Papers.arxiv_2210_09206.klqr`, `klqr_def`, `add_mul_klqr`, `stageCost`, `stageCost_def`,
  `stageCost_zero`, `stageCost_nonneg`, `linearTraj`, `linearTraj_def`, `linearTraj_zero`,
  `linearTraj_succ_of_lt`, `ofLp_linearTraj_eq_controlTrajectory`, `linearTraj_add`,
  `linearTraj_smul`, `linearTraj_zero_state_zero_control`, `linearTraj_succ_horizon`, `mpcCost`,
  `mpcCost_def`, `mpcCost_eq_lqrFiniteCost`, `mpcCost_zero_state_zero_control`,
  `mpcCost_succ_horizon`, `mpcCost_nonneg`.
- `Papers.arxiv_2210_09206.mpcFeasibleDom`, `mpcFeasibleDom_def`, `mpcFeasibleDom_zero`,
  `mpcFeasibleDom_succ`, `IsMPCAdmissible`, `isMPCAdmissible_def`, `isMPCAdmissible_iff`,
  `isMPCAdmissible_succ_iff`, `mem_mpcFeasibleDom_iff_exists_isMPCAdmissible`,
  `zero_mem_mpcFeasibleDom`, `convex_mpcFeasibleDom`.
- `Papers.arxiv_2210_09206.IsLQRPosInvariant`, `isLQRPosInvariant_def`, `isLQRPosInvariant_iff`,
  `isLQRPosInvariant_iff_isPositiveInvariantSet`, `maxLQRPosInvariant`, `maxLQRPosInvariant_def`,
  `mem_maxLQRPosInvariant`, `isGreatest_maxLQRPosInvariant`,
  `maxLQRPosInvariant_subset_mpcFeasibleDom`, `isClosed_maxLQRPosInvariant`,
  `convex_maxLQRPosInvariant`, `zero_mem_maxLQRPosInvariant`,
  `zero_mem_interior_maxLQRPosInvariant`, `lqr_clf_decrease`.

## Source correspondence

In `main.tex` (`arXiv:2210.09206v1`):
- Section 3: `matCLM`,
  `klqr`, `stageCost`, `linearTraj`.
- Section 3: `mpcCost`.
- Section 3: `mpcFeasibleDom`, `IsMPCAdmissible`,
  `mem_mpcFeasibleDom_iff_exists_isMPCAdmissible`.
- Section 3: `IsLQRPosInvariant`, `maxLQRPosInvariant`,
  `isGreatest_maxLQRPosInvariant`, `zero_mem_interior_maxLQRPosInvariant`.
- Section 3: `lqr_clf_decrease`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2210_09206

open Filter Set Topology
open scoped Matrix InnerProductSpace Pointwise

/-! ### Part 1: Euclidean matrix operators and quadratic helpers -/

section LinearOperators
variable {p q r : Type*} [Fintype p] [Fintype q] [Fintype r]

/-- Continuous linear map `EuclideanSpace ℝ q →L[ℝ] EuclideanSpace ℝ p` induced by `M *ᵥ ·`. -/
noncomputable def matCLM (M : Matrix p q ℝ) : EuclideanSpace ℝ q →L[ℝ] EuclideanSpace ℝ p :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 (M *ᵥ x.ofLp)
      map_add' := fun x y ↦ WithLp.ofLp_injective 2 <| by simp [Matrix.mulVec_add]
      map_smul' := fun c x ↦ WithLp.ofLp_injective 2 <| by simp [Matrix.mulVec_smul] }
theorem matCLM_def (M : Matrix p q ℝ) (x : EuclideanSpace ℝ q) :
    matCLM M x = WithLp.toLp 2 (M *ᵥ x.ofLp) := rfl
@[simp, grind =] lemma ofLp_matCLM (M : Matrix p q ℝ) (x : EuclideanSpace ℝ q) :
    (matCLM M x).ofLp = M *ᵥ x.ofLp := rfl
@[simp, grind =] lemma matCLM_apply (M : Matrix p q ℝ) (x : EuclideanSpace ℝ q) (i : p) :
    matCLM M x i = (M *ᵥ x.ofLp) i := rfl
@[simp, grind =] lemma matCLM_zero : matCLM (0 : Matrix p q ℝ) = 0 := by ext x i; simp
@[simp, grind =] lemma matCLM_one [DecidableEq p] :
    matCLM (1 : Matrix p p ℝ) = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ p) := by ext x i; simp
lemma matCLM_add (M₁ M₂ : Matrix p q ℝ) : matCLM (M₁ + M₂) = matCLM M₁ + matCLM M₂ := by
  ext x i; simp [Matrix.add_mulVec]
@[simp, grind =] lemma matCLM_neg (M : Matrix p q ℝ) : matCLM (-M) = -matCLM M := by
  ext x i; simp [Matrix.neg_mulVec]
lemma matCLM_smul (c : ℝ) (M : Matrix p q ℝ) : matCLM (c • M) = c • matCLM M := by
  ext x i; simp [Matrix.smul_mulVec]
lemma matCLM_mul (M₁ : Matrix p q ℝ) (M₂ : Matrix q r ℝ) :
    matCLM (M₁ * M₂) = (matCLM M₁).comp (matCLM M₂) := by ext x i; simp [Matrix.mulVec_mulVec]
lemma matCLM_mul_apply (M₁ : Matrix p q ℝ) (M₂ : Matrix q r ℝ) (x : EuclideanSpace ℝ r) :
    matCLM (M₁ * M₂) x = matCLM M₁ (matCLM M₂ x) := by
  rw [matCLM_mul, ContinuousLinearMap.comp_apply]

end LinearOperators

section QuadHelpers

private lemma real_norm_sq_euclidean {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι) :
    ‖x‖ ^ 2 = x.ofLp ⬝ᵥ x.ofLp := by simpa [dotProduct, sq] using EuclideanSpace.real_norm_sq_eq x

private lemma quad_nonneg {ι : Type*} [Fintype ι] {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    (x : EuclideanSpace ℝ ι) : 0 ≤ x.ofLp ⬝ᵥ (S *ᵥ x.ofLp) := by
  simpa only [star_trivial] using hS.dotProduct_mulVec_nonneg x.ofLp

lemma exists_pos_quad_bounds {ι : Type*} [Fintype ι] {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ x : EuclideanSpace ℝ ι,
      a * ‖x‖ ^ 2 ≤ x.ofLp ⬝ᵥ (S *ᵥ x.ofLp) ∧ x.ofLp ⬝ᵥ (S *ᵥ x.ofLp) ≤ b * ‖x‖ ^ 2 := by
  classical
  obtain ⟨a, b, ha, hb, hbds⟩ :=
    TauCeti.exists_uniform_quadratic_bounds (X := Unit) (fun _ ↦ S) continuous_const fun _ ↦ hS
  exact ⟨a, b, ha, hb, fun x ↦ by simpa [Matrix.toQuadraticForm'_apply] using hbds () x⟩

lemma continuous_quad {ι : Type*} [Fintype ι] (S : Matrix ι ι ℝ) :
    Continuous (fun v : EuclideanSpace ℝ ι ↦ v.ofLp ⬝ᵥ (S *ᵥ v.ofLp)) :=
  (continuous_id.inner (matCLM S).continuous).congr fun v ↦ by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]

lemma convexOn_quad {E ι : Type*} [AddCommGroup E] [Module ℝ E] [Fintype ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (L : E →ₗ[ℝ] EuclideanSpace ℝ ι)
    (c : EuclideanSpace ℝ ι) :
    ConvexOn ℝ univ (fun z : E ↦ (L z + c).ofLp ⬝ᵥ (S *ᵥ (L z + c).ofLp)) := by
  have hcomm : ∀ u v : ι → ℝ, v ⬝ᵥ (S *ᵥ u) = u ⬝ᵥ (S *ᵥ v) := fun u v ↦ by
    rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, hS.isHermitian.isSymm.eq,
      dotProduct_comm]
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  let vx := (L x + c).ofLp; let vy := (L y + c).ofLp
  have hlin : (L (a • x + b • y) + c).ofLp = a • vx + b • vy := by
    funext i; simp only [map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, vx, vy]
    have hci : c i = a * c i + b * c i := by rw [← add_mul, hab, one_mul]
    linarith
  have hvdiff : 0 ≤ a * b * ((vx - vy) ⬝ᵥ (S *ᵥ (vx - vy))) :=
    mul_nonneg (mul_nonneg ha hb) (by simpa using hS.dotProduct_mulVec_nonneg (vx - vy))
  have hexp : a * (vx ⬝ᵥ (S *ᵥ vx)) + b * (vy ⬝ᵥ (S *ᵥ vy)) -
      (a • vx + b • vy) ⬝ᵥ (S *ᵥ (a • vx + b • vy)) =
      a * b * ((vx - vy) ⬝ᵥ (S *ᵥ (vx - vy))) := by
    simp only [Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_add,
      add_dotProduct, dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct,
      smul_eq_mul, hcomm vy vx]; rw [show b = 1 - a by linarith]; ring
  change (L (a • x + b • y) + c).ofLp ⬝ᵥ (S *ᵥ (L (a • x + b • y) + c).ofLp) ≤
    a * (vx ⬝ᵥ (S *ᵥ vx)) + b * (vy ⬝ᵥ (S *ᵥ vy))
  rw [hlin]; linarith

lemma convexOn_quad_sub_norm_sq {ι : Type*} [Fintype ι] {S : Matrix ι ι ℝ} {μ : ℝ}
    (hlo : ∀ x : EuclideanSpace ℝ ι, μ * ‖x‖ ^ 2 ≤ x.ofLp ⬝ᵥ (S *ᵥ x.ofLp)) (hS : S.PosDef) :
    ConvexOn ℝ univ (fun x : EuclideanSpace ℝ ι ↦ x.ofLp ⬝ᵥ (S *ᵥ x.ofLp) - μ * ‖x‖ ^ 2) := by
  classical
  have hpsd : (S - μ • (1 : Matrix ι ι ℝ)).PosSemidef :=
    Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (Matrix.isHermitian_iff_isSymm.mpr (hS.isHermitian.isSymm.sub (Matrix.isSymm_one.smul μ)))
      fun v ↦ by
        have hv := hlo (WithLp.toLp 2 v); rw [real_norm_sq_euclidean] at hv
        simpa [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, sub_nonneg]
          using hv
  rw [show (fun x : EuclideanSpace ℝ ι ↦ x.ofLp ⬝ᵥ (S *ᵥ x.ofLp) - μ * ‖x‖ ^ 2) =
      fun x : EuclideanSpace ℝ ι ↦ (x + 0).ofLp ⬝ᵥ ((S - μ • 1) *ᵥ (x + 0).ofLp) by
    ext x; simp [real_norm_sq_euclidean, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul]]
  simpa using convexOn_quad hpsd LinearMap.id 0

lemma convexOn_finset_sum_univ {E ι : Type*} [AddCommMonoid E] [Module ℝ E]
    (s : Finset ι) {f : ι → E → ℝ} (hf : ∀ i ∈ s, ConvexOn ℝ univ (f i)) :
    ConvexOn ℝ univ (fun z ↦ ∑ i ∈ s, f i z) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i hi ↦ by
    simpa only [smul_eq_mul] using (hf i hi).2 (mem_univ x) (mem_univ y) ha hb hab

end QuadHelpers

/-! ### Part 2: LQR feedback gain, stage cost, linear trajectory, and MPC horizon cost -/

section LinearMPCSetup
variable {n m : Type*} [Fintype n] [Fintype m]

/-- Unconstrained LQR state-feedback matrix
$K^{\mathrm{lqr}} = -(R + B^\top P^{\mathrm{lqr}} B)^{-1} B^\top P^{\mathrm{lqr}} A$. -/
noncomputable def klqr [DecidableEq m] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (R : Matrix m m ℝ) (Plqr : Matrix n n ℝ) : Matrix m n ℝ := -Matrix.lqrGain A B R Plqr
theorem klqr_def [DecidableEq m] (A : Matrix n n ℝ) (B : Matrix n m ℝ) (R : Matrix m m ℝ)
    (Plqr : Matrix n n ℝ) : klqr A B R Plqr = -Matrix.lqrGain A B R Plqr := rfl
@[simp, grind =] lemma add_mul_klqr [DecidableEq m] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (R : Matrix m m ℝ) (Plqr : Matrix n n ℝ) :
    A + B * klqr A B R Plqr = A - B * Matrix.lqrGain A B R Plqr := by
  rw [klqr_def, Matrix.mul_neg, sub_eq_add_neg]

/-- Quadratic LQR stage cost $\ell(x, u) = x^\top Q x + u^\top R u$ on `EuclideanSpace ℝ`. -/
def stageCost (Q : Matrix n n ℝ) (R : Matrix m m ℝ)
    (x : EuclideanSpace ℝ n) (u : EuclideanSpace ℝ m) : ℝ :=
  x.ofLp ⬝ᵥ (Q *ᵥ x.ofLp) + u.ofLp ⬝ᵥ (R *ᵥ u.ofLp)
theorem stageCost_def (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (x : EuclideanSpace ℝ n)
    (u : EuclideanSpace ℝ m) :
    stageCost Q R x u = x.ofLp ⬝ᵥ (Q *ᵥ x.ofLp) + u.ofLp ⬝ᵥ (R *ᵥ u.ofLp) := rfl
@[simp, grind =] lemma stageCost_zero (Q : Matrix n n ℝ) (R : Matrix m m ℝ) :
    stageCost Q R 0 0 = 0 := by simp [stageCost]
lemma stageCost_nonneg {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosSemidef) (x : EuclideanSpace ℝ n) (u : EuclideanSpace ℝ m) :
    0 ≤ stageCost Q R x u := add_nonneg (quad_nonneg hQ x) (quad_nonneg hR u)

/-- Nominal discrete-time linear trajectory $x_{k+1} = A x_k + B u_k$ on `EuclideanSpace ℝ n`. -/
noncomputable def linearTraj {N : ℕ} (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (x₀ : EuclideanSpace ℝ n) (u : Fin N → EuclideanSpace ℝ m) : ℕ → EuclideanSpace ℝ n
  | 0 => x₀
  | k + 1 => let xk := linearTraj A B x₀ u k
      if h : k < N then matCLM A xk + matCLM B (u ⟨k, h⟩) else matCLM A xk
theorem linearTraj_def {N : ℕ} (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (x₀ : EuclideanSpace ℝ n) (u : Fin N → EuclideanSpace ℝ m) : linearTraj A B x₀ u =
      Nat.rec x₀ (fun k xk ↦ if h : k < N then matCLM A xk + matCLM B (u ⟨k, h⟩)
        else matCLM A xk) := by
  funext k; induction k with | zero => rfl | succ k ih =>
    change (if h : k < N then matCLM A (linearTraj A B x₀ u k) + matCLM B (u ⟨k, h⟩)
      else matCLM A (linearTraj A B x₀ u k)) = _; rw [ih]
@[simp, grind =] lemma linearTraj_zero {N : ℕ} (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (x₀ : EuclideanSpace ℝ n) (u : Fin N → EuclideanSpace ℝ m) : linearTraj A B x₀ u 0 = x₀ := rfl
lemma linearTraj_succ_of_lt {N : ℕ} (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (x₀ : EuclideanSpace ℝ n) (u : Fin N → EuclideanSpace ℝ m) {k : ℕ} (hk : k < N) :
    linearTraj A B x₀ u (k + 1) = matCLM A (linearTraj A B x₀ u k) + matCLM B (u ⟨k, hk⟩) := by
  simp [linearTraj, hk]

lemma linearTraj_succ_of_not_lt {N : ℕ} (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (x₀ : EuclideanSpace ℝ n) (u : Fin N → EuclideanSpace ℝ m) {k : ℕ} (hk : ¬ k < N) :
    linearTraj A B x₀ u (k + 1) = matCLM A (linearTraj A B x₀ u k) := by
  simp [linearTraj, hk]

/-- Bridge from `linearTraj` to `Matrix.controlTrajectory`. -/
theorem ofLp_linearTraj_eq_controlTrajectory {N : ℕ} (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (x₀ : EuclideanSpace ℝ n) (u : Fin N → EuclideanSpace ℝ m) (k : ℕ) :
    (linearTraj A B x₀ u k).ofLp = Matrix.controlTrajectory A B x₀.ofLp
      (fun j ↦ if h : j < N then (u ⟨j, h⟩).ofLp else 0) k := by
  induction k with | zero => simp | succ k ih =>
    rw [Matrix.controlTrajectory_succ, ← ih]; by_cases hk : k < N <;> simp [linearTraj, hk]

/-- Joint additivity of `linearTraj` in `(x₀, u)`. -/
theorem linearTraj_add {N : ℕ} (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (x₁ x₂ : EuclideanSpace ℝ n) (u₁ u₂ : Fin N → EuclideanSpace ℝ m) (k : ℕ) :
    linearTraj A B (x₁ + x₂) (u₁ + u₂) k = linearTraj A B x₁ u₁ k + linearTraj A B x₂ u₂ k := by
  induction k with | zero => rfl | succ k ih =>
    by_cases hk : k < N
    · simp only [linearTraj, hk, ↓reduceDIte, ih, map_add, Pi.add_apply]; abel
    · simp only [linearTraj, hk, ↓reduceDIte, ih, map_add]

/-- Joint scalar homogeneity of `linearTraj` in `(x₀, u)`. -/
theorem linearTraj_smul {N : ℕ} (A : Matrix n n ℝ) (B : Matrix n m ℝ) (c : ℝ)
    (x₀ : EuclideanSpace ℝ n) (u : Fin N → EuclideanSpace ℝ m) (k : ℕ) :
    linearTraj A B (c • x₀) (c • u) k = c • linearTraj A B x₀ u k := by
  induction k with | zero => rfl | succ k ih =>
    by_cases hk : k < N
    · simp only [linearTraj, hk, ↓reduceDIte, ih, map_smul, Pi.smul_apply, smul_add]
    · simp only [linearTraj, hk, ↓reduceDIte, ih, map_smul]

@[simp, grind =] lemma linearTraj_zero_state_zero_control {N : ℕ} (A : Matrix n n ℝ)
    (B : Matrix n m ℝ) (k : ℕ) :
    linearTraj A B (0 : EuclideanSpace ℝ n) (0 : Fin N → EuclideanSpace ℝ m) k = 0 := by
  simpa using linearTraj_smul A B (0 : ℝ) 0 (0 : Fin N → EuclideanSpace ℝ m) k

/-- One-step shift identity for `linearTraj` on horizon `N + 1`. -/
theorem linearTraj_succ_horizon {N : ℕ} (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (x₀ : EuclideanSpace ℝ n) (u : Fin (N + 1) → EuclideanSpace ℝ m) (k : ℕ) :
    linearTraj A B x₀ u (k + 1) =
      linearTraj A B (matCLM A x₀ + matCLM B (u 0)) (fun i : Fin N ↦ u i.succ) k := by
  induction k with | zero => simp [linearTraj] | succ k ih =>
    by_cases hk : k < N
    · rw [linearTraj_succ_of_lt A B x₀ u (Nat.succ_lt_succ hk), ih,
        linearTraj_succ_of_lt _ _ _ _ hk]; rfl
    · have hk1 : ¬ k + 1 < N + 1 := fun h ↦ hk (Nat.lt_of_succ_lt_succ h)
      simp only [linearTraj, hk, ↓reduceDIte, hk1] at ih ⊢; exact congrArg (matCLM A) ih

section MPCCostAPI
variable (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ) (R : Matrix m m ℝ)
  (Pf : Matrix n n ℝ)

/-- Finite-horizon MPC cost functional
$V_N(x, u) = \sum_{k=0}^{N-1} \ell(x_k, u_k) + x_N^\top P_f x_N$. -/
noncomputable def mpcCost (N : ℕ) (x : EuclideanSpace ℝ n) (u : Fin N → EuclideanSpace ℝ m) : ℝ :=
  (∑ k : Fin N, stageCost Q R (linearTraj A B x u k.1) (u k)) +
    (linearTraj A B x u N).ofLp ⬝ᵥ (Pf *ᵥ (linearTraj A B x u N).ofLp)
theorem mpcCost_def (N : ℕ) (x : EuclideanSpace ℝ n) (u : Fin N → EuclideanSpace ℝ m) :
    mpcCost A B Q R Pf N x u = (∑ k : Fin N, stageCost Q R (linearTraj A B x u k.1) (u k)) +
      (linearTraj A B x u N).ofLp ⬝ᵥ (Pf *ᵥ (linearTraj A B x u N).ofLp) := rfl
/-- Exact bridge from `mpcCost` to `Matrix.lqrFiniteCost`. -/
theorem mpcCost_eq_lqrFiniteCost (N : ℕ) (x : EuclideanSpace ℝ n) (u : Fin N → EuclideanSpace ℝ m) :
    mpcCost A B Q R Pf N x u = Matrix.lqrFiniteCost A B Q R Pf N x.ofLp
      (fun j ↦ if h : j < N then (u ⟨j, h⟩).ofLp else 0) := by
  rw [mpcCost_def, Matrix.lqrFiniteCost_def, ofLp_linearTraj_eq_controlTrajectory]
  congr 1; rw [← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun k _ ↦ by simp [stageCost, ofLp_linearTraj_eq_controlTrajectory]
@[simp, grind =] lemma mpcCost_zero_state_zero_control (N : ℕ) :
    mpcCost A B Q R Pf N 0 0 = 0 := by simp [mpcCost]
/-- Dynamic-programming one-step decomposition of `mpcCost` at horizon `N + 1`. -/
theorem mpcCost_succ_horizon (N : ℕ) (x : EuclideanSpace ℝ n)
    (u : Fin (N + 1) → EuclideanSpace ℝ m) : mpcCost A B Q R Pf (N + 1) x u =
      stageCost Q R x (u 0) +
        mpcCost A B Q R Pf N (matCLM A x + matCLM B (u 0)) (fun i : Fin N ↦ u i.succ) := by
  rw [mpcCost_def, Fin.sum_univ_succ, mpcCost_def]
  simp only [Fin.val_zero, linearTraj_zero, Fin.val_succ, linearTraj_succ_horizon, add_assoc]

end MPCCostAPI

lemma mpcCost_nonneg {A : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {Pf : Matrix n n ℝ} (hQ : Q.PosSemidef) (hR : R.PosSemidef) (hPf : Pf.PosSemidef) (N : ℕ)
    (x : EuclideanSpace ℝ n) (u : Fin N → EuclideanSpace ℝ m) : 0 ≤ mpcCost A B Q R Pf N x u :=
  add_nonneg (Finset.sum_nonneg fun k _ ↦ stageCost_nonneg hQ hR _ (u k)) (quad_nonneg hPf _)

end LinearMPCSetup

/-! ### Part 3: MPC feasible domain, LQR positive invariance, and CLF decrease -/

section FeasibleDomainAndPosInvariance
variable {n m : Type*} [Fintype n] [Fintype m]

section DomAdmAPI
variable (A : Matrix n n ℝ) (B : Matrix n m ℝ) (X : Set (EuclideanSpace ℝ n))
  (U : Set (EuclideanSpace ℝ m)) (Xf : Set (EuclideanSpace ℝ n))

/-- Backwards-recursive **MPC feasible domain** $\mathcal{X}_0$
(Definition ). -/
def mpcFeasibleDom : ℕ → Set (EuclideanSpace ℝ n)
  | 0 => Xf
  | k + 1 => {x ∈ X | ∃ u ∈ U, matCLM A x + matCLM B u ∈ mpcFeasibleDom k}
theorem mpcFeasibleDom_def : mpcFeasibleDom A B X U Xf =
    Nat.rec Xf (fun _ S ↦ {x ∈ X | ∃ u ∈ U, matCLM A x + matCLM B u ∈ S}) := by
  funext k; induction k with | zero => rfl | succ k ih => simp only [mpcFeasibleDom, ih]
@[simp, grind =] lemma mpcFeasibleDom_zero : mpcFeasibleDom A B X U Xf 0 = Xf := rfl
@[simp, grind =] lemma mpcFeasibleDom_succ (k : ℕ) : mpcFeasibleDom A B X U Xf (k + 1) =
    {x ∈ X | ∃ u ∈ U, matCLM A x + matCLM B u ∈ mpcFeasibleDom A B X U Xf k} := rfl

/-- Admissibility of `u : Fin N → EuclideanSpace ℝ m` from `x` for `(X, U, Xf)`. -/
def IsMPCAdmissible (N : ℕ) (x : EuclideanSpace ℝ n) (u : Fin N → EuclideanSpace ℝ m) : Prop :=
  (∀ k : Fin N, linearTraj A B x u k.1 ∈ X ∧ u k ∈ U) ∧ linearTraj A B x u N ∈ Xf
theorem isMPCAdmissible_def (N : ℕ) (x : EuclideanSpace ℝ n) (u : Fin N → EuclideanSpace ℝ m) :
    IsMPCAdmissible A B X U Xf N x u =
      ((∀ k : Fin N, linearTraj A B x u k.1 ∈ X ∧ u k ∈ U) ∧ linearTraj A B x u N ∈ Xf) := rfl

/-- **Exact equivalence between the recursive feasible domain and existence of an admissible
horizon-$N$ control sequence** (Definition ). -/
theorem mem_mpcFeasibleDom_iff_exists_isMPCAdmissible (N : ℕ) (x : EuclideanSpace ℝ n) :
    x ∈ mpcFeasibleDom A B X U Xf N ↔
      ∃ u : Fin N → EuclideanSpace ℝ m, IsMPCAdmissible A B X U Xf N x u := by
  induction N generalizing x with
  | zero =>
    simp only [mpcFeasibleDom_zero, IsMPCAdmissible, IsEmpty.forall_iff, true_and, linearTraj_zero]
    exact ⟨fun hx ↦ ⟨Fin.elim0, hx⟩, fun ⟨_, hx⟩ ↦ hx⟩
  | succ N ih =>
    rw [mpcFeasibleDom_succ]; refine ⟨fun ⟨hxX, u₀, hu₀, hnext⟩ ↦ ?_, fun ⟨u, hadm⟩ ↦ ?_⟩
    · obtain ⟨uTail, hadmTail⟩ := (ih _).mp hnext
      refine ⟨Fin.cons u₀ uTail, ?_⟩
      simp only [IsMPCAdmissible, Fin.forall_fin_succ, Fin.val_zero, linearTraj_zero,
        Fin.cons_zero, Fin.val_succ, linearTraj_succ_horizon, Fin.cons_succ]
      exact ⟨⟨⟨hxX, hu₀⟩, hadmTail.1⟩, hadmTail.2⟩
    · simp only [IsMPCAdmissible, Fin.forall_fin_succ, Fin.val_zero, linearTraj_zero,
        Fin.val_succ, linearTraj_succ_horizon] at hadm
      exact ⟨hadm.1.1.1, u 0, hadm.1.1.2, (ih _).mpr ⟨fun i ↦ u i.succ, hadm.1.2, hadm.2⟩⟩

end DomAdmAPI

@[simp, grind =] lemma isMPCAdmissible_iff {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {X : Set (EuclideanSpace ℝ n)} {U : Set (EuclideanSpace ℝ m)} {Xf : Set (EuclideanSpace ℝ n)}
    {N : ℕ} {x : EuclideanSpace ℝ n} {u : Fin N → EuclideanSpace ℝ m} :
    IsMPCAdmissible A B X U Xf N x u ↔
      (∀ k : Fin N, linearTraj A B x u k.1 ∈ X ∧ u k ∈ U) ∧ linearTraj A B x u N ∈ Xf := Iff.rfl
lemma isMPCAdmissible_succ_iff {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {X : Set (EuclideanSpace ℝ n)} {U : Set (EuclideanSpace ℝ m)} {Xf : Set (EuclideanSpace ℝ n)}
    {N : ℕ} {x : EuclideanSpace ℝ n} {u : Fin (N + 1) → EuclideanSpace ℝ m} :
    IsMPCAdmissible A B X U Xf (N + 1) x u ↔ x ∈ X ∧ u 0 ∈ U ∧
      IsMPCAdmissible A B X U Xf N (matCLM A x + matCLM B (u 0)) (fun i : Fin N ↦ u i.succ) := by
  simp only [isMPCAdmissible_iff, Fin.forall_fin_succ, Fin.val_zero, linearTraj_zero,
    Fin.val_succ, linearTraj_succ_horizon]; tauto
lemma zero_mem_mpcFeasibleDom {A : Matrix n n ℝ} {B : Matrix n m ℝ} {X : Set (EuclideanSpace ℝ n)}
    {U : Set (EuclideanSpace ℝ m)} {Xf : Set (EuclideanSpace ℝ n)}
    (hX : 0 ∈ X) (hU : 0 ∈ U) (hXf : 0 ∈ Xf) (N : ℕ) :
    (0 : EuclideanSpace ℝ n) ∈ mpcFeasibleDom A B X U Xf N :=
  (mem_mpcFeasibleDom_iff_exists_isMPCAdmissible A B X U Xf N 0).mpr
    ⟨0, fun _ ↦ ⟨by simp [hX], hU⟩, by simp [hXf]⟩
lemma convex_mpcFeasibleDom {A : Matrix n n ℝ} {B : Matrix n m ℝ} {X : Set (EuclideanSpace ℝ n)}
    {U : Set (EuclideanSpace ℝ m)} {Xf : Set (EuclideanSpace ℝ n)}
    (hX : Convex ℝ X) (hU : Convex ℝ U) (hXf : Convex ℝ Xf) (N : ℕ) :
    Convex ℝ (mpcFeasibleDom A B X U Xf N) := by
  intro x₁ hx₁ x₂ hx₂ a b ha hb hab
  rw [mem_mpcFeasibleDom_iff_exists_isMPCAdmissible] at hx₁ hx₂ ⊢
  obtain ⟨u₁, h₁, hN₁⟩ := hx₁; obtain ⟨u₂, h₂, hN₂⟩ := hx₂
  refine ⟨a • u₁ + b • u₂, fun k ↦ ?_, ?_⟩ <;> rw [linearTraj_add, linearTraj_smul, linearTraj_smul]
  · exact ⟨hX (h₁ k).1 (h₂ k).1 ha hb hab, hU (h₁ k).2 (h₂ k).2 ha hb hab⟩
  · exact hXf hN₁ hN₂ ha hb hab

section InvAPI
variable (A : Matrix n n ℝ) (B : Matrix n m ℝ) (K : Matrix m n ℝ)
  (X : Set (EuclideanSpace ℝ n)) (U : Set (EuclideanSpace ℝ m))

/-- **Positive invariance with respect to $u = K x$** (Definition ). -/
def IsLQRPosInvariant (O : Set (EuclideanSpace ℝ n)) : Prop :=
  O ⊆ X ∧ ∀ x ∈ O, matCLM (A + B * K) x ∈ O ∧ matCLM K x ∈ U
theorem isLQRPosInvariant_def (O : Set (EuclideanSpace ℝ n)) : IsLQRPosInvariant A B K X U O =
    (O ⊆ X ∧ ∀ x ∈ O, matCLM (A + B * K) x ∈ O ∧ matCLM K x ∈ U) := rfl
/-- Bridge from `IsLQRPosInvariant` to `Dynamics.IsPositiveInvariantSet`. -/
theorem isLQRPosInvariant_iff_isPositiveInvariantSet (O : Set (EuclideanSpace ℝ n)) :
    IsLQRPosInvariant A B K X U O ↔
      Dynamics.IsPositiveInvariantSet (matCLM (A + B * K)) (X ∩ {x | matCLM K x ∈ U}) O := by
  rw [IsLQRPosInvariant, Dynamics.isPositiveInvariantSet_iff]
  exact ⟨fun ⟨hOX, hstep⟩ ↦ ⟨fun x hx ↦ ⟨hOX hx, (hstep x hx).2⟩, fun x hx ↦ (hstep x hx).1⟩,
    fun ⟨hsub, hstep⟩ ↦ ⟨fun x hx ↦ (hsub hx).1, fun x hx ↦ ⟨hstep x hx, (hsub hx).2⟩⟩⟩
/-- **Maximal positively invariant set** $\mathcal{O}_\infty^{\mathrm{lqr}}(X, U)$
(Definition ). -/
def maxLQRPosInvariant [DecidableEq n] : Set (EuclideanSpace ℝ n) :=
  {x | ∀ t : ℕ, matCLM ((A + B * K) ^ t) x ∈ X ∧ matCLM K (matCLM ((A + B * K) ^ t) x) ∈ U}
theorem maxLQRPosInvariant_def [DecidableEq n] : maxLQRPosInvariant A B K X U =
    {x | ∀ t : ℕ, matCLM ((A + B * K) ^ t) x ∈ X ∧ matCLM K (matCLM ((A + B * K) ^ t) x) ∈ U} :=
  rfl
/-- `maxLQRPosInvariant` is the greatest positively invariant set (`IsGreatest`). -/
theorem isGreatest_maxLQRPosInvariant [DecidableEq n] :
    IsGreatest {O : Set (EuclideanSpace ℝ n) | IsLQRPosInvariant A B K X U O}
      (maxLQRPosInvariant A B K X U) := by
  refine ⟨⟨fun x hx ↦ by simpa using (hx 0).1, fun x hx ↦ ⟨fun t ↦ ?_, by simpa using (hx 0).2⟩⟩,
    fun O hO x hxO t ↦ ?_⟩
  · have hxt := hx (t + 1); rwa [pow_succ, matCLM_mul_apply] at hxt
  · have horbit : matCLM ((A + B * K) ^ t) x ∈ O := by
      induction t with | zero => simpa using hxO | succ t ih =>
        rw [pow_succ', matCLM_mul_apply]; exact (hO.2 _ ih).1
    exact ⟨hO.1 horbit, (hO.2 _ horbit).2⟩
lemma maxLQRPosInvariant_subset_mpcFeasibleDom [DecidableEq n] (N : ℕ) :
    maxLQRPosInvariant A B K X U ⊆ mpcFeasibleDom A B X U (maxLQRPosInvariant A B K X U) N := by
  have hinv := (isGreatest_maxLQRPosInvariant A B K X U).1
  induction N with | zero => exact Subset.rfl | succ N ih =>
    intro x hx; refine ⟨hinv.1 hx, matCLM K x, (hinv.2 x hx).2, ?_⟩
    rw [show matCLM A x + matCLM B (matCLM K x) = matCLM (A + B * K) x by
      rw [matCLM_add, add_apply, matCLM_mul_apply]]; exact ih (hinv.2 x hx).1

end InvAPI

@[simp, grind =] lemma isLQRPosInvariant_iff {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {K : Matrix m n ℝ} {X : Set (EuclideanSpace ℝ n)} {U : Set (EuclideanSpace ℝ m)}
    {O : Set (EuclideanSpace ℝ n)} : IsLQRPosInvariant A B K X U O ↔
      O ⊆ X ∧ ∀ x ∈ O, matCLM (A + B * K) x ∈ O ∧ matCLM K x ∈ U := Iff.rfl
@[simp, grind =] lemma mem_maxLQRPosInvariant [DecidableEq n] {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {K : Matrix m n ℝ} {X : Set (EuclideanSpace ℝ n)} {U : Set (EuclideanSpace ℝ m)}
    {x : EuclideanSpace ℝ n} : x ∈ maxLQRPosInvariant A B K X U ↔
      ∀ t : ℕ, matCLM ((A + B * K) ^ t) x ∈ X ∧ matCLM K (matCLM ((A + B * K) ^ t) x) ∈ U :=
  Iff.rfl
/-- `maxLQRPosInvariant` is closed whenever `X` and `U` are closed. -/
theorem isClosed_maxLQRPosInvariant [DecidableEq n] {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {K : Matrix m n ℝ} {X : Set (EuclideanSpace ℝ n)} {U : Set (EuclideanSpace ℝ m)}
    (hX : IsClosed X) (hU : IsClosed U) : IsClosed (maxLQRPosInvariant A B K X U) := by
  rw [show maxLQRPosInvariant A B K X U = ⋂ t : ℕ, (matCLM ((A + B * K) ^ t) ⁻¹' X) ∩
      ((fun x ↦ matCLM K (matCLM ((A + B * K) ^ t) x)) ⁻¹' U) by ext x; simp]
  exact isClosed_iInter fun t ↦
    (hX.preimage (matCLM _).continuous).inter (hU.preimage (by fun_prop))
/-- `maxLQRPosInvariant` is convex whenever `X` and `U` are convex. -/
theorem convex_maxLQRPosInvariant [DecidableEq n] {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {K : Matrix m n ℝ} {X : Set (EuclideanSpace ℝ n)} {U : Set (EuclideanSpace ℝ m)}
    (hX : Convex ℝ X) (hU : Convex ℝ U) : Convex ℝ (maxLQRPosInvariant A B K X U) := by
  intro x₁ hx₁ x₂ hx₂ a b ha hb hab t; simp only [map_add, map_smul]
  exact ⟨hX (hx₁ t).1 (hx₂ t).1 ha hb hab, hU (hx₁ t).2 (hx₂ t).2 ha hb hab⟩
/-- If `0 ∈ X` and `0 ∈ U`, then `0 ∈ maxLQRPosInvariant A B K X U`. -/
theorem zero_mem_maxLQRPosInvariant [DecidableEq n] {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {K : Matrix m n ℝ} {X : Set (EuclideanSpace ℝ n)} {U : Set (EuclideanSpace ℝ m)}
    (hX : 0 ∈ X) (hU : 0 ∈ U) : (0 : EuclideanSpace ℝ n) ∈ maxLQRPosInvariant A B K X U :=
  fun _ ↦ by simp [hX, hU]

/-- When `0 ∈ interior X`, `0 ∈ interior U`, and `A + B * K` is Schur stable,
`0 ∈ interior (maxLQRPosInvariant A B K X U)`. -/
theorem zero_mem_interior_maxLQRPosInvariant [DecidableEq n] {A : Matrix n n ℝ}
    {B : Matrix n m ℝ} {K : Matrix m n ℝ} {X : Set (EuclideanSpace ℝ n)}
    {U : Set (EuclideanSpace ℝ m)} (hX : (0 : EuclideanSpace ℝ n) ∈ interior X)
    (hU : (0 : EuclideanSpace ℝ m) ∈ interior U) (hstab : (A + B * K).IsSchurStable) :
    (0 : EuclideanSpace ℝ n) ∈ interior (maxLQRPosInvariant A B K X U) := by
  obtain ⟨rX, hrX, hballX⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hX)
  obtain ⟨rU, hrU, hballU⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hU)
  obtain ⟨M, _, γ, hγ, hpow⟩ := Matrix.isSchurStable_iff_exists_mulVec_norm_bound.mp hstab
  let r := min (rX / (M + 1)) (rU / ((‖matCLM K‖ + 1) * (M + 1)))
  have hr_pos : 0 < r := lt_min (div_pos hrX (by positivity)) (div_pos hrU (by positivity))
  refine mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset
    (Metric.ball_mem_nhds 0 hr_pos) fun x hx t ↦ ?_)
  have hx_norm : ‖x‖ < r := by simpa only [Metric.mem_ball, dist_zero_right] using hx
  have hxt_norm : ‖matCLM ((A + B * K) ^ t) x‖ ≤ (M + 1) * ‖x‖ := by
    have hγ1 : γ ^ t ≤ 1 := pow_le_one₀ hγ.1.le hγ.2.le
    calc ‖matCLM ((A + B * K) ^ t) x‖ ≤ M * γ ^ t * ‖x‖ := hpow t x.ofLp
      _ ≤ M * 1 * ‖x‖ := by gcongr
      _ ≤ (M + 1) * ‖x‖ := by linarith [norm_nonneg x]
  refine ⟨hballX ?_, hballU ?_⟩
  · rw [Metric.mem_ball, dist_zero_right]
    exact hxt_norm.trans_lt ((mul_lt_mul_of_pos_left (hx_norm.trans_le (min_le_left _ _))
      (by positivity)).trans_eq (mul_div_cancel₀ rX (by positivity)))
  · rw [Metric.mem_ball, dist_zero_right]
    calc ‖matCLM K (matCLM ((A + B * K) ^ t) x)‖
        ≤ ‖matCLM K‖ * ‖matCLM ((A + B * K) ^ t) x‖ := (matCLM K).le_opNorm _
      _ ≤ ((‖matCLM K‖ + 1) * (M + 1)) * ‖x‖ := (mul_le_mul (by linarith) hxt_norm
          (norm_nonneg _) (by positivity)).trans_eq (mul_assoc _ _ _).symm
      _ < ((‖matCLM K‖ + 1) * (M + 1)) * (rU / ((‖matCLM K‖ + 1) * (M + 1))) :=
          mul_lt_mul_of_pos_left (hx_norm.trans_le (min_le_right _ _)) (by positivity)
      _ = rU := mul_div_cancel₀ rU (by positivity)

/-- **Control Lyapunov Function (CLF) identity and decrease** (Eq. `\eqref{cond:control_lya}`). -/
theorem lqr_clf_decrease [DecidableEq n] [DecidableEq m] {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {Plqr : Matrix n n ℝ}
    {X : Set (EuclideanSpace ℝ n)} {U : Set (EuclideanSpace ℝ m)}
    (hR : R.PosDef) (hDARE : Matrix.IsStabilizingDARE A B Q R Plqr)
    {x : EuclideanSpace ℝ n} (hx : x ∈ maxLQRPosInvariant A B (klqr A B R Plqr) X U) :
    let u := matCLM (klqr A B R Plqr) x; let xNext := matCLM A x + matCLM B u
    u ∈ U ∧ xNext ∈ maxLQRPosInvariant A B (klqr A B R Plqr) X U ∧
      xNext.ofLp ⬝ᵥ (Plqr *ᵥ xNext.ofLp) - x.ofLp ⬝ᵥ (Plqr *ᵥ x.ofLp) + stageCost Q R x u = 0 := by
  intro u xNext; have hinv := (isGreatest_maxLQRPosInvariant A B (klqr A B R Plqr) X U).1
  refine ⟨(hinv.2 x hx).2, (show xNext = matCLM (A + B * klqr A B R Plqr) x by
    dsimp only [xNext, u]; rw [matCLM_add, add_apply, matCLM_mul_apply]) ▸ (hinv.2 x hx).1, ?_⟩
  obtain ⟨hP_psd, hdare, -⟩ := Matrix.isStabilizingDARE_iff.mp hDARE
  have hcomp := Matrix.lqr_step_completion_of_squares A B Q hR hP_psd x.ofLp u.ofLp
  rw [hdare, show u.ofLp + Matrix.lqrGain A B R Plqr *ᵥ x.ofLp = 0 by
    dsimp only [u]; simp [klqr_def], Matrix.mulVec_zero, dotProduct_zero, add_zero] at hcomp
  rw [show xNext.ofLp = A *ᵥ x.ofLp + B *ᵥ u.ofLp by
    dsimp only [xNext]; rw [WithLp.ofLp_add, ofLp_matCLM, ofLp_matCLM], stageCost_def]; linarith

end FeasibleDomainAndPosInvariance

end Papers.arxiv_2210_09206
