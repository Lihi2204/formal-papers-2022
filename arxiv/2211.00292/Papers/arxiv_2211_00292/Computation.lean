module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huy Tran, Sansen Wei, Claire Donnat, "The
   Generalized Elastic Net for least squares regression with network-aligned signal and
   correlated design", arXiv:2211.00292 (v2), https://arxiv.org/abs/2211.00292, DOI:
   https://doi.org/10.1109/TSIPN.2025.3617171. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_00292.Model

import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Sequences

/-!
# Dual Problem, Primal-Dual Optimality, and Coordinate Descent for the Generalized Elastic Net

This module formalizes the Generalized Lasso dual formulation of the half-scaled Generalized
Elastic Net (GEN) estimator, exact weak and strong duality, primal-dual recovery and uniqueness
when the augmented design has trivial kernel, the symmetric clamping map `clampSymm`, and cyclic
coordinate descent (`dualCDIter`) with its Gauss-Seidel sweep formula, sufficient decrease, finite
stopping-criterion termination, global dual cluster-point optimality, and primal iterate
convergence under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2211_00292.dualProjResponse`, `Papers.arxiv_2211_00292.dualCheckGamma`,
  `Papers.arxiv_2211_00292.dualGramMatrix`, `Papers.arxiv_2211_00292.dualLinearVec`,
  `Papers.arxiv_2211_00292.dualNormObjective`, `Papers.arxiv_2211_00292.dualQuadObjective`,
  `Papers.arxiv_2211_00292.IsDualFeasible`, `Papers.arxiv_2211_00292.IsBoxFeasible`,
  `Papers.arxiv_2211_00292.primalFromDual`, `Papers.arxiv_2211_00292.primalFromDualZero`.
- `Papers.arxiv_2211_00292.halfGenObjective_weak_duality`,
  `Papers.arxiv_2211_00292.exists_dualQuadObjective_minimizer`,
  `Papers.arxiv_2211_00292.strong_duality_and_unique_halfGENMinimizer`.
- `Papers.arxiv_2211_00292.clampSymm`, `Papers.arxiv_2211_00292.dualCoordStep`,
  `Papers.arxiv_2211_00292.dualCoordSweep`, `Papers.arxiv_2211_00292.dualCDIter`,
  `Papers.arxiv_2211_00292.dualQuadObjective_dualCDIter_succ_le`,
  `Papers.arxiv_2211_00292.tendsto_norm_dualCDIter_sub`,
  `Papers.arxiv_2211_00292.exists_dualCDIter_step_le`,
  `Papers.arxiv_2211_00292.isMinOn_dualQuadObjective_of_mapClusterPt`,
  `Papers.arxiv_2211_00292.tendsto_primalFromDualZero_dualCDIter`.

## Source correspondence

- `arXiv:2211.00292v2`, Section 3 `\label{eq:28}`,
  primal-dual relation, `T_λ`, and Algorithm 1 `\label{alg:1}`.

## Formalization Notes

None.
-/

public section
namespace Papers.arxiv_2211_00292
open scoped BigOperators InnerProductSpace Matrix
open Finset Matrix

/-! ### 1. Dual Matrices, Vectors, Objectives, Feasibility & Primal Recovery -/

private lemma toEuclideanLin_mul {l m p : ℕ} (A : Matrix (Fin l) (Fin m) ℝ) (B : Matrix (Fin m) (Fin
    p) ℝ) (v : EuclideanSpace ℝ (Fin p)) : (A * B).toEuclideanLin v = A.toEuclideanLin
    (B.toEuclideanLin v) := by ext i; simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
private lemma mul_pinv_mul_pinv_transpose {q p : ℕ} (A : Matrix (Fin q) (Fin p) ℝ) : A * A.pinv *
    (A.pinv)ᵀ = (A.pinv)ᵀ := by
  have hs : (A * A.pinv)ᵀ = A * A.pinv := (Matrix.isHermitian_mul_pinv A).eq
  have htr : ((A * A.pinv) * (A.pinv)ᵀ)ᵀ = A.pinv := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, hs, ← Matrix.mul_assoc,
      Matrix.pinv_mul_self_mul_pinv]
  simpa using congrArg Matrix.transpose htr
private lemma pinv_mul_self_of_ker_eq_bot {q p : ℕ} {A : Matrix (Fin q) (Fin p) ℝ} (hker :
    LinearMap.ker A.toEuclideanLin = ⊥) : A.pinv * A = 1 := by
  have hrange : LinearMap.range (kerProj A).toEuclideanLin = ⊥ := by
    rw [range_toEuclideanLin_kerProj, hker]
  have hzero : kerProj A = 0 := by
    ext i j; have hv : (kerProj A).toEuclideanLin (EuclideanSpace.single j 1) = 0 :=
      Submodule.mem_bot ℝ |>.mp (hrange ▸ LinearMap.mem_range_self _ _)
    simpa [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct] using congrArg (· i) hv
  have h1 := one_sub_kerProj A; rwa [hzero, sub_zero, eq_comm] at h1
private lemma symm_quad_sub_eq {m : ℕ} {Q : Matrix (Fin m) (Fin m) ℝ} (hQs : Q.IsSymm) (b u v :
    EuclideanSpace ℝ (Fin m)) : ((1 / 2 : ℝ) * ⟪v, Q.toEuclideanLin v⟫_ℝ - ⟪b, v⟫_ℝ) - ((1 / 2 : ℝ)
    * ⟪u, Q.toEuclideanLin u⟫_ℝ - ⟪b, u⟫_ℝ) = ⟪Q.toEuclideanLin u - b, v - u⟫_ℝ + (1 / 2 : ℝ) * ⟪v -
    u, Q.toEuclideanLin (v - u)⟫_ℝ := by
  let d := v - u
  have hs1 : ⟪u, Q.toEuclideanLin d⟫_ℝ = ⟪Q.toEuclideanLin u, d⟫_ℝ := by
    rw [real_inner_comm, inner_toEuclideanLin_left, hQs.eq, real_inner_comm]
  have hs2 : ⟪d, Q.toEuclideanLin u⟫_ℝ = ⟪Q.toEuclideanLin u, d⟫_ℝ := real_inner_comm _ _
  conv_lhs => rw [(add_sub_cancel u v).symm]
  change ((1 / 2 : ℝ) * ⟪u + d, Q.toEuclideanLin (u + d)⟫_ℝ - ⟪b, u + d⟫_ℝ) - ((1 / 2 : ℝ) * ⟪u,
    Q.toEuclideanLin u⟫_ℝ - ⟪b, u⟫_ℝ) = ⟪Q.toEuclideanLin u - b, d⟫_ℝ + (1 / 2 : ℝ) * ⟪d,
    Q.toEuclideanLin d⟫_ℝ
  simp only [map_add, inner_add_left, inner_add_right, inner_sub_left, hs1, hs2]; ring
section DualDefs
variable {n m p : ℕ} (Y : EuclideanSpace ℝ (Fin n)) (X : Matrix (Fin n) (Fin p) ℝ) (Γ : Matrix (Fin
  m) (Fin p) ℝ)
/-- Projected augmented response `Y̌ = X̃ X̃† Ỹ ∈ ℝ^{n + m}` for the half-scaled GEN dual. -/
noncomputable def dualProjResponse (lam2 : ℝ) : EuclideanSpace ℝ (Fin (n + m)) := (halfAugDesign X Γ
  lam2 * (halfAugDesign X Γ lam2).pinv).toEuclideanLin (augResponse (m := m) Y)
theorem dualProjResponse_def (lam2 : ℝ) : dualProjResponse Y X Γ lam2 = (halfAugDesign X Γ lam2 *
    (halfAugDesign X Γ lam2).pinv).toEuclideanLin (augResponse (m := m) Y) := by rfl
/-- Transformed penalty matrix `Γ̌ = Γ X̃† ∈ ℝ^{m × (n + m)}` for the half-scaled GEN dual. -/
noncomputable def dualCheckGamma (lam2 : ℝ) : Matrix (Fin m) (Fin (n + m)) ℝ := Γ * (halfAugDesign X
  Γ lam2).pinv
theorem dualCheckGamma_def (lam2 : ℝ) : dualCheckGamma X Γ lam2 = Γ * (halfAugDesign X Γ lam2).pinv
    := by rfl
/-- Dual Gram matrix `Q = Γ̌ Γ̌ᵀ = (Γ X̃†)(Γ X̃†)ᵀ ∈ ℝ^{m × m}`. -/
noncomputable def dualGramMatrix (lam2 : ℝ) : Matrix (Fin m) (Fin m) ℝ := dualCheckGamma X Γ lam2 *
  (dualCheckGamma X Γ lam2)ᵀ
theorem dualGramMatrix_def (lam2 : ℝ) : dualGramMatrix X Γ lam2 = dualCheckGamma X Γ lam2 *
    (dualCheckGamma X Γ lam2)ᵀ := by rfl
theorem posSemidef_dualGramMatrix (lam2 : ℝ) : (dualGramMatrix X Γ lam2).PosSemidef := by
  rw [dualGramMatrix_def]; exact Matrix.posSemidef_self_mul_conjTranspose (dualCheckGamma X Γ lam2)
theorem isHermitian_dualGramMatrix (lam2 : ℝ) : (dualGramMatrix X Γ lam2).IsHermitian :=
  (posSemidef_dualGramMatrix X Γ lam2).isHermitian
@[simp] theorem isSymm_dualGramMatrix (lam2 : ℝ) : (dualGramMatrix X Γ lam2).IsSymm :=
  (isHermitian_dualGramMatrix X Γ lam2).eq
theorem dualGramMatrix_diag_nonneg (lam2 : ℝ) (i : Fin m) : 0 ≤ dualGramMatrix X Γ lam2 i i := by
  rw [dualGramMatrix_def, Matrix.mul_apply]
  exact Finset.sum_nonneg fun k _ ↦ by rw [Matrix.transpose_apply]; exact mul_self_nonneg _
/-- Dual linear term `b = Γ̌ Y̌ ∈ ℝ^m`. -/
noncomputable def dualLinearVec (lam2 : ℝ) : EuclideanSpace ℝ (Fin m) := (dualCheckGamma X Γ
  lam2).toEuclideanLin (dualProjResponse Y X Γ lam2)
theorem dualLinearVec_def (lam2 : ℝ) : dualLinearVec Y X Γ lam2 = (dualCheckGamma X Γ
    lam2).toEuclideanLin (dualProjResponse Y X Γ lam2) := by rfl
theorem dualLinearVec_eq_checkGamma_augResponse (lam2 : ℝ) : dualLinearVec Y X Γ lam2 =
    (dualCheckGamma X Γ lam2).toEuclideanLin (augResponse (m := m) Y) := by
  rw [dualLinearVec_def, dualProjResponse_def, dualCheckGamma_def, ← toEuclideanLin_mul,
    Matrix.mul_assoc Γ, ← Matrix.mul_assoc (halfAugDesign X Γ lam2).pinv,
    Matrix.pinv_mul_self_mul_pinv]
/-- Least-squares dual objective `(1 / 2) ‖Y̌ - Γ̌ᵀ u‖₂²` on `ℝ^m`. -/
noncomputable def dualNormObjective (lam2 : ℝ) (u : EuclideanSpace ℝ (Fin m)) : ℝ := (1 / 2 : ℝ) *
  ‖dualProjResponse Y X Γ lam2 - (dualCheckGamma X Γ lam2)ᵀ.toEuclideanLin u‖ ^ 2
theorem dualNormObjective_def (lam2 : ℝ) (u : EuclideanSpace ℝ (Fin m)) : dualNormObjective Y X Γ
    lam2 u = (1 / 2 : ℝ) * ‖dualProjResponse Y X Γ lam2 - (dualCheckGamma X Γ lam2)ᵀ.toEuclideanLin
    u‖ ^ 2 := by rfl
/-- Reduced quadratic dual objective `(1 / 2) ⟪u, Q u⟫ - ⟪b, u⟫` on `ℝ^m`. -/
noncomputable def dualQuadObjective (lam2 : ℝ) (u : EuclideanSpace ℝ (Fin m)) : ℝ := (1 / 2 : ℝ) *
  ⟪u, (dualGramMatrix X Γ lam2).toEuclideanLin u⟫_ℝ - ⟪dualLinearVec Y X Γ lam2, u⟫_ℝ
theorem dualQuadObjective_def (lam2 : ℝ) (u : EuclideanSpace ℝ (Fin m)) : dualQuadObjective Y X Γ
    lam2 u = (1 / 2 : ℝ) * ⟪u, (dualGramMatrix X Γ lam2).toEuclideanLin u⟫_ℝ - ⟪dualLinearVec Y X Γ
    lam2, u⟫_ℝ := by rfl
theorem dualQuadObjective_sub_eq (lam2 : ℝ) (u v : EuclideanSpace ℝ (Fin m)) : dualQuadObjective Y X
    Γ lam2 v - dualQuadObjective Y X Γ lam2 u = ⟪(dualGramMatrix X Γ lam2).toEuclideanLin u -
    dualLinearVec Y X Γ lam2, v - u⟫_ℝ + (1 / 2 : ℝ) * ⟪v - u, (dualGramMatrix X Γ
    lam2).toEuclideanLin (v - u)⟫_ℝ := by
  rw [dualQuadObjective_def, dualQuadObjective_def]
  exact symm_quad_sub_eq (isSymm_dualGramMatrix X Γ lam2) (dualLinearVec Y X Γ lam2) u v
/-- Exact constant-shift relation `dualNormObjective u = dualQuadObjective u + (1 / 2) ‖Y̌‖₂²`. -/
theorem dualNormObjective_eq_add_const (lam2 : ℝ) (u : EuclideanSpace ℝ (Fin m)) : dualNormObjective
    Y X Γ lam2 u = dualQuadObjective Y X Γ lam2 u + (1 / 2 : ℝ) * ‖dualProjResponse Y X Γ lam2‖ ^ 2
    := by
  rw [dualNormObjective_def, dualQuadObjective_def, norm_sub_sq_real]
  have hQ : ‖(dualCheckGamma X Γ lam2)ᵀ.toEuclideanLin u‖ ^ 2 = ⟪u, (dualGramMatrix X Γ
    lam2).toEuclideanLin u⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq, inner_toEuclideanLin_left, Matrix.transpose_transpose, ←
      toEuclideanLin_mul, ← dualGramMatrix_def]
  have hb : ⟪dualProjResponse Y X Γ lam2, (dualCheckGamma X Γ lam2)ᵀ.toEuclideanLin u⟫_ℝ =
    ⟪dualLinearVec Y X Γ lam2, u⟫_ℝ := by
    rw [real_inner_comm, inner_toEuclideanLin_left, Matrix.transpose_transpose, ← dualLinearVec_def,
      real_inner_comm]
  rw [hQ, hb]; ring
theorem isMinOn_dualNormObjective_iff_dualQuadObjective (lam2 : ℝ) (S : Set (EuclideanSpace ℝ (Fin
    m))) (uHat : EuclideanSpace ℝ (Fin m)) : IsMinOn (dualNormObjective Y X Γ lam2) S uHat ↔ IsMinOn
    (dualQuadObjective Y X Γ lam2) S uHat := by
  simp only [IsMinOn, IsMinFilter, Filter.eventually_principal, dualNormObjective_eq_add_const,
    add_le_add_iff_right]
/-- Full Generalized Lasso dual feasibility predicate `‖u‖_∞ ≤ λ₁ ∧ Γᵀ u ∈ range X̃ᵀ`. -/
def IsDualFeasible (lam1 lam2 : ℝ) (u : EuclideanSpace ℝ (Fin m)) : Prop := linftyNorm u ≤ lam1 ∧
  Γᵀ.toEuclideanLin u ∈ LinearMap.range (halfAugDesign X Γ lam2)ᵀ.toEuclideanLin
end DualDefs
@[simp] theorem isDualFeasible_iff {n m p : ℕ} {X : Matrix (Fin n) (Fin p) ℝ} {Γ : Matrix (Fin m)
    (Fin p) ℝ} {lam1 lam2 : ℝ} {u : EuclideanSpace ℝ (Fin m)} : IsDualFeasible X Γ lam1 lam2 u ↔
    linftyNorm u ≤ lam1 ∧ Γᵀ.toEuclideanLin u ∈ LinearMap.range (halfAugDesign X Γ
    lam2)ᵀ.toEuclideanLin := by rfl
/-- Box dual feasibility predicate `‖u‖_∞ ≤ λ₁`. -/
def IsBoxFeasible {m : ℕ} (lam1 : ℝ) (u : EuclideanSpace ℝ (Fin m)) : Prop := linftyNorm u ≤ lam1
@[simp] theorem isBoxFeasible_iff {m : ℕ} {lam1 : ℝ} {u : EuclideanSpace ℝ (Fin m)} : IsBoxFeasible
    lam1 u ↔ linftyNorm u ≤ lam1 := by rfl
theorem ker_halfAugDesign_eq_bot_of_ker_eq_bot {n m p : ℕ} {X : Matrix (Fin n) (Fin p) ℝ} (Γ :
    Matrix (Fin m) (Fin p) ℝ) (lam2 : ℝ) (hX : LinearMap.ker X.toEuclideanLin = ⊥) : LinearMap.ker
    (halfAugDesign X Γ lam2).toEuclideanLin = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro β hβ
  have hXβ : X.toEuclideanLin β = 0 := by ext i; simpa using congrArg (· (Fin.castAdd m i)) hβ
  exact Submodule.mem_bot ℝ |>.mp (hX ▸ hXβ)
theorem ker_halfAugDesign_eq_bot_of_pos_lam2 {n m p : ℕ} {X : Matrix (Fin n) (Fin p) ℝ} {Γ : Matrix
    (Fin m) (Fin p) ℝ} {lam2 : ℝ} (hlam2 : 0 < lam2) (hker : LinearMap.ker X.toEuclideanLin ⊓
    LinearMap.ker Γ.toEuclideanLin = ⊥) : LinearMap.ker (halfAugDesign X Γ lam2).toEuclideanLin = ⊥
    := by
  rw [Submodule.eq_bot_iff]; intro β hβ
  have hXβ : X.toEuclideanLin β = 0 := by ext i; simpa using congrArg (· (Fin.castAdd m i)) hβ
  have hsqrt : Real.sqrt (2 * lam2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (mul_pos two_pos hlam2))
  have hΓβ : Γ.toEuclideanLin β = 0 := by
    ext j; have hj := congrArg (· (Fin.natAdd n j)) hβ
    simp only [halfAugDesign_toEuclideanLin_natAdd, PiLp.zero_apply, mul_eq_zero] at hj
    exact hj.resolve_left hsqrt
  exact Submodule.mem_bot ℝ |>.mp (hker ▸ ⟨hXβ, hΓβ⟩)
theorem isDualFeasible_iff_isBoxFeasible_of_ker_eq_bot {n m p : ℕ} {X : Matrix (Fin n) (Fin p) ℝ} {Γ
    : Matrix (Fin m) (Fin p) ℝ} (lam1 : ℝ) {lam2 : ℝ} (hker : LinearMap.ker (halfAugDesign X Γ
    lam2).toEuclideanLin = ⊥) (u : EuclideanSpace ℝ (Fin m)) : IsDualFeasible X Γ lam1 lam2 u ↔
    IsBoxFeasible lam1 u := by
  rw [isDualFeasible_iff, isBoxFeasible_iff, and_iff_left_iff_imp]; intro _
  have htr : (halfAugDesign X Γ lam2)ᵀ * ((halfAugDesign X Γ lam2).pinv)ᵀ = 1 := by
    simpa [Matrix.transpose_mul] using congrArg Matrix.transpose (pinv_mul_self_of_ker_eq_bot hker)
  refine ⟨((halfAugDesign X Γ lam2).pinv)ᵀ.toEuclideanLin (Γᵀ.toEuclideanLin u), ?_⟩
  rw [← toEuclideanLin_mul, htr]; ext k; simp

/-! ### 2. Exact Primal-Dual Duality Gap, Weak Duality & Strong Duality -/

theorem isCompact_boxFeasibleSet {m : ℕ} (lam1 : ℝ) : IsCompact {u : EuclideanSpace ℝ (Fin m) |
    linftyNorm u ≤ lam1} := by
  by_cases hlam1 : 0 ≤ lam1
  · refine (isCompact_closedBall 0 (Real.sqrt m * lam1)).of_isClosed_subset (isClosed_le
      continuous_linftyNorm continuous_const) fun u hu ↦ ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
    rw [PiLp.norm_sq_eq_of_L2, mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
    calc ∑ i : Fin m, ‖u i‖ ^ 2 ≤ ∑ _i : Fin m, lam1 ^ 2 := Finset.sum_le_sum fun i _ ↦ by
            rw [Real.norm_eq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) ((abs_apply_le_linftyNorm u i).trans hu) 2
      _ = (m : ℝ) * lam1 ^ 2 := by simp
  · have hemp : {u : EuclideanSpace ℝ (Fin m) | linftyNorm u ≤ lam1} = ∅ :=
      Set.eq_empty_of_forall_notMem fun u hu ↦ hlam1 ((linftyNorm_nonneg u).trans hu)
    rw [hemp]; exact isCompact_empty
private lemma quad_first_order_opt_on_box {m : ℕ} {Q : Matrix (Fin m) (Fin m) ℝ} (hQs : Q.IsSymm) (b
    : EuclideanSpace ℝ (Fin m)) {lam1 : ℝ} {uHat : EuclideanSpace ℝ (Fin m)} (huHat : linftyNorm
    uHat ≤ lam1) (hmin : ∀ v : EuclideanSpace ℝ (Fin m), linftyNorm v ≤ lam1 → (1 / 2 : ℝ) * ⟪uHat,
    Q.toEuclideanLin uHat⟫_ℝ - ⟪b, uHat⟫_ℝ ≤ (1 / 2 : ℝ) * ⟪v, Q.toEuclideanLin v⟫_ℝ - ⟪b, v⟫_ℝ) {v
    : EuclideanSpace ℝ (Fin m)} (hv : linftyNorm v ≤ lam1) : 0 ≤ ⟪Q.toEuclideanLin uHat - b, v -
    uHat⟫_ℝ := by
  by_contra hneg; push Not at hneg; let d := v - uHat; let g := ⟪Q.toEuclideanLin uHat - b, d⟫_ℝ
  let q := ⟪d, Q.toEuclideanLin d⟫_ℝ; let t : ℝ := min 1 (-g / (|q| + 1))
  have hden : 0 < |q| + 1 := by positivity
  have ht_pos : 0 < t := lt_min zero_lt_one (div_pos (neg_pos.mpr hneg) hden)
  have ht_le1 : t ≤ 1 := min_le_left _ _
  have ht_lt : t < (-2 * g) / (|q| + 1) := (min_le_right _ _).trans_lt (div_lt_div_of_pos_right (by
    linarith) hden)
  let w := uHat + t • d
  have hw_box : linftyNorm w ≤ lam1 := by
    rw [linftyNorm_le_iff ((linftyNorm_nonneg v).trans hv)]; intro i
    obtain ⟨u1, u2⟩ := abs_le.mp ((abs_apply_le_linftyNorm uHat i).trans huHat)
    obtain ⟨v1, v2⟩ := abs_le.mp ((abs_apply_le_linftyNorm v i).trans hv)
    simp only [w, d, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, abs_le]
    constructor <;> nlinarith
  have hexp := symm_quad_sub_eq hQs b uHat w; have hwd : w - uHat = t • d := by simp [w]
  rw [hwd, map_smul, inner_smul_right, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    at hexp; have hle := hmin w hw_box
  have h2 := mul_lt_mul_of_pos_left ((lt_div_iff₀ hden).mp ht_lt) ht_pos
  have h1 : t * (t * q) ≤ t * (t * (|q| + 1)) := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (by linarith [le_abs_self q]) (le_of_lt ht_pos)) (le_of_lt ht_pos)
  dsimp only [g, q] at h2 h1; nlinarith
section PrimalDual
variable {n m p : ℕ} (Y : EuclideanSpace ℝ (Fin n)) (X : Matrix (Fin n) (Fin p) ℝ) (Γ : Matrix (Fin
  m) (Fin p) ℝ)
/-- Primal recovery map `X̃† (Y̌ - Γ̌ᵀ u) + z` parameterized by `u ∈ ℝ^m` and `z ∈ ℝ^p`. -/
noncomputable def primalFromDual (lam2 : ℝ) (u : EuclideanSpace ℝ (Fin m)) (z : EuclideanSpace ℝ
  (Fin p)) : EuclideanSpace ℝ (Fin p) := (halfAugDesign X Γ lam2).pinv.toEuclideanLin
  (dualProjResponse Y X Γ lam2 - (dualCheckGamma X Γ lam2)ᵀ.toEuclideanLin u) + z
theorem primalFromDual_def (lam2 : ℝ) (u : EuclideanSpace ℝ (Fin m)) (z : EuclideanSpace ℝ (Fin p))
    : primalFromDual Y X Γ lam2 u z = (halfAugDesign X Γ lam2).pinv.toEuclideanLin (dualProjResponse
    Y X Γ lam2 - (dualCheckGamma X Γ lam2)ᵀ.toEuclideanLin u) + z := by rfl
/-- Canonical `z = 0` primal recovery map `β̂(u) = X̃† (Y̌ - Γ̌ᵀ u)`. -/
noncomputable def primalFromDualZero (lam2 : ℝ) (u : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ
  (Fin p) := primalFromDual Y X Γ lam2 u 0
theorem primalFromDualZero_def (lam2 : ℝ) (u : EuclideanSpace ℝ (Fin m)) : primalFromDualZero Y X Γ
    lam2 u = (halfAugDesign X Γ lam2).pinv.toEuclideanLin (dualProjResponse Y X Γ lam2 -
    (dualCheckGamma X Γ lam2)ᵀ.toEuclideanLin u) := by
  unfold primalFromDualZero primalFromDual; simp
theorem halfAugDesign_primalFromDual (lam2 : ℝ) (u : EuclideanSpace ℝ (Fin m)) {z : EuclideanSpace ℝ
    (Fin p)} (hz : z ∈ LinearMap.ker (halfAugDesign X Γ lam2).toEuclideanLin) : (halfAugDesign X Γ
    lam2).toEuclideanLin (primalFromDual Y X Γ lam2 u z) = dualProjResponse Y X Γ lam2 -
    (dualCheckGamma X Γ lam2)ᵀ.toEuclideanLin u := by
  let A := halfAugDesign X Γ lam2
  rw [primalFromDual_def, map_add, LinearMap.mem_ker.mp hz, add_zero, map_sub, map_sub, ←
    toEuclideanLin_mul A, ← toEuclideanLin_mul A, ← toEuclideanLin_mul (A * A.pinv)]
  have hY : (A * A.pinv).toEuclideanLin (dualProjResponse Y X Γ lam2) = dualProjResponse Y X Γ lam2
    := by
    rw [dualProjResponse_def, ← toEuclideanLin_mul, ← Matrix.mul_assoc, Matrix.mul_pinv_mul_self]
  have hU : A * A.pinv * (dualCheckGamma X Γ lam2)ᵀ = (dualCheckGamma X Γ lam2)ᵀ := by
    rw [dualCheckGamma_def, Matrix.transpose_mul, ← Matrix.mul_assoc, mul_pinv_mul_pinv_transpose]
  rw [hY, hU]
theorem gamma_primalFromDualZero (lam2 : ℝ) (u : EuclideanSpace ℝ (Fin m)) : Γ.toEuclideanLin
    (primalFromDualZero Y X Γ lam2 u) = dualLinearVec Y X Γ lam2 - (dualGramMatrix X Γ
    lam2).toEuclideanLin u := by
  rw [primalFromDualZero_def, ← toEuclideanLin_mul, ← dualCheckGamma_def, map_sub, ←
    dualLinearVec_def, ← toEuclideanLin_mul, ← dualGramMatrix_def]
/-- Exact primal-dual decomposition identity whenever `Γᵀ u ∈ range X̃ᵀ` and `0 ≤ lam2`. -/
theorem halfGenObjective_duality_gap_eq (lam1 : ℝ) {lam2 : ℝ} (hlam2 : 0 ≤ lam2) (β : EuclideanSpace
    ℝ (Fin p)) {u : EuclideanSpace ℝ (Fin m)} (hrow : Γᵀ.toEuclideanLin u ∈ LinearMap.range
    (halfAugDesign X Γ lam2)ᵀ.toEuclideanLin) : halfGenObjective Y X Γ lam1 lam2 β - ((1 / 2 : ℝ) *
    ‖augResponse (m := m) Y‖ ^ 2 - dualNormObjective Y X Γ lam2 u) = (lam1 * EuclideanSpace.l1Norm
    (Γ.toEuclideanLin β) - ⟪u, Γ.toEuclideanLin β⟫_ℝ) + (1 / 2 : ℝ) * ‖(halfAugDesign X Γ
    lam2).toEuclideanLin β - (dualProjResponse Y X Γ lam2 - (dualCheckGamma X Γ
    lam2)ᵀ.toEuclideanLin u)‖ ^ 2 := by
  let A := halfAugDesign X Γ lam2; let yAug := augResponse (m := m) Y
  let yProj := dualProjResponse Y X Γ lam2; let gVec := (dualCheckGamma X Γ lam2)ᵀ.toEuclideanLin u
  have hPs : (A * A.pinv)ᵀ = A * A.pinv := (Matrix.isHermitian_mul_pinv A).eq
  have horth : ∀ v : EuclideanSpace ℝ (Fin p), ⟪yAug - yProj, A.toEuclideanLin v⟫_ℝ = 0 := fun v ↦
    by
    have hdiff : yAug - yProj = (1 - A * A.pinv).toEuclideanLin yAug := by
      ext i; simp [yAug, yProj, A, dualProjResponse_def]
    rw [hdiff, inner_toEuclideanLin_left, Matrix.transpose_sub, Matrix.transpose_one, hPs, ←
      toEuclideanLin_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_pinv_mul_self, sub_self,
      map_zero, LinearMap.zero_apply, inner_zero_right]
  have hyProj_orth : ⟪yAug - yProj, yProj⟫_ℝ = 0 := by
    simpa [yProj, dualProjResponse_def, toEuclideanLin_mul] using horth (A.pinv.toEuclideanLin yAug)
  have hpyth_y : ‖yAug‖ ^ 2 = ‖yAug - yProj‖ ^ 2 + ‖yProj‖ ^ 2 := by
    conv_lhs => rw [(sub_add_cancel yAug yProj).symm]
    rw [norm_add_sq_real, hyProj_orth]; ring
  have hpyth_β : ‖yAug - A.toEuclideanLin β‖ ^ 2 = ‖yAug - yProj‖ ^ 2 + ‖yProj - A.toEuclideanLin β‖
    ^ 2 := by
    have hsum : yAug - A.toEuclideanLin β = (yAug - yProj) + (yProj - A.toEuclideanLin β) := by abel
    rw [hsum, norm_add_sq_real, inner_sub_right, hyProj_orth, horth β, sub_zero]; ring
  have hinner_u : ⟪A.toEuclideanLin β, gVec⟫_ℝ = ⟪u, Γ.toEuclideanLin β⟫_ℝ := by
    obtain ⟨w, hw⟩ := hrow
    have hs2 : (A.pinv * A)ᵀ = A.pinv * A := (Matrix.isHermitian_pinv_mul A).eq
    have hpinv_row : (A.pinv * A) * Aᵀ = Aᵀ := by
      have htr : (A * (A.pinv * A))ᵀ = Aᵀ := by rw [← Matrix.mul_assoc, Matrix.mul_pinv_mul_self]
      rwa [Matrix.transpose_mul, hs2] at htr
    have hAg : Aᵀ.toEuclideanLin gVec = Γᵀ.toEuclideanLin u := by
      dsimp only [gVec]; rw [dualCheckGamma_def, Matrix.transpose_mul, toEuclideanLin_mul, ←
        toEuclideanLin_mul, ← hw, ← toEuclideanLin_mul, ← Matrix.transpose_mul, hs2, hpinv_row]
    rw [inner_toEuclideanLin_left, hAg, real_inner_comm, inner_toEuclideanLin_left,
      Matrix.transpose_transpose]
  have hexp1 : ‖A.toEuclideanLin β - (yProj - gVec)‖ ^ 2 = ‖(A.toEuclideanLin β - yProj) + gVec‖ ^ 2
    := by rw [sub_sub_eq_add_sub, add_sub_right_comm]
  rw [halfGenObjective_eq_halfAug Y X Γ lam1 hlam2 β, dualNormObjective_def]
  change (1 / 2 : ℝ) * ‖yAug - A.toEuclideanLin β‖ ^ 2 +
      lam1 * EuclideanSpace.l1Norm (Γ.toEuclideanLin β) -
      ((1 / 2 : ℝ) * ‖yAug‖ ^ 2 - (1 / 2 : ℝ) * ‖yProj - gVec‖ ^ 2) =
    (lam1 * EuclideanSpace.l1Norm (Γ.toEuclideanLin β) - ⟪u, Γ.toEuclideanLin β⟫_ℝ) +
      (1 / 2 : ℝ) * ‖A.toEuclideanLin β - (yProj - gVec)‖ ^ 2
  rw [hexp1, norm_add_sq_real, norm_sub_rev (A.toEuclideanLin β) yProj, inner_sub_left, hinner_u,
    norm_sub_sq_real yProj gVec, hpyth_β, hpyth_y]; ring
/-- **Weak duality for the half-scaled GEN estimator.** -/
theorem halfGenObjective_weak_duality {lam1 lam2 : ℝ} (hlam2 : 0 ≤ lam2) (β : EuclideanSpace ℝ (Fin
    p)) {u : EuclideanSpace ℝ (Fin m)} (hu : IsDualFeasible X Γ lam1 lam2 u) : (1 / 2 : ℝ) *
    ‖augResponse (m := m) Y‖ ^ 2 - dualNormObjective Y X Γ lam2 u ≤ halfGenObjective Y X Γ lam1 lam2
    β := by
  obtain ⟨hbox, hrow⟩ := isDualFeasible_iff.mp hu
  have hgap := halfGenObjective_duality_gap_eq Y X Γ lam1 hlam2 β hrow
  have hholder := (inner_le_linftyNorm_mul_l1Norm u (Γ.toEuclideanLin β)).trans
    (mul_le_mul_of_nonneg_right hbox (EuclideanSpace.l1Norm_nonneg _))
  have hsq : 0 ≤ (1 / 2 : ℝ) * ‖(halfAugDesign X Γ lam2).toEuclideanLin β - (dualProjResponse Y X Γ
    lam2 - (dualCheckGamma X Γ lam2)ᵀ.toEuclideanLin u)‖ ^ 2 := by positivity
  linarith
theorem continuous_dualQuadObjective (lam2 : ℝ) : Continuous (dualQuadObjective Y X Γ lam2) := by
  rw [funext (dualQuadObjective_def Y X Γ lam2)]
  have hQ := (dualGramMatrix X Γ lam2).toEuclideanLin.toContinuousLinearMap.continuous
  exact (continuous_const.mul (continuous_id.inner hQ)).sub (continuous_const.inner continuous_id)
/-- Existence of a global dual minimizer of `dualQuadObjective` over `{u | linftyNorm u ≤ lam1}`. -/
theorem exists_dualQuadObjective_minimizer {lam1 : ℝ} (hlam1 : 0 ≤ lam1) (lam2 : ℝ) :
    ∃ uHat : EuclideanSpace ℝ (Fin m), linftyNorm uHat ≤ lam1 ∧ IsMinOn (dualQuadObjective Y X Γ
      lam2) {u | linftyNorm u ≤ lam1} uHat :=
  (isCompact_boxFeasibleSet lam1).exists_isMinOn ⟨0, by simpa using hlam1⟩
    (continuous_dualQuadObjective Y X Γ lam2).continuousOn
/-- **Strong duality, primal recovery, and uniqueness for the half-scaled GEN estimator.** -/
theorem strong_duality_and_unique_halfGENMinimizer {lam1 lam2 : ℝ} (hlam1 : 0 ≤ lam1) (hlam2 : 0 ≤
    lam2) (hker : LinearMap.ker (halfAugDesign X Γ lam2).toEuclideanLin = ⊥) {uHat : EuclideanSpace
    ℝ (Fin m)} (huHat : linftyNorm uHat ≤ lam1) (hmin : IsMinOn (dualQuadObjective Y X Γ lam2) {u |
    linftyNorm u ≤ lam1} uHat) : let βHat := primalFromDualZero Y X Γ lam2 uHat; IsHalfGENMinimizer
    Y X Γ lam1 lam2 βHat ∧ halfGenObjective Y X Γ lam1 lam2 βHat = (1 / 2 : ℝ) * ‖augResponse (m :=
    m) Y‖ ^ 2 - dualNormObjective Y X Γ lam2 uHat ∧ ∀ β' : EuclideanSpace ℝ (Fin p),
    IsHalfGENMinimizer Y X Γ lam1 lam2 β' → β' = βHat := by
  intro βHat
  have hfeas := (isDualFeasible_iff_isBoxFeasible_of_ker_eq_bot lam1 hker uHat).mpr huHat
  have hrow := (isDualFeasible_iff.mp hfeas).2
  let vSign : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 fun i ↦ if 0 ≤ Γ.toEuclideanLin βHat i then
    lam1 else -lam1
  have hvSign_box : linftyNorm vSign ≤ lam1 := by
    rw [linftyNorm_le_iff hlam1]; intro i; dsimp only [vSign]
    split_ifs <;> simp [abs_of_nonneg hlam1]
  have hfo := quad_first_order_opt_on_box (isSymm_dualGramMatrix X Γ lam2) (dualLinearVec Y X Γ
    lam2) huHat (fun v hv ↦ by simpa [dualQuadObjective_def] using hmin hv) hvSign_box
  have hgrad : (dualGramMatrix X Γ lam2).toEuclideanLin uHat - dualLinearVec Y X Γ lam2 =
    -Γ.toEuclideanLin βHat := by rw [gamma_primalFromDualZero]; abel
  rw [hgrad, inner_neg_left, inner_sub_right] at hfo
  have hvSign_inner : ⟪Γ.toEuclideanLin βHat, vSign⟫_ℝ =
      lam1 * EuclideanSpace.l1Norm (Γ.toEuclideanLin βHat) := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, EuclideanSpace.l1Norm_def,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; dsimp only [vSign]; split_ifs with hi
    · rw [abs_of_nonneg hi]
    · push Not at hi; rw [abs_of_neg hi]; ring
  have halign : ⟪uHat, Γ.toEuclideanLin βHat⟫_ℝ =
      lam1 * EuclideanSpace.l1Norm (Γ.toEuclideanLin βHat) := by
    refine le_antisymm ((inner_le_linftyNorm_mul_l1Norm uHat _).trans (mul_le_mul_of_nonneg_right
      huHat (EuclideanSpace.l1Norm_nonneg _))) ?_; rw [real_inner_comm]; linarith
  have hAβHat : (halfAugDesign X Γ lam2).toEuclideanLin βHat = dualProjResponse Y X Γ lam2 -
    (dualCheckGamma X Γ lam2)ᵀ.toEuclideanLin uHat := halfAugDesign_primalFromDual Y X Γ lam2 uHat
    (Submodule.zero_mem _)
  have hgap_zero : halfGenObjective Y X Γ lam1 lam2 βHat = (1 / 2 : ℝ) * ‖augResponse (m := m) Y‖ ^
    2 - dualNormObjective Y X Γ lam2 uHat := by
    have hgap := halfGenObjective_duality_gap_eq Y X Γ lam1 hlam2 βHat hrow
    rw [halign, sub_self, hAβHat, sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, add_zero,
      sub_eq_zero] at hgap; exact hgap
  refine ⟨(isHalfGENMinimizer_def Y X Γ lam1 lam2 βHat).mpr fun β ↦
      hgap_zero ▸ halfGenObjective_weak_duality Y X Γ hlam2 β hfeas, hgap_zero, fun β' hβ' ↦ ?_⟩
  have hle : halfGenObjective Y X Γ lam1 lam2 β' ≤ (1 / 2 : ℝ) * ‖augResponse (m := m) Y‖ ^ 2 -
    dualNormObjective Y X Γ lam2 uHat := by
    rw [← hgap_zero]; exact (isHalfGENMinimizer_def Y X Γ lam1 lam2 β').mp hβ' βHat
  have hgap' := halfGenObjective_duality_gap_eq Y X Γ lam1 hlam2 β' hrow
  have hterm1 : 0 ≤ lam1 * EuclideanSpace.l1Norm (Γ.toEuclideanLin β') -
      ⟪uHat, Γ.toEuclideanLin β'⟫_ℝ := by
    linarith [(inner_le_linftyNorm_mul_l1Norm uHat (Γ.toEuclideanLin β')).trans
      (mul_le_mul_of_nonneg_right huHat (EuclideanSpace.l1Norm_nonneg _))]
  have hnorm0 : ‖(halfAugDesign X Γ lam2).toEuclideanLin β' - (dualProjResponse Y X Γ lam2 -
    (dualCheckGamma X Γ lam2)ᵀ.toEuclideanLin uHat)‖ ^ 2 ≤ 0 := by nlinarith
  have hAeq : (halfAugDesign X Γ lam2).toEuclideanLin β' = (halfAugDesign X Γ lam2).toEuclideanLin
    βHat := by
    rw [sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hnorm0 (sq_nonneg _)))),
      hAβHat]
  have hker_mem : β' - βHat ∈ LinearMap.ker (halfAugDesign X Γ lam2).toEuclideanLin := by
    rw [LinearMap.mem_ker, map_sub, hAeq, sub_self]
  exact sub_eq_zero.mp (Submodule.mem_bot ℝ |>.mp (hker ▸ hker_mem))
end PrimalDual

/-! ### 3. Symmetric Clamping Operator `clampSymm` & Algorithm 1 Coordinate Descent -/

/-- Symmetric projection map `T_λ(x)` onto `[-λ, λ]`. -/
noncomputable def clampSymm (lam x : ℝ) : ℝ := if x > lam then lam else if x ≥ -lam then x else -lam
theorem clampSymm_def (lam x : ℝ) : clampSymm lam x = if x > lam then lam else if x ≥ -lam then x
    else -lam := by rfl
theorem clampSymm_eq_max_min {lam : ℝ} (hlam : 0 ≤ lam) (x : ℝ) : clampSymm lam x = max (-lam) (min
    lam x) := by
  rw [clampSymm_def]; split_ifs with h1 h2
  · rw [min_eq_left (le_of_lt h1), max_eq_right (by linarith)]
  · rw [min_eq_right (not_lt.mp h1), max_eq_right h2]
  · rw [min_eq_right (by linarith), max_eq_left (le_of_lt (not_le.mp h2))]
theorem abs_clampSymm_le {lam : ℝ} (hlam : 0 ≤ lam) (x : ℝ) : |clampSymm lam x| ≤ lam := by
  rw [clampSymm_eq_max_min hlam, abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
@[simp] theorem clampSymm_eq_self_of_abs_le {lam x : ℝ} (hx : |x| ≤ lam) : clampSymm lam x = x := by
  obtain ⟨hlo, hhi⟩ := abs_le.mp hx
  rw [clampSymm_def, ite_eq_right_iff.mpr fun h ↦ False.elim (not_lt_of_ge hhi h),
    ite_eq_left_iff.mpr fun h ↦ False.elim (h hlo)]
theorem abs_clampSymm_sub_clampSymm_le {lam : ℝ} (hlam : 0 ≤ lam) (x y : ℝ) : |clampSymm lam x -
    clampSymm lam y| ≤ |x - y| := by
  simp only [clampSymm_def]
  split_ifs <;> (rw [abs_le]; constructor <;> linarith [le_abs_self (x - y), neg_le_abs (x - y)])
theorem continuous_clampSymm {lam : ℝ} (hlam : 0 ≤ lam) : Continuous (clampSymm lam) := by
  rw [Metric.continuous_iff]; intro x ε hε
  exact ⟨ε, hε, fun y hy ↦ lt_of_le_of_lt (abs_clampSymm_sub_clampSymm_le hlam y x) hy⟩
theorem clampSymm_variational_ineq {lam : ℝ} (x : ℝ) {t₀ : ℝ} (ht₀ : |t₀| ≤ lam) : (x - clampSymm
    lam x) * (t₀ - clampSymm lam x) ≤ 0 := by
  obtain ⟨hlo, hhi⟩ := abs_le.mp ht₀; rw [clampSymm_def]; split_ifs with h1 h2 <;> nlinarith
/-- Strong-convexity quadratic decrease of `t = clampSymm lam (r / qii)` on `[-lam, lam]`. -/
theorem clampSymm_quad_decrease {qii r lam : ℝ} (hqii : 0 < qii) {t₀ : ℝ} (ht₀ : |t₀| ≤ lam) : ((1 /
    2 : ℝ) * qii * (clampSymm lam (r / qii)) ^ 2 - r * clampSymm lam (r / qii)) + (qii / 2) *
    (clampSymm lam (r / qii) - t₀) ^ 2 ≤ (1 / 2 : ℝ) * qii * t₀ ^ 2 - r * t₀ := by
  let t := clampSymm lam (r / qii); have hvi := clampSymm_variational_ineq (r / qii) ht₀
  have hmul : qii * (r / qii - t) = r - qii * t := by
    rw [mul_sub, mul_div_cancel₀ r (ne_of_gt hqii)]
  have hprod : (r - qii * t) * (t₀ - t) ≤ 0 := by
    rw [← hmul, mul_assoc]; exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt hqii) hvi
  dsimp only [t] at hprod; nlinarith
theorem eq_clampSymm_of_quad_le {qii r lam : ℝ} (hqii : 0 < qii) {t₀ : ℝ} (ht₀ : |t₀| ≤ lam) (hle :
    (1 / 2 : ℝ) * qii * t₀ ^ 2 - r * t₀ ≤ (1 / 2 : ℝ) * qii * (clampSymm lam (r / qii)) ^ 2 - r *
    clampSymm lam (r / qii)) : t₀ = clampSymm lam (r / qii) := by
  have hdec := clampSymm_quad_decrease (r := r) hqii ht₀
  have hsq : (clampSymm lam (r / qii) - t₀) ^ 2 ≤ 0 := by
    nlinarith [sq_nonneg (clampSymm lam (r / qii) - t₀)]
  exact (sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _)))).symm
section CoordSweep
variable {m : ℕ} (Q : Matrix (Fin m) (Fin m) ℝ) (b : EuclideanSpace ℝ (Fin m))
/-- Single-coordinate Gauss-Seidel update at coordinate `i` for the dual quadratic problem. -/
noncomputable def dualCoordStep (lam1 : ℝ) (i : Fin m) (u : EuclideanSpace ℝ (Fin m)) :
  EuclideanSpace ℝ (Fin m) := if 0 < Q i i then WithLp.toLp 2 (Function.update u.ofLp i (clampSymm
  lam1 ((b i - ∑ j ∈ Finset.univ.erase i, Q i j * u j) / Q i i))) else u
theorem dualCoordStep_def (lam1 : ℝ) (i : Fin m) (u : EuclideanSpace ℝ (Fin m)) : dualCoordStep Q b
    lam1 i u = if 0 < Q i i then WithLp.toLp 2 (Function.update u.ofLp i (clampSymm lam1 ((b i - ∑ j
    ∈ Finset.univ.erase i, Q i j * u j) / Q i i))) else u := by rfl
@[simp] theorem dualCoordStep_apply_ne (lam1 : ℝ) (i : Fin m) (u : EuclideanSpace ℝ (Fin m)) {j :
    Fin m} (hji : j ≠ i) : dualCoordStep Q b lam1 i u j = u j := by
  rw [dualCoordStep_def]; split_ifs <;> simp [hji]
theorem dualCoordStep_apply_self (lam1 : ℝ) {i : Fin m} (hq : 0 < Q i i) (u : EuclideanSpace ℝ (Fin
    m)) : dualCoordStep Q b lam1 i u i = clampSymm lam1 ((b i - ∑ j ∈ Finset.univ.erase i, Q i j * u
    j) / Q i i) := by rw [dualCoordStep_def, ite_eq_left_iff.mpr fun h ↦ False.elim (h hq)]; simp
/-- Full cyclic Gauss-Seidel coordinate sweep over `Fin m`. -/
noncomputable def dualCoordSweep (lam1 : ℝ) (u : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin
  m) := Fin.foldl m (fun w idx ↦ dualCoordStep Q b lam1 idx w) u
theorem dualCoordSweep_def (lam1 : ℝ) (u : EuclideanSpace ℝ (Fin m)) : dualCoordSweep Q b lam1 u =
    Fin.foldl m (fun w idx ↦ dualCoordStep Q b lam1 idx w) u := by rfl
private noncomputable def sweepPrefix (lam1 : ℝ) (u : EuclideanSpace ℝ (Fin m)) :
    (r : ℕ) → r ≤ m → EuclideanSpace ℝ (Fin m)
  | 0, _ => u
  | r + 1, hr => dualCoordStep Q b lam1 ⟨r, hr⟩ (sweepPrefix lam1 u r (Nat.le_of_succ_le hr))
private lemma foldl_eq_sweepPrefix (lam1 : ℝ) (u : EuclideanSpace ℝ (Fin m)) : dualCoordSweep Q b
    lam1 u = sweepPrefix Q b lam1 u m le_rfl := by
  rw [dualCoordSweep_def]
  have haux : ∀ (r : ℕ) (hr : r ≤ m), Fin.foldl r (fun w idx ↦ dualCoordStep Q b lam1 ⟨idx.1,
    lt_of_lt_of_le idx.2 hr⟩ w) u = sweepPrefix Q b lam1 u r hr := fun r ↦ Nat.recOn r (fun _ ↦ by
    simp [sweepPrefix]) fun r ih hr ↦ by
      rw [Fin.foldl_succ_last]
      simp [Fin.val_last, Fin.val_castSucc, sweepPrefix, ih (Nat.le_of_succ_le hr)]
  exact haux m le_rfl
private lemma sweepPrefix_apply_ge (lam1 : ℝ) (u : EuclideanSpace ℝ (Fin m)) (r : ℕ) (hr : r ≤ m)
    (j : Fin m) (hj : r ≤ j.1) : sweepPrefix Q b lam1 u r hr j = u j :=
  Nat.recOn r (fun _ _ ↦ rfl) (fun r ih hr hj ↦ by
    simp [sweepPrefix, dualCoordStep_apply_ne Q b lam1 ⟨r, hr⟩ _ (Fin.ne_of_gt hj), ih
      (Nat.le_of_succ_le hr) (Nat.le_of_succ_le hj)]) hr hj
private lemma sweepPrefix_apply_lt (lam1 : ℝ) (u : EuclideanSpace ℝ (Fin m)) (r : ℕ) (hr : r ≤ m) (j
    : Fin m) (hj : j.1 < r) : sweepPrefix Q b lam1 u r hr j = sweepPrefix Q b lam1 u (j.1 + 1)
    (Nat.succ_le_of_lt j.2) j := by
  induction r with
  | zero => omega
  | succ r ih =>
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hj) with hjeq | hjlt
      · subst hjeq; rfl
      · simp [sweepPrefix, dualCoordStep_apply_ne Q b lam1 ⟨r, hr⟩ _ (Fin.ne_of_lt hjlt), ih
          (Nat.le_of_succ_le hr) hjlt]
/-- Exact Gauss-Seidel coordinate update formula matching the `< i` and `> i` split sum. -/
theorem dualCoordSweep_apply_eq_split_sum (lam1 : ℝ) (u : EuclideanSpace ℝ (Fin m)) {i : Fin m} (hq
    : 0 < Q i i) : dualCoordSweep Q b lam1 u i = clampSymm lam1 ((b i - ∑ j ∈ Finset.univ.filter (·
    < i), Q i j * dualCoordSweep Q b lam1 u j - ∑ j ∈ Finset.univ.filter (i < ·), Q i j * u j) / Q i
    i) := by
  have hi_eq : dualCoordSweep Q b lam1 u i = dualCoordStep Q b lam1 i (sweepPrefix Q b lam1 u i.1
    (le_of_lt i.2)) i := by
    rw [foldl_eq_sweepPrefix, sweepPrefix_apply_lt Q b lam1 u m le_rfl i i.2]; rfl
  rw [hi_eq, dualCoordStep_apply_self Q b lam1 hq]; congr 2
  have hpart : (Finset.univ.erase i : Finset (Fin m)) = Finset.univ.filter (· < i) ∪
    Finset.univ.filter (i < ·) := by
    ext j; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
      Finset.mem_filter, true_and]; exact ne_iff_lt_or_gt
  rw [hpart, Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ lt_asymm h1 h2)]
  have hlt : ∑ j ∈ Finset.univ.filter (· < i), Q i j * sweepPrefix Q b lam1 u i.1 (le_of_lt i.2) j =
    ∑ j ∈ Finset.univ.filter (· < i), Q i j * dualCoordSweep Q b lam1 u j := Finset.sum_congr rfl
    fun j hj ↦ by
      rw [foldl_eq_sweepPrefix, sweepPrefix_apply_lt Q b lam1 u i.1 (le_of_lt i.2) j
        (Finset.mem_filter.mp hj).2, sweepPrefix_apply_lt Q b lam1 u m le_rfl j j.2]
  have hgt : ∑ j ∈ Finset.univ.filter (i < ·), Q i j * sweepPrefix Q b lam1 u i.1 (le_of_lt i.2) j =
    ∑ j ∈ Finset.univ.filter (i < ·), Q i j * u j := Finset.sum_congr rfl fun j hj ↦ by
      rw [sweepPrefix_apply_ge Q b lam1 u i.1 (le_of_lt i.2) j (le_of_lt (Finset.mem_filter.mp
        hj).2)]
  rw [hlt, hgt]; ring
private lemma linftyNorm_dualCoordStep_le {lam1 : ℝ} (hlam1 : 0 ≤ lam1) (i : Fin m) {u :
    EuclideanSpace ℝ (Fin m)} (hu : linftyNorm u ≤ lam1) : linftyNorm (dualCoordStep Q b lam1 i u) ≤
    lam1 := by
  rw [linftyNorm_le_iff hlam1]; intro j; by_cases hji : j = i
  · subst hji; rw [dualCoordStep_def]; split_ifs
    · simpa using abs_clampSymm_le hlam1 _
    · exact (abs_apply_le_linftyNorm u j).trans hu
  · rw [dualCoordStep_apply_ne Q b lam1 i u hji]; exact (abs_apply_le_linftyNorm u j).trans hu
theorem linftyNorm_dualCoordSweep_le (lam1 : ℝ) (hlam1 : 0 ≤ lam1) {u : EuclideanSpace ℝ (Fin m)}
    (hu : linftyNorm u ≤ lam1) : linftyNorm (dualCoordSweep Q b lam1 u) ≤ lam1 := by
  rw [foldl_eq_sweepPrefix]
  have haux : ∀ (r : ℕ) (hr : r ≤ m), linftyNorm (sweepPrefix Q b lam1 u r hr) ≤ lam1 := fun r ↦
    Nat.recOn r (fun _ ↦ hu) fun r ih hr ↦ linftyNorm_dualCoordStep_le Q b hlam1 ⟨r, hr⟩ (ih
    (Nat.le_of_succ_le hr)); exact haux m le_rfl
private lemma continuous_dualCoordSweep {lam1 : ℝ} (hlam1 : 0 ≤ lam1) : Continuous (dualCoordSweep Q
    b lam1) := by
  have hstep : ∀ i : Fin m, Continuous (dualCoordStep Q b lam1 i) := fun i ↦ by
    unfold dualCoordStep; split_ifs
    · refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦ ?_)
      by_cases hji : j = i
      · subst hji; simp only [Function.update_self]
        exact (continuous_clampSymm hlam1).comp ((continuous_const.sub (by fun_prop)).div_const _)
      · simp only [Function.update_of_ne hji]
        exact (continuous_apply j).comp (PiLp.continuous_ofLp 2 _)
    · exact continuous_id
  have hpref : ∀ (r : ℕ) (hr : r ≤ m), Continuous fun u ↦ sweepPrefix Q b lam1 u r hr := fun r ↦
    Nat.recOn r (fun _ ↦ continuous_id) fun r ih hr ↦ (hstep ⟨r, hr⟩).comp (ih (Nat.le_of_succ_le
    hr)); rw [funext (foldl_eq_sweepPrefix Q b lam1)]; exact hpref m le_rfl
end CoordSweep
private lemma quad_coord_step_decrease {m : ℕ} {Q : Matrix (Fin m) (Fin m) ℝ} (hQs : Q.IsSymm) (b :
    EuclideanSpace ℝ (Fin m)) {lam1 : ℝ} (i : Fin m) {u : EuclideanSpace ℝ (Fin m)} (hu : linftyNorm
    u ≤ lam1) : ((1 / 2 : ℝ) * ⟪dualCoordStep Q b lam1 i u, Q.toEuclideanLin (dualCoordStep Q b lam1
    i u)⟫_ℝ - ⟪b, dualCoordStep Q b lam1 i u⟫_ℝ) + (Q i i / 2) * (dualCoordStep Q b lam1 i u i - u
    i) ^ 2 ≤ (1 / 2 : ℝ) * ⟪u, Q.toEuclideanLin u⟫_ℝ - ⟪b, u⟫_ℝ := by
  let u' := dualCoordStep Q b lam1 i u; by_cases hq : 0 < Q i i
  · let t₀ := u i; let r := b i - ∑ j ∈ Finset.univ.erase i, Q i j * u j
    let t := clampSymm lam1 (r / Q i i)
    have ht_eq : u' i = t := dualCoordStep_apply_self Q b lam1 hq u
    have hu'_sub : u' - u = (t - t₀) • EuclideanSpace.single i 1 := by
      ext j; by_cases hji : j = i
      · subst hji; simp [ht_eq, t₀]
      · simp [u', hji]
    have heQu : ⟪Q.toEuclideanLin u - b, EuclideanSpace.single i 1⟫_ℝ = Q i i * t₀ - r := by
      have he : ⟪Q.toEuclideanLin u - b, EuclideanSpace.single i 1⟫_ℝ = (Q.toEuclideanLin u) i - b i
        := by simp [PiLp.inner_apply]
      rw [he]; simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, t₀, r]
      linarith [Finset.add_sum_erase Finset.univ (fun j ↦ Q i j * u j) (Finset.mem_univ i)]
    have heQe : ⟪EuclideanSpace.single i 1, Q.toEuclideanLin (EuclideanSpace.single i 1)⟫_ℝ = Q i i
      := by simp [PiLp.inner_apply, Matrix.toLpLin_apply]
    have hdiff := symm_quad_sub_eq hQs b u u'
    rw [hu'_sub, map_smul, inner_smul_right, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
      heQu, heQe] at hdiff
    have h1d := clampSymm_quad_decrease (r := r) hq ((abs_apply_le_linftyNorm u i).trans hu)
    dsimp only [t, t₀] at hdiff ht_eq
    change ((1 / 2 : ℝ) * ⟪u', Q.toEuclideanLin u'⟫_ℝ - ⟪b, u'⟫_ℝ) + (Q i i / 2) * (u' i - u i) ^ 2
      ≤ _; rw [ht_eq]; nlinarith
  · rw [show dualCoordStep Q b lam1 i u = u from by
      rw [dualCoordStep_def, ite_eq_right_iff.mpr fun h ↦ False.elim (hq h)]]; simp
private lemma exists_pos_lower_bound_diag {m : ℕ} {Q : Matrix (Fin m) (Fin m) ℝ} (hq : ∀ i : Fin m,
    0 < Q i i) : ∃ c_min > 0, ∀ i : Fin m, c_min ≤ Q i i := by
  by_cases hm : 0 < m
  · let hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
    exact ⟨Finset.univ.inf' hne (fun i ↦ Q i i), (Finset.lt_inf'_iff hne).mpr fun i _ ↦ hq i, fun i
      ↦ Finset.inf'_le _ (Finset.mem_univ i)⟩
  · exact ⟨1, zero_lt_one, fun i ↦ False.elim (hm i.pos)⟩
section CDIter
variable {n m p : ℕ} (Y : EuclideanSpace ℝ (Fin n)) (X : Matrix (Fin n) (Fin p) ℝ) (Γ : Matrix (Fin
  m) (Fin p) ℝ)
/-- Sequence of dual coordinate-descent iterates initialized at `0`. -/
noncomputable def dualCDIter (lam1 lam2 : ℝ) : ℕ → EuclideanSpace ℝ (Fin m)
  | 0 => 0
  | k + 1 => dualCoordSweep (dualGramMatrix X Γ lam2) (dualLinearVec Y X Γ lam2) lam1
      (dualCDIter lam1 lam2 k)
@[simp] theorem dualCDIter_zero (lam1 lam2 : ℝ) : dualCDIter Y X Γ lam1 lam2 0 = 0 := by rfl
@[simp] theorem dualCDIter_succ (lam1 lam2 : ℝ) (k : ℕ) : dualCDIter Y X Γ lam1 lam2 (k + 1) =
    dualCoordSweep (dualGramMatrix X Γ lam2) (dualLinearVec Y X Γ lam2) lam1 (dualCDIter Y X Γ lam1
    lam2 k) := by rfl
theorem linftyNorm_dualCDIter_le {lam1 : ℝ} (hlam1 : 0 ≤ lam1) (lam2 : ℝ) (k : ℕ) : linftyNorm
  (dualCDIter Y X Γ lam1 lam2 k) ≤ lam1 := Nat.recOn k (by simpa using hlam1) fun _ ih ↦
  linftyNorm_dualCoordSweep_le _ _ lam1 hlam1 ih
/-- Sweep sufficient-decrease inequality weighted by `(Q i i / 2)` across all coordinates. -/
theorem dualQuadObjective_dualCoordSweep_le (lam1 : ℝ) (hlam1 : 0 ≤ lam1) (lam2 : ℝ) {u :
    EuclideanSpace ℝ (Fin m)} (hu : linftyNorm u ≤ lam1) : dualQuadObjective Y X Γ lam2
    (dualCoordSweep (dualGramMatrix X Γ lam2) (dualLinearVec Y X Γ lam2) lam1 u) + ∑ i : Fin m,
    (dualGramMatrix X Γ lam2 i i / 2) * (dualCoordSweep (dualGramMatrix X Γ lam2) (dualLinearVec Y X
    Γ lam2) lam1 u i - u i) ^ 2 ≤ dualQuadObjective Y X Γ lam2 u := by
  let Q := dualGramMatrix X Γ lam2; let b := dualLinearVec Y X Γ lam2
  let f : EuclideanSpace ℝ (Fin m) → ℝ := fun w ↦ (1 / 2 : ℝ) * ⟪w, Q.toEuclideanLin w⟫_ℝ - ⟪b, w⟫_ℝ
  let term : Fin m → ℝ := fun i ↦ (Q i i / 2) * (sweepPrefix Q b lam1 u (i.1 + 1) (Nat.succ_le_of_lt
    i.2) i - sweepPrefix Q b lam1 u i.1 (le_of_lt i.2) i) ^ 2
  have hprefix : ∀ (r : ℕ) (hr : r ≤ m), f (sweepPrefix Q b lam1 u r hr) + ∑ k : Fin r, term ⟨k.1,
    lt_of_lt_of_le k.2 hr⟩ ≤ f u ∧ linftyNorm (sweepPrefix Q b lam1 u r hr) ≤ lam1 := fun r ↦
    Nat.recOn r (fun _ ↦ by simp [sweepPrefix, hu]) fun r ih hr ↦ by
      obtain ⟨hdec, hbox⟩ := ih (Nat.le_of_succ_le hr); let idx : Fin m := ⟨r, hr⟩
      have hstep : f (sweepPrefix Q b lam1 u (r + 1) hr) + term idx ≤ f (sweepPrefix Q b lam1 u r
        (Nat.le_of_succ_le hr)) := quad_coord_step_decrease (isSymm_dualGramMatrix X Γ lam2) b idx
        hbox; refine ⟨?_, linftyNorm_dualCoordStep_le Q b hlam1 idx hbox⟩
      rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]; linarith
  obtain ⟨hfinal, _⟩ := hprefix m le_rfl
  have hsum_eq : ∑ i : Fin m, term i = ∑ i : Fin m, (Q i i / 2) * (dualCoordSweep Q b lam1 u i - u
    i) ^ 2 := Finset.sum_congr rfl fun i _ ↦ by
      dsimp only [term]; rw [foldl_eq_sweepPrefix, sweepPrefix_apply_lt Q b lam1 u m le_rfl i i.2,
        sweepPrefix_apply_ge Q b lam1 u i.1 (le_of_lt i.2) i le_rfl]
  rw [hsum_eq, ← foldl_eq_sweepPrefix] at hfinal
  simpa [f, b, Q, dualQuadObjective_def] using hfinal
/-- **Monotonic descent & sufficient decrease of `dualCDIter`.** -/
theorem dualQuadObjective_dualCDIter_succ_le {lam1 : ℝ} (hlam1 : 0 ≤ lam1) (lam2 : ℝ) {c_min : ℝ}
    (hc : ∀ i : Fin m, c_min ≤ dualGramMatrix X Γ lam2 i i) (k : ℕ) : dualQuadObjective Y X Γ lam2
    (dualCDIter Y X Γ lam1 lam2 (k + 1)) + (c_min / 2) * ‖dualCDIter Y X Γ lam1 lam2 (k + 1) -
    dualCDIter Y X Γ lam1 lam2 k‖ ^ 2 ≤ dualQuadObjective Y X Γ lam2 (dualCDIter Y X Γ lam1 lam2 k)
    := by
  have hdec := dualQuadObjective_dualCoordSweep_le Y X Γ lam1 hlam1 lam2 (linftyNorm_dualCDIter_le Y
    X Γ hlam1 lam2 k); rw [← dualCDIter_succ] at hdec
  have hnorm : (c_min / 2) * ‖dualCDIter Y X Γ lam1 lam2 (k + 1) - dualCDIter Y X Γ lam1 lam2 k‖ ^ 2
    ≤ ∑ i : Fin m, (dualGramMatrix X Γ lam2 i i / 2) * (dualCDIter Y X Γ lam1 lam2 (k + 1) i -
    dualCDIter Y X Γ lam1 lam2 k i) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (hc i) zero_le_two) (sq_nonneg _)
  linarith
/-- **Step-difference convergence** `‖u^{(k+1)} - u^{(k)}‖₂ → 0` when `0 ≤ lam1` and `Q i i > 0`. -/
theorem tendsto_norm_dualCDIter_sub {lam1 : ℝ} (hlam1 : 0 ≤ lam1) (lam2 : ℝ) (hq : ∀ i : Fin m, 0 <
    dualGramMatrix X Γ lam2 i i) : Filter.Tendsto (fun k ↦ ‖dualCDIter Y X Γ lam1 lam2 (k + 1) -
    dualCDIter Y X Γ lam1 lam2 k‖) Filter.atTop (nhds 0) := by
  obtain ⟨c_min, hc_pos, hcle⟩ := exists_pos_lower_bound_diag hq
  obtain ⟨uHat, _, hmin⟩ := exists_dualQuadObjective_minimizer Y X Γ hlam1 lam2
  let f := dualQuadObjective Y X Γ lam2; let u := dualCDIter Y X Γ lam1 lam2
  have htel : ∀ N : ℕ, (c_min / 2) * ∑ k ∈ Finset.range N, ‖u (k + 1) - u k‖ ^ 2 ≤ f (u 0) - f (u N)
    := fun N ↦ Nat.recOn N (by simp) fun N ih ↦ by
      rw [Finset.sum_range_succ, mul_add]
      linarith [dualQuadObjective_dualCDIter_succ_le Y X Γ hlam1 lam2 hcle N]
  have hsum : Summable (fun k ↦ ‖u (k + 1) - u k‖ ^ 2) := summable_of_sum_range_le (fun _ ↦
    sq_nonneg _) (c := (f (u 0) - f uHat) / (c_min / 2)) fun N ↦ by
        rw [le_div_iff₀ (half_pos hc_pos), mul_comm]
        have hlow : f uHat ≤ f (u N) := hmin (linftyNorm_dualCDIter_le Y X Γ hlam1 lam2 N)
        linarith [htel N]
  have hrt := (Real.continuous_sqrt.tendsto 0).comp hsum.tendsto_atTop_zero
  rw [Real.sqrt_zero] at hrt; exact hrt.congr fun k ↦ Real.sqrt_sq (norm_nonneg (u (k + 1) - u k))
/-- **Finite-time termination of the Algorithm 1 stopping condition.** -/
theorem exists_dualCDIter_step_le {lam1 : ℝ} (hlam1 : 0 ≤ lam1) (lam2 : ℝ) (hq : ∀ i : Fin m, 0 <
    dualGramMatrix X Γ lam2 i i) {ε : ℝ} (hε : 0 < ε) : ∃ k ≥ 1, ‖dualCDIter Y X Γ lam1 lam2 k -
    dualCDIter Y X Γ lam1 lam2 (k - 1)‖ ≤ ε := by
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp (tendsto_norm_dualCDIter_sub Y X Γ hlam1 lam2 hq)) ε hε
  refine ⟨N + 1, Nat.le_add_left 1 N, ?_⟩; have hlt := hN N le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hlt; exact le_of_lt hlt
/-- **Global dual convergence (Tseng's theorem specialized to the GEN dual).** -/
theorem isMinOn_dualQuadObjective_of_mapClusterPt {lam1 : ℝ} (hlam1 : 0 ≤ lam1) (lam2 : ℝ) (hq : ∀ i
    : Fin m, 0 < dualGramMatrix X Γ lam2 i i) {uStar : EuclideanSpace ℝ (Fin m)} (hcl : MapClusterPt
    uStar Filter.atTop (dualCDIter Y X Γ lam1 lam2)) : linftyNorm uStar ≤ lam1 ∧ IsMinOn
    (dualQuadObjective Y X Γ lam2) {u | linftyNorm u ≤ lam1} uStar := by
  let Q := dualGramMatrix X Γ lam2; let b := dualLinearVec Y X Γ lam2
  let S := dualCoordSweep Q b lam1; let u := dualCDIter Y X Γ lam1 lam2
  have huStar_box : linftyNorm uStar ≤ lam1 := (isClosed_le continuous_linftyNorm
    continuous_const).mem_of_mapClusterPt hcl (Filter.Eventually.of_forall fun k ↦
    linftyNorm_dualCDIter_le Y X Γ hlam1 lam2 k)
  have hfix : S uStar = uStar := by
    by_contra hne; have hδ : 0 < ‖S uStar - uStar‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    have hcont : Continuous (fun w : EuclideanSpace ℝ (Fin m) ↦ ‖S w - w‖) :=
      ((continuous_dualCoordSweep Q b hlam1).sub continuous_id).norm
    have hfreq := (mapClusterPt_iff_frequently.mp hcl) _ (hcont.continuousAt.eventually (lt_mem_nhds
      (half_lt_self hδ)))
    have hev := (tendsto_norm_dualCDIter_sub Y X Γ hlam1 lam2 hq).eventually (gt_mem_nhds (half_pos
      hδ)); obtain ⟨k, hk1, hk2⟩ := (hfreq.and_eventually hev).exists
    have hk1' : ‖S uStar - uStar‖ / 2 < ‖S (u k) - u k‖ := hk1
    rw [dualCDIter_succ] at hk2; change ‖S (u k) - u k‖ < ‖S uStar - uStar‖ / 2 at hk2; linarith
  refine ⟨huStar_box, fun v hv ↦ ?_⟩
  have hpref_eq : ∀ (r : ℕ) (hr : r ≤ m), sweepPrefix Q b lam1 uStar r hr = uStar := fun r hr ↦ by
    induction r with
    | zero => rfl
    | succ r ih =>
        let idx : Fin m := ⟨r, hr⟩; have hprev := ih (Nat.le_of_succ_le hr)
        ext j; by_cases hji : j = idx
        · rw [hji]; have h1 : S uStar idx = sweepPrefix Q b lam1 uStar (r + 1) hr idx := by
            dsimp only [S]
            rw [foldl_eq_sweepPrefix, sweepPrefix_apply_lt Q b lam1 uStar m le_rfl idx hr]
          rw [← h1, hfix]
        · simp only [sweepPrefix, hprev]; exact dualCoordStep_apply_ne Q b lam1 idx uStar hji
  have hcoord_vi : ∀ i : Fin m, 0 ≤ ((Q.toEuclideanLin uStar - b) i) * (v i - uStar i) := fun i ↦ by
    have hstep_fix : dualCoordStep Q b lam1 i uStar i = uStar i := by
      simpa only [sweepPrefix, hpref_eq i.1 (le_of_lt i.2)] using congrArg (· i) (hpref_eq (i.1 + 1)
        (Nat.succ_le_of_lt i.2))
    rw [dualCoordStep_apply_self Q b lam1 (hq i) uStar] at hstep_fix
    have hvi := clampSymm_variational_ineq ((b i - ∑ j ∈ Finset.univ.erase i, Q i j * uStar j) / Q i
      i) ((abs_apply_le_linftyNorm v i).trans hv); rw [hstep_fix] at hvi
    have hmul : Q i i * ((b i - ∑ j ∈ Finset.univ.erase i, Q i j * uStar j) / Q i i - uStar i) =
      -((Q.toEuclideanLin uStar - b) i) := by
      rw [mul_sub, mul_div_cancel₀ _ (ne_of_gt (hq i)), PiLp.sub_apply]
      simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
      linarith [Finset.add_sum_erase Finset.univ (fun j ↦ Q i j * uStar j) (Finset.mem_univ i)]
    have hprod := mul_nonpos_of_nonneg_of_nonpos (le_of_lt (hq i)) hvi
    rw [← mul_assoc, hmul, neg_mul, neg_nonpos] at hprod; exact hprod
  have hgrad_inner : 0 ≤ ⟪Q.toEuclideanLin uStar - b, v - uStar⟫_ℝ := by
    rw [PiLp.inner_apply]; exact Finset.sum_nonneg fun i _ ↦ by simpa [mul_comm] using hcoord_vi i
  have hpsd : 0 ≤ ⟪v - uStar, Q.toEuclideanLin (v - uStar)⟫_ℝ := (mul_nonneg
    (gammaMin_nonneg_of_posSemidef (posSemidef_dualGramMatrix X Γ lam2)) (sq_nonneg ‖v -
    uStar‖)).trans (gammaMin_mul_norm_sq_le_inner (isHermitian_dualGramMatrix X Γ lam2) (v - uStar))
  have hexp := dualQuadObjective_sub_eq Y X Γ lam2 uStar v
  change dualQuadObjective Y X Γ lam2 uStar ≤ dualQuadObjective Y X Γ lam2 v; linarith
/-- **Global primal convergence of Algorithm 1.** -/
theorem tendsto_primalFromDualZero_dualCDIter {lam1 lam2 : ℝ} (hlam1 : 0 ≤ lam1) (hlam2 : 0 ≤ lam2)
    (hker : LinearMap.ker (halfAugDesign X Γ lam2).toEuclideanLin = ⊥) (hq : ∀ i : Fin m, 0 <
    dualGramMatrix X Γ lam2 i i) : ∃! βHat : EuclideanSpace ℝ (Fin p), IsHalfGENMinimizer Y X Γ lam1
    lam2 βHat ∧ Filter.Tendsto (fun k ↦ primalFromDualZero Y X Γ lam2 (dualCDIter Y X Γ lam1 lam2
    k)) Filter.atTop (nhds βHat) := by
  obtain ⟨uHat, huHat, hmin⟩ := exists_dualQuadObjective_minimizer Y X Γ hlam1 lam2
  obtain ⟨hβHat_min, _, hβHat_uniq⟩ :=
    strong_duality_and_unique_halfGENMinimizer Y X Γ hlam1 hlam2 hker huHat hmin
  let βHat := primalFromDualZero Y X Γ lam2 uHat; let P := primalFromDualZero Y X Γ lam2
  have hcont_P : Continuous P := by
    rw [show P = _ from funext (primalFromDualZero_def Y X Γ lam2)]
    exact (halfAugDesign X Γ lam2).pinv.toEuclideanLin.toContinuousLinearMap.continuous.comp
      (continuous_const.sub (dualCheckGamma X Γ
      lam2)ᵀ.toEuclideanLin.toContinuousLinearMap.continuous)
  have htend : Filter.Tendsto (fun k ↦ P (dualCDIter Y X Γ lam1 lam2 k)) Filter.atTop (nhds βHat) :=
    by
    by_contra hnot; rw [Metric.tendsto_atTop] at hnot; push Not at hnot
    obtain ⟨ε, hε, hfar⟩ := hnot
    let ns : ℕ → ℕ := fun j ↦ Nat.recOn j (Classical.choose (hfar 0)) (fun _ prev ↦ Classical.choose
      (hfar (prev + 1)))
    have hns_mono : StrictMono ns := strictMono_nat_of_lt_succ fun j ↦ Nat.lt_of_succ_le
      (Classical.choose_spec (hfar (ns j + 1))).1
    have hns_far : ∀ j : ℕ, ε ≤ dist (P (dualCDIter Y X Γ lam1 lam2 (ns j))) βHat := fun j ↦
      Nat.casesOn j (Classical.choose_spec (hfar 0)).2 fun k ↦ (Classical.choose_spec (hfar (ns k +
      1))).2
    obtain ⟨uStar, _, φ, hφ_mono, hφ_tend⟩ := (isCompact_boxFeasibleSet lam1).tendsto_subseq fun j ↦
      linftyNorm_dualCDIter_le Y X Γ hlam1 lam2 (ns j)
    have hcl : MapClusterPt uStar Filter.atTop (dualCDIter Y X Γ lam1 lam2) := MapClusterPt.of_comp
      (hns_mono.tendsto_atTop.comp hφ_mono.tendsto_atTop) hφ_tend.mapClusterPt
    obtain ⟨huStar_box, huStar_min⟩ := isMinOn_dualQuadObjective_of_mapClusterPt Y X Γ hlam1 lam2 hq
      hcl
    obtain ⟨hβStar_min, _, _⟩ :=
      strong_duality_and_unique_halfGENMinimizer Y X Γ hlam1 hlam2 hker huStar_box huStar_min
    have hβ_eq : P uStar = βHat := hβHat_uniq _ hβStar_min
    have hsub_tend : Filter.Tendsto (fun j ↦ dist (P (dualCDIter Y X Γ lam1 lam2 (ns (φ j)))) βHat)
      Filter.atTop (nhds 0) := by
      simpa [hβ_eq, dist_self] using ((hcont_P.tendsto uStar).comp hφ_tend).dist (tendsto_const_nhds
        (x := βHat))
    obtain ⟨J, hJ⟩ := (Metric.tendsto_atTop.mp hsub_tend) ε hε; have hlt := hJ J le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at hlt; linarith [hns_far (φ J)]
  exact ⟨βHat, ⟨hβHat_min, htend⟩, fun β' ⟨hβ'_min, _⟩ ↦ hβHat_uniq β' hβ'_min⟩
end CDIter

end Papers.arxiv_2211_00292
