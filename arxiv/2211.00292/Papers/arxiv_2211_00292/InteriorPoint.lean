module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huy Tran, Sansen Wei, Claire Donnat, "The
   Generalized Elastic Net for least squares regression with network-aligned signal and
   correlated design", arXiv:2211.00292 (v1), https://arxiv.org/abs/2211.00292, DOI:
   https://doi.org/10.1109/TSIPN.2025.3617171. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2211_00292.Computation

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Primal-Dual Interior-Point Method on the Generalized Elastic Net Dual Objective

This module formalizes the barrier interior-point algorithm on the quadratic dual objective of the
Generalized Elastic Net (GEN) estimator: box inequality constraint maps `ipConstraintUpper` and
`ipConstraintLower`, strict interior feasibility `IsStrictlyIPFeasible`, perturbed KKT residual
`ipResidual` and Euclidean norm `ipResidualNorm`, surrogate duality gap `surrogateDualityGap` with
its suboptimality certificate and unperturbed KKT global optimality characterization, the strictly
positive-definite Schur-complement Newton matrix `ipSchurMatrix`, exact Fréchet linearization
(`hasFDerivAt_ipResidual`) and equivalence between the full Newton system and the reduced
Schur-complement equations, dual step-size cap `ipMaxDualStep`, directional derivative
`hasDerivAt_ipResidualNorm_newton` and finite termination of `(α, γ)` backtracking line search, and
the complete interior-point iteration `ipStep` and sequence `ipIter` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2211_00292.onesVec`, `Papers.arxiv_2211_00292.ipConstraintUpper`,
  `Papers.arxiv_2211_00292.ipConstraintLower`, `Papers.arxiv_2211_00292.IsStrictlyIPFeasible`,
  `Papers.arxiv_2211_00292.ipResidual`, `Papers.arxiv_2211_00292.ipResidualNorm`,
  `Papers.arxiv_2211_00292.surrogateDualityGap`, `Papers.arxiv_2211_00292.IsDualKKTPoint`.
- `Papers.arxiv_2211_00292.ipSchurMatrix`, `Papers.arxiv_2211_00292.posDef_ipSchurMatrix`,
  `Papers.arxiv_2211_00292.ipJacobianLinearMap`,
  `Papers.arxiv_2211_00292.hasFDerivAt_ipResidual`,
  `Papers.arxiv_2211_00292.IsIPSchurSolution`, `Papers.arxiv_2211_00292.ipNewtonDir`,
  `Papers.arxiv_2211_00292.fderiv_ipResidual_eq_neg_iff_isIPSchurSolution`.
- `Papers.arxiv_2211_00292.ipMaxDualStep`,
  `Papers.arxiv_2211_00292.hasDerivAt_ipResidualNorm_newton`,
  `Papers.arxiv_2211_00292.exists_ipBacktrack_pow`, `Papers.arxiv_2211_00292.ipBacktrackStep`,
  `Papers.arxiv_2211_00292.ipStep`, `Papers.arxiv_2211_00292.ipIter`,
  `Papers.arxiv_2211_00292.ipOptimality_of_zero_tol`.

## Source correspondence

- `arXiv:2211.00292v1`, Appendix B `\label{eq:A29}`, perturbed KKT residual `r_t`, Newton
  equation, backtracking
  line search, and Algorithm 2 `\label{alg:2}`.

## Formalization Notes

None.
-/

public section
namespace Papers.arxiv_2211_00292
open scoped BigOperators InnerProductSpace Matrix
open Finset Matrix

/-! ### 1. Inequality Constraints, Perturbed KKT Residual & Surrogate Duality Gap -/

/-- All-ones vector `1_m ∈ ℝ^m`. -/
noncomputable def onesVec (m : ℕ) : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
theorem onesVec_def (m : ℕ) : onesVec m = WithLp.toLp 2 fun _ ↦ (1 : ℝ) := by rfl
@[simp] theorem onesVec_apply {m : ℕ} (i : Fin m) : onesVec m i = 1 := by rfl
/-- Upper box constraint map `f₁(u) = u - λ₁ 1_m` on `ℝ^m`. -/
noncomputable def ipConstraintUpper {m : ℕ} (lam1 : ℝ) (u : EuclideanSpace ℝ (Fin m)) :
  EuclideanSpace ℝ (Fin m) := u - lam1 • onesVec m
theorem ipConstraintUpper_def {m : ℕ} (lam1 : ℝ) (u : EuclideanSpace ℝ (Fin m)) : ipConstraintUpper
    lam1 u = u - lam1 • onesVec m := by rfl
@[simp] theorem ipConstraintUpper_apply {m : ℕ} (lam1 : ℝ) (u : EuclideanSpace ℝ (Fin m)) (i : Fin
    m) : ipConstraintUpper lam1 u i = u i - lam1 := by simp [ipConstraintUpper]
/-- Lower box constraint map `f₂(u) = -u - λ₁ 1_m` on `ℝ^m`. -/
noncomputable def ipConstraintLower {m : ℕ} (lam1 : ℝ) (u : EuclideanSpace ℝ (Fin m)) :
  EuclideanSpace ℝ (Fin m) := -u - lam1 • onesVec m
theorem ipConstraintLower_def {m : ℕ} (lam1 : ℝ) (u : EuclideanSpace ℝ (Fin m)) : ipConstraintLower
    lam1 u = -u - lam1 • onesVec m := by rfl
@[simp] theorem ipConstraintLower_apply {m : ℕ} (lam1 : ℝ) (u : EuclideanSpace ℝ (Fin m)) (i : Fin
    m) : ipConstraintLower lam1 u i = -u i - lam1 := by simp [ipConstraintLower]
theorem ipConstraints_nonpos_iff_linftyNorm_le {m : ℕ} {lam1 : ℝ} (hlam1 : 0 ≤ lam1) (u :
    EuclideanSpace ℝ (Fin m)) : (∀ i : Fin m, ipConstraintUpper lam1 u i ≤ 0 ∧ ipConstraintLower
    lam1 u i ≤ 0) ↔ linftyNorm u ≤ lam1 := by
  rw [linftyNorm_le_iff hlam1]; refine forall_congr' fun i ↦ ?_
  rw [ipConstraintUpper_apply, ipConstraintLower_apply, abs_le]
  constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
/-- Strict primal-dual interior feasibility `f₁(u) < 0`, `f₂(u) < 0`, `μ₁ > 0`, `μ₂ > 0`. -/
def IsStrictlyIPFeasible {m : ℕ} (lam1 : ℝ) (u μ1 μ2 : EuclideanSpace ℝ (Fin m)) : Prop := ∀ i : Fin
  m, ipConstraintUpper lam1 u i < 0 ∧ ipConstraintLower lam1 u i < 0 ∧ 0 < μ1 i ∧ 0 < μ2 i
theorem isStrictlyIPFeasible_def {m : ℕ} (lam1 : ℝ) (u μ1 μ2 : EuclideanSpace ℝ (Fin m)) :
    IsStrictlyIPFeasible lam1 u μ1 μ2 ↔ ∀ i : Fin m, ipConstraintUpper lam1 u i < 0 ∧
    ipConstraintLower lam1 u i < 0 ∧ 0 < μ1 i ∧ 0 < μ2 i := by rfl
@[simp] theorem isStrictlyIPFeasible_iff {m : ℕ} {lam1 : ℝ} {u μ1 μ2 : EuclideanSpace ℝ (Fin m)} :
    IsStrictlyIPFeasible lam1 u μ1 μ2 ↔ ∀ i : Fin m, ipConstraintUpper lam1 u i < 0 ∧
    ipConstraintLower lam1 u i < 0 ∧ 0 < μ1 i ∧ 0 < μ2 i := by rfl
theorem isStrictlyIPFeasible_zero {m : ℕ} {lam1 : ℝ} (hlam1 : 0 < lam1)
    {μ1 μ2 : EuclideanSpace ℝ (Fin m)} (hμ : ∀ i : Fin m, 0 < μ1 i ∧ 0 < μ2 i) :
    IsStrictlyIPFeasible lam1 0 μ1 μ2 := fun i ↦ by simp [hlam1, (hμ i).1, (hμ i).2]
/-- Euclidean `ℓ₂` norm of a 3-block vector in `(ℝ^m)³`. -/
noncomputable def ipTripleNorm {m : ℕ} (r : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) ×
  EuclideanSpace ℝ (Fin m)) : ℝ := Real.sqrt (‖r.1‖ ^ 2 + ‖r.2.1‖ ^ 2 + ‖r.2.2‖ ^ 2)
theorem ipTripleNorm_def {m : ℕ} (r : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) ×
    EuclideanSpace ℝ (Fin m)) : ipTripleNorm r = Real.sqrt (‖r.1‖ ^ 2 + ‖r.2.1‖ ^ 2 + ‖r.2.2‖ ^ 2)
    := by rfl
section ResidualGap
variable {m : ℕ} (Q : Matrix (Fin m) (Fin m) ℝ) (b : EuclideanSpace ℝ (Fin m))
/-- Perturbed KKT residual `r_t(u, μ₁, μ₂)` on `(ℝ^m)³`. -/
noncomputable def ipResidual (lam1 t : ℝ) (u μ1 μ2 : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ
  (Fin m) × EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) := (Q.toEuclideanLin u - b + μ1 -
  μ2, WithLp.toLp 2 (fun i ↦ -μ1 i * ipConstraintUpper lam1 u i - 1 / t), WithLp.toLp 2 (fun i ↦ -μ2
  i * ipConstraintLower lam1 u i - 1 / t))
theorem ipResidual_def (lam1 t : ℝ) (u μ1 μ2 : EuclideanSpace ℝ (Fin m)) : ipResidual Q b lam1 t u
    μ1 μ2 = (Q.toEuclideanLin u - b + μ1 - μ2, WithLp.toLp 2 (fun i ↦ -μ1 i * ipConstraintUpper lam1
    u i - 1 / t), WithLp.toLp 2 (fun i ↦ -μ2 i * ipConstraintLower lam1 u i - 1 / t)) := by rfl
/-- Euclidean `ℓ₂` norm `‖r_t(u, μ₁, μ₂)‖₂` of the perturbed KKT residual. -/
noncomputable def ipResidualNorm (lam1 t : ℝ) (u μ1 μ2 : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ipTripleNorm (ipResidual Q b lam1 t u μ1 μ2)
theorem ipResidualNorm_def (lam1 t : ℝ) (u μ1 μ2 : EuclideanSpace ℝ (Fin m)) : ipResidualNorm Q b
    lam1 t u μ1 μ2 = ipTripleNorm (ipResidual Q b lam1 t u μ1 μ2) := by rfl
theorem ipResidualNorm_nonneg (lam1 t : ℝ) (u μ1 μ2 : EuclideanSpace ℝ (Fin m)) : 0 ≤ ipResidualNorm
  Q b lam1 t u μ1 μ2 := Real.sqrt_nonneg _
/-- Unperturbed KKT optimality conditions for the box-constrained dual program. -/
def IsDualKKTPoint (lam1 : ℝ) (u μ1 μ2 : EuclideanSpace ℝ (Fin m)) : Prop := (Q.toEuclideanLin u - b
  + μ1 - μ2 = 0) ∧ (∀ i : Fin m, ipConstraintUpper lam1 u i ≤ 0 ∧ ipConstraintLower lam1 u i ≤ 0 ∧ 0
  ≤ μ1 i ∧ 0 ≤ μ2 i) ∧ (∀ i : Fin m, μ1 i * ipConstraintUpper lam1 u i = 0 ∧ μ2 i *
  ipConstraintLower lam1 u i = 0)
theorem isDualKKTPoint_def (lam1 : ℝ) (u μ1 μ2 : EuclideanSpace ℝ (Fin m)) : IsDualKKTPoint Q b lam1
    u μ1 μ2 ↔ (Q.toEuclideanLin u - b + μ1 - μ2 = 0) ∧ (∀ i : Fin m, ipConstraintUpper lam1 u i ≤ 0
    ∧ ipConstraintLower lam1 u i ≤ 0 ∧ 0 ≤ μ1 i ∧ 0 ≤ μ2 i) ∧ (∀ i : Fin m, μ1 i * ipConstraintUpper
    lam1 u i = 0 ∧ μ2 i * ipConstraintLower lam1 u i = 0) := by rfl
end ResidualGap
@[simp] theorem ipResidualNorm_eq_zero_iff {m : ℕ} {Q : Matrix (Fin m) (Fin m) ℝ} {b :
    EuclideanSpace ℝ (Fin m)} {lam1 t : ℝ} {u μ1 μ2 : EuclideanSpace ℝ (Fin m)} : ipResidualNorm Q b
    lam1 t u μ1 μ2 = 0 ↔ ipResidual Q b lam1 t u μ1 μ2 = 0 := by
  rw [ipResidualNorm_def, ipTripleNorm_def, Real.sqrt_eq_zero (by positivity)]
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  let r := ipResidual Q b lam1 t u μ1 μ2
  have h1 : ‖r.1‖ ^ 2 ≤ 0 := by nlinarith [sq_nonneg ‖r.2.1‖, sq_nonneg ‖r.2.2‖]
  have h2 : ‖r.2.1‖ ^ 2 ≤ 0 := by nlinarith [sq_nonneg ‖r.1‖, sq_nonneg ‖r.2.2‖]
  have h3 : ‖r.2.2‖ ^ 2 ≤ 0 := by nlinarith [sq_nonneg ‖r.1‖, sq_nonneg ‖r.2.1‖]
  exact Prod.ext (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h1 (sq_nonneg _)))) (Prod.ext
    (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h2 (sq_nonneg _)))) (norm_eq_zero.mp
    (sq_eq_zero_iff.mp (le_antisymm h3 (sq_nonneg _)))))
/-- Surrogate duality gap `η = -⟪f₁(u), μ₁⟫ - ⟪f₂(u), μ₂⟫`. -/
noncomputable def surrogateDualityGap {m : ℕ} (lam1 : ℝ) (u μ1 μ2 : EuclideanSpace ℝ (Fin m)) : ℝ :=
  -⟪ipConstraintUpper lam1 u, μ1⟫_ℝ - ⟪ipConstraintLower lam1 u, μ2⟫_ℝ
theorem surrogateDualityGap_def {m : ℕ} (lam1 : ℝ) (u μ1 μ2 : EuclideanSpace ℝ (Fin m)) :
    surrogateDualityGap lam1 u μ1 μ2 = -⟪ipConstraintUpper lam1 u, μ1⟫_ℝ - ⟪ipConstraintLower lam1
    u, μ2⟫_ℝ := by rfl
theorem surrogateDualityGap_eq_sum {m : ℕ} (lam1 : ℝ) (u μ1 μ2 : EuclideanSpace ℝ (Fin m)) :
    surrogateDualityGap lam1 u μ1 μ2 = ∑ i : Fin m, (-ipConstraintUpper lam1 u i * μ1 i -
    ipConstraintLower lam1 u i * μ2 i) := by
  rw [surrogateDualityGap_def]; simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  rw [← Finset.sum_neg_distrib, sub_eq_add_neg, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring
theorem surrogateDualityGap_nonneg_of_isStrictlyIPFeasible {m : ℕ} {lam1 : ℝ} {u μ1 μ2 :
    EuclideanSpace ℝ (Fin m)} (h : IsStrictlyIPFeasible lam1 u μ1 μ2) : 0 ≤ surrogateDualityGap lam1
    u μ1 μ2 := by
  rw [surrogateDualityGap_eq_sum]
  exact Finset.sum_nonneg fun i _ ↦ by obtain ⟨hf1, hf2, hμ1, hμ2⟩ := h i; nlinarith
theorem surrogateDualityGap_pos_of_isStrictlyIPFeasible {m : ℕ} (hm : 1 ≤ m) {lam1 : ℝ} {u μ1 μ2 :
    EuclideanSpace ℝ (Fin m)} (h : IsStrictlyIPFeasible lam1 u μ1 μ2) : 0 < surrogateDualityGap lam1
    u μ1 μ2 := by
  rw [surrogateDualityGap_eq_sum]; let i₀ : Fin m := ⟨0, hm⟩
  have hi₀ : 0 < -ipConstraintUpper lam1 u i₀ * μ1 i₀ - ipConstraintLower lam1 u i₀ * μ2 i₀ := by
    obtain ⟨hf1, hf2, hμ1, hμ2⟩ := h i₀; nlinarith
  have hnn : ∀ i ∈ (Finset.univ : Finset (Fin m)), 0 ≤ -ipConstraintUpper lam1 u i * μ1 i -
    ipConstraintLower lam1 u i * μ2 i := fun i _ ↦ by obtain ⟨hf1, hf2, hμ1, hμ2⟩ := h i; nlinarith
  exact lt_of_lt_of_le hi₀ (Finset.single_le_sum hnn (Finset.mem_univ i₀))
theorem surrogateDualityGap_eq_of_ipResidual_eq_zero {m : ℕ} {Q : Matrix (Fin m) (Fin m) ℝ} {b :
    EuclideanSpace ℝ (Fin m)} {lam1 t : ℝ} {u μ1 μ2 : EuclideanSpace ℝ (Fin m)} (hr : ipResidual Q b
    lam1 t u μ1 μ2 = 0) : surrogateDualityGap lam1 u μ1 μ2 = 2 * (m : ℝ) / t := by
  rw [surrogateDualityGap_eq_sum]
  have hterm : ∀ i : Fin m, -ipConstraintUpper lam1 u i * μ1 i - ipConstraintLower lam1 u i * μ2 i =
    2 / t := fun i ↦ by
    have h2i : -μ1 i * ipConstraintUpper lam1 u i - 1 / t = 0 := by
      simpa [ipResidual] using congrArg (· i) (congrArg (fun x ↦ x.2.1) hr)
    have h3i : -μ2 i * ipConstraintLower lam1 u i - 1 / t = 0 := by
      simpa [ipResidual] using congrArg (· i) (congrArg (fun x ↦ x.2.2) hr)
    have h2' : -μ1 i * ipConstraintUpper lam1 u i = 1 / t := by linarith
    have h3' : -μ2 i * ipConstraintLower lam1 u i = 1 / t := by linarith
    calc -ipConstraintUpper lam1 u i * μ1 i - ipConstraintLower lam1 u i * μ2 i
        = (-μ1 i * ipConstraintUpper lam1 u i) + (-μ2 i * ipConstraintLower lam1 u i) := by ring
      _ = 2 / t := by rw [h2', h3']; ring
  simp_rw [hterm]; simp; ring
/-- **Surrogate duality gap suboptimality bound.** -/
theorem dualQuadObjective_sub_le_surrogateDualityGap {n m p : ℕ} (Y : EuclideanSpace ℝ (Fin n)) (X :
    Matrix (Fin n) (Fin p) ℝ) (Γ : Matrix (Fin m) (Fin p) ℝ) {lam1 : ℝ} (hlam1 : 0 ≤ lam1) (lam2 :
    ℝ) {u μ1 μ2 : EuclideanSpace ℝ (Fin m)} (hstat : (dualGramMatrix X Γ lam2).toEuclideanLin u -
    dualLinearVec Y X Γ lam2 + μ1 - μ2 = 0) (hfeas : ∀ i : Fin m, ipConstraintUpper lam1 u i ≤ 0 ∧
    ipConstraintLower lam1 u i ≤ 0 ∧ 0 ≤ μ1 i ∧ 0 ≤ μ2 i) {v : EuclideanSpace ℝ (Fin m)} (hv :
    linftyNorm v ≤ lam1) : dualQuadObjective Y X Γ lam2 u - dualQuadObjective Y X Γ lam2 v ≤
    surrogateDualityGap lam1 u μ1 μ2 := by
  let Q := dualGramMatrix X Γ lam2; let b := dualLinearVec Y X Γ lam2
  have hv_con := (ipConstraints_nonpos_iff_linftyNorm_le hlam1 v).mpr hv
  have hgrad : Q.toEuclideanLin u - b = μ2 - μ1 := by
    ext i; have hi := congrArg (· i) hstat
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.zero_apply] at hi ⊢; linarith
  have hinner_ge : -surrogateDualityGap lam1 u μ1 μ2 ≤ ⟪Q.toEuclideanLin u - b, v - u⟫_ℝ := by
    rw [hgrad, surrogateDualityGap_eq_sum, ← Finset.sum_neg_distrib]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    obtain ⟨_, _, hμ1, hμ2⟩ := hfeas i; obtain ⟨hvf1, hvf2⟩ := hv_con i
    simp only [PiLp.sub_apply, ipConstraintUpper_apply, ipConstraintLower_apply] at hvf1 hvf2 ⊢
    nlinarith
  have hpsd : 0 ≤ ⟪v - u, Q.toEuclideanLin (v - u)⟫_ℝ := (mul_nonneg (gammaMin_nonneg_of_posSemidef
    (posSemidef_dualGramMatrix X Γ lam2)) (sq_nonneg ‖v - u‖)).trans (gammaMin_mul_norm_sq_le_inner
    (isHermitian_dualGramMatrix X Γ lam2) (v - u))
  have hexp := dualQuadObjective_sub_eq Y X Γ lam2 u v; linarith
/-- **Global dual optimality of KKT points.** -/
theorem isMinOn_dualQuadObjective_of_isDualKKTPoint {n m p : ℕ} (Y : EuclideanSpace ℝ (Fin n)) (X :
    Matrix (Fin n) (Fin p) ℝ) (Γ : Matrix (Fin m) (Fin p) ℝ) {lam1 : ℝ} (hlam1 : 0 ≤ lam1) (lam2 :
    ℝ) {u μ1 μ2 : EuclideanSpace ℝ (Fin m)} (hkkt : IsDualKKTPoint (dualGramMatrix X Γ lam2)
    (dualLinearVec Y X Γ lam2) lam1 u μ1 μ2) : linftyNorm u ≤ lam1 ∧ surrogateDualityGap lam1 u μ1
    μ2 = 0 ∧ IsMinOn (dualQuadObjective Y X Γ lam2) {v | linftyNorm v ≤ lam1} u := by
  obtain ⟨hstat, hfeas, hcomp⟩ := (isDualKKTPoint_def _ _ lam1 u μ1 μ2).mp hkkt
  have hu_box : linftyNorm u ≤ lam1 := (ipConstraints_nonpos_iff_linftyNorm_le hlam1 u).mp fun i ↦
    ⟨(hfeas i).1, (hfeas i).2.1⟩
  have hgap0 : surrogateDualityGap lam1 u μ1 μ2 = 0 := by
    rw [surrogateDualityGap_eq_sum]
    exact Finset.sum_eq_zero fun i _ ↦ by obtain ⟨hc1, hc2⟩ := hcomp i; nlinarith
  refine ⟨hu_box, hgap0, fun v hv ↦ ?_⟩
  have hsub := dualQuadObjective_sub_le_surrogateDualityGap Y X Γ hlam1 lam2 hstat hfeas hv
  change dualQuadObjective Y X Γ lam2 u ≤ dualQuadObjective Y X Γ lam2 v; linarith
/-- **Asymptotic KKT optimality as `1 / t → 0` and `r_t → 0`.** -/
theorem isDualKKTPoint_of_tendsto_ipResidual_zero {m : ℕ} (Q : Matrix (Fin m) (Fin m) ℝ) (b :
    EuclideanSpace ℝ (Fin m)) (lam1 : ℝ) {tSeq : ℕ → ℝ} {uSeq μ1Seq μ2Seq : ℕ → EuclideanSpace ℝ
    (Fin m)} {u μ1 μ2 : EuclideanSpace ℝ (Fin m)} (hfeas : ∀ k : ℕ, IsStrictlyIPFeasible lam1 (uSeq
    k) (μ1Seq k) (μ2Seq k)) (hu : Filter.Tendsto uSeq Filter.atTop (nhds u)) (hμ1 : Filter.Tendsto
    μ1Seq Filter.atTop (nhds μ1)) (hμ2 : Filter.Tendsto μ2Seq Filter.atTop (nhds μ2)) (ht :
    Filter.Tendsto (fun k ↦ 1 / tSeq k) Filter.atTop (nhds 0)) (hr : Filter.Tendsto (fun k ↦
    ipResidual Q b lam1 (tSeq k) (uSeq k) (μ1Seq k) (μ2Seq k)) Filter.atTop (nhds 0)) :
    IsDualKKTPoint Q b lam1 u μ1 μ2 := by
  rw [isDualKKTPoint_def]
  have hci : ∀ i : Fin m, Continuous fun w : EuclideanSpace ℝ (Fin m) ↦ w i := fun i ↦
    (continuous_apply i).comp (PiLp.continuous_ofLp 2 _); refine ⟨?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · have hQ := (Q.toEuclideanLin.toContinuousLinearMap.continuous.tendsto u).comp hu
    exact tendsto_nhds_unique (((hQ.sub tendsto_const_nhds).add hμ1).sub hμ2)
      ((continuous_fst.tendsto 0).comp hr)
  · have hui := ((hci i).tendsto u).comp hu
    refine ⟨?_, ?_, ge_of_tendsto (((hci i).tendsto μ1).comp hμ1) (Filter.Eventually.of_forall fun k
      ↦ le_of_lt (hfeas k i).2.2.1), ge_of_tendsto (((hci i).tendsto μ2).comp hμ2)
      (Filter.Eventually.of_forall fun k ↦ le_of_lt (hfeas k i).2.2.2)⟩
    · simpa [ipConstraintUpper_apply] using le_of_tendsto (hui.sub tendsto_const_nhds)
        (Filter.Eventually.of_forall fun k ↦ le_of_lt (hfeas k i).1)
    · simpa [ipConstraintLower_apply] using le_of_tendsto (hui.neg.sub tendsto_const_nhds)
        (Filter.Eventually.of_forall fun k ↦ le_of_lt (hfeas k i).2.1)
  · have hui := ((hci i).tendsto u).comp hu
    have hμ1i := ((hci i).tendsto μ1).comp hμ1; have hμ2i := ((hci i).tendsto μ2).comp hμ2
    have hr2i : Filter.Tendsto (fun k ↦ -μ1Seq k i * (uSeq k i - lam1) - 1 / tSeq k) Filter.atTop
      (nhds 0) := ((((hci i).comp (continuous_fst.comp continuous_snd)).tendsto 0).comp hr).congr
      fun k ↦ by simp [ipResidual]
    have hr3i : Filter.Tendsto (fun k ↦ -μ2Seq k i * (-uSeq k i - lam1) - 1 / tSeq k) Filter.atTop
      (nhds 0) := ((((hci i).comp (continuous_snd.comp continuous_snd)).tendsto 0).comp hr).congr
      fun k ↦ by simp [ipResidual]
    have heq2 := tendsto_nhds_unique ((hμ1i.neg.mul (hui.sub tendsto_const_nhds)).sub ht) hr2i
    have heq3 := tendsto_nhds_unique ((hμ2i.neg.mul (hui.neg.sub tendsto_const_nhds)).sub ht) hr3i
    exact ⟨by simp only [ipConstraintUpper_apply]; linarith,
      by simp only [ipConstraintLower_apply]; linarith⟩

/-! ### 2. Schur-Complement Newton System, Positive Definiteness & Exact Equivalence -/

/-- Reduced Schur-complement Newton matrix `Q - diag(μ₁ / f₁(u)) - diag(μ₂ / f₂(u))`. -/
noncomputable def ipSchurMatrix {m : ℕ} (Q : Matrix (Fin m) (Fin m) ℝ) (lam1 : ℝ) (u μ1 μ2 :
  EuclideanSpace ℝ (Fin m)) : Matrix (Fin m) (Fin m) ℝ := Q - Matrix.diagonal (fun i ↦ μ1 i /
  ipConstraintUpper lam1 u i) - Matrix.diagonal (fun i ↦ μ2 i / ipConstraintLower lam1 u i)
theorem ipSchurMatrix_def {m : ℕ} (Q : Matrix (Fin m) (Fin m) ℝ) (lam1 : ℝ) (u μ1 μ2 :
    EuclideanSpace ℝ (Fin m)) : ipSchurMatrix Q lam1 u μ1 μ2 = Q - Matrix.diagonal (fun i ↦ μ1 i /
    ipConstraintUpper lam1 u i) - Matrix.diagonal (fun i ↦ μ2 i / ipConstraintLower lam1 u i) := by
  rfl
/-- **Strict positive definiteness of `ipSchurMatrix`.** -/
theorem posDef_ipSchurMatrix {m : ℕ} {Q : Matrix (Fin m) (Fin m) ℝ} (hQ : Q.PosSemidef) {lam1 : ℝ}
    {u μ1 μ2 : EuclideanSpace ℝ (Fin m)} (hfeas : IsStrictlyIPFeasible lam1 u μ1 μ2) :
    (ipSchurMatrix Q lam1 u μ1 μ2).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  have hd : ∀ v : Fin m → ℝ, (Matrix.diagonal v).IsHermitian := fun v ↦ Matrix.IsHermitian.ext fun i
    j ↦ by by_cases h : i = j <;> simp [h, Ne.symm]
  refine ⟨by rw [ipSchurMatrix_def]; exact (hQ.isHermitian.sub (hd _)).sub (hd _), fun x hx ↦ ?_⟩
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
  have hQ_nn : 0 ≤ star x ⬝ᵥ (Q *ᵥ x) := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hQ).2 x
  have hdiag_pos : ∀ i : Fin m, 0 < -(μ1 i / ipConstraintUpper lam1 u i) - (μ2 i / ipConstraintLower
    lam1 u i) := fun i ↦ by
    obtain ⟨hf1, hf2, hμ1, hμ2⟩ := hfeas i
    linarith [div_neg_of_pos_of_neg hμ1 hf1, div_neg_of_pos_of_neg hμ2 hf2]
  have hexp : star x ⬝ᵥ (ipSchurMatrix Q lam1 u μ1 μ2 *ᵥ x) = star x ⬝ᵥ (Q *ᵥ x) + ∑ i : Fin m,
    (-(μ1 i / ipConstraintUpper lam1 u i) - (μ2 i / ipConstraintLower lam1 u i)) * x i ^ 2 := by
    rw [ipSchurMatrix_def, Matrix.sub_mulVec, Matrix.sub_mulVec, dotProduct_sub, dotProduct_sub]
    simp only [star_trivial, dotProduct, Matrix.mulVec_diagonal]
    rw [sub_sub, sub_eq_add_neg, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hsum_pos : 0 < ∑ i : Fin m, (-(μ1 i / ipConstraintUpper lam1 u i) - (μ2 i / ipConstraintLower
    lam1 u i)) * x i ^ 2 := lt_of_lt_of_le (mul_pos (hdiag_pos i₀) (sq_pos_of_ne_zero hi₀))
    (Finset.single_le_sum (fun i _ ↦ mul_nonneg (le_of_lt (hdiag_pos i)) (sq_nonneg _))
    (Finset.mem_univ i₀)); linarith
theorem isUnit_ipSchurMatrix {m : ℕ} {Q : Matrix (Fin m) (Fin m) ℝ} (hQ : Q.PosSemidef) {lam1 : ℝ}
  {u μ1 μ2 : EuclideanSpace ℝ (Fin m)} (hfeas : IsStrictlyIPFeasible lam1 u μ1 μ2) : IsUnit
  (ipSchurMatrix Q lam1 u μ1 μ2) := (posDef_ipSchurMatrix hQ hfeas).isUnit
/-- Continuous linear map `∇r_t(u, μ₁, μ₂)` representing the Fréchet derivative of `ipResidual`. -/
noncomputable def ipJacobianLinearMap {m : ℕ} (Q : Matrix (Fin m) (Fin m) ℝ) (lam1 : ℝ)
    (u μ1 μ2 : EuclideanSpace ℝ (Fin m)) :
    (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) →L[ℝ]
      (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun d ↦ (Q.toEuclideanLin d.1 + d.2.1 - d.2.2,
        WithLp.toLp 2 (fun i ↦ -μ1 i * d.1 i - ipConstraintUpper lam1 u i * d.2.1 i),
        WithLp.toLp 2 (fun i ↦ μ2 i * d.1 i - ipConstraintLower lam1 u i * d.2.2 i))
      map_add' := fun x y ↦ Prod.ext (by simp only [Prod.fst_add, Prod.snd_add, map_add]; abel)
        (Prod.ext (by ext i; simp; ring) (by ext i; simp; ring))
      map_smul' := fun c x ↦ Prod.ext
        (by simp only [Prod.smul_fst, Prod.smul_snd, map_smul, RingHom.id_apply, smul_sub,
          smul_add]) (Prod.ext (by ext i; simp; ring) (by ext i; simp; ring)) }
@[simp] theorem ipJacobianLinearMap_apply {m : ℕ} (Q : Matrix (Fin m) (Fin m) ℝ) (lam1 : ℝ) (u μ1 μ2
    du dμ1 dμ2 : EuclideanSpace ℝ (Fin m)) : ipJacobianLinearMap Q lam1 u μ1 μ2 (du, dμ1, dμ2) =
    (Q.toEuclideanLin du + dμ1 - dμ2, WithLp.toLp 2 (fun i ↦ -μ1 i * du i - ipConstraintUpper lam1 u
    i * dμ1 i), WithLp.toLp 2 (fun i ↦ μ2 i * du i - ipConstraintLower lam1 u i * dμ2 i)) := by rfl
private lemma norm_hadamard_le {m : ℕ} (x y : EuclideanSpace ℝ (Fin m)) : ‖WithLp.toLp 2 (fun i :
    Fin m ↦ x i * y i)‖ ≤ ‖x‖ * ‖y‖ := by
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  conv_lhs => rw [PiLp.norm_sq_eq_of_L2]
  conv_rhs => rw [mul_pow]; arg 2; rw [PiLp.norm_sq_eq_of_L2]
  rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
  have hxi : |x i| ≤ ‖x‖ := (abs_apply_le_linftyNorm x i).trans (linftyNorm_le_norm x)
  simp only [Real.norm_eq_abs, abs_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hxi 2) (sq_nonneg _)
private lemma schur_dual_coord_iff {a f du dμ t : ℝ} (hf : f ≠ 0) (s : ℝ) : s * a * du - f * dμ =
    -(-a * f - 1 / t) ↔ dμ = -(((-s * a) / f) * du + a + 1 / (t * f)) := by
  constructor <;> intro h
  · apply mul_left_cancel₀ hf
    have hc : f * -(((-s * a) / f) * du + a + 1 / (t * f)) = s * a * du - a * f - 1 / t := by
      field_simp [hf]; ring
    linarith
  · rw [h]; field_simp [hf]; ring
section SchurNewton
variable {m : ℕ} (Q : Matrix (Fin m) (Fin m) ℝ) (b : EuclideanSpace ℝ (Fin m))
/-- **Exact Fréchet derivative of `ipResidual`.** -/
theorem hasFDerivAt_ipResidual (lam1 t : ℝ) (u μ1 μ2 : EuclideanSpace ℝ (Fin m)) : HasFDerivAt (fun
    z : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) ↦ ipResidual
    Q b lam1 t z.1 z.2.1 z.2.2) (ipJacobianLinearMap Q lam1 u μ1 μ2) (u, μ1, μ2) := by
  rw [hasFDerivAt_iff_tendsto]
  refine squeeze_zero (fun _ ↦ by positivity) (fun z ↦ ?_) (tendsto_norm_sub_self (u, μ1, μ2))
  let du := z.1 - u; let dμ1 := z.2.1 - μ1; let dμ2 := z.2.2 - μ2
  have hrem : ipResidual Q b lam1 t z.1 z.2.1 z.2.2 - ipResidual Q b lam1 t u μ1 μ2 -
    ipJacobianLinearMap Q lam1 u μ1 μ2 (z - (u, μ1, μ2)) = (0, WithLp.toLp 2 (fun i ↦ -dμ1 i * du
    i), WithLp.toLp 2 (fun i ↦ dμ2 i * du i)) := by
    have hz : z - (u, μ1, μ2) = (du, dμ1, dμ2) := rfl; rw [hz, ipJacobianLinearMap_apply]
    refine Prod.ext (by simp only [ipResidual, Prod.fst_sub, du, dμ1, dμ2, map_sub]; abel) (Prod.ext
      (by ext i; simp [ipResidual, du, dμ1]; ring) (by ext i; simp [ipResidual, du, dμ2]; ring))
  have hdu : ‖du‖ ≤ ‖z - (u, μ1, μ2)‖ := le_max_left _ _
  have hdμ1 : ‖dμ1‖ ≤ ‖z - (u, μ1, μ2)‖ := (le_max_left _ _).trans (le_max_right _ _)
  have hdμ2 : ‖dμ2‖ ≤ ‖z - (u, μ1, μ2)‖ := (le_max_right _ _).trans (le_max_right _ _)
  have hq1 : ‖WithLp.toLp 2 (fun i ↦ -dμ1 i * du i)‖ ≤ ‖z - (u, μ1, μ2)‖ ^ 2 := by
    rw [show (WithLp.toLp 2 fun i ↦ -dμ1 i * du i) = WithLp.toLp 2 (fun i ↦ (-dμ1) i * du i) from
      rfl, sq]
    exact (norm_hadamard_le (-dμ1) du).trans
      ((norm_neg dμ1).symm ▸ mul_le_mul hdμ1 hdu (norm_nonneg _) (norm_nonneg _))
  have hq2 : ‖WithLp.toLp 2 (fun i ↦ dμ2 i * du i)‖ ≤ ‖z - (u, μ1, μ2)‖ ^ 2 := by
    rw [sq]; exact (norm_hadamard_le dμ2 du).trans (mul_le_mul hdμ2 hdu (norm_nonneg _) (norm_nonneg
      _))
  have hrem_norm : ‖ipResidual Q b lam1 t z.1 z.2.1 z.2.2 - ipResidual Q b lam1 t u μ1 μ2 -
    ipJacobianLinearMap Q lam1 u μ1 μ2 (z - (u, μ1, μ2))‖ ≤ ‖z - (u, μ1, μ2)‖ ^ 2 := by
    rw [hrem, Prod.norm_mk, Prod.norm_mk, norm_zero]; exact max_le (sq_nonneg _) (max_le hq1 hq2)
  by_cases h0 : ‖z - (u, μ1, μ2)‖ = 0
  · simp [h0]
  · exact (mul_le_mul_of_nonneg_left hrem_norm (inv_nonneg.mpr (norm_nonneg _))).trans_eq (by rw
      [sq, inv_mul_cancel_left₀ h0])
/-- Predicate encoding the three Schur-complement update equations for `(Δu, Δμ₁, Δμ₂)`. -/
def IsIPSchurSolution (lam1 t : ℝ) (u μ1 μ2 du dμ1 dμ2 : EuclideanSpace ℝ (Fin m)) : Prop :=
  (ipSchurMatrix Q lam1 u μ1 μ2).toEuclideanLin du = WithLp.toLp 2 (fun i ↦ -((Q.toEuclideanLin u) i
  - b i - 1 / (t * ipConstraintUpper lam1 u i) + 1 / (t * ipConstraintLower lam1 u i))) ∧ dμ1 =
  WithLp.toLp 2 (fun i ↦ -((μ1 i / ipConstraintUpper lam1 u i) * du i + μ1 i + 1 / (t *
  ipConstraintUpper lam1 u i))) ∧ dμ2 = WithLp.toLp 2 (fun i ↦ -(-(μ2 i / ipConstraintLower lam1 u
  i) * du i + μ2 i + 1 / (t * ipConstraintLower lam1 u i)))
theorem isIPSchurSolution_def (lam1 t : ℝ) (u μ1 μ2 du dμ1 dμ2 : EuclideanSpace ℝ (Fin m)) :
    IsIPSchurSolution Q b lam1 t u μ1 μ2 du dμ1 dμ2 ↔ (ipSchurMatrix Q lam1 u μ1 μ2).toEuclideanLin
    du = WithLp.toLp 2 (fun i ↦ -((Q.toEuclideanLin u) i - b i - 1 / (t * ipConstraintUpper lam1 u
    i) + 1 / (t * ipConstraintLower lam1 u i))) ∧ dμ1 = WithLp.toLp 2 (fun i ↦ -((μ1 i /
    ipConstraintUpper lam1 u i) * du i + μ1 i + 1 / (t * ipConstraintUpper lam1 u i))) ∧ dμ2 =
    WithLp.toLp 2 (fun i ↦ -(-(μ2 i / ipConstraintLower lam1 u i) * du i + μ2 i + 1 / (t *
    ipConstraintLower lam1 u i))) := by rfl
/-- **Exact algebraic equivalence between `∇r_t Δz = -r_t` and the Schur-complement system.** -/
theorem fderiv_ipResidual_eq_neg_iff_isIPSchurSolution (lam1 t : ℝ) {u μ1 μ2 : EuclideanSpace ℝ (Fin
    m)} (hf1 : ∀ i : Fin m, ipConstraintUpper lam1 u i < 0) (hf2 : ∀ i : Fin m, ipConstraintLower
    lam1 u i < 0) (du dμ1 dμ2 : EuclideanSpace ℝ (Fin m)) : fderiv ℝ (fun z : EuclideanSpace ℝ (Fin
    m) × EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) ↦ ipResidual Q b lam1 t z.1 z.2.1
    z.2.2) (u, μ1, μ2) (du, dμ1, dμ2) = -ipResidual Q b lam1 t u μ1 μ2 ↔ IsIPSchurSolution Q b lam1
    t u μ1 μ2 du dμ1 dμ2 := by
  rw [(hasFDerivAt_ipResidual Q b lam1 t u μ1 μ2).fderiv, ipJacobianLinearMap_apply,
    isIPSchurSolution_def, Prod.ext_iff, Prod.ext_iff]
  have hschur_coord : ∀ i : Fin m, (ipSchurMatrix Q lam1 u μ1 μ2).toEuclideanLin du i =
    (Q.toEuclideanLin du) i - (μ1 i / ipConstraintUpper lam1 u i) * du i - (μ2 i / ipConstraintLower
    lam1 u i) * du i := fun i ↦ by
    simp [ipSchurMatrix_def, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]
  have hmu1_iff : (WithLp.toLp 2 fun i ↦ -μ1 i * du i - ipConstraintUpper lam1 u i * dμ1 i) =
    (-ipResidual Q b lam1 t u μ1 μ2).2.1 ↔ dμ1 = WithLp.toLp 2 (fun i ↦ -((μ1 i / ipConstraintUpper
    lam1 u i) * du i + μ1 i + 1 / (t * ipConstraintUpper lam1 u i))) := by
    simp only [PiLp.ext_iff, ipResidual, Prod.snd_neg, Prod.fst_neg, PiLp.neg_apply]
    refine forall_congr' fun i ↦ ?_
    simpa using schur_dual_coord_iff (a := μ1 i) (du := du i) (dμ := dμ1 i) (t := t) (ne_of_lt (hf1
      i)) (-1)
  have hmu2_iff : (WithLp.toLp 2 fun i ↦ μ2 i * du i - ipConstraintLower lam1 u i * dμ2 i) =
    (-ipResidual Q b lam1 t u μ1 μ2).2.2 ↔ dμ2 = WithLp.toLp 2 (fun i ↦ -(-(μ2 i / ipConstraintLower
    lam1 u i) * du i + μ2 i + 1 / (t * ipConstraintLower lam1 u i))) := by
    simp only [PiLp.ext_iff, ipResidual, Prod.snd_neg, PiLp.neg_apply]
    refine forall_congr' fun i ↦ ?_
    simpa [neg_div] using schur_dual_coord_iff (a := μ2 i) (du := du i) (dμ := dμ2 i) (t := t)
      (ne_of_lt (hf2 i)) 1
  rw [hmu1_iff, hmu2_iff]; refine ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨?_, h2, h3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨?_, h2, h3⟩⟩
  · ext i; have h1i := congrArg (· i) h1; have h2i := congrArg (· i) h2
    have h3i := congrArg (· i) h3
    simp only [ipResidual, Prod.fst_neg, PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply] at h1i
    change dμ1 i = _ at h2i; change dμ2 i = _ at h3i; rw [hschur_coord i]
    change _ = -((Q.toEuclideanLin u) i - b i - 1 / (t * ipConstraintUpper lam1 u i) + 1 / (t *
      ipConstraintLower lam1 u i)); linarith
  · ext i; have h1i := congrArg (· i) h1; have h2i := congrArg (· i) h2
    have h3i := congrArg (· i) h3; rw [hschur_coord i] at h1i
    change _ = -((Q.toEuclideanLin u) i - b i - 1 / (t * ipConstraintUpper lam1 u i) + 1 / (t *
      ipConstraintLower lam1 u i)) at h1i; change dμ1 i = _ at h2i; change dμ2 i = _ at h3i
    simp only [ipResidual, Prod.fst_neg, PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply]; linarith
/-- Explicit Schur-complement Newton direction `(Δu, Δμ₁, Δμ₂)` computed via `(ipSchurMatrix)⁻¹`. -/
noncomputable def ipNewtonDir (lam1 t : ℝ) (u μ1 μ2 : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) :=
  let rhs : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (fun i ↦ -((Q.toEuclideanLin u) i - b i -
    1 / (t * ipConstraintUpper lam1 u i) + 1 / (t * ipConstraintLower lam1 u i)))
  let du : EuclideanSpace ℝ (Fin m) := (ipSchurMatrix Q lam1 u μ1 μ2)⁻¹.toEuclideanLin rhs
  (du, WithLp.toLp 2 (fun i ↦ -((μ1 i / ipConstraintUpper lam1 u i) * du i + μ1 i +
      1 / (t * ipConstraintUpper lam1 u i))),
    WithLp.toLp 2 (fun i ↦ -(-(μ2 i / ipConstraintLower lam1 u i) * du i + μ2 i +
      1 / (t * ipConstraintLower lam1 u i))))
theorem ipNewtonDir_def (lam1 t : ℝ) (u μ1 μ2 : EuclideanSpace ℝ (Fin m)) :
    ipNewtonDir Q b lam1 t u μ1 μ2 =
      let rhs : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (fun i ↦ -((Q.toEuclideanLin u) i - b i -
        1 / (t * ipConstraintUpper lam1 u i) + 1 / (t * ipConstraintLower lam1 u i)))
      let du : EuclideanSpace ℝ (Fin m) := (ipSchurMatrix Q lam1 u μ1 μ2)⁻¹.toEuclideanLin rhs
      (du, WithLp.toLp 2 (fun i ↦ -((μ1 i / ipConstraintUpper lam1 u i) * du i + μ1 i +
          1 / (t * ipConstraintUpper lam1 u i))),
        WithLp.toLp 2 (fun i ↦ -(-(μ2 i / ipConstraintLower lam1 u i) * du i + μ2 i +
          1 / (t * ipConstraintLower lam1 u i)))) := by rfl
end SchurNewton
/-- **Existence and uniqueness of the Schur-complement / Newton search direction.** -/
theorem existsUnique_isIPSchurSolution {m : ℕ} {Q : Matrix (Fin m) (Fin m) ℝ} (hQ : Q.PosSemidef) (b
    : EuclideanSpace ℝ (Fin m)) {lam1 : ℝ} (t : ℝ) {u μ1 μ2 : EuclideanSpace ℝ (Fin m)} (hfeas :
    IsStrictlyIPFeasible lam1 u μ1 μ2) :
    let d := ipNewtonDir Q b lam1 t u μ1 μ2
    IsIPSchurSolution Q b lam1 t u μ1 μ2 d.1 d.2.1 d.2.2 ∧ ∀ du dμ1 dμ2 : EuclideanSpace ℝ (Fin m),
      IsIPSchurSolution Q b lam1 t u μ1 μ2 du dμ1 dμ2 → (du, dμ1, dμ2) = d := by
  intro d; let H := ipSchurMatrix Q lam1 u μ1 μ2
  have hdet : IsUnit H.det := (Matrix.isUnit_iff_isUnit_det H).mp (isUnit_ipSchurMatrix hQ hfeas)
  have hmul_inv : H * H⁻¹ = 1 := Matrix.mul_nonsing_inv H hdet
  have hinv_mul : H⁻¹ * H = 1 := Matrix.nonsing_inv_mul H hdet
  refine ⟨(isIPSchurSolution_def Q b lam1 t u μ1 μ2 d.1 d.2.1 d.2.2).mpr ⟨by
      ext i; simp [d, ipNewtonDir, H, Matrix.toLpLin_apply, Matrix.mulVec_mulVec, hmul_inv],
    rfl, rfl⟩, fun du dμ1 dμ2 h' ↦ ?_⟩
  obtain ⟨hdu, hdμ1, hdμ2⟩ := (isIPSchurSolution_def Q b lam1 t u μ1 μ2 du dμ1 dμ2).mp h'
  have hdu_eq : du = d.1 := by
    dsimp only [d, ipNewtonDir]; rw [← hdu]; ext i
    simp [H, Matrix.toLpLin_apply, Matrix.mulVec_mulVec, hinv_mul]
  subst hdu_eq; exact Prod.ext rfl (Prod.ext hdμ1 hdμ2)

/-! ### 3. Dual Step-Size Cap, Backtracking Line Search & Algorithm 2 Iteration -/

/-- Dual nonnegativity step-size cap `s_max ∈ (0, 1]`. -/
noncomputable def ipMaxDualStep {m : ℕ} (μ1 μ2 dμ1 dμ2 : EuclideanSpace ℝ (Fin m)) : ℝ := (({1} :
  Finset ℝ) ∪ (@Finset.filter (Fin m) (fun i ↦ dμ1 i < 0) (fun _ ↦ Classical.propDecidable _)
  Finset.univ).image (fun i ↦ -μ1 i / dμ1 i) ∪ (@Finset.filter (Fin m) (fun i ↦ dμ2 i < 0) (fun _ ↦
  Classical.propDecidable _) Finset.univ).image (fun i ↦ -μ2 i / dμ2 i)).min' (by simp)
theorem ipMaxDualStep_def {m : ℕ} (μ1 μ2 dμ1 dμ2 : EuclideanSpace ℝ (Fin m)) : ipMaxDualStep μ1 μ2
    dμ1 dμ2 = (({1} : Finset ℝ) ∪ (@Finset.filter (Fin m) (fun i ↦ dμ1 i < 0) (fun _ ↦
    Classical.propDecidable _) Finset.univ).image (fun i ↦ -μ1 i / dμ1 i) ∪ (@Finset.filter (Fin m)
    (fun i ↦ dμ2 i < 0) (fun _ ↦ Classical.propDecidable _) Finset.univ).image (fun i ↦ -μ2 i / dμ2
    i)).min' (by simp) := by rfl
theorem ipMaxDualStep_le_one {m : ℕ} (μ1 μ2 dμ1 dμ2 : EuclideanSpace ℝ (Fin m)) : ipMaxDualStep μ1
    μ2 dμ1 dμ2 ≤ 1 := by unfold ipMaxDualStep; exact Finset.min'_le _ _ (by simp)
theorem ipMaxDualStep_le_neg_div_left {m : ℕ} (μ1 μ2 dμ1 dμ2 : EuclideanSpace ℝ (Fin m)) {i : Fin m}
    (hi : dμ1 i < 0) : ipMaxDualStep μ1 μ2 dμ1 dμ2 ≤ -μ1 i / dμ1 i := by
  unfold ipMaxDualStep; apply Finset.min'_le; simp only [Finset.mem_union, Finset.mem_image,
    Finset.mem_filter, Finset.mem_univ, true_and]; exact Or.inl (Or.inr ⟨i, hi, rfl⟩)
theorem ipMaxDualStep_le_neg_div_right {m : ℕ} (μ1 μ2 dμ1 dμ2 : EuclideanSpace ℝ (Fin m)) {i : Fin
    m} (hi : dμ2 i < 0) : ipMaxDualStep μ1 μ2 dμ1 dμ2 ≤ -μ2 i / dμ2 i := by
  unfold ipMaxDualStep; apply Finset.min'_le; simp only [Finset.mem_union, Finset.mem_image,
    Finset.mem_filter, Finset.mem_univ, true_and]; exact Or.inr ⟨i, hi, rfl⟩
theorem ipMaxDualStep_pos {m : ℕ} {μ1 μ2 : EuclideanSpace ℝ (Fin m)} (hμ : ∀ i : Fin m, 0 < μ1 i ∧ 0
    < μ2 i) (dμ1 dμ2 : EuclideanSpace ℝ (Fin m)) : 0 < ipMaxDualStep μ1 μ2 dμ1 dμ2 := by
  unfold ipMaxDualStep; rw [Finset.lt_min'_iff]; intro r hr
  simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and] at hr
  rcases hr with (rfl | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩
  · exact zero_lt_one
  · exact div_pos_of_neg_of_neg (neg_neg_of_pos (hμ i).1) hi
  · exact div_pos_of_neg_of_neg (neg_neg_of_pos (hμ i).2) hi
private lemma step_lin_le_and_lt {a d s M : ℝ} (ha : 0 < a) (hs0 : 0 ≤ s) (hcap : d < 0 → M ≤ -a /
    d) : (s ≤ M → 0 ≤ a + s * d) ∧ (s < M → 0 < a + s * d) := by
  refine ⟨fun hs ↦ ?_, fun hs ↦ ?_⟩ <;> by_cases hd : d < 0
  · have hm := mul_le_mul_of_nonpos_right (hs.trans (hcap hd)) (le_of_lt hd)
    rw [div_mul_cancel₀ _ (ne_of_lt hd)] at hm; linarith
  · nlinarith [not_lt.mp hd]
  · have hm := mul_lt_mul_of_neg_right (hs.trans_le (hcap hd)) hd
    rw [div_mul_cancel₀ _ (ne_of_lt hd)] at hm; linarith
  · nlinarith [not_lt.mp hd]
theorem ipMaxDualStep_dual_nonneg_and_pos {m : ℕ} {μ1 μ2 : EuclideanSpace ℝ (Fin m)} (hμ : ∀ i : Fin
    m, 0 < μ1 i ∧ 0 < μ2 i) (dμ1 dμ2 : EuclideanSpace ℝ (Fin m)) : (∀ {s : ℝ}, 0 ≤ s → s ≤
    ipMaxDualStep μ1 μ2 dμ1 dμ2 → ∀ i : Fin m, 0 ≤ (μ1 + s • dμ1) i ∧ 0 ≤ (μ2 + s • dμ2) i) ∧ (∀ {s
    : ℝ}, 0 ≤ s → s < ipMaxDualStep μ1 μ2 dμ1 dμ2 → ∀ i : Fin m, 0 < (μ1 + s • dμ1) i ∧ 0 < (μ2 + s
    • dμ2) i) := by
  refine ⟨fun {s} hs0 hs i ↦ ⟨?_, ?_⟩, fun {s} hs0 hs i ↦ ⟨?_, ?_⟩⟩ <;> simp only [PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul]
  · exact (step_lin_le_and_lt (hμ i).1 hs0 (ipMaxDualStep_le_neg_div_left μ1 μ2 dμ1 dμ2)).1 hs
  · exact (step_lin_le_and_lt (hμ i).2 hs0 (ipMaxDualStep_le_neg_div_right μ1 μ2 dμ1 dμ2)).1 hs
  · exact (step_lin_le_and_lt (hμ i).1 hs0 (ipMaxDualStep_le_neg_div_left μ1 μ2 dμ1 dμ2)).2 hs
  · exact (step_lin_le_and_lt (hμ i).2 hs0 (ipMaxDualStep_le_neg_div_right μ1 μ2 dμ1 dμ2)).2 hs
private lemma ipTripleNorm_add_le {m : ℕ} (x y : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)
    × EuclideanSpace ℝ (Fin m)) : ipTripleNorm (x + y) ≤ ipTripleNorm x + ipTripleNorm y := by
  have hcs : ‖x.1‖ * ‖y.1‖ + ‖x.2.1‖ * ‖y.2.1‖ + ‖x.2.2‖ * ‖y.2.2‖ ≤ ipTripleNorm x * ipTripleNorm y
    := by
    refine le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      ?_
    rw [mul_pow, ipTripleNorm_def, ipTripleNorm_def, Real.sq_sqrt (by positivity), Real.sq_sqrt (by
      positivity)]
    nlinarith [sq_nonneg (‖x.1‖ * ‖y.2.1‖ - ‖x.2.1‖ * ‖y.1‖), sq_nonneg (‖x.1‖ * ‖y.2.2‖ - ‖x.2.2‖ *
      ‖y.1‖), sq_nonneg (‖x.2.1‖ * ‖y.2.2‖ - ‖x.2.2‖ * ‖y.2.1‖)]
  have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x.1 y.1) 2
  have h2 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x.2.1 y.2.1) 2
  have h3 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x.2.2 y.2.2) 2
  have hrx : ‖x.1‖ ^ 2 + ‖x.2.1‖ ^ 2 + ‖x.2.2‖ ^ 2 = ipTripleNorm x ^ 2 := (Real.sq_sqrt (by
    positivity)).symm
  have hry : ‖y.1‖ ^ 2 + ‖y.2.1‖ ^ 2 + ‖y.2.2‖ ^ 2 = ipTripleNorm y ^ 2 := (Real.sq_sqrt (by
    positivity)).symm
  rw [ipTripleNorm_def]
  exact Real.sqrt_le_iff.mpr ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), by
    change ‖x.1 + y.1‖ ^ 2 + ‖x.2.1 + y.2.1‖ ^ 2 + ‖x.2.2 + y.2.2‖ ^ 2 ≤ _; nlinarith⟩
private lemma ipTripleNorm_smul {m : ℕ} (c : ℝ) (x : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ
    (Fin m) × EuclideanSpace ℝ (Fin m)) : ipTripleNorm (c • x) = |c| * ipTripleNorm x := by
  simp only [ipTripleNorm_def, Prod.smul_fst, Prod.smul_snd, norm_smul, Real.norm_eq_abs, mul_pow]
  rw [show |c| ^ 2 * ‖x.1‖ ^ 2 + |c| ^ 2 * ‖x.2.1‖ ^ 2 + |c| ^ 2 * ‖x.2.2‖ ^ 2 =
    |c| ^ 2 * (‖x.1‖ ^ 2 + ‖x.2.1‖ ^ 2 + ‖x.2.2‖ ^ 2) by ring,
    Real.sqrt_mul (sq_nonneg |c|), Real.sqrt_sq (abs_nonneg c)]
section BacktrackAlg2
variable {m : ℕ} (Q : Matrix (Fin m) (Fin m) ℝ) (b : EuclideanSpace ℝ (Fin m))
private lemma ipResidual_along_newton_eq (lam1 t : ℝ) {u μ1 μ2 du dμ1 dμ2 : EuclideanSpace ℝ (Fin
    m)} (hf1 : ∀ i : Fin m, ipConstraintUpper lam1 u i < 0) (hf2 : ∀ i : Fin m, ipConstraintLower
    lam1 u i < 0) (hsol : IsIPSchurSolution Q b lam1 t u μ1 μ2 du dμ1 dμ2) (s : ℝ) : ipResidual Q b
    lam1 t (u + s • du) (μ1 + s • dμ1) (μ2 + s • dμ2) = (1 - s) • ipResidual Q b lam1 t u μ1 μ2 + (s
    ^ 2) • ((0 : EuclideanSpace ℝ (Fin m)), WithLp.toLp 2 (fun i ↦ -dμ1 i * du i), WithLp.toLp 2
    (fun i ↦ dμ2 i * du i)) := by
  have hlin := (fderiv_ipResidual_eq_neg_iff_isIPSchurSolution Q b lam1 t hf1 hf2 du dμ1 dμ2).mpr
    hsol
  rw [(hasFDerivAt_ipResidual Q b lam1 t u μ1 μ2).fderiv, ipJacobianLinearMap_apply] at hlin
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · ext i; have h1i := congrArg (· i) (congrArg Prod.fst hlin)
    simp only [ipResidual, Prod.fst_add, Prod.smul_fst, Prod.fst_neg, map_add, map_smul,
      PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.neg_apply, PiLp.zero_apply, smul_eq_mul]
      at h1i ⊢
    have hs1 : (Q.toEuclideanLin du) i = -((Q.toEuclideanLin u) i - b i + μ1 i - μ2 i) - dμ1 i + dμ2
      i := by linarith
    rw [hs1]; ring
  · ext i; have h2i := congrArg (· i) (congrArg (fun x ↦ x.2.1) hlin)
    simp only [ipResidual, Prod.snd_neg, Prod.fst_neg, PiLp.neg_apply] at h2i
    change -μ1 i * du i - ipConstraintUpper lam1 u i * dμ1 i = -(-μ1 i * ipConstraintUpper lam1 u i
      - 1 / t) at h2i; rw [ipConstraintUpper_apply] at h2i
    have h2eq : -μ1 i * du i - (u i - lam1) * dμ1 i = μ1 i * (u i - lam1) + 1 / t := by linarith
    simp only [ipResidual, Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst, PiLp.add_apply,
      PiLp.smul_apply, ipConstraintUpper_apply, smul_eq_mul]
    change -(μ1 i + s * dμ1 i) * (u i + s * du i - lam1) - 1 / t = (1 - s) * (-μ1 i * (u i - lam1) -
      1 / t) + s ^ 2 * (-dμ1 i * du i)
    calc -(μ1 i + s * dμ1 i) * (u i + s * du i - lam1) - 1 / t
        = -μ1 i * (u i - lam1) - 1 / t + s * (-μ1 i * du i - (u i - lam1) * dμ1 i) +
            s ^ 2 * (-dμ1 i * du i) := by ring
      _ = (1 - s) * (-μ1 i * (u i - lam1) - 1 / t) + s ^ 2 * (-dμ1 i * du i) := by rw [h2eq]; ring
  · ext i; have h3i := congrArg (· i) (congrArg (fun x ↦ x.2.2) hlin)
    simp only [ipResidual, Prod.snd_neg, PiLp.neg_apply] at h3i
    change μ2 i * du i - ipConstraintLower lam1 u i * dμ2 i = -(-μ2 i * ipConstraintLower lam1 u i -
      1 / t) at h3i; rw [ipConstraintLower_apply] at h3i
    have h3eq : μ2 i * du i - (-u i - lam1) * dμ2 i = μ2 i * (-u i - lam1) + 1 / t := by linarith
    simp only [ipResidual, Prod.snd_add, Prod.smul_snd, PiLp.add_apply, PiLp.smul_apply,
      ipConstraintLower_apply, smul_eq_mul]
    change -(μ2 i + s * dμ2 i) * (-(u i + s * du i) - lam1) - 1 / t = (1 - s) * (-μ2 i * (-u i -
      lam1) - 1 / t) + s ^ 2 * (dμ2 i * du i)
    calc -(μ2 i + s * dμ2 i) * (-(u i + s * du i) - lam1) - 1 / t
        = -μ2 i * (-u i - lam1) - 1 / t + s * (μ2 i * du i - (-u i - lam1) * dμ2 i) +
            s ^ 2 * (dμ2 i * du i) := by ring
      _ = (1 - s) * (-μ2 i * (-u i - lam1) - 1 / t) + s ^ 2 * (dμ2 i * du i) := by rw [h3eq]; ring
/-- **Exact directional derivative of `ipResidualNorm` along the Newton direction.** -/
theorem hasDerivAt_ipResidualNorm_newton (lam1 t : ℝ) {u μ1 μ2 du dμ1 dμ2 : EuclideanSpace ℝ (Fin
    m)} (hf1 : ∀ i : Fin m, ipConstraintUpper lam1 u i < 0) (hf2 : ∀ i : Fin m, ipConstraintLower
    lam1 u i < 0) (hsol : IsIPSchurSolution Q b lam1 t u μ1 μ2 du dμ1 dμ2) (hnz : ipResidual Q b
    lam1 t u μ1 μ2 ≠ 0) : HasDerivAt (fun s : ℝ ↦ ipResidualNorm Q b lam1 t (u + s • du) (μ1 + s •
    dμ1) (μ2 + s • dμ2)) (-ipResidualNorm Q b lam1 t u μ1 μ2) 0 := by
  let r₀ := ipResidual Q b lam1 t u μ1 μ2
  let q₂ : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (fun i ↦ -dμ1 i * du i)
  let q₃ : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (fun i ↦ dμ2 i * du i)
  let R := ipResidualNorm Q b lam1 t u μ1 μ2
  have hR_pos : 0 < R := lt_of_le_of_ne (ipResidualNorm_nonneg Q b lam1 t u μ1 μ2) (Ne.symm (mt
    ipResidualNorm_eq_zero_iff.mp hnz))
  have hR_sq : ‖r₀.1‖ ^ 2 + ‖r₀.2.1‖ ^ 2 + ‖r₀.2.2‖ ^ 2 = R ^ 2 := (Real.sq_sqrt (by
    positivity)).symm
  let φ : ℝ → ℝ := fun s ↦ (1 - s) ^ 2 * R ^ 2 + 2 * ((1 - s) * s ^ 2) * (⟪r₀.2.1, q₂⟫_ℝ + ⟪r₀.2.2,
    q₃⟫_ℝ) + s ^ 4 * (‖q₂‖ ^ 2 + ‖q₃‖ ^ 2)
  have hnorm_eq : ∀ s : ℝ, ipResidualNorm Q b lam1 t (u + s • du) (μ1 + s • dμ1) (μ2 + s • dμ2) =
    Real.sqrt (φ s) := by
    intro s; rw [ipResidualNorm_def, ipResidual_along_newton_eq Q b lam1 t hf1 hf2 hsol s,
      ipTripleNorm_def]; congr 1
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_zero, add_zero,
      norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_add_sq_real, inner_smul_left,
      inner_smul_right, RCLike.conj_to_real]; dsimp only [φ, r₀, q₂, q₃]; rw [← hR_sq]; ring
  have hφ0 : φ 0 = R ^ 2 := by simp [φ]
  have hid := hasDerivAt_id' (0 : ℝ)
  have hφ_deriv : HasDerivAt φ (-2 * R ^ 2) 0 := by
    convert (((((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub hid).pow 2).mul_const (R ^ 2)).add
      ((((((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub hid).mul (hid.pow 2)).const_mul 2)).mul_const
      (⟪r₀.2.1, q₂⟫_ℝ + ⟪r₀.2.2, q₃⟫_ℝ))).add ((hid.pow 4).mul_const (‖q₂‖ ^ 2 + ‖q₃‖ ^ 2)) using 1
    norm_num
  have hsqrt := hφ_deriv.sqrt (by rw [hφ0]; exact ne_of_gt (sq_pos_of_pos hR_pos))
  rw [hφ0, Real.sqrt_sq (le_of_lt hR_pos),
    show -2 * R ^ 2 / (2 * R) = -R by field_simp [ne_of_gt hR_pos]] at hsqrt
  exact hsqrt.congr_of_eventuallyEq (Filter.Eventually.of_forall hnorm_eq)
/-- **Existence & finite termination of `(α, γ)` backtracking line search.** -/
theorem exists_ipBacktrack_pow {lam1 : ℝ} (t : ℝ) {α γ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hγ0 : 0 <
    γ) (hγ1 : γ < 1) {u μ1 μ2 du dμ1 dμ2 : EuclideanSpace ℝ (Fin m)} (hfeas : IsStrictlyIPFeasible
    lam1 u μ1 μ2) (hsol : IsIPSchurSolution Q b lam1 t u μ1 μ2 du dμ1 dμ2) (hnz : ipResidual Q b
    lam1 t u μ1 μ2 ≠ 0) :
    ∃ l : ℕ, let s := γ ^ l * ipMaxDualStep μ1 μ2 dμ1 dμ2;
      0 < s ∧ IsStrictlyIPFeasible lam1 (u + s • du) (μ1 + s • dμ1) (μ2 + s • dμ2) ∧
        ipResidualNorm Q b lam1 t (u + s • du) (μ1 + s • dμ1) (μ2 + s • dμ2) ≤
          (1 - α * s) * ipResidualNorm Q b lam1 t u μ1 μ2 := by
  let sMax := ipMaxDualStep μ1 μ2 dμ1 dμ2
  have hsMax_pos : 0 < sMax := ipMaxDualStep_pos (fun i ↦ ⟨(hfeas i).2.2.1, (hfeas i).2.2.2⟩) dμ1
    dμ2
  let q : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) := (0,
    WithLp.toLp 2 (fun i ↦ -dμ1 i * du i), WithLp.toLp 2 (fun i ↦ dμ2 i * du i))
  let R := ipResidualNorm Q b lam1 t u μ1 μ2
  have hR_pos : 0 < R := lt_of_le_of_ne (ipResidualNorm_nonneg Q b lam1 t u μ1 μ2) (Ne.symm (mt
    ipResidualNorm_eq_zero_iff.mp hnz))
  have hpow0 : Filter.Tendsto (fun l : ℕ ↦ γ ^ l * sMax) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (le_of_lt hγ0) hγ1).mul_const sMax
  have hev_armijo : ∀ᶠ l : ℕ in Filter.atTop, (γ ^ l * sMax) * ipTripleNorm q ≤ (1 - α) * R := by
    have hpos_rhs : 0 < (1 - α) * R / (ipTripleNorm q + 1) := div_pos (mul_pos (sub_pos.mpr hα1)
      hR_pos) (by unfold ipTripleNorm; positivity)
    filter_upwards [hpow0.eventually (gt_mem_nhds hpos_rhs)] with l hl
    have hmul := (lt_div_iff₀ (by unfold ipTripleNorm; positivity)).mp hl
    have hs_pos' : 0 < γ ^ l * sMax := mul_pos (pow_pos hγ0 l) hsMax_pos
    linarith [mul_add (γ ^ l * sMax) (ipTripleNorm q) 1]
  have hev_primal : ∀ᶠ l : ℕ in Filter.atTop, ∀ i : Fin m, ipConstraintUpper lam1 (u + (γ ^ l *
    sMax) • du) i < 0 ∧ ipConstraintLower lam1 (u + (γ ^ l * sMax) • du) i < 0 := by
    rw [Filter.eventually_all]; intro i; obtain ⟨hf1i, hf2i, _, _⟩ := hfeas i
    rw [ipConstraintUpper_apply] at hf1i; rw [ipConstraintLower_apply] at hf2i
    have hc1 : Filter.Tendsto (fun l : ℕ ↦ u i + (γ ^ l * sMax) * du i - lam1) Filter.atTop (nhds (u
      i + 0 * du i - lam1)) := (tendsto_const_nhds.add (hpow0.mul_const (du i))).sub
      tendsto_const_nhds
    have hc2 : Filter.Tendsto (fun l : ℕ ↦ -(u i + (γ ^ l * sMax) * du i) - lam1) Filter.atTop (nhds
      (-(u i + 0 * du i) - lam1)) := (tendsto_const_nhds.add (hpow0.mul_const (du i))).neg.sub
      tendsto_const_nhds; rw [zero_mul, add_zero] at hc1 hc2
    filter_upwards [hc1.eventually (gt_mem_nhds hf1i), hc2.eventually (gt_mem_nhds hf2i)] with
      l h1 h2
    exact ⟨by simpa [ipConstraintUpper_apply] using h1, by simpa [ipConstraintLower_apply] using h2⟩
  obtain ⟨l, hl1, harm, hprim⟩ := ((Filter.eventually_ge_atTop 1).and (hev_armijo.and
    hev_primal)).exists
  let s := γ ^ l * sMax; have hs_pos : 0 < s := mul_pos (pow_pos hγ0 l) hsMax_pos
  have hs_lt_max : s < sMax := by
    nlinarith [pow_lt_one₀ (le_of_lt hγ0) hγ1 (Nat.one_le_iff_ne_zero.mp hl1)]
  have hs_le1 : s ≤ 1 := (le_of_lt hs_lt_max).trans (ipMaxDualStep_le_one μ1 μ2 dμ1 dμ2)
  have hdual_pos := (ipMaxDualStep_dual_nonneg_and_pos (fun i ↦ ⟨(hfeas i).2.2.1, (hfeas i).2.2.2⟩)
    dμ1 dμ2).2 (le_of_lt hs_pos) hs_lt_max
  refine ⟨l, hs_pos, fun i ↦ ⟨(hprim i).1, (hprim i).2, (hdual_pos i).1, (hdual_pos i).2⟩, ?_⟩
  rw [ipResidualNorm_def, ipResidual_along_newton_eq Q b lam1 t (fun i ↦ (hfeas i).1) (fun i ↦
    (hfeas i).2.1) hsol s]
  calc ipTripleNorm ((1 - s) • ipResidual Q b lam1 t u μ1 μ2 + (s ^ 2) • q)
      ≤ ipTripleNorm ((1 - s) • ipResidual Q b lam1 t u μ1 μ2) + ipTripleNorm ((s ^ 2) • q) :=
        ipTripleNorm_add_le _ _
    _ = (1 - s) * R + s ^ 2 * ipTripleNorm q := by
        rw [ipTripleNorm_smul, ipTripleNorm_smul, abs_of_nonneg (sub_nonneg.mpr hs_le1),
          abs_of_nonneg (sq_nonneg s), ← ipResidualNorm_def]
    _ ≤ (1 - α * s) * R := by nlinarith [hα0]
/-- Backtracking step size selected by `Nat.find` (`0` if no positive Armijo step exists). -/
noncomputable def ipBacktrackStep (lam1 t α γ : ℝ)
    (u μ1 μ2 du dμ1 dμ2 : EuclideanSpace ℝ (Fin m)) : ℝ :=
  @dite ℝ (∃ l : ℕ, let s := γ ^ l * ipMaxDualStep μ1 μ2 dμ1 dμ2;
      0 < s ∧ IsStrictlyIPFeasible lam1 (u + s • du) (μ1 + s • dμ1) (μ2 + s • dμ2) ∧
        ipResidualNorm Q b lam1 t (u + s • du) (μ1 + s • dμ1) (μ2 + s • dμ2) ≤
          (1 - α * s) * ipResidualNorm Q b lam1 t u μ1 μ2)
    (Classical.propDecidable _)
    (fun h ↦ γ ^ (@Nat.find _ (fun _ ↦ Classical.propDecidable _) h) * ipMaxDualStep μ1 μ2 dμ1 dμ2)
    (fun _ ↦ 0)
theorem ipBacktrackStep_def (lam1 t α γ : ℝ) (u μ1 μ2 du dμ1 dμ2 : EuclideanSpace ℝ (Fin m)) :
    ipBacktrackStep Q b lam1 t α γ u μ1 μ2 du dμ1 dμ2 =
      @dite ℝ (∃ l : ℕ, let s := γ ^ l * ipMaxDualStep μ1 μ2 dμ1 dμ2;
          0 < s ∧ IsStrictlyIPFeasible lam1 (u + s • du) (μ1 + s • dμ1) (μ2 + s • dμ2) ∧
            ipResidualNorm Q b lam1 t (u + s • du) (μ1 + s • dμ1) (μ2 + s • dμ2) ≤
              (1 - α * s) * ipResidualNorm Q b lam1 t u μ1 μ2)
        (Classical.propDecidable _)
        (fun h ↦ γ ^ (@Nat.find _ (fun _ ↦ Classical.propDecidable _) h) *
          ipMaxDualStep μ1 μ2 dμ1 dμ2) (fun _ ↦ 0) := by rfl
/-- One complete Algorithm 2 primal-dual interior-point iteration (`t = 2 τ m / η`, Schur-Newton
direction, `(α, γ)` backtracking line search, and affine state update). -/
noncomputable def ipStep (lam1 τ α γ : ℝ) (u μ1 μ2 : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) :=
  let η := surrogateDualityGap lam1 u μ1 μ2; let t := 2 * τ * (m : ℝ) / η
  let dir := ipNewtonDir Q b lam1 t u μ1 μ2
  let s := ipBacktrackStep Q b lam1 t α γ u μ1 μ2 dir.1 dir.2.1 dir.2.2
  (u + s • dir.1, μ1 + s • dir.2.1, μ2 + s • dir.2.2)
theorem ipStep_def (lam1 τ α γ : ℝ) (u μ1 μ2 : EuclideanSpace ℝ (Fin m)) :
    ipStep Q b lam1 τ α γ u μ1 μ2 =
      let η := surrogateDualityGap lam1 u μ1 μ2; let t := 2 * τ * (m : ℝ) / η
      let dir := ipNewtonDir Q b lam1 t u μ1 μ2
      let s := ipBacktrackStep Q b lam1 t α γ u μ1 μ2 dir.1 dir.2.1 dir.2.2
      (u + s • dir.1, μ1 + s • dir.2.1, μ2 + s • dir.2.2) := by rfl
/-- Sequence of Algorithm 2 primal-dual interior-point iterates initialized at `(0, μ1₀, μ2₀)`. -/
noncomputable def ipIter (lam1 τ α γ : ℝ) (μ1₀ μ2₀ : EuclideanSpace ℝ (Fin m)) :
    ℕ → EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)
  | 0 => (0, μ1₀, μ2₀)
  | k + 1 => let z := ipIter lam1 τ α γ μ1₀ μ2₀ k; ipStep Q b lam1 τ α γ z.1 z.2.1 z.2.2
@[simp] theorem ipIter_zero (lam1 τ α γ : ℝ) (μ1₀ μ2₀ : EuclideanSpace ℝ (Fin m)) : ipIter Q b lam1
    τ α γ μ1₀ μ2₀ 0 = (0, μ1₀, μ2₀) := by rfl
@[simp] theorem ipIter_succ (lam1 τ α γ : ℝ) (μ1₀ μ2₀ : EuclideanSpace ℝ (Fin m)) (k : ℕ) : ipIter Q
    b lam1 τ α γ μ1₀ μ2₀ (k + 1) = ipStep Q b lam1 τ α γ (ipIter Q b lam1 τ α γ μ1₀ μ2₀ k).1 (ipIter
    Q b lam1 τ α γ μ1₀ μ2₀ k).2.1 (ipIter Q b lam1 τ α γ μ1₀ μ2₀ k).2.2 := by rfl
end BacktrackAlg2
/-- **Strict-feasibility preservation & Armijo residual decrease of `ipStep`.** -/
theorem isStrictlyIPFeasible_and_decrease_ipStep {m : ℕ} (hm : 1 ≤ m) {Q : Matrix (Fin m) (Fin m) ℝ}
    (hQ : Q.PosSemidef) (b : EuclideanSpace ℝ (Fin m)) {lam1 τ α γ : ℝ} (hτ : 1 < τ) (hα0 : 0 < α)
    (hα1 : α < 1) (hγ0 : 0 < γ) (hγ1 : γ < 1) {u μ1 μ2 : EuclideanSpace ℝ (Fin m)} (hfeas :
    IsStrictlyIPFeasible lam1 u μ1 μ2) :
    let η := surrogateDualityGap lam1 u μ1 μ2; let t := 2 * τ * (m : ℝ) / η
    let z' := ipStep Q b lam1 τ α γ u μ1 μ2
    0 < η ∧ 0 < t ∧ IsStrictlyIPFeasible lam1 z'.1 z'.2.1 z'.2.2 ∧ (ipResidual Q b lam1 t u μ1 μ2 ≠
      0 → ∃ s > 0, ipResidualNorm Q b lam1 t z'.1 z'.2.1 z'.2.2 ≤ (1 - α * s) * ipResidualNorm Q b
      lam1 t u μ1 μ2) := by
  intro η t z'; have hη : 0 < η := surrogateDualityGap_pos_of_isStrictlyIPFeasible hm hfeas
  have ht : 0 < t := div_pos (mul_pos (mul_pos two_pos (zero_lt_one.trans hτ)) (Nat.cast_pos.mpr
    hm)) hη; have hsol := (existsUnique_isIPSchurSolution hQ b t hfeas).1
  dsimp only [z', ipStep, η, t]; rw [ipBacktrackStep_def]; split_ifs with hex
  · have hspec := @Nat.find_spec _ (fun _ ↦ Classical.propDecidable _) hex
    exact ⟨hη, ht, hspec.2.1, fun _ ↦ ⟨_, hspec.1, hspec.2.2⟩⟩
  · simp only [zero_smul, add_zero]
    exact ⟨hη, ht, hfeas, fun hnz ↦ False.elim (hex (exists_ipBacktrack_pow Q b t hα0 hα1 hγ0 hγ1
      hfeas hsol hnz))⟩
theorem isStrictlyIPFeasible_ipIter {m : ℕ} (hm : 1 ≤ m) {Q : Matrix (Fin m) (Fin m) ℝ} (hQ :
    Q.PosSemidef) (b : EuclideanSpace ℝ (Fin m)) {lam1 τ α γ : ℝ} (hlam1 : 0 < lam1) (hτ : 1 < τ)
    (hα0 : 0 < α) (hα1 : α < 1) (hγ0 : 0 < γ) (hγ1 : γ < 1) {μ1₀ μ2₀ : EuclideanSpace ℝ (Fin m)}
    (hμ0 : ∀ i : Fin m, 0 < μ1₀ i ∧ 0 < μ2₀ i) (k : ℕ) :
    let z := ipIter Q b lam1 τ α γ μ1₀ μ2₀ k
    IsStrictlyIPFeasible lam1 z.1 z.2.1 z.2.2 := by
  induction k with
  | zero => exact isStrictlyIPFeasible_zero hlam1 hμ0
  | succ k ih =>
      simpa only [ipIter_succ] using (isStrictlyIPFeasible_and_decrease_ipStep hm hQ b hτ hα0 hα1
        hγ0 hγ1 ih).2.2.1
/-- **Exact optimality at tolerance `ε = 0` termination of Algorithm 2.** -/
theorem ipOptimality_of_zero_tol {n m p : ℕ} (Y : EuclideanSpace ℝ (Fin n)) (X : Matrix (Fin n) (Fin
    p) ℝ) (Γ : Matrix (Fin m) (Fin p) ℝ) {lam1 lam2 : ℝ} (hlam1 : 0 ≤ lam1) (hlam2 : 0 ≤ lam2) (hker
    : LinearMap.ker (halfAugDesign X Γ lam2).toEuclideanLin = ⊥) {u μ1 μ2 : EuclideanSpace ℝ (Fin
    m)} (hstat : (dualGramMatrix X Γ lam2).toEuclideanLin u - dualLinearVec Y X Γ lam2 + μ1 - μ2 =
    0) (hfeas : ∀ i : Fin m, ipConstraintUpper lam1 u i ≤ 0 ∧ ipConstraintLower lam1 u i ≤ 0 ∧ 0 ≤
    μ1 i ∧ 0 ≤ μ2 i) (hgap : surrogateDualityGap lam1 u μ1 μ2 ≤ 0) :
    let βHat := primalFromDualZero Y X Γ lam2 u
    IsMinOn (dualQuadObjective Y X Γ lam2) {v | linftyNorm v ≤ lam1} u ∧
      IsHalfGENMinimizer Y X Γ lam1 lam2 βHat ∧ ∀ β' : EuclideanSpace ℝ (Fin p), IsHalfGENMinimizer
      Y X Γ lam1 lam2 β' → β' = βHat := by
  intro βHat
  have hu_box : linftyNorm u ≤ lam1 := (ipConstraints_nonpos_iff_linftyNorm_le hlam1 u).mp fun i ↦
    ⟨(hfeas i).1, (hfeas i).2.1⟩
  have hmin : IsMinOn (dualQuadObjective Y X Γ lam2) {v | linftyNorm v ≤ lam1} u := fun v hv ↦ by
    have hsub := dualQuadObjective_sub_le_surrogateDualityGap Y X Γ hlam1 lam2 hstat hfeas hv
    change dualQuadObjective Y X Γ lam2 u ≤ dualQuadObjective Y X Γ lam2 v; linarith
  obtain ⟨hprimal, _, huniq⟩ :=
    strong_duality_and_unique_halfGENMinimizer Y X Γ hlam1 hlam2 hker hu_box hmin
  exact ⟨hmin, hprimal, huniq⟩

end Papers.arxiv_2211_00292
