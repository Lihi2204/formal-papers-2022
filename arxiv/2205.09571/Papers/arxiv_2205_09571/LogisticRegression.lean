module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haoyang Liu, Xiantao Xiao, Liwei Zhang,
   "Augmented Lagrangian Methods for Time-varying Constrained Online Convex Optimization",
   arXiv:2205.09571, https://arxiv.org/abs/2205.09571. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_09571.Problem
public import Papers.arxiv_2205_09571.Models
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

/-!
# Section 4.2: Online Logistic Regression and `p = 1` Linearized MALM Subproblem

Formalizes Section 4.2 (`\label{subsec:olg}`, lines 1353–1399 of `TVOCO_LXZ_arxiv.tex`) from
Liu, Xiao, and Zhang, *Augmented Lagrangian Methods for Time-varying Constrained Online Convex
Optimization* (`arXiv:2205.09571`), under standard Lean axioms:

- **Logistic loss & $\ell_1$ constraint**: `logisticScalar_convexOn`, `logisticLoss`,
  `logisticLossGrad`, `convexOn_logisticLoss`, `mem_hilbertSubdiff_logisticLoss_iff`,
  `logisticLoss_grad_norm_le`, `l1Constraint`, `l1ConstraintSubgrad`, `convexOn_l1Constraint`,
  `l1Constraint_subgrad_mem_hilbertSubdiff`, `norm_le_sqrt_of_mem_hilbertSubdiff_l1Constraint`,
  `olgBox`, and `hasBoundedSubgrad_olg`.
- **Linearized $p = 1$ subproblem & counterexamples**: `p1LinSubproblemObj`,
  `isMinOn_augLagProxObj_p1_linModel_iff`, `p1LinUnconstrainedMin`, `isMinOn_p1LinUnconstrainedMin`,
  `olgBoxProj`, `olgBoxProj_mem`, `isMinOn_olgBoxProj_dist`, `erratum_olg_box_proj_not_min`, and
  `erratum_olg_paper_unconstrained_not_min`.
- **Concrete 2D OLG witness**: `olgDim`, `olgSamples`, `olgRadius`, `olgBox2`,
  `hasBoundedDiam_olgBox2`, `olgData`, `olgLabel`, `olgThresh`, `olgObj`, `olgObjGrad`,
  `olgConstr`, `olgConstrSubgrad`, `olgSlater`, `hasBoundedSubgrad_olg2`,
  `hasSlaterPoint_olg2`, and `isGlobalLowerModel_olg2_lin`.
-/

@[expose] public section

open Filter Set
open scoped BigOperators InnerProductSpace Topology

namespace Papers.arxiv_2205_09571

/-! ### Logistic loss, $\ell_1$ sparsity constraint, and box domain -/

section OnlineLogisticRegression

private lemma euclideanSpace_norm_le_of_coord_abs_le {p : ℕ} {v : EuclideanSpace ℝ (Fin p)}
    {B : ℝ} (hB : 0 ≤ B) (hv : ∀ i : Fin p, |v i| ≤ B) : ‖v‖ ≤ √(p : ℝ) * B := by
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.real_norm_sq_eq, mul_pow,
    Real.sq_sqrt (Nat.cast_nonneg p)]
  calc ∑ i : Fin p, v i ^ 2
      ≤ ∑ _i : Fin p, B ^ 2 := Finset.sum_le_sum fun i _ ↦ by
        rw [← sq_abs (v i)]; exact sq_le_sq' (by linarith [abs_nonneg (v i)]) (hv i)
    _ = (p : ℝ) * B ^ 2 := by simp

private lemma hasDerivAt_logisticScalar (s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.log (1 + Real.exp t)) (Real.exp s / (1 + Real.exp s)) s :=
  ((Real.hasDerivAt_exp s).const_add (1 : ℝ)).log (by positivity)

private lemma deriv_logisticScalar :
    deriv (fun t : ℝ ↦ Real.log (1 + Real.exp t)) = fun s ↦ Real.exp s / (1 + Real.exp s) :=
  funext fun s ↦ (hasDerivAt_logisticScalar s).deriv

private lemma hasDerivAt_logisticScalar_deriv (s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.exp t / (1 + Real.exp t))
      (Real.exp s / (1 + Real.exp s) ^ 2) s := by
  have hdiv := (Real.hasDerivAt_exp s).fun_div ((Real.hasDerivAt_exp s).const_add 1) (by positivity)
  have hsimp : (Real.exp s * (1 + Real.exp s) - Real.exp s * Real.exp s) /
      (1 + Real.exp s) ^ 2 = Real.exp s / (1 + Real.exp s) ^ 2 := by ring
  simpa only [hsimp] using hdiv

/-- Global convexity of the scalar logistic loss `s ↦ log (1 + exp s)`. -/
theorem logisticScalar_convexOn :
    ConvexOn ℝ Set.univ (fun s : ℝ ↦ Real.log (1 + Real.exp s)) := by
  refine convexOn_univ_of_deriv2_nonneg
    (fun s ↦ (hasDerivAt_logisticScalar s).differentiableAt) ?_ ?_
  · rw [deriv_logisticScalar]; exact fun s ↦ (hasDerivAt_logisticScalar_deriv s).differentiableAt
  · intro s; change 0 ≤ deriv (deriv (fun t : ℝ ↦ Real.log (1 + Real.exp t))) s
    rw [deriv_logisticScalar, (hasDerivAt_logisticScalar_deriv s).deriv]; positivity

/-- Online logistic regression loss `∑ i, log (1 + exp (-l_i * ⟪u_i, x⟫_ℝ))`. -/
noncomputable def logisticLoss {n k : ℕ} (u : Fin k → EuclideanSpace ℝ (Fin n))
    (l : Fin k → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin k, Real.log (1 + Real.exp (-(l i * ⟪u i, x⟫_ℝ)))
/-- Definitional unfolding of `logisticLoss`. -/
theorem logisticLoss_def {n k : ℕ} (u : Fin k → EuclideanSpace ℝ (Fin n)) (l : Fin k → ℝ) :
    logisticLoss u l = fun x ↦ ∑ i : Fin k, Real.log (1 + Real.exp (-(l i * ⟪u i, x⟫_ℝ))) := rfl
/-- Pointwise evaluation of `logisticLoss`. -/
@[simp, grind =]
theorem logisticLoss_apply {n k : ℕ} (u : Fin k → EuclideanSpace ℝ (Fin n)) (l : Fin k → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    logisticLoss u l x = ∑ i : Fin k, Real.log (1 + Real.exp (-(l i * ⟪u i, x⟫_ℝ))) := rfl

/-- Gradient of `logisticLoss u l` at `x`:
`∑ i, (-l i / (1 + exp (l i * ⟪u i, x⟫_ℝ))) • u i`. -/
noncomputable def logisticLossGrad {n k : ℕ} (u : Fin k → EuclideanSpace ℝ (Fin n))
    (l : Fin k → ℝ) (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  ∑ i : Fin k, (-l i / (1 + Real.exp (l i * ⟪u i, x⟫_ℝ))) • u i
/-- Definitional unfolding of `logisticLossGrad`. -/
theorem logisticLossGrad_def {n k : ℕ} (u : Fin k → EuclideanSpace ℝ (Fin n)) (l : Fin k → ℝ) :
    logisticLossGrad u l = fun x ↦
      ∑ i : Fin k, (-l i / (1 + Real.exp (l i * ⟪u i, x⟫_ℝ))) • u i := rfl
/-- Pointwise evaluation of `logisticLossGrad`. -/
@[simp, grind =]
theorem logisticLossGrad_apply {n k : ℕ} (u : Fin k → EuclideanSpace ℝ (Fin n)) (l : Fin k → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    logisticLossGrad u l x = ∑ i : Fin k, (-l i / (1 + Real.exp (l i * ⟪u i, x⟫_ℝ))) • u i := rfl

/-- Global convexity of `logisticLoss u l`. -/
theorem convexOn_logisticLoss {n k : ℕ} (u : Fin k → EuclideanSpace ℝ (Fin n)) (l : Fin k → ℝ) :
    ConvexOn ℝ Set.univ (logisticLoss u l) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [logisticLoss_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hlin : -(l i * ⟪u i, a • x + b • y⟫_ℝ) =
      a * (-(l i * ⟪u i, x⟫_ℝ)) + b * (-(l i * ⟪u i, y⟫_ℝ)) := by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]; ring
  rw [hlin]
  simpa only [smul_eq_mul] using
    logisticScalar_convexOn.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab

private lemma hasDerivAt_logisticLoss_line {n k : ℕ} (u : Fin k → EuclideanSpace ℝ (Fin n))
    (l : Fin k → ℝ) (x d : EuclideanSpace ℝ (Fin n)) :
    HasDerivAt (fun t : ℝ ↦ logisticLoss u l (x + t • d)) ⟪logisticLossGrad u l x, d⟫_ℝ 0 := by
  have hterm : ∀ i : Fin k, HasDerivAt
      (fun t : ℝ ↦ Real.log (1 + Real.exp (-(l i * ⟪u i, x + t • d⟫_ℝ))))
      ((-l i / (1 + Real.exp (l i * ⟪u i, x⟫_ℝ))) * ⟪u i, d⟫_ℝ) 0 := fun i ↦ by
    have hinner : HasDerivAt (fun t : ℝ ↦ -(l i * ⟪u i, x + t • d⟫_ℝ))
        (-(l i * ⟪u i, d⟫_ℝ)) 0 := by
      rw [show (fun t : ℝ ↦ -(l i * ⟪u i, x + t • d⟫_ℝ)) =
          fun t : ℝ ↦ -(l i * ⟪u i, x⟫_ℝ) + t * (-(l i * ⟪u i, d⟫_ℝ)) by
        ext t; rw [inner_add_right, real_inner_smul_right]; ring]
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (-(l i * ⟪u i, d⟫_ℝ))).const_add
        (-(l i * ⟪u i, x⟫_ℝ))
    have hsimp : Real.exp (-(l i * ⟪u i, x⟫_ℝ)) / (1 + Real.exp (-(l i * ⟪u i, x⟫_ℝ))) *
        -(l i * ⟪u i, d⟫_ℝ) = (-l i / (1 + Real.exp (l i * ⟪u i, x⟫_ℝ))) * ⟪u i, d⟫_ℝ := by
      rw [Real.exp_neg]; field_simp [(Real.exp_pos (l i * ⟪u i, x⟫_ℝ)).ne']; ring
    simpa only [Function.comp_def, zero_smul, add_zero, hsimp] using
      (hasDerivAt_logisticScalar (-(l i * ⟪u i, x + (0 : ℝ) • d⟫_ℝ))).comp (0 : ℝ) hinner
  simpa only [logisticLoss_apply, logisticLossGrad_apply, sum_inner, real_inner_smul_left] using
    HasDerivAt.fun_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin k))) ↦ hterm i

/-- `logisticLossGrad u l x` belongs to `Optimization.hilbertSubdiff (logisticLoss u l) x`. -/
theorem logisticLoss_grad_mem_hilbertSubdiff {n k : ℕ} (u : Fin k → EuclideanSpace ℝ (Fin n))
    (l : Fin k → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    logisticLossGrad u l x ∈ Optimization.hilbertSubdiff (logisticLoss u l) x := by
  rw [Optimization.mem_hilbertSubdiff_iff]; intro y
  let ψ : ℝ → ℝ := fun t ↦ logisticLoss u l (x + t • (y - x))
  have hconv : ConvexOn ℝ Set.univ ψ := ⟨convex_univ, fun t₁ _ t₂ _ a b ha hb hab ↦ by
    have hvec : x + (a * t₁ + b * t₂) • (y - x) =
        a • (x + t₁ • (y - x)) + b • (x + t₂ • (y - x)) := by
      calc x + (a * t₁ + b * t₂) • (y - x)
          = (a + b) • x + (a * t₁) • (y - x) + (b * t₂) • (y - x) := by
            rw [hab, one_smul, add_smul, add_assoc]
        _ = a • (x + t₁ • (y - x)) + b • (x + t₂ • (y - x)) := by
            rw [add_smul, smul_add, smul_add, smul_smul, smul_smul]; abel
    dsimp only [ψ]; simp only [smul_eq_mul]; rw [hvec]
    exact (convexOn_logisticLoss u l).2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab⟩
  have hslope := hconv.le_slope_of_hasDerivAt (Set.mem_univ 0) (Set.mem_univ 1) zero_lt_one
    (hasDerivAt_logisticLoss_line u l x (y - x))
  rw [slope_def_field, show ψ 0 = logisticLoss u l x by simp [ψ],
    show ψ 1 = logisticLoss u l y by simp [ψ], sub_zero, div_one] at hslope; linarith

/-- Uniqueness of the subgradient of `logisticLoss u l`:
`w ∈ Optimization.hilbertSubdiff (logisticLoss u l) x ↔ w = logisticLossGrad u l x`. -/
theorem mem_hilbertSubdiff_logisticLoss_iff {n k : ℕ} (u : Fin k → EuclideanSpace ℝ (Fin n))
    (l : Fin k → ℝ) (x w : EuclideanSpace ℝ (Fin n)) :
    w ∈ Optimization.hilbertSubdiff (logisticLoss u l) x ↔ w = logisticLossGrad u l x := by
  refine ⟨fun hw ↦ ?_, fun h ↦ h ▸ logisticLoss_grad_mem_hilbertSubdiff u l x⟩
  set g := logisticLossGrad u l x; set d := w - g
  let φ : ℝ → ℝ := fun t ↦ logisticLoss u l (x + t • d) - t * ⟪w, d⟫_ℝ
  have hderiv : HasDerivAt φ (⟪g, d⟫_ℝ - ⟪w, d⟫_ℝ) 0 :=
    (hasDerivAt_logisticLoss_line u l x d).fun_sub
      (by simpa using (hasDerivAt_id (0 : ℝ)).mul_const ⟪w, d⟫_ℝ)
  have hmin : IsLocalMin φ 0 := Filter.Eventually.of_forall fun t ↦ by
    have hsub := (Optimization.mem_hilbertSubdiff_iff.mp hw) (x + t • d)
    rw [add_sub_cancel_left, real_inner_smul_right] at hsub
    dsimp only [φ]; simp only [zero_smul, add_zero, zero_mul, sub_zero]; linarith
  have hzero := hmin.hasDerivAt_eq_zero hderiv
  have hnorm : ‖d‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq]; dsimp only [d]; rw [inner_sub_left]; linarith
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm))

/-- Exact norm bound on `logisticLossGrad u l x`: `‖∇ logisticLoss u l x‖ ≤ ∑ i, |l i| * ‖u i‖`. -/
theorem logisticLoss_grad_norm_le {n k : ℕ} (u : Fin k → EuclideanSpace ℝ (Fin n))
    (l : Fin k → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ‖logisticLossGrad u l x‖ ≤ ∑ i : Fin k, |l i| * ‖u i‖ := by
  rw [logisticLossGrad_apply]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_div, abs_neg,
    abs_of_pos (by positivity : 0 < 1 + Real.exp (l i * ⟪u i, x⟫_ℝ))]
  exact mul_le_mul_of_nonneg_right
    (div_le_self (abs_nonneg _) (by linarith [Real.exp_pos (l i * ⟪u i, x⟫_ℝ)])) (norm_nonneg _)

/-- Every subgradient `w ∈ hilbertSubdiff (logisticLoss u l) x` has norm at most
`∑ i, |l i| * ‖u i‖`. -/
theorem norm_mem_hilbertSubdiff_logisticLoss_le {n k : ℕ}
    (u : Fin k → EuclideanSpace ℝ (Fin n)) (l : Fin k → ℝ) (x w : EuclideanSpace ℝ (Fin n))
    (hw : w ∈ Optimization.hilbertSubdiff (logisticLoss u l) x) :
    ‖w‖ ≤ ∑ i : Fin k, |l i| * ‖u i‖ :=
  (mem_hilbertSubdiff_logisticLoss_iff u l x w).mp hw ▸ logisticLoss_grad_norm_le u l x

/-- Sparsity constraint `‖x‖₁ - a` for online logistic regression. -/
noncomputable def l1Constraint {n : ℕ} (a : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (∑ j : Fin n, |x j|) - a
/-- Definitional unfolding of `l1Constraint`. -/
theorem l1Constraint_def {n : ℕ} (a : ℝ) :
    l1Constraint a = fun x : EuclideanSpace ℝ (Fin n) ↦ (∑ j : Fin n, |x j|) - a := rfl
/-- Pointwise evaluation of `l1Constraint`. -/
@[simp, grind =]
theorem l1Constraint_apply {n : ℕ} (a : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    l1Constraint a x = (∑ j : Fin n, |x j|) - a := rfl

/-- Canonical subgradient selector `j ↦ if 0 ≤ x j then 1 else -1` for `l1Constraint a`. -/
noncomputable def l1ConstraintSubgrad {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun j ↦ if 0 ≤ x j then 1 else -1
/-- Definitional unfolding of `l1ConstraintSubgrad`. -/
theorem l1ConstraintSubgrad_def {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    l1ConstraintSubgrad x = WithLp.toLp 2 (fun j ↦ if 0 ≤ x j then 1 else -1) := rfl
/-- Coordinatewise evaluation of `l1ConstraintSubgrad`. -/
@[simp, grind =]
theorem l1ConstraintSubgrad_apply {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    l1ConstraintSubgrad x j = if 0 ≤ x j then 1 else -1 := rfl

/-- Global convexity of `l1Constraint a`. -/
theorem convexOn_l1Constraint {n : ℕ} (a : ℝ) :
    ConvexOn ℝ Set.univ (l1Constraint a : EuclideanSpace ℝ (Fin n) → ℝ) := by
  refine ⟨convex_univ, fun x _ y _ c d hc hd hcd ↦ ?_⟩
  simp only [l1Constraint_apply, smul_eq_mul, PiLp.add_apply, PiLp.smul_apply]
  have hsum : ∑ j : Fin n, |c * x j + d * y j| ≤
      c * ∑ j : Fin n, |x j| + d * ∑ j : Fin n, |y j| := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ ↦ (abs_add_le _ _).trans_eq
      (by rw [abs_mul, abs_mul, abs_of_nonneg hc, abs_of_nonneg hd])
  linarith [show c * a + d * a = a by rw [← add_mul, hcd, one_mul]]

/-- `l1ConstraintSubgrad x` belongs to `Optimization.hilbertSubdiff (l1Constraint a) x`. -/
theorem l1Constraint_subgrad_mem_hilbertSubdiff {n : ℕ} (a : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    l1ConstraintSubgrad x ∈ Optimization.hilbertSubdiff (l1Constraint a) x := by
  rw [Optimization.mem_hilbertSubdiff_iff]; intro y
  simp only [l1Constraint_apply, PiLp.inner_apply, PiLp.sub_apply, RCLike.inner_apply,
    conj_trivial, l1ConstraintSubgrad_apply]
  have hsum : ∑ j : Fin n, (|x j| + (y j - x j) * if 0 ≤ x j then 1 else -1) ≤
      ∑ j : Fin n, |y j| := Finset.sum_le_sum fun j _ ↦ by
    split_ifs with hj
    · rw [abs_of_nonneg hj, mul_one]; linarith [le_abs_self (y j)]
    · push Not at hj; rw [abs_of_neg hj]; linarith [neg_le_abs (y j)]
  rw [Finset.sum_add_distrib] at hsum; linarith

/-- Exact Euclidean norm `√n` of `l1ConstraintSubgrad x`. -/
theorem norm_l1ConstraintSubgrad_eq {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    ‖l1ConstraintSubgrad x‖ = √(n : ℝ) := by
  rw [EuclideanSpace.norm_eq]
  have hterm : ∀ j : Fin n, ‖l1ConstraintSubgrad x j‖ ^ 2 = (1 : ℝ) := fun j ↦ by
    rw [l1ConstraintSubgrad_apply, Real.norm_eq_abs, sq_abs]; split_ifs <;> norm_num
  simp only [hterm, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]

private lemma sum_abs_add_single {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (j : Fin n) (δ : ℝ) :
    ∑ k : Fin n, |x k + EuclideanSpace.single j δ k| =
      (∑ k : Fin n, |x k|) - |x j| + |x j + δ| := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  have hrest : ∑ k ∈ Finset.univ.erase j, |x k + EuclideanSpace.single j δ k| =
      ∑ k ∈ Finset.univ.erase j, |x k| :=
    Finset.sum_congr rfl fun k hk ↦ by simp [Finset.ne_of_mem_erase hk]
  linarith [Finset.add_sum_erase (Finset.univ : Finset (Fin n)) (fun k ↦ |x k|) (Finset.mem_univ j),
    show |x j + EuclideanSpace.single j δ j| = |x j + δ| by simp]

/-- Every subgradient `v ∈ Optimization.hilbertSubdiff (l1Constraint a) x` has Euclidean norm at
most `√n`. -/
theorem norm_le_sqrt_of_mem_hilbertSubdiff_l1Constraint {n : ℕ} (a : ℝ)
    {x v : EuclideanSpace ℝ (Fin n)}
    (hv : v ∈ Optimization.hilbertSubdiff (l1Constraint a) x) : ‖v‖ ≤ √(n : ℝ) := by
  rw [Optimization.mem_hilbertSubdiff_iff] at hv
  simpa using euclideanSpace_norm_le_of_coord_abs_le zero_le_one fun j ↦ by
    have hpos := hv (x + EuclideanSpace.single j 1)
    have hneg := hv (x + EuclideanSpace.single j (-1))
    simp only [l1Constraint_apply, PiLp.add_apply, add_sub_cancel_left,
      EuclideanSpace.inner_single_right, conj_trivial, one_mul, sum_abs_add_single] at hpos hneg
    have htri1 : |x j + 1| ≤ |x j| + 1 := by simpa using abs_add_le (x j) 1
    have htri2 : |x j + -1| ≤ |x j| + 1 := by simpa using abs_add_le (x j) (-1)
    exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Box domain `{x | ∀ j, |x j| ≤ M}` for online logistic regression. -/
def olgBox (n : ℕ) (M : ℝ) : Set (EuclideanSpace ℝ (Fin n)) := {x | ∀ j : Fin n, |x j| ≤ M}
/-- Membership characterization for `olgBox`. -/
theorem mem_olgBox_iff (n : ℕ) (M : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ olgBox n M ↔ ∀ j : Fin n, |x j| ≤ M := Iff.rfl
/-- Convexity of `olgBox n M`. -/
theorem convex_olgBox (n : ℕ) (M : ℝ) : Convex ℝ (olgBox n M) := fun x hx y hy a b ha hb hab j ↦ by
  simp only [mem_olgBox_iff, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
  calc |a * x j + b * y j| ≤ |a * x j| + |b * y j| := abs_add_le _ _
    _ = a * |x j| + b * |y j| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * M + b * M :=
        add_le_add (mul_le_mul_of_nonneg_left (hx j) ha) (mul_le_mul_of_nonneg_left (hy j) hb)
    _ = M := by rw [← add_mul, hab, one_mul]
/-- Closedness of `olgBox n M`. -/
theorem isClosed_olgBox (n : ℕ) (M : ℝ) : IsClosed (olgBox n M) := by
  rw [show olgBox n M = ⋂ j : Fin n, (fun x : EuclideanSpace ℝ (Fin n) ↦ x j) ⁻¹' Icc (-M) M by
    ext x; simp [olgBox, abs_le]]
  exact isClosed_iInter fun j ↦ isClosed_Icc.preimage (PiLp.continuous_apply 2 _ j)

/-- Boundedness and subgradient verification (`HasBoundedSubgrad`) for online logistic
regression with `|l t i| ≤ 1` and `‖u t i‖ ≤ B`. -/
theorem hasBoundedSubgrad_olg {n k : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    (u : ℕ → Fin k → EuclideanSpace ℝ (Fin n)) (l : ℕ → Fin k → ℝ) (a : ℕ → ℝ)
    (T : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (hl : ∀ t < T, ∀ i : Fin k, |l t i| ≤ 1) (hu : ∀ t < T, ∀ i : Fin k, ‖u t i‖ ≤ B) :
    HasBoundedSubgrad C (fun t ↦ logisticLoss (u t) (l t))
      (fun t x ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ l1Constraint (a t) x))
      T (k * B + 1) (√(n : ℝ) + 1) := by
  rw [hasBoundedSubgrad_def]
  refine ⟨by positivity, by positivity, fun t ht ↦
    ⟨convexOn_logisticLoss (u t) (l t), fun _ ↦ convexOn_l1Constraint (a t),
      fun x _ ↦ ⟨fun w hw ↦ ?_, fun _ v hv ↦ ?_⟩⟩⟩
  · have hsum : ∑ i : Fin k, |l t i| * ‖u t i‖ ≤ k * B :=
      (Finset.sum_le_sum fun i _ ↦
        mul_le_mul (hl t ht i) (hu t ht i) (norm_nonneg _) zero_le_one).trans_eq (by simp)
    linarith [norm_mem_hilbertSubdiff_logisticLoss_le (u t) (l t) x w hw]
  · exact (norm_le_sqrt_of_mem_hilbertSubdiff_l1Constraint (a t) hv).trans (by linarith)

end OnlineLogisticRegression

/-! ### Exact $p = 1$ linearized MALM subproblem equivalence and closed-form analysis -/

section SubproblemEquivalence

/-- Reduced `p = 1` linearized MALM subproblem objective. -/
noncomputable def p1LinSubproblemObj {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a b : E) (γ α σ : ℝ) (y : E) : ℝ :=
  (α / 2) * ‖y‖ ^ 2 + ⟪a, y⟫_ℝ + (σ / 2) * (max (⟪b, y⟫_ℝ + γ) 0) ^ 2
/-- Definitional unfolding of `p1LinSubproblemObj`. -/
theorem p1LinSubproblemObj_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a b : E) (γ α σ : ℝ) : p1LinSubproblemObj a b γ α σ = fun y ↦
      (α / 2) * ‖y‖ ^ 2 + ⟪a, y⟫_ℝ + (σ / 2) * (max (⟪b, y⟫_ℝ + γ) 0) ^ 2 := rfl
/-- Pointwise evaluation of `p1LinSubproblemObj`. -/
@[simp, grind =] theorem p1LinSubproblemObj_apply {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (a b : E) (γ α σ : ℝ) (y : E) : p1LinSubproblemObj a b γ α σ y =
      (α / 2) * ‖y‖ ^ 2 + ⟪a, y⟫_ℝ + (σ / 2) * (max (⟪b, y⟫_ℝ + γ) 0) ^ 2 := rfl

private lemma augLagProxObj_p1_linModel_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (f : ℕ → E → ℝ) (u : ℕ → E → E)
    (g : ℕ → E → EuclideanSpace ℝ (Fin 1)) (v : ℕ → E → Fin 1 → E)
    (t : ℕ) (x : E) (lam : EuclideanSpace ℝ (Fin 1)) {α σ : ℝ} (hσ : 0 < σ) (y : E) :
    augLagProxObj (linModelF f u t x) (linModelG g v t x) σ α x lam y =
      p1LinSubproblemObj (-α • x + u t x) (v t x 0)
        (lam 0 / σ + g t x 0 - ⟪v t x 0, x⟫_ℝ) α σ y +
        (f t x - ⟪u t x, x⟫_ℝ + (α / 2) * ‖x‖ ^ 2 - (1 / (2 * σ)) * (lam 0) ^ 2) := by
  rw [augLagProxObj_apply, augLag_apply, linModelF_apply, p1LinSubproblemObj_apply]
  set γ : ℝ := lam 0 / σ + g t x 0 - ⟪v t x 0, x⟫_ℝ
  have hpos_sq : ‖posPartVec (lam + σ • linModelG g v t x y)‖ ^ 2 =
      (σ * max (⟪v t x 0, y⟫_ℝ + γ) 0) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]
    simp only [posPartVec_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, linModelG_apply]
    rw [show σ * max (⟪v t x 0, y⟫_ℝ + γ) 0 = max (σ * (⟪v t x 0, y⟫_ℝ + γ)) 0 by
      simpa only [mul_zero] using mul_max_of_nonneg (⟪v t x 0, y⟫_ℝ + γ) 0 hσ.le]
    congr 2; rw [inner_sub_right]; dsimp only [γ]; field_simp [hσ.ne']; ring
  have hpen : (1 / (2 * σ)) * (‖posPartVec (lam + σ • linModelG g v t x y)‖ ^ 2 - ‖lam‖ ^ 2) =
      (σ / 2) * (max (⟪v t x 0, y⟫_ℝ + γ) 0) ^ 2 - (1 / (2 * σ)) * (lam 0) ^ 2 := by
    rw [hpos_sq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]; field_simp [hσ.ne']
  have hquad : f t x + ⟪u t x, y - x⟫_ℝ + (α / 2) * ‖y - x‖ ^ 2 = (α / 2) * ‖y‖ ^ 2 +
      ⟪-α • x + u t x, y⟫_ℝ + (f t x - ⟪u t x, x⟫_ℝ + (α / 2) * ‖x‖ ^ 2) := by
    rw [inner_sub_right, norm_sub_sq_real y x, real_inner_comm x y, inner_add_left,
      real_inner_smul_left]; ring
  linarith

/-- Exact `p = 1` linearized MALM subproblem equivalence over `C` for `0 < σ`. -/
theorem isMinOn_augLagProxObj_p1_linModel_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (f : ℕ → E → ℝ) (u : ℕ → E → E)
    (g : ℕ → E → EuclideanSpace ℝ (Fin 1)) (v : ℕ → E → Fin 1 → E)
    (t : ℕ) (x : E) (lam : EuclideanSpace ℝ (Fin 1)) {α σ : ℝ} (hσ : 0 < σ)
    (C : Set E) (w : E) :
    IsMinOn (augLagProxObj (linModelF f u t x) (linModelG g v t x) σ α x lam) C w ↔
      IsMinOn (p1LinSubproblemObj (-α • x + u t x) (v t x 0)
        (lam 0 / σ + g t x 0 - ⟪v t x 0, x⟫_ℝ) α σ) C w := by
  rw [isMinOn_iff, isMinOn_iff]; exact forall₂_congr fun y _ ↦ by
    rw [augLagProxObj_p1_linModel_eq f u g v t x lam hσ w,
      augLagProxObj_p1_linModel_eq f u g v t x lam hσ y, add_le_add_iff_right]

/-- Exact unconstrained minimizer of `p1LinSubproblemObj a b γ α σ` for `0 < α` and `0 < σ`. -/
noncomputable def p1LinUnconstrainedMin {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a b : E) (γ α σ : ℝ) : E :=
  if α * γ ≤ ⟪a, b⟫_ℝ then -(1 / α) • a
  else -(1 / α) • a - ((σ * (α * γ - ⟪a, b⟫_ℝ)) / (α * (α + σ * ‖b‖ ^ 2))) • b
/-- Definitional unfolding of `p1LinUnconstrainedMin`. -/
theorem p1LinUnconstrainedMin_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a b : E) (γ α σ : ℝ) : p1LinUnconstrainedMin a b γ α σ =
      if α * γ ≤ ⟪a, b⟫_ℝ then -(1 / α) • a
      else -(1 / α) • a - ((σ * (α * γ - ⟪a, b⟫_ℝ)) / (α * (α + σ * ‖b‖ ^ 2))) • b := rfl
/-- Inactive-halfspace branch (`α * γ ≤ ⟪a, b⟫_ℝ`) of `p1LinUnconstrainedMin`. -/
theorem p1LinUnconstrainedMin_of_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a b : E) (γ α σ : ℝ) (h : α * γ ≤ ⟪a, b⟫_ℝ) : p1LinUnconstrainedMin a b γ α σ =
      -(1 / α) • a := ite_eq_left_iff.mpr fun hne ↦ absurd h hne
/-- Active-halfspace branch (`⟪a, b⟫_ℝ < α * γ`) of `p1LinUnconstrainedMin`. -/
theorem p1LinUnconstrainedMin_of_lt {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a b : E) (γ α σ : ℝ) (h : ⟪a, b⟫_ℝ < α * γ) : p1LinUnconstrainedMin a b γ α σ =
      -(1 / α) • a - ((σ * (α * γ - ⟪a, b⟫_ℝ)) / (α * (α + σ * ‖b‖ ^ 2))) • b :=
  ite_eq_right_iff.mpr fun hle ↦ absurd h (not_lt_of_ge hle)

private lemma real_mul_add_half_sq_le_half_max_sq {s δ : ℝ} (hs : 0 ≤ s) :
    s * δ + (1 / 2 : ℝ) * s ^ 2 ≤ (1 / 2 : ℝ) * (max (s + δ) 0) ^ 2 := by
  rcases le_total 0 (s + δ) with h | h
  · rw [max_eq_left h]; nlinarith [sq_nonneg δ]
  · rw [max_eq_right h, zero_pow two_ne_zero, mul_zero]; nlinarith [sq_nonneg s]

/-- Global unconstrained optimality of `p1LinUnconstrainedMin a b γ α σ` for `0 < α, σ`. -/
theorem isMinOn_p1LinUnconstrainedMin {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (a b : E) (γ : ℝ) {α σ : ℝ} (hα : 0 < α) (hσ : 0 < σ) :
    IsMinOn (p1LinSubproblemObj a b γ α σ) Set.univ (p1LinUnconstrainedMin a b γ α σ) := by
  rw [isMinOn_iff]; intro y _
  set xStar := p1LinUnconstrainedMin a b γ α σ; set d := y - xStar
  rw [show y = xStar + d by simp [d], p1LinSubproblemObj_apply, p1LinSubproblemObj_apply]
  have hd_nn : 0 ≤ (α / 2) * ‖d‖ ^ 2 := by positivity
  rcases le_or_gt (α * γ) ⟪a, b⟫_ℝ with hcase | hcase
  · have hxStar : xStar = -(1 / α) • a := p1LinUnconstrainedMin_of_le a b γ α σ hcase
    have hgrad0 : α * ⟪xStar, d⟫_ℝ + ⟪a, d⟫_ℝ = 0 := by
      rw [hxStar, real_inner_smul_left]; field_simp [hα.ne']; ring
    have hs_nonpos : ⟪b, xStar⟫_ℝ + γ ≤ 0 := by
      rw [hxStar, real_inner_smul_right, real_inner_comm a b]
      linarith [div_nonneg (show 0 ≤ ⟪a, b⟫_ℝ - α * γ by linarith) hα.le,
        show -(1 / α) * ⟪a, b⟫_ℝ + γ = -((⟪a, b⟫_ℝ - α * γ) / α) by field_simp [hα.ne']; ring]
    rw [norm_add_sq_real xStar d, inner_add_right a xStar d, max_eq_right hs_nonpos]
    linarith [show 0 ≤ (σ / 2) * (max (⟪b, xStar + d⟫_ℝ + γ) 0) ^ 2 by positivity]
  · have hxStar : xStar = -(1 / α) • a -
        ((σ * (α * γ - ⟪a, b⟫_ℝ)) / (α * (α + σ * ‖b‖ ^ 2))) • b :=
      p1LinUnconstrainedMin_of_lt a b γ α σ hcase
    have hdenom : 0 < α + σ * ‖b‖ ^ 2 := by positivity
    set sStar : ℝ := (α * γ - ⟪a, b⟫_ℝ) / (α + σ * ‖b‖ ^ 2)
    have hsStar_pos : 0 < sStar := div_pos (by linarith) hdenom
    have hbx : ⟪b, xStar⟫_ℝ + γ = sStar := by
      rw [hxStar, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
        real_inner_comm a b, real_inner_self_eq_norm_sq]
      dsimp only [sStar]; field_simp [hα.ne', hdenom.ne']; ring
    have hgrad : α * ⟪xStar, d⟫_ℝ + ⟪a, d⟫_ℝ = -(σ * (sStar * ⟪b, d⟫_ℝ)) := by
      rw [hxStar, inner_sub_left, real_inner_smul_left, real_inner_smul_left]
      dsimp only [sStar]; field_simp [hα.ne', hdenom.ne']; ring
    have hpen : σ * (sStar * ⟪b, d⟫_ℝ) + (σ / 2) * sStar ^ 2 ≤
        (σ / 2) * (max (⟪b, xStar⟫_ℝ + ⟪b, d⟫_ℝ + γ) 0) ^ 2 := by
      rw [add_right_comm (⟪b, xStar⟫_ℝ) ⟪b, d⟫_ℝ γ, hbx]
      linarith [mul_le_mul_of_nonneg_left
        (real_mul_add_half_sq_le_half_max_sq (s := sStar) (δ := ⟪b, d⟫_ℝ) hsStar_pos.le) hσ.le]
    rw [norm_add_sq_real xStar d, inner_add_right a xStar d, inner_add_right b xStar d,
      hbx, max_eq_left hsStar_pos.le]; linarith

/-- Euclidean projection onto `olgBox n M` for `0 ≤ M`: `j ↦ max (-M) (min (x j) M)`. -/
noncomputable def olgBoxProj (n : ℕ) (M : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun j ↦ max (-M) (min (x j) M)
/-- Definitional unfolding of `olgBoxProj`. -/
theorem olgBoxProj_def (n : ℕ) (M : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    olgBoxProj n M x = WithLp.toLp 2 (fun j ↦ max (-M) (min (x j) M)) := rfl
/-- Coordinatewise evaluation of `olgBoxProj`. -/
@[simp, grind =] theorem olgBoxProj_apply (n : ℕ) (M : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (j : Fin n) : olgBoxProj n M x j = max (-M) (min (x j) M) := rfl
/-- When `0 ≤ M`, `olgBoxProj n M x` lies in `olgBox n M`. -/
theorem olgBoxProj_mem {n : ℕ} {M : ℝ} (hM : 0 ≤ M) (x : EuclideanSpace ℝ (Fin n)) :
    olgBoxProj n M x ∈ olgBox n M := by
  rw [mem_olgBox_iff]; intro j; rw [olgBoxProj_apply, abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩

/-- Euclidean projection `olgBoxProj n M x` minimizes squared distance to `x` over `olgBox n M`. -/
theorem isMinOn_olgBoxProj_dist {n : ℕ} {M : ℝ} (hM : 0 ≤ M) (x : EuclideanSpace ℝ (Fin n)) :
    IsMinOn (fun y ↦ ‖x - y‖ ^ 2) (olgBox n M) (olgBoxProj n M x) := by
  rw [isMinOn_iff, EuclideanSpace.real_norm_sq_eq]; intro y hy
  rw [EuclideanSpace.real_norm_sq_eq]; refine Finset.sum_le_sum fun j _ ↦ ?_
  have hj := abs_le.mp ((mem_olgBox_iff n M y).mp hy j)
  simp only [PiLp.sub_apply, olgBoxProj_apply]; set xj : ℝ := x j; set yj : ℝ := y j
  rcases le_total xj (-M) with hle | hge
  · rw [min_eq_left (by linarith), max_eq_left hle, show (xj - -M) ^ 2 = (-M - xj) ^ 2 by ring,
      show (xj - yj) ^ 2 = (yj - xj) ^ 2 by ring]
    exact (sq_le_sq₀ (by linarith) (by linarith)).mpr (by linarith)
  · rcases le_total xj M with hle2 | hge2
    · rw [min_eq_left hle2, max_eq_right hge, sub_self, zero_pow two_ne_zero]; exact sq_nonneg _
    · rw [min_eq_right hge2, max_eq_right (by linarith)]
      exact (sq_le_sq₀ (by linarith) (by linarith)).mpr (by linarith)

private noncomputable def olgVec2 (x0 x1 : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun j : Fin 2 ↦ if j.1 = 0 then x0 else x1
private lemma olgVec2_eq_iff (x : EuclideanSpace ℝ (Fin 2)) (x0 x1 : ℝ) :
    x = olgVec2 x0 x1 ↔ x 0 = x0 ∧ x 1 = x1 := by
  rw [PiLp.ext_iff, Fin.forall_fin_two]; simp [olgVec2]
private lemma olgVec2_inner_ab : ⟪olgVec2 (-2) 0, olgVec2 1 1⟫_ℝ = -2 := by
  rw [PiLp.inner_apply]; simp [olgVec2]
private lemma olgVec2_norm_b : ‖olgVec2 1 1‖ ^ 2 = 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]; simp [olgVec2]
private lemma eval_p1_2d (x0 x1 : ℝ) :
    p1LinSubproblemObj (olgVec2 (-2) 0) (olgVec2 1 1) 0 1 1 (olgVec2 x0 x1) =
      (1 / 2 : ℝ) * (x0 ^ 2 + x1 ^ 2) + (-2 * x0) + (1 / 2 : ℝ) * (max (x0 + x1) 0) ^ 2 := by
  rw [p1LinSubproblemObj_apply, EuclideanSpace.real_norm_sq_eq, PiLp.inner_apply, PiLp.inner_apply]
  simp [olgVec2]; ring

/-- Counterexample showing that projecting the exact unconstrained minimizer onto `olgBox 2 1`
does NOT solve the box-constrained `p = 1` linearized MALM subproblem in general. -/
theorem erratum_olg_box_proj_not_min :
    ∃ (a b : EuclideanSpace ℝ (Fin 2)),
      ⟪a, b⟫_ℝ < (1 : ℝ) * 0 ∧
      ¬ IsMinOn (p1LinSubproblemObj a b 0 1 1) (olgBox 2 1)
        (olgBoxProj 2 1 (p1LinUnconstrainedMin a b 0 1 1)) := by
  refine ⟨olgVec2 (-2) 0, olgVec2 1 1, by rw [olgVec2_inner_ab]; norm_num, fun hmin ↦ ?_⟩
  have hp : olgBoxProj 2 1 (p1LinUnconstrainedMin (olgVec2 (-2) 0) (olgVec2 1 1) 0 1 1) =
      olgVec2 1 (-(2 / 3)) := by
    rw [p1LinUnconstrainedMin_of_lt _ _ 0 1 1 (by rw [olgVec2_inner_ab]; norm_num),
      olgVec2_inner_ab, olgVec2_norm_b, olgVec2_eq_iff]
    simp only [olgBoxProj_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, olgVec2]; norm_num
  have hle := hmin (show olgVec2 1 (-(1 / 2)) ∈ olgBox 2 1 by
    rw [mem_olgBox_iff, Fin.forall_fin_two]; simp only [olgVec2]; norm_num)
  change p1LinSubproblemObj _ _ 0 1 1 _ ≤ p1LinSubproblemObj _ _ 0 1 1 _ at hle
  rw [hp, eval_p1_2d, eval_p1_2d] at hle; norm_num at hle

/-- Counterexample showing that the paper's Eq. (1381) closed-form expression does not solve the
unconstrained `p = 1` linearized MALM subproblem under either reading of `b_t b_t^T`. -/
theorem erratum_olg_paper_unconstrained_not_min :
    ∃ (a b : EuclideanSpace ℝ (Fin 2)),
      ⟪a, b⟫_ℝ < (1 : ℝ) * 0 ∧
      ¬ IsMinOn (p1LinSubproblemObj a b 0 1 1) Set.univ
        (-(1 / 1 : ℝ) • (a + (1 * 0 / 2 : ℝ) • b) +
          ((1 : ℝ) / (2 * 1 ^ 2 + 1 * 1 * ‖b‖ ^ 2)) • (⟪b, a⟫_ℝ • b)) ∧
      ¬ IsMinOn (p1LinSubproblemObj a b 0 1 1) Set.univ
        (-(1 / 1 : ℝ) • (a + (1 * 0 / 2 : ℝ) • b) +
          ((1 : ℝ) / (2 * 1 ^ 2 + 1 * 1 * ‖b‖ ^ 2)) • b) := by
  have hba : ⟪olgVec2 1 1, olgVec2 (-2) 0⟫_ℝ = -2 := by
    rw [real_inner_comm (olgVec2 (-2) 0) (olgVec2 1 1), olgVec2_inner_ab]
  refine ⟨olgVec2 (-2) 0, olgVec2 1 1, by rw [olgVec2_inner_ab]; norm_num, fun h1 ↦ ?_,
    fun h2 ↦ ?_⟩
  · have hle := h1 (Set.mem_univ (olgVec2 (4 / 3) (-(2 / 3))))
    rw [show -(1 / 1 : ℝ) • (olgVec2 (-2) 0 + (1 * 0 / 2 : ℝ) • olgVec2 1 1) +
        ((1 : ℝ) / (2 * 1 ^ 2 + 1 * 1 * ‖olgVec2 1 1‖ ^ 2)) •
          (⟪olgVec2 1 1, olgVec2 (-2) 0⟫_ℝ • olgVec2 1 1) = olgVec2 (3 / 2) (-(1 / 2)) by
      rw [hba, olgVec2_norm_b, olgVec2_eq_iff]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, olgVec2]; norm_num] at hle
    change p1LinSubproblemObj _ _ 0 1 1 _ ≤ p1LinSubproblemObj _ _ 0 1 1 _ at hle
    rw [eval_p1_2d, eval_p1_2d] at hle; norm_num at hle
  · have hle := h2 (Set.mem_univ (olgVec2 (4 / 3) (-(2 / 3))))
    rw [show -(1 / 1 : ℝ) • (olgVec2 (-2) 0 + (1 * 0 / 2 : ℝ) • olgVec2 1 1) +
        ((1 : ℝ) / (2 * 1 ^ 2 + 1 * 1 * ‖olgVec2 1 1‖ ^ 2)) • olgVec2 1 1 =
        olgVec2 (9 / 4) (1 / 4) by
      rw [olgVec2_norm_b, olgVec2_eq_iff]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, olgVec2]; norm_num] at hle
    change p1LinSubproblemObj _ _ 0 1 1 _ ≤ p1LinSubproblemObj _ _ 0 1 1 _ at hle
    rw [eval_p1_2d, eval_p1_2d] at hle; norm_num at hle

end SubproblemEquivalence

/-! ### Concrete time-varying 2D OLG witness -/

section ConcreteOLGWitness

/-- Ambient decision dimension `n = 2` for the concrete OLG instance. -/
def olgDim : ℕ := 2
/-- Sample count `k = 2` per round for the concrete OLG instance. -/
def olgSamples : ℕ := 2
/-- Box radius `M = 2` for the concrete OLG instance. -/
def olgRadius : ℝ := 2
/-- Box feasible domain `C = {x ∈ ℝ² | ∀ j, |x j| ≤ 2}` for the concrete OLG instance. -/
def olgBox2 : Set (EuclideanSpace ℝ (Fin 2)) := olgBox 2 2
/-- Membership characterization for `olgBox2`. -/
theorem mem_olgBox2_iff (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ olgBox2 ↔ ∀ j : Fin 2, |x j| ≤ 2 := Iff.rfl
/-- Convexity of `olgBox2`. -/
theorem convex_olgBox2 : Convex ℝ olgBox2 := convex_olgBox 2 2
/-- Closedness of `olgBox2`. -/
theorem isClosed_olgBox2 : IsClosed olgBox2 := isClosed_olgBox 2 2
/-- The origin belongs to `olgBox2`. -/
theorem zero_mem_olgBox2 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ olgBox2 := fun _ ↦ by simp

/-- Bounded diameter verification (`HasBoundedDiam olgBox2 6`) for `[-2, 2]^2`. -/
theorem hasBoundedDiam_olgBox2 : HasBoundedDiam olgBox2 6 := by
  refine ⟨by norm_num, fun x hx y hy ↦ ?_⟩
  rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num), EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  have hx0 := abs_le.mp (hx 0); have hx1 := abs_le.mp (hx 1)
  have hy0 := abs_le.mp (hy 0); have hy1 := abs_le.mp (hy 1)
  simp only [PiLp.sub_apply]; nlinarith

/-- Time-varying feature vectors `u_{i, t} ∈ ℝ²` for the concrete OLG instance. -/
noncomputable def olgData (t : ℕ) (i : Fin 2) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2
  fun j : Fin 2 ↦ if i = j then 1 + (1 / 2 : ℝ) * Real.sin t else (1 / 2 : ℝ) * Real.cos t
/-- Definitional unfolding of `olgData`. -/
theorem olgData_def (t : ℕ) (i : Fin 2) : olgData t i = WithLp.toLp 2 (fun j : Fin 2 ↦
    if i = j then 1 + (1 / 2 : ℝ) * Real.sin t else (1 / 2 : ℝ) * Real.cos t) := rfl
/-- Coordinatewise evaluation of `olgData`. -/
@[simp, grind =] theorem olgData_apply (t : ℕ) (i j : Fin 2) :
    olgData t i j = if i = j then 1 + (1 / 2 : ℝ) * Real.sin t else (1 / 2 : ℝ) * Real.cos t := rfl

/-- Binary labels `l_{i, t} ∈ {-1, 1}` for the concrete OLG instance. -/
def olgLabel (_t : ℕ) (i : Fin 2) : ℝ := if i.1 = 0 then 1 else -1
/-- Definitional unfolding of `olgLabel`. -/
theorem olgLabel_def : olgLabel = fun (_t : ℕ) (i : Fin 2) ↦ if i.1 = 0 then (1 : ℝ) else -1 := rfl
/-- Pointwise evaluation of `olgLabel`. -/
@[simp, grind =] theorem olgLabel_apply (t : ℕ) (i : Fin 2) :
    olgLabel t i = if i.1 = 0 then 1 else -1 := rfl

/-- Time-varying sparsity threshold `a_t = 1 + (1 / 2) * sin t ∈ [1/2, 3/2]`. -/
noncomputable def olgThresh (t : ℕ) : ℝ := 1 + (1 / 2 : ℝ) * Real.sin t
/-- Definitional unfolding of `olgThresh`. -/
theorem olgThresh_def : olgThresh = fun t : ℕ ↦ 1 + (1 / 2 : ℝ) * Real.sin t := rfl
/-- Pointwise evaluation of `olgThresh`. -/
@[simp, grind =] theorem olgThresh_apply (t : ℕ) :
    olgThresh t = 1 + (1 / 2 : ℝ) * Real.sin t := rfl

/-- Time-varying logistic regression loss `f_t(x)` for the concrete OLG instance. -/
noncomputable def olgObj (t : ℕ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  logisticLoss (olgData t) (olgLabel t) x
/-- Definitional unfolding of `olgObj`. -/
theorem olgObj_def (t : ℕ) : olgObj t = fun x ↦ logisticLoss (olgData t) (olgLabel t) x := rfl
/-- Pointwise evaluation of `olgObj`. -/
@[simp, grind =] theorem olgObj_apply (t : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    olgObj t x = logisticLoss (olgData t) (olgLabel t) x := rfl

/-- Exact gradient `∇ f_t(x)` for the concrete OLG instance. -/
noncomputable def olgObjGrad (t : ℕ) (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  logisticLossGrad (olgData t) (olgLabel t) x
/-- Definitional unfolding of `olgObjGrad`. -/
theorem olgObjGrad_def (t : ℕ) :
    olgObjGrad t = fun x ↦ logisticLossGrad (olgData t) (olgLabel t) x := rfl
/-- Pointwise evaluation of `olgObjGrad`. -/
@[simp, grind =] theorem olgObjGrad_apply (t : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    olgObjGrad t x = logisticLossGrad (olgData t) (olgLabel t) x := rfl

/-- Scalar `ℓ¹` sparsity constraint `g_t(x) = ‖x‖₁ - a_t` in `EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def olgConstr (t : ℕ) (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 fun _ : Fin 1 ↦ l1Constraint (olgThresh t) x
/-- Definitional unfolding of `olgConstr`. -/
theorem olgConstr_def (t : ℕ) :
    olgConstr t = fun x ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ l1Constraint (olgThresh t) x) := rfl
/-- Coordinatewise evaluation of `olgConstr`. -/
@[simp, grind =] theorem olgConstr_apply (t : ℕ) (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 1) :
    olgConstr t x i = l1Constraint (olgThresh t) x := rfl

/-- Subgradient selector `v_{t, x}^{(0)} ∈ ∂ g_t^{(0)}(x)` for the concrete OLG instance. -/
noncomputable def olgConstrSubgrad (_t : ℕ) (x : EuclideanSpace ℝ (Fin 2)) (_i : Fin 1) :
    EuclideanSpace ℝ (Fin 2) := l1ConstraintSubgrad x
/-- Definitional unfolding of `olgConstrSubgrad`. -/
theorem olgConstrSubgrad_def : olgConstrSubgrad =
    fun (_t : ℕ) (x : EuclideanSpace ℝ (Fin 2)) (_i : Fin 1) ↦ l1ConstraintSubgrad x := rfl
/-- Pointwise evaluation of `olgConstrSubgrad`. -/
@[simp, grind =] theorem olgConstrSubgrad_apply (t : ℕ) (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 1) :
    olgConstrSubgrad t x i = l1ConstraintSubgrad x := rfl

/-- Slater point `xHat = 0 ∈ olgBox2` for the concrete OLG instance. -/
def olgSlater : EuclideanSpace ℝ (Fin 2) := 0
/-- Membership of `olgSlater` in `olgBox2`. -/
theorem olgSlater_mem_olgBox2 : olgSlater ∈ olgBox2 := zero_mem_olgBox2

/-- Standing subgradient bound (`HasBoundedSubgrad olgBox2 olgObj olgConstr T 5 3`). -/
theorem hasBoundedSubgrad_olg2 (T : ℕ) : HasBoundedSubgrad olgBox2 olgObj olgConstr T 5 3 := by
  have hbase := hasBoundedSubgrad_olg (C := olgBox2) olgData olgLabel olgThresh T (B := 2)
    (by norm_num) (fun t _ i ↦ by fin_cases i <;> simp [olgLabel_apply]) (fun t _ i ↦ by
      rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num), EuclideanSpace.real_norm_sq_eq,
        Fin.sum_univ_two]
      have hs1 := Real.neg_one_le_sin (t : ℝ); have hs2 := Real.sin_le_one (t : ℝ)
      have hc1 := Real.neg_one_le_cos (t : ℝ); have hc2 := Real.cos_le_one (t : ℝ)
      fin_cases i <;> simp only [olgData_apply] <;> norm_num <;> nlinarith)
  rw [hasBoundedSubgrad_def] at hbase ⊢; simp only [Nat.cast_ofNat] at hbase
  have hsqrt2 : √(2 : ℝ) ≤ 2 := (Real.sqrt_le_iff).mpr ⟨by norm_num, by norm_num⟩
  exact ⟨by norm_num, by norm_num, fun t ht ↦ ⟨(hbase.2.2 t ht).1, (hbase.2.2 t ht).2.1,
    fun x hx ↦ ⟨fun w hw ↦ by linarith [((hbase.2.2 t ht).2.2 x hx).1 w hw],
      fun i v hv ↦ (((hbase.2.2 t ht).2.2 x hx).2 i v hv).trans (by linarith)⟩⟩⟩

/-- Slater strict feasibility (`HasSlaterPoint olgBox2 olgConstr T (1 / 2) olgSlater`). -/
theorem hasSlaterPoint_olg2 (T : ℕ) : HasSlaterPoint olgBox2 olgConstr T (1 / 2) olgSlater := by
  refine ⟨by norm_num, olgSlater_mem_olgBox2, fun t _ i ↦ ?_⟩
  fin_cases i; have hs := Real.neg_one_le_sin (t : ℝ)
  simp only [olgConstr_apply, l1Constraint_apply, olgSlater, PiLp.zero_apply, abs_zero,
    Finset.sum_const_zero, olgThresh_apply]; linarith

/-- Global linearized lower-model verification (`νg = 16`) for the concrete OLG instance. -/
theorem isGlobalLowerModel_olg2_lin (T : ℕ) :
    IsGlobalLowerModel olgBox2 olgObj olgConstr
      (linModelF olgObj olgObjGrad) (linModelG olgConstr olgConstrSubgrad) T 16 := by
  refine isGlobalLowerModel_linModel (by norm_num)
    (fun t _ x _ ↦ logisticLoss_grad_mem_hilbertSubdiff (olgData t) (olgLabel t) x)
    (fun t _ x _ i ↦ by fin_cases i; exact l1Constraint_subgrad_mem_hilbertSubdiff (olgThresh t) x)
    fun t _ x hx y hy ↦ ?_
  rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num), EuclideanSpace.real_norm_sq_eq]
  have hs1 := Real.neg_one_le_sin (t : ℝ); have hs2 := Real.sin_le_one (t : ℝ)
  have hg_abs : |olgConstr t x 0| ≤ 7 / 2 := by
    rw [olgConstr_apply, l1Constraint_apply, Fin.sum_univ_two, olgThresh_apply, abs_le]
    constructor <;> linarith [abs_nonneg (x 0), abs_nonneg (x 1), hx 0, hx 1]
  have hsub_norm : ‖l1ConstraintSubgrad x‖ ≤ 2 :=
    norm_l1ConstraintSubgrad_eq x ▸ (Real.sqrt_le_iff).mpr ⟨by norm_num, by norm_num⟩
  have hinner_abs : |⟪l1ConstraintSubgrad x, y - x⟫_ℝ| ≤ 12 := (abs_real_inner_le_norm _ _).trans
    ((mul_le_mul hsub_norm (hasBoundedDiam_olgBox2.2 y hy x hx) (norm_nonneg _)
      (by norm_num)).trans_eq (by norm_num))
  have hcoord_abs : |linModelG olgConstr olgConstrSubgrad t x y 0| ≤ 16 := by
    rw [linModelG_apply, olgConstrSubgrad_apply]
    linarith [abs_add_le (olgConstr t x 0) ⟪l1ConstraintSubgrad x, y - x⟫_ℝ]
  simpa only [Fin.sum_univ_one, sq_abs] using
    sq_le_sq' (by linarith [abs_nonneg (linModelG olgConstr olgConstrSubgrad t x y 0)]) hcoord_abs

end ConcreteOLGWitness

end Papers.arxiv_2205_09571
