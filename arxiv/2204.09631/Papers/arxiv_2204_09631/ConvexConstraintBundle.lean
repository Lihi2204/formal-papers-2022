module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jingyi Wang and Cosmin G. Petra,
"An optimization algorithm for nonsmooth nonconvex problems with upper-C^2 objective",
arXiv:2204.09631 (arXiv:2204.09631v1), https://arxiv.org/abs/2204.09631. Original paper
copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2204_09631.Problem

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.Sequences

/-!
# Line-Search-Free Bundle Method under Convex Feasible Constraints

Formalizes the exact-constraint quadratic bundle subproblem (`IsConvexBundleModelOpt`,
`IsConvexBundleSubproblemOpt`, `existsUnique_isConvexBundleSubproblemOpt`,
`isClarkeKKTPoint_of_isConvexBundleSubproblemOpt_zero`), line-search-free trajectory semantics and
global Clarke KKT convergence (`ConvexBundleThresholds`, `ConvexBundleTrajectory`,
`IsConvexBundleRun`, `IsConvexBundleRun.exists_eventually_const_α`,
`IsConvexBundleRun.tendsto_norm_d_zero`, `BoxEqProblem.eventually_hasLICQ_of_contDiff`,
`IsConvexBundleRun.isClarkeKKTPoint_of_mapClusterPt`), and a 2D non-vacuity witness
(`convexWitnessProblem`, `isConvexBundleRun_convexWitnessTraj`,
`convexWitness_nonvacuous_convergence`), under standard Lean axioms.

Anchored to `arXiv:2204.09631v1`, `Sections_journal/Algorithm2.tex` (lines 827–848, formalized
under standard Lean axioms): Proposition 3.9 and Eq. (3.45).
-/

public section
open Filter Set
open scoped Topology BigOperators Gradient InnerProductSpace ContDiff NNReal

namespace Papers.arxiv_2204_09631
open Optimization VariationalAnalysis NonsmoothOptimization

/-! ### 1. Exact-Constraint Convex Bundle Subproblem -/
section ConvexBundleSubproblem
variable {n m : ℕ}

/-- Primal-point global optimality for `bundleQuadModelX P.r xk gk αk` on `P.feasibleSet`. -/
def IsConvexBundleModelOpt (P : BoxEqProblem n m) (xk gk : EuclideanSpace ℝ (Fin n)) (αk : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Prop := x ∈ P.feasibleSet ∧
  ∀ y ∈ P.feasibleSet, bundleQuadModelX P.r xk gk αk x ≤ bundleQuadModelX P.r xk gk αk y
/-- Definitional unfolding of `IsConvexBundleModelOpt`. -/
theorem isConvexBundleModelOpt_def (P : BoxEqProblem n m) (xk gk : EuclideanSpace ℝ (Fin n))
    (αk : ℝ) (x : EuclideanSpace ℝ (Fin n)) : IsConvexBundleModelOpt P xk gk αk x =
      (x ∈ P.feasibleSet ∧ ∀ y ∈ P.feasibleSet,
        bundleQuadModelX P.r xk gk αk x ≤ bundleQuadModelX P.r xk gk αk y) := by rfl
@[grind =] theorem isConvexBundleModelOpt_iff (P : BoxEqProblem n m)
    (xk gk : EuclideanSpace ℝ (Fin n)) (αk : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    IsConvexBundleModelOpt P xk gk αk x ↔ x ∈ P.feasibleSet ∧ ∀ y ∈ P.feasibleSet,
      bundleQuadModelX P.r xk gk αk x ≤ bundleQuadModelX P.r xk gk αk y := by rfl

/-- Step-variable optimality for `bundleQuadModel (P.r xk) gk αk` on `xk + d ∈ P.feasibleSet`. -/
def IsConvexBundleSubproblemOpt (P : BoxEqProblem n m) (xk gk : EuclideanSpace ℝ (Fin n))
    (αk : ℝ) (dk : EuclideanSpace ℝ (Fin n)) : Prop := xk + dk ∈ P.feasibleSet ∧
  ∀ d : EuclideanSpace ℝ (Fin n), xk + d ∈ P.feasibleSet →
    bundleQuadModel (P.r xk) gk αk dk ≤ bundleQuadModel (P.r xk) gk αk d
/-- Definitional unfolding of `IsConvexBundleSubproblemOpt`. -/
theorem isConvexBundleSubproblemOpt_def (P : BoxEqProblem n m) (xk gk : EuclideanSpace ℝ (Fin n))
    (αk : ℝ) (dk : EuclideanSpace ℝ (Fin n)) : IsConvexBundleSubproblemOpt P xk gk αk dk =
      (xk + dk ∈ P.feasibleSet ∧ ∀ d : EuclideanSpace ℝ (Fin n), xk + d ∈ P.feasibleSet →
        bundleQuadModel (P.r xk) gk αk dk ≤ bundleQuadModel (P.r xk) gk αk d) := by rfl
@[grind =] theorem isConvexBundleSubproblemOpt_iff (P : BoxEqProblem n m)
    (xk gk : EuclideanSpace ℝ (Fin n)) (αk : ℝ) (dk : EuclideanSpace ℝ (Fin n)) :
    IsConvexBundleSubproblemOpt P xk gk αk dk ↔ xk + dk ∈ P.feasibleSet ∧
      ∀ d : EuclideanSpace ℝ (Fin n), xk + d ∈ P.feasibleSet →
        bundleQuadModel (P.r xk) gk αk dk ≤ bundleQuadModel (P.r xk) gk αk d := by rfl
/-- Equivalence between step optimality at `dk` and primal-point optimality at `xk + dk`. -/
theorem isConvexBundleSubproblemOpt_iff_modelOpt (P : BoxEqProblem n m)
    (xk gk : EuclideanSpace ℝ (Fin n)) (αk : ℝ) (dk : EuclideanSpace ℝ (Fin n)) :
    IsConvexBundleSubproblemOpt P xk gk αk dk ↔ IsConvexBundleModelOpt P xk gk αk (xk + dk) :=
  and_congr_right fun _ ↦ ⟨fun h y hy ↦ by
    simpa [bundleQuadModelX_eq_bundleQuadModel] using h (y - xk) (by simpa using hy),
    fun h d hd ↦ by simpa [bundleQuadModelX_eq_bundleQuadModel] using h (xk + d) hd⟩

private lemma isClosed_feasibleSet_of_cont (P : BoxEqProblem n m)
    (hc : ∀ j : Fin m, Continuous (fun x ↦ P.c x j)) : IsClosed P.feasibleSet := by
  rw [show P.feasibleSet = (⋂ j, {x | P.c x j = 0}) ∩ zeroBox P.xUpper by
    ext x
    simp [BoxEqProblem.isFeasible_iff, funext_iff]]
  exact (isClosed_iInter fun j ↦ isClosed_eq (hc j) continuous_const).inter
    (isClosed_zeroBox P.xUpper)

/-- Variational inequality `0 ≤ ⟪gk + αk • dk, y - (xk + dk)⟫_ℝ` on convex `P.feasibleSet`. -/
theorem IsConvexBundleSubproblemOpt.inner_grad_nonneg {P : BoxEqProblem n m}
    {xk gk dk : EuclideanSpace ℝ (Fin n)} {αk : ℝ} (hconv : Convex ℝ P.feasibleSet)
    (hopt : IsConvexBundleSubproblemOpt P xk gk αk dk) {y : EuclideanSpace ℝ (Fin n)}
    (hy : y ∈ P.feasibleSet) : 0 ≤ ⟪gk + αk • dk, y - (xk + dk)⟫_ℝ := by
  by_contra! hneg; let v : EuclideanSpace ℝ (Fin n) := y - (xk + dk)
  let B : ℝ := |αk| * ‖v‖ ^ 2 + 1; have hB : 0 < B := by positivity
  let t : ℝ := min 1 ((-⟪gk + αk • dk, v⟫_ℝ) / B)
  have ht : 0 < t := lt_min one_pos (div_pos (neg_pos.2 hneg) hB)
  have htf : xk + (dk + t • v) ∈ P.feasibleSet := by
    rw [show xk + (dk + t • v) = (1 - t) • (xk + dk) + t • y by
      dsimp [v]; rw [sub_smul, one_smul, smul_sub]; abel]
    exact hconv hopt.1 hy (sub_nonneg.2 (min_le_left _ _)) ht.le (sub_add_cancel 1 t)
  have hle := sub_nonneg.2 (hopt.2 (dk + t • v) htf)
  rw [bundleQuadModel_apply, bundleQuadModel_apply, inner_add_right, inner_smul_right,
    norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_right] at hle
  have hdiv : 0 ≤ ⟪gk + αk • dk, v⟫_ℝ + (1 / 2 : ℝ) * αk * t * ‖v‖ ^ 2 :=
    nonneg_of_mul_nonneg_right (by rw [inner_add_left, real_inner_smul_left]; linarith) ht
  have htB : t * B ≤ -⟪gk + αk • dk, v⟫_ℝ := (le_div_iff₀ hB).1 (min_le_right _ _)
  nlinarith [le_abs_self αk, mul_nonneg ht.le (sq_nonneg ‖v‖)]

/-- Strict convexity uniqueness of the exact-constraint bundle step `dk` when `0 < αk`. -/
theorem eq_of_isConvexBundleSubproblemOpt {P : BoxEqProblem n m} (hconv : Convex ℝ P.feasibleSet)
    {xk gk d₁ d₂ : EuclideanSpace ℝ (Fin n)} {αk : ℝ} (hα : 0 < αk)
    (hd₁ : IsConvexBundleSubproblemOpt P xk gk αk d₁)
    (hd₂ : IsConvexBundleSubproblemOpt P xk gk αk d₂) : d₁ = d₂ := by
  by_contra hne; have h₁ := hd₁.inner_grad_nonneg hconv hd₂.1
  have h₂ := hd₂.inner_grad_nonneg hconv hd₁.1
  rw [show (xk + d₂) - (xk + d₁) = d₂ - d₁ by abel] at h₁
  rw [show (xk + d₁) - (xk + d₂) = -(d₂ - d₁) by abel, inner_neg_right] at h₂
  have hdiff : ⟪gk + αk • d₁, d₂ - d₁⟫_ℝ - ⟪gk + αk • d₂, d₂ - d₁⟫_ℝ = -αk * ‖d₂ - d₁‖ ^ 2 := by
    rw [← inner_sub_left, show (gk + αk • d₁) - (gk + αk • d₂) = -αk • (d₂ - d₁) by
      rw [neg_smul]; module, real_inner_smul_left, real_inner_self_eq_norm_sq]
  nlinarith [sq_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hne)))]

/-- Existence and uniqueness of the exact-constraint bundle step `dk` when `P.feasibleSet` is
convex and nonempty, `P.c` has continuous components, and `0 < αk`. -/
theorem existsUnique_isConvexBundleSubproblemOpt (P : BoxEqProblem n m)
    (xk gk : EuclideanSpace ℝ (Fin n)) (hconv : Convex ℝ P.feasibleSet)
    (hne : P.feasibleSet.Nonempty) (hc : ∀ j : Fin m, Continuous (fun x ↦ P.c x j))
    {αk : ℝ} (hα : 0 < αk) :
    ∃! dk : EuclideanSpace ℝ (Fin n), IsConvexBundleSubproblemOpt P xk gk αk dk := by
  have hsub : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ x - xk) :=
    continuous_id.sub continuous_const
  have hcont_mod : Continuous (bundleQuadModelX P.r xk gk αk) := by
    rw [show bundleQuadModelX P.r xk gk αk = fun x ↦
        P.r xk + ⟪gk, x - xk⟫_ℝ + (1 / 2 : ℝ) * αk * ‖x - xk‖ ^ 2 from
      funext fun x ↦ bundleQuadModelX_apply P.r xk gk αk x]
    exact (continuous_const.add (continuous_const.inner hsub)).add
      (continuous_const.mul ((continuous_norm.comp hsub).pow 2))
  obtain ⟨xStar, hxStar, hmin⟩ := ((isCompact_zeroBox P.xUpper).of_isClosed_subset
    (isClosed_feasibleSet_of_cont P hc) fun _ hx ↦
      ((P.isFeasible_iff _).1 (P.mem_feasibleSet_iff.1 hx)).2).exists_isMinOn hne
      hcont_mod.continuousOn
  have hopt : IsConvexBundleSubproblemOpt P xk gk αk (xStar - xk) :=
    (isConvexBundleSubproblemOpt_iff_modelOpt P xk gk αk (xStar - xk)).2
      (by rw [add_sub_cancel]; exact ⟨hxStar, fun y hy ↦ hmin hy⟩)
  exact ⟨xStar - xk, hopt, fun d₁ hd₁ ↦ eq_of_isConvexBundleSubproblemOpt hconv hα hd₁ hopt⟩

/-- Descent inequality `0 ≤ -⟪gk, dk⟫_ℝ - αk * ‖dk‖ ^ 2` at a feasible iterate `xk`. -/
theorem IsConvexBundleSubproblemOpt.neg_inner_sub_norm_sq_nonneg {P : BoxEqProblem n m}
    {xk gk dk : EuclideanSpace ℝ (Fin n)} {αk : ℝ} (hconv : Convex ℝ P.feasibleSet)
    (hxk : xk ∈ P.feasibleSet) (hopt : IsConvexBundleSubproblemOpt P xk gk αk dk) :
    0 ≤ -⟪gk, dk⟫_ℝ - αk * ‖dk‖ ^ 2 := by
  have hvi := hopt.inner_grad_nonneg hconv hxk
  rw [show xk - (xk + dk) = -dk by abel, inner_neg_right, inner_add_left,
    real_inner_smul_left, real_inner_self_eq_norm_sq] at hvi; linarith
/-- Lower bound `(1 / 2) * αk * ‖dk‖ ^ 2 ≤ bundlePredChange gk αk dk` at feasible `xk`. -/
theorem IsConvexBundleSubproblemOpt.bundlePredChange_ge {P : BoxEqProblem n m}
    {xk gk dk : EuclideanSpace ℝ (Fin n)} {αk : ℝ} (hconv : Convex ℝ P.feasibleSet)
    (hxk : xk ∈ P.feasibleSet) (hopt : IsConvexBundleSubproblemOpt P xk gk αk dk) :
    (1 / 2 : ℝ) * αk * ‖dk‖ ^ 2 ≤ bundlePredChange gk αk dk := by
  rw [bundlePredChange_apply]; linarith [hopt.neg_inner_sub_norm_sq_nonneg hconv hxk]

private lemma hasStrictFDerivAt_bundleQuadModelX (r : EuclideanSpace ℝ (Fin n) → ℝ)
    (xk gk : EuclideanSpace ℝ (Fin n)) (αk : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    HasStrictFDerivAt (bundleQuadModelX r xk gk αk) (innerSL ℝ (gk + αk • (x - xk))) x := by
  have hsub : ContDiff ℝ 1 (fun y : EuclideanSpace ℝ (Fin n) ↦ y - xk) :=
    contDiff_id.sub contDiff_const
  have hcomp := (hasGradientAt_bundleQuadModel (r xk) gk αk (x - xk)).hasFDerivAt.comp x
    ((hasFDerivAt_id x).sub_const xk)
  have hf : HasFDerivAt (bundleQuadModelX r xk gk αk) (innerSL ℝ (gk + αk • (x - xk))) x := by
    rw [show bundleQuadModelX r xk gk αk = bundleQuadModel (r xk) gk αk ∘ fun y ↦ id y - xk from
      funext fun y ↦ bundleQuadModelX_eq_bundleQuadModel r xk gk αk y]
    exact hcomp.congr_fderiv (by ext v; rfl)
  rw [← hf.fderiv]
  have hcd : ContDiff ℝ 1 (bundleQuadModelX r xk gk αk) := by
    rw [show bundleQuadModelX r xk gk αk = fun y ↦
        r xk + ⟪gk, y - xk⟫_ℝ + (1 / 2 : ℝ) * αk * ‖y - xk‖ ^ 2 from
      funext fun y ↦ bundleQuadModelX_apply r xk gk αk y]
    exact (contDiff_const.add (contDiff_const.inner ℝ hsub)).add
      (contDiff_const.mul (hsub.norm_sq ℝ))
  exact hcd.contDiffAt.hasStrictFDerivAt_fderiv one_ne_zero
/-- Exact Clarke subdifferential of `bundleQuadModelX r xk gk αk` at `x`. -/
@[simp] theorem clarkeGradSubdiff_bundleQuadModelX (r : EuclideanSpace ℝ (Fin n) → ℝ)
    (xk gk : EuclideanSpace ℝ (Fin n)) (αk : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    VariationalAnalysis.clarkeGradSubdiff (bundleQuadModelX r xk gk αk) x =
      {gk + αk • (x - xk)} :=
  (hasStrictFDerivAt_bundleQuadModelX r xk gk αk x).clarkeGradSubdiff_eq_singleton

private lemma exists_trial_kkt_of_hasLICQ {P : BoxEqProblem n m}
    {xk gk dk : EuclideanSpace ℝ (Fin n)} {αk : ℝ}
    (hopt : IsConvexBundleSubproblemOpt P xk gk αk dk)
    (hc : ∀ j : Fin m, ContDiffAt ℝ 1 (fun x ↦ P.c x j) (xk + dk))
    (hlicq : P.toNonlinearProgram.HasLICQ (xk + dk)) :
    ({ r := bundleQuadModelX P.r xk gk αk, c := P.c, xUpper := P.xUpper } :
      BoxEqProblem n m).IsClarkeKKTPoint (xk + dk) := by
  let Pmod : BoxEqProblem n m :=
    { r := bundleQuadModelX P.r xk gk αk, c := P.c, xUpper := P.xUpper }
  have hmod := (isConvexBundleSubproblemOpt_iff_modelOpt P xk gk αk dk).1 hopt
  obtain ⟨K, U, hU, hlip⟩ :=
    (hasStrictFDerivAt_bundleQuadModelX P.r xk gk αk (xk + dk)).exists_lipschitzOnWith
  have hmod_feas : Pmod.IsFeasible (xk + dk) := by
    rw [BoxEqProblem.isFeasible_iff]
    exact (P.isFeasible_iff _).1 (P.mem_feasibleSet_iff.1 hmod.1)
  have hmod_min : IsLocalMinOn Pmod.r Pmod.feasibleSet (xk + dk) := by
    refine IsMinOn.isLocalMinOn fun y hy ↦ hmod.2 y ?_
    rw [BoxEqProblem.mem_feasibleSet_iff, BoxEqProblem.isFeasible_iff] at hy ⊢
    exact hy
  have hmod_licq : Pmod.toNonlinearProgram.HasLICQ (xk + dk) :=
    (Pmod.toNonlinearProgram_hasLICQ_iff_forall_sum_eq_zero (xk + dk)).2
      ((P.toNonlinearProgram_hasLICQ_iff_forall_sum_eq_zero (xk + dk)).1 hlicq)
  exact Pmod.isClarkeKKTPoint_of_isLocalMinOn_hasLICQ hmod_min hmod_feas
    ⟨K, K.coe_nonneg, U, hU, fun y hy z hz ↦ by
      simpa [Pmod, Real.dist_eq, dist_eq_norm] using hlip.dist_le_mul y hy z hz⟩ hc hmod_licq
/-- Finite-step KKT termination when `dk = 0` solves `IsConvexBundleSubproblemOpt` under LICQ. -/
theorem isClarkeKKTPoint_of_isConvexBundleSubproblemOpt_zero {P : BoxEqProblem n m}
    {xk gk : EuclideanSpace ℝ (Fin n)} {αk : ℝ}
    (hgk : gk ∈ VariationalAnalysis.clarkeGradSubdiff P.r xk)
    (hopt : IsConvexBundleSubproblemOpt P xk gk αk 0)
    (hc : ∀ j : Fin m, ContDiffAt ℝ 1 (fun x ↦ P.c x j) xk)
    (hlicq : P.toNonlinearProgram.HasLICQ xk) : P.IsClarkeKKTPoint xk := by
  have hkkt := exists_trial_kkt_of_hasLICQ hopt (by simpa using hc) (by simpa using hlicq)
  rw [BoxEqProblem.isClarkeKKTPoint_iff] at hkkt ⊢
  obtain ⟨lam, zetaL, zetaU, hkktAt⟩ := hkkt
  rw [BoxEqProblem.isClarkeKKTAt_iff] at hkktAt
  obtain ⟨⟨g, hg, hstat⟩, hU, hL, hcj, hlc, hnn⟩ := hkktAt
  simp only [clarkeGradSubdiff_bundleQuadModelX, add_zero, sub_self, smul_zero,
    Set.mem_singleton_iff] at hg hstat hU hL hcj hlc hnn
  exact ⟨lam, zetaL, zetaU, (BoxEqProblem.isClarkeKKTAt_iff P xk lam zetaL zetaU).2
    ⟨⟨gk, hgk, hg ▸ hstat⟩, hU, hL, hcj, hlc, hnn⟩⟩
end ConvexBundleSubproblem

/-! ### 2. Line-Search-Free Trajectory Semantics and Global Convergence -/
section ConvexBundleConvergence
variable {n m : ℕ}

/-- Acceptance factors `ηlp ∈ (0, 1]`, `ηlm ≥ 1` and proximal growth `ηα > 1`. -/
@[ext] structure ConvexBundleThresholds where
  /-- Trial acceptance lower factor $\eta_l^+ \in (0, 1]$. -/
  ηlp : ℝ
  /-- Trial acceptance upper factor $\eta_l^- \ge 1$. -/
  ηlm : ℝ
  /-- Proximal growth factor $\eta_\alpha > 1$. -/
  ηα : ℝ
  ηlp_pos : 0 < ηlp
  ηlp_le_one : ηlp ≤ 1
  ηlm_ge_one : 1 ≤ ηlm
  ηα_gt_one : 1 < ηα
/-- Canonical projection from `BundleThresholds` to `ConvexBundleThresholds`. -/
def BundleThresholds.toConvexBundleThresholds (cfg : BundleThresholds) : ConvexBundleThresholds :=
  ⟨cfg.ηlp, cfg.ηlm, cfg.ηα, cfg.ηlp_pos, cfg.ηlp_le_one, cfg.ηlm_ge_one, cfg.ηα_gt_one⟩
/-- Definitional unfolding of `BundleThresholds.toConvexBundleThresholds`. -/
theorem BundleThresholds.toConvexBundleThresholds_def (cfg : BundleThresholds) :
    cfg.toConvexBundleThresholds = ⟨cfg.ηlp, cfg.ηlm, cfg.ηα, cfg.ηlp_pos, cfg.ηlp_le_one,
      cfg.ηlm_ge_one, cfg.ηα_gt_one⟩ := by rfl
@[simp, grind =] theorem BundleThresholds.toConvexBundleThresholds_ηlp (cfg : BundleThresholds) :
    cfg.toConvexBundleThresholds.ηlp = cfg.ηlp := by rfl
@[simp, grind =] theorem BundleThresholds.toConvexBundleThresholds_ηlm (cfg : BundleThresholds) :
    cfg.toConvexBundleThresholds.ηlm = cfg.ηlm := by rfl
@[simp, grind =] theorem BundleThresholds.toConvexBundleThresholds_ηα (cfg : BundleThresholds) :
    cfg.toConvexBundleThresholds.ηα = cfg.ηα := by rfl
/-- Coercion from `BundleThresholds` to `ConvexBundleThresholds`. -/
instance instCoeBundleThresholdsConvexBundleThresholds :
    Coe BundleThresholds ConvexBundleThresholds := ⟨BundleThresholds.toConvexBundleThresholds⟩

/-- Infinite execution trace `(x, g, α, d, isSerious)` of the line-search-free bundle method. -/
@[ext] structure ConvexBundleTrajectory (n : ℕ) where
  /-- Iterate sequence $x_k \in \mathbb{R}^n$. -/
  x : ℕ → EuclideanSpace ℝ (Fin n)
  /-- Clarke generalized gradient sequence $g_k \in \bar{\partial} r(x_k)$. -/
  g : ℕ → EuclideanSpace ℝ (Fin n)
  /-- Quadratic proximal parameter sequence $\alpha_k > 0$. -/
  α : ℕ → ℝ
  /-- Exact-constraint quadratic subproblem step sequence $d_k \in \mathbb{R}^n$. -/
  d : ℕ → EuclideanSpace ℝ (Fin n)
  /-- Acceptance flag (`true` for $x_{k+1} = x_k + d_k$, `false` for a rejected step). -/
  isSerious : ℕ → Bool
/-- Validity predicate for an infinite line-search-free bundle trajectory solving
`IsConvexBundleSubproblemOpt` at each step with unit update `x_{k+1} = x_k + d_k`. -/
def IsConvexBundleRun (P : BoxEqProblem n m) (cfg : ConvexBundleThresholds)
    (tr : ConvexBundleTrajectory n) : Prop := 0 < tr.α 0 ∧ tr.x 0 ∈ P.feasibleSet ∧ ∀ k : ℕ,
  tr.g k ∈ VariationalAnalysis.clarkeGradSubdiff P.r (tr.x k) ∧ 0 < tr.α k ∧ tr.d k ≠ 0 ∧
  IsConvexBundleSubproblemOpt P (tr.x k) (tr.g k) (tr.α k) (tr.d k) ∧
  (tr.isSerious k = true → 0 < bundleRatio P.r (tr.x k) (tr.g k) (tr.d k) (tr.α k) cfg.ηlp
    cfg.ηlm ∧ tr.x (k + 1) = tr.x k + tr.d k ∧ tr.α (k + 1) = tr.α k) ∧
  (tr.isSerious k = false → bundleRatio P.r (tr.x k) (tr.g k) (tr.d k) (tr.α k) cfg.ηlp
    cfg.ηlm ≤ 0 ∧ tr.x (k + 1) = tr.x k ∧ tr.α (k + 1) = cfg.ηα * tr.α k)
/-- Definitional unfolding of `IsConvexBundleRun`. -/
theorem isConvexBundleRun_def (P : BoxEqProblem n m) (cfg : ConvexBundleThresholds)
    (tr : ConvexBundleTrajectory n) : IsConvexBundleRun P cfg tr =
      (0 < tr.α 0 ∧ tr.x 0 ∈ P.feasibleSet ∧ ∀ k : ℕ,
        tr.g k ∈ VariationalAnalysis.clarkeGradSubdiff P.r (tr.x k) ∧ 0 < tr.α k ∧ tr.d k ≠ 0 ∧
        IsConvexBundleSubproblemOpt P (tr.x k) (tr.g k) (tr.α k) (tr.d k) ∧
        (tr.isSerious k = true → 0 < bundleRatio P.r (tr.x k) (tr.g k) (tr.d k) (tr.α k) cfg.ηlp
          cfg.ηlm ∧ tr.x (k + 1) = tr.x k + tr.d k ∧ tr.α (k + 1) = tr.α k) ∧
        (tr.isSerious k = false → bundleRatio P.r (tr.x k) (tr.g k) (tr.d k) (tr.α k) cfg.ηlp
          cfg.ηlm ≤ 0 ∧ tr.x (k + 1) = tr.x k ∧ tr.α (k + 1) = cfg.ηα * tr.α k)) := by rfl
@[grind =] theorem isConvexBundleRun_iff (P : BoxEqProblem n m)
    (cfg : ConvexBundleThresholds) (tr : ConvexBundleTrajectory n) : IsConvexBundleRun P cfg tr ↔
      0 < tr.α 0 ∧ tr.x 0 ∈ P.feasibleSet ∧ ∀ k : ℕ,
        tr.g k ∈ VariationalAnalysis.clarkeGradSubdiff P.r (tr.x k) ∧ 0 < tr.α k ∧ tr.d k ≠ 0 ∧
        IsConvexBundleSubproblemOpt P (tr.x k) (tr.g k) (tr.α k) (tr.d k) ∧
        (tr.isSerious k = true → 0 < bundleRatio P.r (tr.x k) (tr.g k) (tr.d k) (tr.α k) cfg.ηlp
          cfg.ηlm ∧ tr.x (k + 1) = tr.x k + tr.d k ∧ tr.α (k + 1) = tr.α k) ∧
        (tr.isSerious k = false → bundleRatio P.r (tr.x k) (tr.g k) (tr.d k) (tr.α k) cfg.ηlp
          cfg.ηlm ≤ 0 ∧ tr.x (k + 1) = tr.x k ∧ tr.α (k + 1) = cfg.ηα * tr.α k) := by rfl

/-- Exact feasibility invariance `tr.x k ∈ P.feasibleSet` along every `IsConvexBundleRun`. -/
theorem IsConvexBundleRun.x_mem_feasibleSet {P : BoxEqProblem n m} {cfg : ConvexBundleThresholds}
    {tr : ConvexBundleTrajectory n} (hrun : IsConvexBundleRun P cfg tr) :
    ∀ k : ℕ, tr.x k ∈ P.feasibleSet
  | 0 => hrun.2.1
  | k + 1 => by
      obtain ⟨_, _, _, hopt, hpos, hneg⟩ := hrun.2.2 k; cases hser : tr.isSerious k
      · rw [(hneg hser).2.1]; exact hrun.x_mem_feasibleSet k
      · rw [(hpos hser).2.1]; exact hopt.1
/-- Along any `IsConvexBundleRun`, `bundleL1Merit P θ` equals `P.r` at `tr.x k`. -/
theorem IsConvexBundleRun.bundleL1Merit_eq_r {P : BoxEqProblem n m} {cfg : ConvexBundleThresholds}
    {tr : ConvexBundleTrajectory n} (hrun : IsConvexBundleRun P cfg tr) (θ : ℝ) (k : ℕ) :
    bundleL1Merit P θ (tr.x k) = P.r (tr.x k) := by
  rw [bundleL1Merit_apply]
  have hc0 := ((P.isFeasible_iff _).1 (P.mem_feasibleSet_iff.1 (hrun.x_mem_feasibleSet k))).1
  simp [hc0]
/-- Monotonicity of the proximal parameter sequence `tr.α` along any `IsConvexBundleRun`. -/
theorem IsConvexBundleRun.monotone_α {P : BoxEqProblem n m} {cfg : ConvexBundleThresholds}
    {tr : ConvexBundleTrajectory n} (hrun : IsConvexBundleRun P cfg tr) : Monotone tr.α :=
  monotone_nat_of_le_succ fun k ↦ by
    obtain ⟨_, hα_pos, _, _, hpos, hneg⟩ := hrun.2.2 k; cases hser : tr.isSerious k
    · rw [(hneg hser).2.2]; nlinarith [cfg.ηα_gt_one]
    · rw [(hpos hser).2.2]

private lemma isSerious_of_two_mul_lt {P : BoxEqProblem n m} {cfg : ConvexBundleThresholds}
    {tr : ConvexBundleTrajectory n} {C : ℝ} {L : NNReal} (hup : IsUpperC2OnBox P.xUpper C L P.r)
    (hrun : IsConvexBundleRun P cfg tr) {k : ℕ} (hα : 2 * C < tr.α k) :
    tr.isSerious k = true := by
  obtain ⟨hgk, _, hdk, hopt, _, hneg⟩ := hrun.2.2 k
  have hxk_box := ((P.isFeasible_iff _).1 (P.mem_feasibleSet_iff.1 (hrun.x_mem_feasibleSet k))).2
  have hxd_box := ((P.isFeasible_iff _).1 (P.mem_feasibleSet_iff.1 hopt.1)).2
  have hmaj := ((isUpperC2OnBox_iff _ _ _ _).1 hup).2.2.2 (tr.x k) hxk_box _ hxd_box (tr.g k) hgk
  rw [add_sub_cancel_left] at hmaj
  have hstrict : bundlePredChange (tr.g k) (tr.α k) (tr.d k) <
      P.r (tr.x k) - P.r (tr.x k + tr.d k) := by
    rw [bundlePredChange_apply]; nlinarith [sq_pos_of_pos (norm_pos_iff.2 hdk)]
  have hrho : 0 < bundleRatio P.r (tr.x k) (tr.g k) (tr.d k) (tr.α k) cfg.ηlp cfg.ηlm := by
    rw [bundleRatio_def]; dsimp only; split_ifs with hδ
    · nlinarith [cfg.ηlp_le_one]
    · push Not at hδ; nlinarith [cfg.ηlm_ge_one]
  cases hser : tr.isSerious k
  · linarith [(hneg hser).1]
  · rfl

/-- Uniform upper bound on `tr.α` along any `IsConvexBundleRun` under `IsUpperC2OnBox`. -/
theorem IsConvexBundleRun.exists_upperBound_α {P : BoxEqProblem n m}
    {cfg : ConvexBundleThresholds} {tr : ConvexBundleTrajectory n} {C : ℝ} {L : NNReal}
    (hup : IsUpperC2OnBox P.xUpper C L P.r) (hrun : IsConvexBundleRun P cfg tr) :
    ∃ αBar > 0, ∀ k : ℕ, tr.α k ≤ αBar := by
  refine ⟨max (tr.α 0) (cfg.ηα * (2 * C)), lt_max_of_lt_left hrun.1, fun k ↦ ?_⟩
  induction k with
  | zero => exact le_max_left _ _
  | succ k ih =>
      obtain ⟨_, _, _, _, hpos, hneg⟩ := hrun.2.2 k; cases hser : tr.isSerious k
      · have hle : tr.α k ≤ 2 * C := by
          by_contra! hgt; exact Bool.false_ne_true (hser ▸ isSerious_of_two_mul_lt hup hrun hgt)
        rw [(hneg hser).2.2]
        exact (mul_le_mul_of_nonneg_left hle
          (by linarith [cfg.ηα_gt_one])).trans (le_max_right _ _)
      · rw [(hpos hser).2.2]; exact ih
/-- Eventual constancy of `tr.α` and eventual acceptance of all steps under `IsUpperC2OnBox`. -/
theorem IsConvexBundleRun.exists_eventually_const_α {P : BoxEqProblem n m}
    {cfg : ConvexBundleThresholds} {tr : ConvexBundleTrajectory n} {C : ℝ} {L : NNReal}
    (hup : IsUpperC2OnBox P.xUpper C L P.r) (hrun : IsConvexBundleRun P cfg tr) :
    ∃ k₀ : ℕ, ∀ t ≥ k₀, tr.α t = tr.α k₀ ∧ tr.isSerious t = true := by
  obtain ⟨αBar, _, hαBar⟩ := hrun.exists_upperBound_α hup
  let δ : ℝ := (cfg.ηα - 1) * tr.α 0; have hδ : 0 < δ := mul_pos (sub_pos.2 cfg.ηα_gt_one) hrun.1
  obtain ⟨k₀, hk₀⟩ : ∃ k₀ : ℕ, ∀ t ≥ k₀, tr.isSerious t = true := by
    by_contra! hall
    have hlin : ∀ q : ℕ, ∃ k : ℕ, (q : ℝ) * δ ≤ tr.α k := fun q ↦ by
      induction q with
      | zero => exact ⟨0, by simp [(hrun.2.2 0).2.1.le]⟩
      | succ q ih =>
          obtain ⟨k, hk⟩ := ih; obtain ⟨t, htk, hser⟩ := hall k; refine ⟨t + 1, ?_⟩
          rw [((hrun.2.2 t).2.2.2.2.2 (Bool.eq_false_iff.2 hser)).2.2, Nat.cast_succ, add_mul,
            one_mul]
          nlinarith [hrun.monotone_α htk, hrun.monotone_α (Nat.zero_le t), cfg.ηα_gt_one]
    obtain ⟨q, hq⟩ := exists_nat_gt (αBar / δ); obtain ⟨K, hK⟩ := hlin q
    linarith [(div_lt_iff₀ hδ).1 hq, hαBar K]
  refine ⟨k₀, fun t ht ↦ ⟨?_, hk₀ t ht⟩⟩; obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le ht; clear ht
  induction s with
  | zero => simp
  | succ s ih =>
      rw [← Nat.add_assoc, ((hrun.2.2 (k₀ + s)).2.2.2.2.1
        (hk₀ (k₀ + s) (Nat.le_add_right k₀ s))).2.2, ih]
/-- Finiteness of `{k | tr.isSerious k = false}` under `IsUpperC2OnBox`. -/
theorem IsConvexBundleRun.finite_rejectedSteps {P : BoxEqProblem n m}
    {cfg : ConvexBundleThresholds} {tr : ConvexBundleTrajectory n} {C : ℝ} {L : NNReal}
    (hup : IsUpperC2OnBox P.xUpper C L P.r) (hrun : IsConvexBundleRun P cfg tr) :
    {k : ℕ | tr.isSerious k = false}.Finite := by
  obtain ⟨k₀, hk₀⟩ := hrun.exists_eventually_const_α hup
  exact (Finset.finite_toSet (Finset.range k₀)).subset fun k hk ↦ Finset.mem_range.2
    (by by_contra! hge; exact Bool.false_ne_true (hk.symm.trans (hk₀ k hge).2))

/-- Uniform strict sufficient decrease at every serious step. -/
theorem IsConvexBundleRun.r_sub_r_gt_of_isSerious {P : BoxEqProblem n m}
    {cfg : ConvexBundleThresholds} {tr : ConvexBundleTrajectory n}
    (hconv : Convex ℝ P.feasibleSet) (hrun : IsConvexBundleRun P cfg tr) {k : ℕ}
    (hser : tr.isSerious k = true) :
    (1 / 2 : ℝ) * cfg.ηlp * tr.α 0 * ‖tr.d k‖ ^ 2 < P.r (tr.x k) - P.r (tr.x (k + 1)) := by
  obtain ⟨_, hα_pos, _, hopt, hpos, _⟩ := hrun.2.2 k; obtain ⟨hrho, hx_next, _⟩ := hpos hser
  have hpred := hopt.bundlePredChange_ge hconv (hrun.x_mem_feasibleSet k)
  have hnn : 0 ≤ bundlePredChange (tr.g k) (tr.α k) (tr.d k) := le_trans (by positivity) hpred
  rw [bundleRatio_def] at hrho; dsimp only at hrho; split_ifs at hrho; rw [← hx_next] at hrho
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hrun.monotone_α (Nat.zero_le k))
    (by linarith [cfg.ηlp_pos])) (sq_nonneg _)).trans_lt
      (by linarith [mul_le_mul_of_nonneg_left hpred cfg.ηlp_pos.le])
/-- Step-norm vanishing `Tendsto (fun k ↦ ‖tr.d k‖) atTop (𝓝 0)` along any `IsConvexBundleRun`. -/
theorem IsConvexBundleRun.tendsto_norm_d_zero {P : BoxEqProblem n m}
    {cfg : ConvexBundleThresholds} {tr : ConvexBundleTrajectory n} {C : ℝ} {L : NNReal}
    (hconv : Convex ℝ P.feasibleSet) (hup : IsUpperC2OnBox P.xUpper C L P.r)
    (hrun : IsConvexBundleRun P cfg tr) : Tendsto (fun k ↦ ‖tr.d k‖) atTop (𝓝 0) := by
  have hant : Antitone (fun k ↦ P.r (tr.x k)) := antitone_nat_of_succ_le fun k ↦ by
    cases hser : tr.isSerious k
    · rw [((hrun.2.2 k).2.2.2.2.2 hser).2.1]
    · have := cfg.ηlp_pos; have := hrun.1; linarith [hrun.r_sub_r_gt_of_isSerious hconv hser,
        show 0 ≤ (1 / 2 : ℝ) * cfg.ηlp * tr.α 0 * ‖tr.d k‖ ^ 2 by positivity]
  have hx0_box := ((P.isFeasible_iff _).1 (P.mem_feasibleSet_iff.1 (hrun.x_mem_feasibleSet 0))).2
  obtain ⟨xMin, _, hmin⟩ := (isCompact_zeroBox P.xUpper).exists_isMinOn ⟨tr.x 0, hx0_box⟩
    ((isUpperC2OnBox_iff _ _ _ _).1 hup).2.1.continuousOn
  have hr_tend := tendsto_atTop_ciInf hant ⟨P.r xMin, by
    rintro _ ⟨k, rfl⟩
    exact hmin ((P.isFeasible_iff _).1 (P.mem_feasibleSet_iff.1 (hrun.x_mem_feasibleSet k))).2⟩
  have hdiff : Tendsto (fun k ↦ P.r (tr.x k) - P.r (tr.x (k + 1))) atTop (𝓝 0) := by
    simpa [sub_self] using hr_tend.sub (hr_tend.comp (tendsto_add_atTop_nat 1))
  obtain ⟨k₀, hk₀⟩ := hrun.exists_eventually_const_α hup
  let c₀ : ℝ := (1 / 2 : ℝ) * cfg.ηlp * tr.α 0
  have hc₀ : 0 < c₀ := by have := cfg.ηlp_pos; have := hrun.1; positivity
  have hnsq : Tendsto (fun k ↦ ‖tr.d k‖ ^ 2) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hdiff.const_mul c₀⁻¹) (Eventually.of_forall fun _ ↦ sq_nonneg _) ?_
    filter_upwards [eventually_ge_atTop k₀] with k hk
    exact (le_inv_mul_iff₀ hc₀).2 (by
      simpa [c₀, mul_assoc] using (hrun.r_sub_r_gt_of_isSerious hconv (hk₀ k hk).2).le)
  simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using
    (Real.continuous_sqrt.tendsto 0).comp hnsq

/-- Global $C^1$ regularity of equality constraints under `HasBoundedConstraintHessian`. -/
theorem BoxEqProblem.HasBoundedConstraintHessian.contDiff_one_c {P : BoxEqProblem n m} {Hc : ℝ}
    (hHc : P.HasBoundedConstraintHessian Hc) (j : Fin m) : ContDiff ℝ 1 (fun x ↦ P.c x j) := by
  rw [BoxEqProblem.hasBoundedConstraintHessian_iff] at hHc
  exact contDiff_one_iff_fderiv.2 ⟨hHc.2.1 j, (hHc.2.2.1 j).continuous⟩
/-- Openness of `P.toNonlinearProgram.HasLICQ` at `xBar` under globally $C^1$ constraints. -/
theorem BoxEqProblem.eventually_hasLICQ_of_contDiff (P : BoxEqProblem n m)
    {xBar : EuclideanSpace ℝ (Fin n)} (hc : ∀ j : Fin m, ContDiff ℝ 1 (fun x ↦ P.c x j))
    (hlicq : P.toNonlinearProgram.HasLICQ xBar) :
    ∀ᶠ y in 𝓝 xBar, P.toNonlinearProgram.HasLICQ y := by
  refine hlicq.eventually_of_contDiffAt (fun j ↦ ?_) fun s ↦ match s with
    | Sum.inl i => by
        rw [show P.toNonlinearProgram.ineqCon (Sum.inl i) = fun x ↦ x i from
          funext fun x ↦ P.toNonlinearProgram_ineqCon_inl i x]
        exact (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt
    | Sum.inr i => by
        rw [show P.toNonlinearProgram.ineqCon (Sum.inr i) = fun x ↦ P.xUpper i - x i from
          funext fun x ↦ P.toNonlinearProgram_ineqCon_inr i x]
        exact contDiffAt_const.sub (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt
  rw [show P.toNonlinearProgram.eqCon j = fun x ↦ P.c x j from
    funext fun x ↦ P.toNonlinearProgram_eqCon j x]
  exact (hc j).contDiffAt
/-- Openness of `P.toNonlinearProgram.HasLICQ` at `xBar` under `HasBoundedConstraintHessian`. -/
theorem BoxEqProblem.HasBoundedConstraintHessian.eventually_hasLICQ {P : BoxEqProblem n m}
    {Hc : ℝ} (hHc : P.HasBoundedConstraintHessian Hc) {xBar : EuclideanSpace ℝ (Fin n)}
    (hlicq : P.toNonlinearProgram.HasLICQ xBar) :
    ∀ᶠ y in 𝓝 xBar, P.toNonlinearProgram.HasLICQ y :=
  P.eventually_hasLICQ_of_contDiff hHc.contDiff_one_c hlicq
/-- Existence of at least one accumulation point `MapClusterPt xBar atTop tr.x` for `tr`. -/
theorem IsConvexBundleRun.exists_mapClusterPt {P : BoxEqProblem n m}
    {cfg : ConvexBundleThresholds} {tr : ConvexBundleTrajectory n}
    (hrun : IsConvexBundleRun P cfg tr) :
    ∃ xBar : EuclideanSpace ℝ (Fin n), MapClusterPt xBar atTop tr.x := by
  obtain ⟨xBar, _, hclus⟩ := (isCompact_zeroBox P.xUpper).exists_mapClusterPt (f := atTop)
    (Filter.tendsto_principal.2 (Eventually.of_forall fun k ↦
      ((P.isFeasible_iff _).1 (P.mem_feasibleSet_iff.1 (hrun.x_mem_feasibleSet k))).2))
  exact ⟨xBar, hclus⟩

private lemma tendsto_coord {v : ℕ → EuclideanSpace ℝ (Fin n)} {vBar : EuclideanSpace ℝ (Fin n)}
    (hv : Tendsto v atTop (𝓝 vBar)) (i : Fin n) : Tendsto (fun q ↦ v q i) atTop (𝓝 (vBar i)) :=
  ((PiLp.continuous_apply 2 _ i).tendsto vBar).comp hv
private noncomputable def kktDualSum (P : BoxEqProblem n m) (z : EuclideanSpace ℝ (Fin n))
    (M : (Fin m → ℝ) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) := (∑ j : Fin m, M.1 j • ∇ (fun x ↦ P.c x j) z) - M.2.1 + M.2.2
private lemma tendsto_kktDualSum {P : BoxEqProblem n m}
    (hc : ∀ j : Fin m, ContDiff ℝ 1 (fun x ↦ P.c x j))
    {z : ℕ → EuclideanSpace ℝ (Fin n)} {zBar : EuclideanSpace ℝ (Fin n)}
    {N : ℕ → (Fin m → ℝ) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    {NBar : (Fin m → ℝ) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hz : Tendsto z atTop (𝓝 zBar)) (hN : Tendsto N atTop (𝓝 NBar)) :
    Tendsto (fun q ↦ kktDualSum P (z q) (N q)) atTop (𝓝 (kktDualSum P zBar NBar)) := by
  have hgrad : ∀ j : Fin m, Continuous (fun y ↦ ∇ (fun x ↦ P.c x j) y) := fun j ↦
    (InnerProductSpace.toDual ℝ _).symm.continuous.comp ((hc j).continuous_fderiv one_ne_zero)
  have hsum := tendsto_finsetSum Finset.univ fun j _ ↦
    (((continuous_apply j).tendsto NBar.1).comp hN.fst_nhds).smul
      ((hgrad j).tendsto zBar |>.comp hz)
  exact (hsum.sub hN.snd_nhds.fst_nhds).add hN.snd_nhds.snd_nhds
private lemma kktDualSum_smul (P : BoxEqProblem n m) (z : EuclideanSpace ℝ (Fin n)) (c : ℝ)
    (M : (Fin m → ℝ) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    kktDualSum P z (c • M) = c • kktDualSum P z M := by
  dsimp [kktDualSum]; rw [smul_add, smul_sub, Finset.smul_sum]; congr 2
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [smul_smul]

/-- **Global Clarke KKT convergence of the line-search-free convex-constraint bundle method**
under $C^1$ equality constraints and LICQ at accumulation points. -/
theorem IsConvexBundleRun.isClarkeKKTPoint_of_mapClusterPt_of_contDiff {P : BoxEqProblem n m}
    {cfg : ConvexBundleThresholds} {tr : ConvexBundleTrajectory n} {C : ℝ} {L : NNReal}
    (hconv : Convex ℝ P.feasibleSet) (hup : IsUpperC2OnBox P.xUpper C L P.r)
    (hc : ∀ j : Fin m, ContDiff ℝ 1 (fun x ↦ P.c x j)) (hrun : IsConvexBundleRun P cfg tr)
    (hlicq : ∀ xBar, MapClusterPt xBar atTop tr.x → P.toNonlinearProgram.HasLICQ xBar) :
    (∃ xBar, MapClusterPt xBar atTop tr.x) ∧
      ∀ xBar, MapClusterPt xBar atTop tr.x → P.IsClarkeKKTPoint xBar := by
  refine ⟨hrun.exists_mapClusterPt, fun xBar hclus ↦ ?_⟩
  have hlicq_bar := hlicq xBar hclus; obtain ⟨φ, hφ_mono, hx_tend⟩ := hclus.tendsto_subseq
  have hxBar_feas : xBar ∈ P.feasibleSet :=
    (isClosed_feasibleSet_of_cont P fun j ↦ (hc j).continuous).mem_of_tendsto hx_tend
      (Eventually.of_forall fun s ↦ hrun.x_mem_feasibleSet (φ s))
  have hxBar_feas' := (P.isFeasible_iff _).1 (P.mem_feasibleSet_iff.1 hxBar_feas)
  have hup' := (isUpperC2OnBox_iff _ _ _ _).1 hup
  obtain ⟨gBar, _, ψ, hψ_mono, hg_tend⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) (L : ℝ)).tendsto_subseq
      (x := fun s ↦ tr.g (φ s)) fun s ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      have hxs_box := ((P.isFeasible_iff _).1
        (P.mem_feasibleSet_iff.1 (hrun.x_mem_feasibleSet (φ s)))).2
      exact (hup'.2.2.1 _ hxs_box).norm_le_of_mem_clarkeGradSubdiff (hrun.2.2 (φ s)).1
  let idx : ℕ → ℕ := φ ∘ ψ
  have hidx : Tendsto idx atTop atTop := hφ_mono.tendsto_atTop.comp hψ_mono.tendsto_atTop
  have hx_idx : Tendsto (fun t ↦ tr.x (idx t)) atTop (𝓝 xBar) :=
    hx_tend.comp hψ_mono.tendsto_atTop
  have hd_zero := tendsto_zero_iff_norm_tendsto_zero.2 (hrun.tendsto_norm_d_zero hconv hup)
  have hy_idx : Tendsto (fun t ↦ tr.x (idx t) + tr.d (idx t)) atTop (𝓝 xBar) := by
    simpa using hx_idx.add (hd_zero.comp hidx)
  have hgBar_mem : gBar ∈ VariationalAnalysis.clarkeGradSubdiff P.r xBar := by
    obtain ⟨hL_nn, U, hU, hlip⟩ := hup'.2.2.1 xBar hxBar_feas'.2
    exact VariationalAnalysis.mem_clarkeGradSubdiff_of_tendsto ⟨L, hL_nn, U, hU, hlip⟩
      hx_idx hg_tend (Eventually.of_forall fun t ↦ (hrun.2.2 (idx t)).1)
  obtain ⟨k₀, hk₀⟩ := hrun.exists_eventually_const_α hup
  have hαd_idx : Tendsto (fun t ↦ tr.α (idx t) • tr.d (idx t)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      ((tendsto_atTop_of_eventually_const fun t ht ↦ (hk₀ t ht).1).smul hd_zero).comp hidx
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.1
    (hy_idx.eventually (P.eventually_hasLICQ_of_contDiff hc hlicq_bar))
  let kSub : ℕ → ℕ := fun t ↦ idx (t + T₀)
  let u : ℕ → EuclideanSpace ℝ (Fin n) := fun t ↦ tr.x (kSub t) + tr.d (kSub t)
  let w : ℕ → EuclideanSpace ℝ (Fin n) := fun t ↦ tr.g (kSub t) + tr.α (kSub t) • tr.d (kSub t)
  have hu_tend : Tendsto u atTop (𝓝 xBar) := hy_idx.comp (tendsto_add_atTop_nat T₀)
  have hw_tend : Tendsto w atTop (𝓝 gBar) := by
    rw [← add_zero gBar]; exact (hg_tend.add hαd_idx).comp (tendsto_add_atTop_nat T₀)
  choose M hM_stat hM_U hM_L hM_nn using fun t : ℕ ↦
    show ∃ M : (Fin m → ℝ) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
        w t + kktDualSum P (u t) M = 0 ∧ (∀ i, M.2.2 i * (u t i - P.xUpper i) = 0) ∧
        (∀ i, M.2.1 i * u t i = 0) ∧ (∀ i, 0 ≤ M.2.1 i ∧ 0 ≤ M.2.2 i) from by
      have hkkt := exists_trial_kkt_of_hasLICQ ((hrun.2.2 (kSub t)).2.2.2.1)
        (fun j ↦ (hc j).contDiffAt) (hT₀ (t + T₀) (Nat.le_add_left T₀ t))
      rw [BoxEqProblem.isClarkeKKTPoint_iff] at hkkt
      obtain ⟨lam, zetaL, zetaU, hkktAt⟩ := hkkt
      rw [BoxEqProblem.isClarkeKKTAt_iff] at hkktAt
      obtain ⟨⟨g, hg, hstat⟩, hU, hL, _, _, hnn⟩ := hkktAt
      simp only [clarkeGradSubdiff_bundleQuadModelX, add_sub_cancel_left,
        Set.mem_singleton_iff] at hg
      exact ⟨(lam, zetaL, zetaU), by dsimp [w, u, kktDualSum]; rw [← hg, ← hstat]; abel,
        hU, hL, fun i ↦ ⟨(hnn i).1, (hnn i).2.1⟩⟩
  let r : ℕ → ℝ := fun t ↦ (1 + ‖M t‖)⁻¹
  let S : ℕ → (Fin m → ℝ) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) :=
    fun t ↦ r t • M t
  have hr_pos : ∀ t, 0 < r t := fun t ↦ inv_pos.2 (by positivity)
  have hrS_sum : ∀ t, r t + ‖S t‖ = 1 := fun t ↦ by
    rw [show r t + ‖S t‖ = r t * (1 + ‖M t‖) by
      dsimp [S]; rw [norm_smul, Real.norm_of_nonneg (hr_pos t).le]; ring]
    exact inv_mul_cancel₀ (by positivity)
  obtain ⟨⟨rBar, SBar⟩, ⟨hrBar_Icc, _⟩, ρ, hρ, hrS_tend⟩ :=
    ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod (isCompact_closedBall
      (0 : (Fin m → ℝ) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) 1)).tendsto_subseq
      (x := fun t ↦ (r t, S t)) fun t ↦
        ⟨⟨(hr_pos t).le, by linarith [hrS_sum t, norm_nonneg (S t)]⟩, by
          rw [Metric.mem_closedBall, dist_zero_right]; linarith [hrS_sum t, (hr_pos t).le]⟩
  have hr_ρ : Tendsto (fun q ↦ r (ρ q)) atTop (𝓝 rBar) := hrS_tend.fst_nhds
  have hS_ρ : Tendsto (fun q ↦ S (ρ q)) atTop (𝓝 SBar) := hrS_tend.snd_nhds
  have hu_ρ : Tendsto (fun q ↦ u (ρ q)) atTop (𝓝 xBar) := hu_tend.comp hρ.tendsto_atTop
  have hrS_bar : rBar + ‖SBar‖ = 1 := tendsto_nhds_unique
    ((hr_ρ.add (continuous_norm.tendsto SBar |>.comp hS_ρ)).congr fun q ↦ hrS_sum (ρ q))
    tendsto_const_nhds
  have hFJ : rBar • gBar + kktDualSum P xBar SBar = 0 := tendsto_nhds_unique
    (((hr_ρ.smul (hw_tend.comp hρ.tendsto_atTop)).add (tendsto_kktDualSum hc hu_ρ hS_ρ)).congr
      fun q ↦ by
        dsimp [S, Function.comp_def]; rw [kktDualSum_smul, ← smul_add, hM_stat, smul_zero])
    tendsto_const_nhds
  have hSL : ∀ i, SBar.2.1 i * xBar i = 0 := fun i ↦ tendsto_nhds_unique
    (((tendsto_coord hS_ρ.snd_nhds.fst_nhds i).mul (tendsto_coord hu_ρ i)).congr fun q ↦ by
      dsimp [S]; rw [mul_assoc, hM_L, mul_zero]) tendsto_const_nhds
  have hSU : ∀ i, SBar.2.2 i * (xBar i - P.xUpper i) = 0 := fun i ↦ tendsto_nhds_unique
    (((tendsto_coord hS_ρ.snd_nhds.snd_nhds i).mul
      ((tendsto_coord hu_ρ i).sub tendsto_const_nhds)).congr fun q ↦ by
        dsimp [S]; rw [mul_assoc, hM_U, mul_zero]) tendsto_const_nhds
  have hrBar_pos : 0 < rBar := lt_of_le_of_ne hrBar_Icc.1 fun h0 ↦ by
    rw [← h0, zero_smul, zero_add] at hFJ; rw [← h0, zero_add] at hrS_bar
    have hneg_sum : (∑ j : Fin m, (-SBar.1) j • ∇ (fun x ↦ P.c x j) xBar) +
        SBar.2.1 - SBar.2.2 = 0 := by
      have hneg := congr_arg Neg.neg hFJ; dsimp [kktDualSum] at hneg
      simp only [neg_zero, Pi.neg_apply, neg_smul, Finset.sum_neg_distrib] at hneg ⊢
      rw [← hneg]; abel
    obtain ⟨hlam0, hzL0, hzU0⟩ := (P.toNonlinearProgram_hasLICQ_iff_forall_sum_eq_zero xBar).1
      hlicq_bar (-SBar.1) SBar.2.1 SBar.2.2
      (fun i hi ↦ (mul_eq_zero.1 (hSL i)).resolve_right hi)
      (fun i hi ↦ (mul_eq_zero.1 (hSU i)).resolve_right (sub_ne_zero.2 (sub_ne_zero.1 hi).symm))
      hneg_sum
    have hS0 : SBar = 0 := Prod.ext (neg_eq_zero.1 hlam0) (Prod.ext hzL0 hzU0)
    rw [hS0, norm_zero] at hrS_bar; exact zero_ne_one hrS_bar
  let MBar := rBar⁻¹ • SBar
  rw [BoxEqProblem.isClarkeKKTPoint_iff]
  refine ⟨MBar.1, MBar.2.1, MBar.2.2, (P.isClarkeKKTAt_iff _ _ _ _).2 ⟨⟨gBar, hgBar_mem, ?_⟩,
    fun i ↦ by dsimp [MBar]; rw [mul_assoc, hSU i, mul_zero],
    fun i ↦ by dsimp [MBar]; rw [mul_assoc, hSL i, mul_zero],
    fun j ↦ congr_fun hxBar_feas'.1 j, fun j ↦ by simp [hxBar_feas'.1], fun i ↦ ⟨?_, ?_,
      sub_nonneg.2 (hxBar_feas'.2 i).2, (hxBar_feas'.2 i).1⟩⟩⟩
  · have hsc := congr_arg (fun v : EuclideanSpace ℝ (Fin n) ↦ rBar⁻¹ • v) hFJ
    rw [smul_add, smul_smul, inv_mul_cancel₀ hrBar_pos.ne', one_smul, ← kktDualSum_smul,
      smul_zero] at hsc; dsimp [MBar, kktDualSum] at hsc ⊢; rw [← hsc]; abel
  · exact mul_nonneg (inv_nonneg.2 hrBar_pos.le) <| ge_of_tendsto'
      (tendsto_coord hS_ρ.snd_nhds.fst_nhds i) fun q ↦ mul_nonneg (hr_pos _).le (hM_nn _ i).1
  · exact mul_nonneg (inv_nonneg.2 hrBar_pos.le) <| ge_of_tendsto'
      (tendsto_coord hS_ρ.snd_nhds.snd_nhds i) fun q ↦ mul_nonneg (hr_pos _).le (hM_nn _ i).2
/-- **Global Clarke KKT convergence of the line-search-free convex-constraint bundle method**
under `HasBoundedConstraintHessian` and LICQ at accumulation points. -/
theorem IsConvexBundleRun.isClarkeKKTPoint_of_mapClusterPt {P : BoxEqProblem n m}
    {cfg : ConvexBundleThresholds} {tr : ConvexBundleTrajectory n} {C Hc : ℝ} {L : NNReal}
    (hconv : Convex ℝ P.feasibleSet) (hup : IsUpperC2OnBox P.xUpper C L P.r)
    (hHc : P.HasBoundedConstraintHessian Hc) (hrun : IsConvexBundleRun P cfg tr)
    (hlicq : ∀ xBar, MapClusterPt xBar atTop tr.x → P.toNonlinearProgram.HasLICQ xBar) :
    (∃ xBar, MapClusterPt xBar atTop tr.x) ∧
      ∀ xBar, MapClusterPt xBar atTop tr.x → P.IsClarkeKKTPoint xBar :=
  hrun.isClarkeKKTPoint_of_mapClusterPt_of_contDiff hconv hup hHc.contDiff_one_c hlicq
end ConvexBundleConvergence

/-! ### 3. Concrete Two-Dimensional Non-Vacuity Witness -/
section NonVacuousWitness

/-- Two-dimensional concrete `BoxEqProblem 2 1` minimizing `r(x) = (1 / 2) * (x_0 - 1 / 2) ^ 2`
subject to `x_0 + x_1 - 1 = 0` and `0 ≤ x_i ≤ 2`. -/
noncomputable def convexWitnessProblem : BoxEqProblem 2 1 :=
  ⟨fun x ↦ (1 / 2 : ℝ) * (x 0 - 1 / 2) ^ 2, fun x _ ↦ x 0 + x 1 - 1, WithLp.toLp 2 fun _ ↦ 2⟩
/-- Definitional unfolding of `convexWitnessProblem`. -/
theorem convexWitnessProblem_def : convexWitnessProblem =
    ⟨fun x ↦ (1 / 2 : ℝ) * (x 0 - 1 / 2) ^ 2, fun x _ ↦ x 0 + x 1 - 1,
      WithLp.toLp 2 fun _ ↦ 2⟩ := by rfl
@[simp, grind =] theorem convexWitnessProblem_r (x : EuclideanSpace ℝ (Fin 2)) :
    convexWitnessProblem.r x = (1 / 2 : ℝ) * (x 0 - 1 / 2) ^ 2 := by rfl
@[simp, grind =] theorem convexWitnessProblem_c (x : EuclideanSpace ℝ (Fin 2)) (j : Fin 1) :
    convexWitnessProblem.c x j = x 0 + x 1 - 1 := by rfl
@[simp, grind =] theorem convexWitnessProblem_xUpper_apply (i : Fin 2) :
    convexWitnessProblem.xUpper i = 2 := by rfl

/-- Threshold configuration `(ηlp = 1 / 2, ηlm = 1, ηα = 2)` for the two-dimensional witness. -/
noncomputable def convexWitnessCfg : ConvexBundleThresholds :=
  ⟨1 / 2, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
/-- Definitional unfolding of `convexWitnessCfg`. -/
theorem convexWitnessCfg_def : convexWitnessCfg =
    ⟨1 / 2, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩ := by rfl
@[simp, grind =] theorem convexWitnessCfg_ηlp : convexWitnessCfg.ηlp = 1 / 2 := by rfl
@[simp, grind =] theorem convexWitnessCfg_ηlm : convexWitnessCfg.ηlm = 1 := by rfl
@[simp, grind =] theorem convexWitnessCfg_ηα : convexWitnessCfg.ηα = 2 := by rfl

/-- Infinite trajectory starting at `(1, 0)` on `x_0 + x_1 = 1` and converging geometrically to
`(1 / 2, 1 / 2)` with `α_k = 1` and all serious steps. -/
noncomputable def convexWitnessTraj : ConvexBundleTrajectory 2 :=
  ⟨fun k ↦ WithLp.toLp 2 ![1 / 2 + (1 / 2 : ℝ) ^ (k + 1), 1 / 2 - (1 / 2 : ℝ) ^ (k + 1)],
    fun k ↦ EuclideanSpace.single 0 ((1 / 2 : ℝ) ^ (k + 1)), fun _ ↦ 1,
    fun k ↦ WithLp.toLp 2 ![-(1 / 2 : ℝ) ^ (k + 2), (1 / 2 : ℝ) ^ (k + 2)], fun _ ↦ true⟩
/-- Definitional unfolding of `convexWitnessTraj`. -/
theorem convexWitnessTraj_def : convexWitnessTraj =
    ⟨fun k ↦ WithLp.toLp 2 ![1 / 2 + (1 / 2 : ℝ) ^ (k + 1), 1 / 2 - (1 / 2 : ℝ) ^ (k + 1)],
      fun k ↦ EuclideanSpace.single 0 ((1 / 2 : ℝ) ^ (k + 1)), fun _ ↦ 1,
      fun k ↦ WithLp.toLp 2 ![-(1 / 2 : ℝ) ^ (k + 2), (1 / 2 : ℝ) ^ (k + 2)],
      fun _ ↦ true⟩ := by rfl
@[simp, grind =] theorem convexWitnessTraj_x (k : ℕ) : convexWitnessTraj.x k =
    WithLp.toLp 2 ![1 / 2 + (1 / 2 : ℝ) ^ (k + 1), 1 / 2 - (1 / 2 : ℝ) ^ (k + 1)] := by rfl
@[simp, grind =] theorem convexWitnessTraj_g (k : ℕ) :
    convexWitnessTraj.g k = EuclideanSpace.single 0 ((1 / 2 : ℝ) ^ (k + 1)) := by rfl
@[simp, grind =] theorem convexWitnessTraj_α (k : ℕ) : convexWitnessTraj.α k = 1 := by rfl
@[simp, grind =] theorem convexWitnessTraj_d (k : ℕ) : convexWitnessTraj.d k =
    WithLp.toLp 2 ![-(1 / 2 : ℝ) ^ (k + 2), (1 / 2 : ℝ) ^ (k + 2)] := by rfl
@[simp, grind =] theorem convexWitnessTraj_isSerious (k : ℕ) :
    convexWitnessTraj.isSerious k = true := by rfl

private lemma convex_witness : Convex ℝ convexWitnessProblem.feasibleSet := by
  intro x hx y hy a b ha hb hab
  rw [BoxEqProblem.mem_feasibleSet_iff, BoxEqProblem.isFeasible_iff] at hx hy ⊢
  refine ⟨funext fun _ ↦ ?_, convex_zeroBox convexWitnessProblem.xUpper hx.2 hy.2 ha hb hab⟩
  have hx0 := congr_fun hx.1 0; have hy0 := congr_fun hy.1 0
  simp only [convexWitnessProblem_c, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    Pi.zero_apply] at hx0 hy0 ⊢; nlinarith
private lemma hasStrictFDerivAt_witness_r (x : EuclideanSpace ℝ (Fin 2)) :
    HasStrictFDerivAt convexWitnessProblem.r
      (innerSL ℝ (EuclideanSpace.single 0 (x 0 - 1 / 2))) x := by
  let e0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) 0
  have hf : HasFDerivAt convexWitnessProblem.r
      (innerSL ℝ (EuclideanSpace.single 0 (x 0 - 1 / 2))) x :=
    (((e0.hasFDerivAt.sub_const (1 / 2 : ℝ)).pow 2).const_mul (1 / 2 : ℝ)).congr_fderiv
      (by ext v; rw [innerSL_apply_apply, EuclideanSpace.inner_single_left]; simp [e0]; ring)
  rw [← hf.fderiv]; exact (contDiff_const.mul ((e0.contDiff.sub contDiff_const).pow 2)
    |>.contDiffAt.hasStrictFDerivAt_fderiv one_ne_zero)
private lemma hasFDerivAt_witness_c (j : Fin 1) (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun z ↦ convexWitnessProblem.c z j)
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
        EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) x := by
  let Lc : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    EuclideanSpace.proj (𝕜 := ℝ) 0 + EuclideanSpace.proj (𝕜 := ℝ) 1
  simpa [Lc, convexWitnessProblem_c] using (Lc.hasFDerivAt (x := x)).sub_const (1 : ℝ)
private lemma norm_sq_fin2 (u : EuclideanSpace ℝ (Fin 2)) : ‖u‖ ^ 2 = (u 0) ^ 2 + (u 1) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]; simp [sq]

private lemma isUpperC2_witness :
    IsUpperC2OnBox convexWitnessProblem.xUpper 1 5 convexWitnessProblem.r := by
  have hc0 : ∀ z : EuclideanSpace ℝ (Fin 2), |z 0| ≤ ‖z‖ := fun z ↦ by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z 0
  have hU : IsOpen {z : EuclideanSpace ℝ (Fin 2) | |z 0| < 3} :=
    isOpen_Iio.preimage (continuous_abs.comp (PiLp.continuous_apply 2 _ 0))
  have hsub : ∀ x ∈ zeroBox convexWitnessProblem.xUpper, |x 0| < 3 := fun x hx ↦ by
    have hx0 : 0 ≤ x 0 ∧ x 0 ≤ 2 := by simpa using hx 0
    exact abs_lt.2 ⟨by linarith, by linarith⟩
  have hlip : ∀ y : EuclideanSpace ℝ (Fin 2), |y 0| < 3 →
      ∀ z : EuclideanSpace ℝ (Fin 2), |z 0| < 3 →
      |convexWitnessProblem.r y - convexWitnessProblem.r z| ≤ 5 * ‖y - z‖ := fun y hy z hz ↦ by
    have hbd : |y 0 + z 0 - 1| ≤ 7 := abs_le.2 ⟨by linarith [(abs_lt.1 hy).1, (abs_lt.1 hz).1],
      by linarith [(abs_lt.1 hy).2, (abs_lt.1 hz).2]⟩
    rw [show convexWitnessProblem.r y - convexWitnessProblem.r z =
      (1 / 2 : ℝ) * (y 0 + z 0 - 1) * ((y - z) 0) by simp [convexWitnessProblem_r]; ring,
      abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    nlinarith [hc0 (y - z), abs_nonneg ((y - z) 0), norm_nonneg (y - z)]
  rw [isUpperC2OnBox_iff]
  refine ⟨one_pos, LipschitzOnWith.of_dist_le_mul fun y hy z hz ↦ by
    simpa [Real.dist_eq, dist_eq_norm] using hlip y (hsub y hy) z (hsub z hz),
    fun x hx ↦ ⟨by norm_num, {z | |z 0| < 3}, hU.mem_nhds (hsub x hx),
      fun y hy z hz ↦ hlip y hy z hz⟩, fun x _ y _ g hg ↦ ?_⟩
  rw [(hasStrictFDerivAt_witness_r x).clarkeGradSubdiff_eq_singleton, Set.mem_singleton_iff] at hg
  subst hg; rw [show convexWitnessProblem.r y - convexWitnessProblem.r x -
      ⟪EuclideanSpace.single 0 (x 0 - 1 / 2), y - x⟫_ℝ = (1 / 2 : ℝ) * ((y - x) 0) ^ 2 by
    simp [convexWitnessProblem_r, EuclideanSpace.inner_single_left]; ring]
  nlinarith [pow_le_pow_left₀ (abs_nonneg _) (hc0 (y - x)) 2, sq_abs ((y - x) 0)]
private lemma hasBoundedHessian_witness : convexWitnessProblem.HasBoundedConstraintHessian 0 := by
  have hfderiv_eq : ∀ j : Fin 1, fderiv ℝ (fun z ↦ convexWitnessProblem.c z j) = fun _ ↦
      EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) + EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) :=
    fun j ↦ funext fun x ↦ (hasFDerivAt_witness_c j x).fderiv
  rw [BoxEqProblem.hasBoundedConstraintHessian_iff]
  refine ⟨le_rfl, fun j x ↦ (hasFDerivAt_witness_c j x).differentiableAt,
    fun j ↦ by rw [hfderiv_eq j]; exact differentiable_const _,
    fun j z _ _ ↦ by rw [hfderiv_eq j, fderiv_const_apply]; simp⟩

/-- `convexWitnessTraj` is a valid infinite `IsConvexBundleRun` on `convexWitnessProblem`. -/
theorem isConvexBundleRun_convexWitnessTraj :
    IsConvexBundleRun convexWitnessProblem convexWitnessCfg convexWitnessTraj := by
  have hx_feas : ∀ k : ℕ, convexWitnessTraj.x k ∈ convexWitnessProblem.feasibleSet := fun k ↦ by
    have hp1 : (1 / 2 : ℝ) ^ (k + 1) ≤ 1 / 2 := by
      rw [pow_succ]; exact mul_le_of_le_one_left (by norm_num)
        (pow_le_one₀ (by norm_num) (by norm_num))
    have hp0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (k + 1) := by positivity
    rw [BoxEqProblem.mem_feasibleSet_iff, BoxEqProblem.isFeasible_iff]
    refine ⟨funext fun _ ↦ by simp; ring, ?_⟩; rw [mem_zeroBox_iff, Fin.forall_fin_two]
    simp only [convexWitnessTraj_x, convexWitnessProblem_xUpper_apply, WithLp.ofLp_toLp,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    exact ⟨⟨by norm_num; linarith, by norm_num; linarith⟩,
      ⟨by norm_num; linarith, by norm_num; linarith⟩⟩
  have hx_step : ∀ k : ℕ, convexWitnessTraj.x (k + 1) =
      convexWitnessTraj.x k + convexWitnessTraj.d k := fun k ↦ by
    ext i; fin_cases i <;> simp [pow_succ] <;> ring
  refine ⟨by simp, hx_feas 0, fun k ↦ ?_⟩
  let ek : ℝ := (1 / 2 : ℝ) ^ (k + 1); have hek_pos : 0 < ek := by positivity
  have hgk : convexWitnessTraj.g k ∈
      VariationalAnalysis.clarkeGradSubdiff convexWitnessProblem.r (convexWitnessTraj.x k) := by
    rw [(hasStrictFDerivAt_witness_r _).clarkeGradSubdiff_eq_singleton, Set.mem_singleton_iff]
    simp
  have hdk_ne : convexWitnessTraj.d k ≠ 0 := fun h0 ↦ by
    simpa using congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
  have hopt : IsConvexBundleSubproblemOpt convexWitnessProblem (convexWitnessTraj.x k)
      (convexWitnessTraj.g k) (convexWitnessTraj.α k) (convexWitnessTraj.d k) := by
    refine ⟨hx_step k ▸ hx_feas (k + 1), fun d hd ↦ ?_⟩
    rw [BoxEqProblem.mem_feasibleSet_iff, BoxEqProblem.isFeasible_iff] at hd
    have hd1 : d 1 = -d 0 := by have hc := congr_fun hd.1 0; simp at hc; linarith
    have hdiff : bundleQuadModel (convexWitnessProblem.r (convexWitnessTraj.x k))
        (convexWitnessTraj.g k) (convexWitnessTraj.α k) d -
        bundleQuadModel (convexWitnessProblem.r (convexWitnessTraj.x k))
          (convexWitnessTraj.g k) (convexWitnessTraj.α k) (convexWitnessTraj.d k) =
        (d 0 + (1 / 2 : ℝ) * ek) ^ 2 := by
      rw [bundleQuadModel_apply, bundleQuadModel_apply, norm_sq_fin2, norm_sq_fin2, hd1]
      simp [EuclideanSpace.inner_single_left, ek, pow_succ]; ring
    linarith [sq_nonneg (d 0 + (1 / 2 : ℝ) * ek)]
  refine ⟨hgk, by simp, hdk_ne, hopt, fun _ ↦ ⟨?_, hx_step k, rfl⟩, fun hf ↦ by simp at hf⟩
  have hpred : bundlePredChange (convexWitnessTraj.g k) (convexWitnessTraj.α k)
      (convexWitnessTraj.d k) = (1 / 4 : ℝ) * ek ^ 2 := by
    rw [bundlePredChange_apply, norm_sq_fin2]
    simp [EuclideanSpace.inner_single_left, ek, pow_succ]; ring
  rw [bundleRatio_def]; dsimp only; rw [hpred, ← hx_step k]; split_ifs with hnn
  · have hrd : convexWitnessProblem.r (convexWitnessTraj.x k) -
        convexWitnessProblem.r (convexWitnessTraj.x (k + 1)) = (3 / 8 : ℝ) * ek ^ 2 := by
      simp [ek, pow_succ]; ring
    rw [hrd, convexWitnessCfg_ηlp]; nlinarith [sq_pos_of_pos hek_pos]
  · exfalso; exact hnn (by positivity)

/-- Joint non-vacuity and convergence verification for `convexWitnessProblem`, `convexWitnessCfg`,
and `convexWitnessTraj` converging to the Clarke KKT point `(1 / 2, 1 / 2)`. -/
theorem convexWitness_nonvacuous_convergence :
    Convex ℝ convexWitnessProblem.feasibleSet ∧
      IsUpperC2OnBox convexWitnessProblem.xUpper 1 5 convexWitnessProblem.r ∧
      convexWitnessProblem.HasBoundedConstraintHessian 0 ∧
      IsConvexBundleRun convexWitnessProblem convexWitnessCfg convexWitnessTraj ∧
      (∀ xBar, MapClusterPt xBar atTop convexWitnessTraj.x →
        convexWitnessProblem.toNonlinearProgram.HasLICQ xBar) ∧
      convexWitnessProblem.IsClarkeKKTPoint (WithLp.toLp 2 ![1 / 2, 1 / 2]) := by
  let xStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 1 / 2]
  have hx_tend : Tendsto convexWitnessTraj.x atTop (𝓝 xStar) :=
    tendsto_iff_norm_sub_tendsto_zero.2 <| squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ by
      have hsq : ‖convexWitnessTraj.x k - xStar‖ ^ 2 = (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ k) ^ 2 := by
        rw [norm_sq_fin2]; simp [xStar, pow_succ]; ring
      nlinarith [norm_nonneg (convexWitnessTraj.x k - xStar),
        pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) k])
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  have hlicq_star : convexWitnessProblem.toNonlinearProgram.HasLICQ xStar := by
    rw [convexWitnessProblem.toNonlinearProgram_hasLICQ_iff_forall_sum_eq_zero]
    intro lam zetaL zetaU hL hU hsum
    have hzL : zetaL = 0 := by ext i; refine hL i ?_; fin_cases i <;> norm_num [xStar]
    have hzU : zetaU = 0 := by ext i; refine hU i ?_; fin_cases i <;> norm_num [xStar]
    rw [hzL, hzU, add_zero, sub_zero, Fin.sum_univ_one] at hsum
    have hgrad : ∇ (fun z ↦ convexWitnessProblem.c z 0) xStar = WithLp.toLp 2 ![1, 1] :=
      HasGradientAt.gradient <| hasGradientAt_iff_hasFDerivAt.2 <|
        (hasFDerivAt_witness_c 0 xStar).congr_fderiv
          (by ext v; simp [EuclideanSpace.inner_eq_star_dotProduct]; rfl)
    have hc0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hsum
    rw [hgrad] at hc0; exact ⟨funext fun j ↦ by fin_cases j; simpa using hc0, hzL, hzU⟩
  have hlicq_all : ∀ xBar, MapClusterPt xBar atTop convexWitnessTraj.x →
      convexWitnessProblem.toNonlinearProgram.HasLICQ xBar := fun xBar hclus ↦ by
    obtain ⟨ψ, hψ, hsub⟩ := hclus.tendsto_subseq
    exact (tendsto_nhds_unique hsub (hx_tend.comp hψ.tendsto_atTop)) ▸ hlicq_star
  exact ⟨convex_witness, isUpperC2_witness, hasBoundedHessian_witness,
    isConvexBundleRun_convexWitnessTraj, hlicq_all,
    (isConvexBundleRun_convexWitnessTraj.isClarkeKKTPoint_of_mapClusterPt convex_witness
      isUpperC2_witness hasBoundedHessian_witness hlicq_all).2 xStar hx_tend.mapClusterPt⟩
end NonVacuousWitness
end Papers.arxiv_2204_09631
