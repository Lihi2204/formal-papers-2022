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

public import PaperLib.Optimization.VariationalAnalysis.ProxRegularity
public import Papers.arxiv_2204_09631.Problem

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Normed.Group.Uniform
import Papers.arxiv_2204_09631.Subdifferential

/-!
# Squared-Distance Recourse Functions and Synthetic Two-Stage Examples (`arXiv:2204.09631v1`)

Squared-distance recourse functions on real inner product spaces and analytic two-stage nonconvex
examples on `EuclideanSpace ℝ (Fin 3)` from *An optimization algorithm for nonsmooth nonconvex
problems with upper-$C^2$ objective* by Jingyi Wang and Cosmin G. Petra (`arXiv:2204.09631v1`):

1. **Squared-distance recourse functions**: `Papers.«arxiv-2204.09631».sqDistToSet`, infimum
   representation over nonempty sets, compact attainment, global `2`-weak concavity
   (`isWeaklyConcave_sqDistToSet`) via the Legendre-type identity
   `‖x‖ ^ 2 - (⨅ y : S, ‖x - y.1‖ ^ 2) = ⨆ y : S, (2 * ⟪x, y.1⟫_ℝ - ‖y.1‖ ^ 2)`, and Lipschitz
   continuity on bounded sets.
2. **Differentiable recourse with unbounded curvature**:
   `Papers.«arxiv-2204.09631».example1SecondStageSet`,
   `Papers.«arxiv-2204.09631».example1Recourse`, `Papers.«arxiv-2204.09631».example1FirstStageSet`,
   `Papers.«arxiv-2204.09631».example1Obj`, and `Papers.«arxiv-2204.09631».example1Tilde`, with
   closed-form recourse values along `x_3 = 0`, `x_3 ∈ [-1, 0]`, and `x_3 ∈ (0, 1 / 4]`, Fréchet
   differentiability at `example1Tilde x1` with gradient `(0, 1, 0)`, failure of local weak
   convexity and prox-regularity at `example1Tilde x1`, and unbounded quadratic Taylor ratio on
   the feasible box.
3. **Nondifferentiable recourse with multiple second-stage minimizers**:
   `Papers.«arxiv-2204.09631».example2SecondStageSet`,
   `Papers.«arxiv-2204.09631».example2Recourse`, `Papers.«arxiv-2204.09631».example2FirstStageSet`,
   and `Papers.«arxiv-2204.09631».example2Obj`, with global `2`-weak concavity, Lipschitz
   continuity on the feasible box, distinct symmetric minimizers along `x_3 = 0` for
   `x_2 ∈ (1 / 2, 11 / 2)`, empty Fréchet subdifferential, failure of Fréchet differentiability,
   failure of local weak convexity, and failure of prox-regularity.

## Main declarations

- `Papers.«arxiv-2204.09631».sqDistToSet`, `Papers.«arxiv-2204.09631».sqDistToSet_le_of_mem`,
  `Papers.«arxiv-2204.09631».le_sqDistToSet_of_forall_le`,
  `Papers.«arxiv-2204.09631».sqDistToSet_eq_iInf_norm_sub_sq`,
  `Papers.«arxiv-2204.09631».exists_isLeast_sqDistToSet_of_isCompact`,
  `Papers.«arxiv-2204.09631».norm_sq_sub_sqDistToSet_eq_iSup`,
  `Papers.«arxiv-2204.09631».isWeaklyConcave_sqDistToSet`,
  `Papers.«arxiv-2204.09631».lipschitzOnWith_sqDistToSet_of_subset_closedBall`,
  `Papers.«arxiv-2204.09631».exists_lipschitzOnWith_sqDistToSet_of_isBounded`,
  `Papers.«arxiv-2204.09631».isLocallyLipschitzAt_sqDistToSet`.
- `Papers.«arxiv-2204.09631».example1SecondStageSet`, `Papers.«arxiv-2204.09631».example1Recourse`,
  `Papers.«arxiv-2204.09631».example1FirstStageSet`, `Papers.«arxiv-2204.09631».example1Obj`,
  `Papers.«arxiv-2204.09631».example1Tilde`,
  `Papers.«arxiv-2204.09631».isWeaklyConcave_example1Recourse`,
  `Papers.«arxiv-2204.09631».hasGradientAt_example1Recourse_example1Tilde`,
  `Papers.«arxiv-2204.09631».not_isWeaklyConvexOn_example1Recourse_example1Tilde`,
  `Papers.«arxiv-2204.09631».not_isProxRegularAt_example1Recourse_example1Tilde`,
  `Papers.«arxiv-2204.09631».exists_quadratic_taylor_ratio_gt_example1Recourse`.
- `Papers.«arxiv-2204.09631».example2SecondStageSet`, `Papers.«arxiv-2204.09631».example2Recourse`,
  `Papers.«arxiv-2204.09631».example2FirstStageSet`, `Papers.«arxiv-2204.09631».example2Obj`,
  `Papers.«arxiv-2204.09631».two_minimizers_example2Recourse_zero_slice`,
  `Papers.«arxiv-2204.09631».innerFrechetSubdiff_example2Recourse_zero_slice_eq_empty`,
  `Papers.«arxiv-2204.09631».not_differentiableAt_example2Recourse_zero_slice`,
  `Papers.«arxiv-2204.09631».not_isWeaklyConvexOn_example2Recourse_zero_slice`,
  `Papers.«arxiv-2204.09631».not_isProxRegularAt_example2Recourse_zero_slice`.
- **Canonical problem formulations & regularity witnesses**:
  `Papers.«arxiv-2204.09631».example1Problem`, `Papers.«arxiv-2204.09631».example2Problem`,
  `Papers.«arxiv-2204.09631».example1BoxProblem`, `Papers.«arxiv-2204.09631».example2BoxProblem`,
  `Papers.«arxiv-2204.09631».exists_isUpperC2OnBox_example1BoxProblem_of_locallyLipschitz_deriv`,
  `Papers.«arxiv-2204.09631».exists_isUpperC2OnBox_example2BoxProblem_of_locallyLipschitz_deriv`,
  `Papers.«arxiv-2204.09631».exists_isUpperC2OnBox_example1BoxProblem`,
  `Papers.«arxiv-2204.09631».exists_isUpperC2OnBox_example2BoxProblem`,
  `Papers.«arxiv-2204.09631».hasLICQ_of_xUpper_pos_m_zero`.

## Source correspondence

Anchored to `arXiv:2204.09631v1` (`Sections_journal/Introduction.tex`,
`Sections_journal/Twostage.tex`, and `Sections_journal/Examples.tex`; formalized under standard
Lean axioms):

- `Introduction.tex` (lines 80–81) and `Examples.tex` (line 33): `sqDistToSet`,
  `sqDistToSet_eq_iInf_norm_sub_sq`, `exists_isLeast_sqDistToSet_of_isCompact`,
  `norm_sq_sub_sqDistToSet_eq_iSup`, `isWeaklyConcave_sqDistToSet`,
  `lipschitzOnWith_sqDistToSet_of_subset_closedBall`,
  `exists_lipschitzOnWith_sqDistToSet_of_isBounded`.
- `Examples.tex` (Example 1, Eq. (4.1), Eq. (4.2), lines 12–39):
  `example1SecondStageSet`, `example1Recourse`, `example1FirstStageSet`, `example1Obj`,
  `example1Tilde`, `isWeaklyConcave_example1Recourse`,
  `lipschitzOnWith_example1Recourse_example1FirstStageSet`, `example1Recourse_example1Tilde`,
  `unique_minimizer_example1Recourse_example1Tilde`, `example1Recourse_neg_slice`,
  `example1Recourse_pos_slice`, `hasGradientAt_example1Recourse_example1Tilde`,
  `hasGradientAt_example1Recourse_example1Tilde_of_mem_Ioo`,
  `hasFDerivWithinAt_example1Recourse_example1Tilde`,
  `not_isWeaklyConvexOn_example1Recourse_example1Tilde`,
  `not_isProxRegularAt_example1Recourse_example1Tilde`,
  `exists_quadratic_taylor_ratio_gt_example1Recourse`, `example1Problem`, `example1BoxProblem`,
  `exists_isUpperC2OnBox_example1BoxProblem_of_locallyLipschitz_deriv`,
  `exists_isUpperC2OnBox_example1BoxProblem`.
- `Examples.tex` (Example 2, Eq. (4.3), Eq. (4.4), lines 62–88):
  `example2SecondStageSet`, `example2Recourse`, `example2FirstStageSet`, `example2Obj`,
  `isWeaklyConcave_example2Recourse`, `lipschitzOnWith_example2Recourse_example2FirstStageSet`,
  `example2Recourse_zero_slice`, `two_minimizers_example2Recourse_zero_slice`,
  `innerFrechetSubdiff_example2Recourse_zero_slice_eq_empty`,
  `not_differentiableAt_example2Recourse_zero_slice`,
  `not_isWeaklyConvexOn_example2Recourse_zero_slice`,
  `not_isProxRegularAt_example2Recourse_zero_slice`, `example2Problem`, `example2BoxProblem`,
  `exists_isUpperC2OnBox_example2BoxProblem_of_locallyLipschitz_deriv`,
  `exists_isUpperC2OnBox_example2BoxProblem`.
-/

public section

open Filter Set
open scoped Topology NNReal InnerProductSpace

namespace Papers.arxiv_2204_09631

open Optimization VariationalAnalysis NonsmoothOptimization

/-! ### General Squared-Distance Recourse Function -/

section SqDistMetric
variable {E : Type*} [PseudoMetricSpace E]

/-- Squared metric distance `dist(x, S)^2` from a point `x : E` to a set `S : Set E`. -/
noncomputable def sqDistToSet (S : Set E) (x : E) : ℝ := Metric.infDist x S ^ 2
/-- Definitional unfolding of `sqDistToSet`. -/
theorem sqDistToSet_def (S : Set E) (x : E) : sqDistToSet S x = Metric.infDist x S ^ 2 := by rfl
/-- Pointwise evaluation of `sqDistToSet`. -/
@[simp, grind =] theorem sqDistToSet_apply (S : Set E) (x : E) :
    sqDistToSet S x = Metric.infDist x S ^ 2 := by rfl
/-- Squared distance to any set is nonnegative. -/
theorem sqDistToSet_nonneg (S : Set E) (x : E) : 0 ≤ sqDistToSet S x :=
  sq_nonneg (Metric.infDist x S)
/-- Squared distance vanishes at any point of `S`. -/
theorem sqDistToSet_of_mem {S : Set E} {x : E} (hx : x ∈ S) : sqDistToSet S x = 0 := by
  rw [sqDistToSet_def, Metric.infDist_zero_of_mem hx, zero_pow two_ne_zero]
/-- For a nonempty closed set `S`, `sqDistToSet S x = 0` iff `x ∈ S`. -/
theorem sqDistToSet_eq_zero_iff {S : Set E} (hS_ne : S.Nonempty) (hS_closed : IsClosed S)
    {x : E} : sqDistToSet S x = 0 ↔ x ∈ S := by
  rw [sqDistToSet_def, sq_eq_zero_iff, hS_closed.mem_iff_infDist_zero hS_ne]

/-- On any subset of `Metric.closedBall y₀ R` with `y₀ ∈ S`, `sqDistToSet S` is `(2 * R)`-Lipschitz.
-/
theorem lipschitzOnWith_sqDistToSet_of_subset_closedBall {S B : Set E} {y₀ : E} {R : ℝ≥0}
    (hy₀ : y₀ ∈ S) (hB : B ⊆ Metric.closedBall y₀ R) :
    LipschitzOnWith (2 * R) (sqDistToSet S) B := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx z hz ↦ ?_
  have hdx : Metric.infDist x S ≤ (R : ℝ) :=
    (Metric.infDist_le_dist_of_mem hy₀).trans (Metric.mem_closedBall.1 (hB hx))
  have hdz : Metric.infDist z S ≤ (R : ℝ) :=
    (Metric.infDist_le_dist_of_mem hy₀).trans (Metric.mem_closedBall.1 (hB hz))
  have hsum_nn : 0 ≤ Metric.infDist x S + Metric.infDist z S :=
    add_nonneg Metric.infDist_nonneg Metric.infDist_nonneg
  have hsum_le : Metric.infDist x S + Metric.infDist z S ≤ 2 * (R : ℝ) := by linarith
  have hdiff_le : |Metric.infDist x S - Metric.infDist z S| ≤ dist x z := by
    simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using
      (Metric.lipschitz_infDist_pt S).dist_le_mul x z
  rw [Real.dist_eq, sqDistToSet_def, sqDistToSet_def,
    show Metric.infDist x S ^ 2 - Metric.infDist z S ^ 2 =
      (Metric.infDist x S + Metric.infDist z S) * (Metric.infDist x S - Metric.infDist z S)
      by ring,
    abs_mul, abs_of_nonneg hsum_nn]
  push_cast
  exact mul_le_mul hsum_le hdiff_le (abs_nonneg _) (by positivity)

/-- Whenever `S` is nonempty and `B` is metrically bounded, `sqDistToSet S` is Lipschitz on `B`. -/
theorem exists_lipschitzOnWith_sqDistToSet_of_isBounded {S B : Set E}
    (hS : S.Nonempty) (hB : Bornology.IsBounded B) :
    ∃ K : ℝ≥0, LipschitzOnWith K (sqDistToSet S) B := by
  obtain ⟨y₀, hy₀⟩ := hS; obtain ⟨r, hr⟩ := hB.subset_closedBall y₀
  let R : ℝ≥0 := Real.toNNReal (max r 0)
  have hsub : B ⊆ Metric.closedBall y₀ R := fun x hx ↦
    Metric.mem_closedBall.2 <| (Metric.mem_closedBall.1 (hr hx)).trans
      ((le_max_left r 0).trans_eq (Real.coe_toNNReal _ (le_max_right r 0)).symm)
  exact ⟨2 * R, lipschitzOnWith_sqDistToSet_of_subset_closedBall hy₀ hsub⟩

end SqDistMetric

section SqDistSeminormed
variable {E : Type*} [SeminormedAddCommGroup E]

/-- Upper bound `sqDistToSet S x ≤ ‖x - y‖ ^ 2` for any feasible point `y ∈ S`. -/
theorem sqDistToSet_le_of_mem {S : Set E} (x : E) {y : E} (hy : y ∈ S) :
    sqDistToSet S x ≤ ‖x - y‖ ^ 2 := by
  rw [sqDistToSet_def]
  have hle : Metric.infDist x S ≤ ‖x - y‖ :=
    dist_eq_norm x y ▸ Metric.infDist_le_dist_of_mem hy
  have hnn : 0 ≤ Metric.infDist x S := Metric.infDist_nonneg
  gcongr

/-- Lower bound `c ≤ sqDistToSet S x` on a nonempty set `S` from pointwise bounds `c ≤ ‖x - y‖ ^ 2`.
-/
theorem le_sqDistToSet_of_forall_le {S : Set E} (hS : S.Nonempty) {x : E} {c : ℝ}
    (h : ∀ y ∈ S, c ≤ ‖x - y‖ ^ 2) : c ≤ sqDistToSet S x := by
  rcases le_or_gt c 0 with hc | hc
  · exact hc.trans (sqDistToSet_nonneg S x)
  · have hsqrt : Real.sqrt c ≤ Metric.infDist x S :=
      (Metric.le_infDist hS).2 fun y hy ↦ by
        rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg (x - y))]
        exact Real.sqrt_le_sqrt (h y hy)
    rw [sqDistToSet_def, ← Real.sq_sqrt hc.le]
    have hsnn : 0 ≤ Real.sqrt c := Real.sqrt_nonneg c
    gcongr

/-- When `S` is nonempty, `sqDistToSet S x` equals the infimum `⨅ y : S, ‖x - y.1‖ ^ 2`. -/
theorem sqDistToSet_eq_iInf_norm_sub_sq {S : Set E} (hS : S.Nonempty) (x : E) :
    sqDistToSet S x = ⨅ y : S, ‖x - y.1‖ ^ 2 := by
  have : Nonempty S := hS.to_subtype
  have hbdd : BddBelow (Set.range fun y : S ↦ ‖x - y.1‖ ^ 2) :=
    ⟨0, Set.forall_mem_range.2 fun y ↦ sq_nonneg _⟩
  exact le_antisymm (le_ciInf fun y ↦ sqDistToSet_le_of_mem x y.2)
    (le_sqDistToSet_of_forall_le hS fun z hz ↦ ciInf_le hbdd ⟨z, hz⟩)

/-- When `S` is compact and nonempty, `sqDistToSet S x` is attained as the minimum of
`z ↦ ‖x - z‖ ^ 2` over `S`. -/
theorem exists_isLeast_sqDistToSet_of_isCompact {S : Set E}
    (hS_comp : IsCompact S) (hS_ne : S.Nonempty) (x : E) :
    ∃ y ∈ S, IsLeast ((fun z ↦ ‖x - z‖ ^ 2) '' S) (sqDistToSet S x) ∧
      sqDistToSet S x = ‖x - y‖ ^ 2 := by
  have hcont : ContinuousOn (fun z : E ↦ ‖x - z‖ ^ 2) S :=
    ((continuous_const.sub continuous_id).norm.pow 2).continuousOn
  obtain ⟨y, hyS, hy_min⟩ := hS_comp.exists_isMinOn hS_ne hcont
  have heq : sqDistToSet S x = ‖x - y‖ ^ 2 :=
    le_antisymm (sqDistToSet_le_of_mem x hyS) (le_sqDistToSet_of_forall_le hS_ne hy_min)
  exact ⟨y, hyS, ⟨⟨y, hyS, heq.symm⟩, fun _ ⟨_, hzS, h⟩ ↦ h ▸ heq.trans_le (hy_min hzS)⟩, heq⟩

end SqDistSeminormed

section SqDistNormed
variable {E : Type*} [NormedAddCommGroup E]

/-- When `S` is nonempty, `sqDistToSet S` is locally Lipschitz at every point. -/
theorem isLocallyLipschitzAt_sqDistToSet {S : Set E} (hS : S.Nonempty) (x : E) :
    VariationalAnalysis.IsLocallyLipschitzAt (sqDistToSet S) x := by
  obtain ⟨K, hK⟩ := exists_lipschitzOnWith_sqDistToSet_of_isBounded hS
    (Metric.isBounded_closedBall (x := x) (r := 1))
  refine ⟨(K : ℝ), NNReal.coe_nonneg K, Metric.closedBall x 1,
    Metric.closedBall_mem_nhds x zero_lt_one, fun y hy z hz ↦ ?_⟩
  simpa only [dist_eq_norm, Real.norm_eq_abs] using hK.dist_le_mul y hy z hz

end SqDistNormed

section SqDistInnerProduct
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Supremum-of-affines representation of `‖x‖ ^ 2 - ⨅ y : S, ‖x - y.1‖ ^ 2` for nonempty `S`. -/
theorem norm_sq_sub_sqDistToSet_eq_iSup {S : Set E} (hS : S.Nonempty) (x : E) :
    ‖x‖ ^ 2 - (⨅ y : S, ‖x - y.1‖ ^ 2) = ⨆ y : S, (2 * ⟪x, y.1⟫_ℝ - ‖y.1‖ ^ 2) := by
  have : Nonempty S := hS.to_subtype
  have hident : ∀ y : S, 2 * ⟪x, y.1⟫_ℝ - ‖y.1‖ ^ 2 = ‖x‖ ^ 2 - ‖x - y.1‖ ^ 2 := fun y ↦ by
    rw [norm_sub_sq_real]; ring
  have hbdd_lo : BddBelow (Set.range fun y : S ↦ ‖x - y.1‖ ^ 2) :=
    ⟨0, Set.forall_mem_range.2 fun y ↦ sq_nonneg _⟩
  have hbdd_hi : BddAbove (Set.range fun y : S ↦ 2 * ⟪x, y.1⟫_ℝ - ‖y.1‖ ^ 2) :=
    ⟨‖x‖ ^ 2, Set.forall_mem_range.2 fun y ↦ by rw [hident y]; linarith [sq_nonneg ‖x - y.1‖]⟩
  refine le_antisymm ?_ ?_
  · suffices h : ‖x‖ ^ 2 - (⨆ y : S, (2 * ⟪x, y.1⟫_ℝ - ‖y.1‖ ^ 2)) ≤ ⨅ y : S, ‖x - y.1‖ ^ 2 by
      linarith
    refine le_ciInf fun y ↦ ?_; have hle := le_ciSup hbdd_hi y; rw [hident y] at hle; linarith
  · refine ciSup_le fun y ↦ ?_; have hle := ciInf_le hbdd_lo y; rw [hident y]; linarith

/-- For every nonempty set `S : Set E` in a real inner product space, `sqDistToSet S` is globally
`2`-weakly concave (`upper-C^2`). -/
theorem isWeaklyConcave_sqDistToSet {S : Set E} (hS : S.Nonempty) :
    NonsmoothOptimization.IsWeaklyConcave 2 (sqDistToSet S) := by
  have : Nonempty S := hS.to_subtype
  rw [NonsmoothOptimization.isWeaklyConcave_iff, NonsmoothOptimization.isWeaklyConvex_iff]
  have hfun : (fun x : E ↦ (-sqDistToSet S) x + (2 / 2 : ℝ) * ‖x‖ ^ 2) =
      fun x : E ↦ ⨆ y : S, (2 * ⟪x, y.1⟫_ℝ - ‖y.1‖ ^ 2) := by
    ext x; change -sqDistToSet S x + (2 / 2 : ℝ) * ‖x‖ ^ 2 = _
    rw [sqDistToSet_eq_iInf_norm_sub_sq hS x, ← norm_sq_sub_sqDistToSet_eq_iSup hS x]; ring
  rw [hfun]
  refine ⟨convex_univ, fun x _ z _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hbdd : ∀ w : E, BddAbove (Set.range fun y : S ↦ 2 * ⟪w, y.1⟫_ℝ - ‖y.1‖ ^ 2) := fun w ↦
    ⟨‖w‖ ^ 2, Set.forall_mem_range.2 fun y ↦ by
      have hsq : 0 ≤ ‖w - y.1‖ ^ 2 := sq_nonneg _; rw [norm_sub_sq_real] at hsq; linarith⟩
  refine ciSup_le fun y ↦ ?_
  have hx := le_ciSup (hbdd x) y; have hz := le_ciSup (hbdd z) y
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have hlin : 2 * (a * ⟪x, y.1⟫_ℝ + b * ⟪z, y.1⟫_ℝ) - ‖y.1‖ ^ 2 =
      a * (2 * ⟪x, y.1⟫_ℝ - ‖y.1‖ ^ 2) + b * (2 * ⟪z, y.1⟫_ℝ - ‖y.1‖ ^ 2) := by
    conv_lhs => rw [show ‖y.1‖ ^ 2 = (a + b) * ‖y.1‖ ^ 2 by rw [hab, one_mul]]
    ring
  rw [hlin]
  exact add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hz hb)

end SqDistInnerProduct

/-! ### Coordinate Helpers on `EuclideanSpace ℝ (Fin 3)` -/

private lemma norm_sq_eq_three (x : EuclideanSpace ℝ (Fin 3)) :
    ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp only [Real.norm_eq_abs, sq_abs]

private lemma norm_sub_sq_eq_three (x y : EuclideanSpace ℝ (Fin 3)) :
    ‖x - y‖ ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 + (x 2 - y 2) ^ 2 :=
  norm_sq_eq_three (x - y)

private lemma norm_toLp_sq (a b c : ℝ) :
    ‖(WithLp.toLp 2 ![a, b, c] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 :=
  norm_sq_eq_three _

private lemma norm_toLp_sub_sq (a b c : ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    ‖(WithLp.toLp 2 ![a, b, c] : EuclideanSpace ℝ (Fin 3)) - y‖ ^ 2 =
      (a - y 0) ^ 2 + (b - y 1) ^ 2 + (c - y 2) ^ 2 :=
  norm_sub_sq_eq_three _ y

private lemma norm_sub_toLp_sq (x : EuclideanSpace ℝ (Fin 3)) (a b c : ℝ) :
    ‖x - (WithLp.toLp 2 ![a, b, c] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 =
      (x 0 - a) ^ 2 + (x 1 - b) ^ 2 + (x 2 - c) ^ 2 :=
  norm_sub_sq_eq_three x _

private lemma norm_toLp_sub_toLp_sq (a₁ b₁ c₁ a₂ b₂ c₂ : ℝ) :
    ‖(WithLp.toLp 2 ![a₁, b₁, c₁] : EuclideanSpace ℝ (Fin 3)) -
        WithLp.toLp 2 ![a₂, b₂, c₂]‖ ^ 2 =
      (a₁ - a₂) ^ 2 + (b₁ - b₂) ^ 2 + (c₁ - c₂) ^ 2 :=
  norm_sub_sq_eq_three _ _

private lemma inner_eq_three (x y : EuclideanSpace ℝ (Fin 3)) :
    ⟪x, y⟫_ℝ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
  simp only [star_trivial]; ring

private lemma inner_toLp_left (a b c : ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    ⟪(WithLp.toLp 2 ![a, b, c] : EuclideanSpace ℝ (Fin 3)), y⟫_ℝ =
      a * y 0 + b * y 1 + c * y 2 :=
  inner_eq_three _ y

private lemma inner_toLp_sub_toLp (a b c d₁ d₂ d₃ e₁ e₂ e₃ : ℝ) :
    ⟪(WithLp.toLp 2 ![a, b, c] : EuclideanSpace ℝ (Fin 3)),
        (WithLp.toLp 2 ![d₁, d₂, d₃] : EuclideanSpace ℝ (Fin 3)) -
          WithLp.toLp 2 ![e₁, e₂, e₃]⟫_ℝ =
      a * (d₁ - e₁) + b * (d₂ - e₂) + c * (d₃ - e₃) :=
  inner_eq_three _ _

private lemma toLp_add_smul_e2 (x1 x2 t : ℝ) :
    (WithLp.toLp 2 ![x1, x2, 0] : EuclideanSpace ℝ (Fin 3)) +
        t • (WithLp.toLp 2 ![0, 0, 1] : EuclideanSpace ℝ (Fin 3)) =
      WithLp.toLp 2 ![x1, x2, t] := by
  ext i; fin_cases i <;> simp

private lemma toLp_sub_smul_e2 (x1 x2 t : ℝ) :
    (WithLp.toLp 2 ![x1, x2, 0] : EuclideanSpace ℝ (Fin 3)) -
        t • (WithLp.toLp 2 ![0, 0, 1] : EuclideanSpace ℝ (Fin 3)) =
      WithLp.toLp 2 ![x1, x2, -t] := by
  ext i; fin_cases i <;> simp

private lemma midpoint_toLp_pm (a b c : ℝ) :
    (1 / 2 : ℝ) • (WithLp.toLp 2 ![a, b, c] : EuclideanSpace ℝ (Fin 3)) +
        (1 / 2 : ℝ) • (WithLp.toLp 2 ![a, b, -c] : EuclideanSpace ℝ (Fin 3)) =
      WithLp.toLp 2 ![a, b, 0] := by
  rw [← toLp_add_smul_e2 a b c, ← toLp_sub_smul_e2 a b c]
  set u : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![a, b, 0]
  set v : EuclideanSpace ℝ (Fin 3) := c • WithLp.toLp 2 ![0, 0, 1]
  rw [smul_add, smul_sub, add_add_sub_cancel, ← add_smul]; norm_num

private lemma isCompact_parabolaBox (a₀ b₀ a₁ b₁ a₂ b₂ R : ℝ) (hR : 0 ≤ R)
    (hbd : ∀ y : EuclideanSpace ℝ (Fin 3),
      a₀ ≤ y 0 → y 0 ≤ b₀ → a₁ ≤ y 1 → y 1 ≤ b₁ → a₂ ≤ y 2 → y 2 ≤ b₂ →
        (y 0) ^ 2 + (y 1) ^ 2 + (y 2) ^ 2 ≤ R ^ 2) :
    IsCompact {y : EuclideanSpace ℝ (Fin 3) |
      y 1 ≤ (y 2) ^ 2 ∧ a₀ ≤ y 0 ∧ y 0 ≤ b₀ ∧ a₁ ≤ y 1 ∧ y 1 ≤ b₁ ∧ a₂ ≤ y 2 ∧ y 2 ≤ b₂} := by
  have hc0 : Continuous fun y : EuclideanSpace ℝ (Fin 3) ↦ y 0 := PiLp.continuous_apply 2 _ 0
  have hc1 : Continuous fun y : EuclideanSpace ℝ (Fin 3) ↦ y 1 := PiLp.continuous_apply 2 _ 1
  have hc2 : Continuous fun y : EuclideanSpace ℝ (Fin 3) ↦ y 2 := PiLp.continuous_apply 2 _ 2
  have hcl : IsClosed {y : EuclideanSpace ℝ (Fin 3) |
      y 1 ≤ (y 2) ^ 2 ∧ a₀ ≤ y 0 ∧ y 0 ≤ b₀ ∧ a₁ ≤ y 1 ∧ y 1 ≤ b₁ ∧ a₂ ≤ y 2 ∧ y 2 ≤ b₂} :=
    (isClosed_le hc1 (hc2.pow 2)).inter <| (isClosed_le continuous_const hc0).inter <|
      (isClosed_le hc0 continuous_const).inter <| (isClosed_le continuous_const hc1).inter <|
        (isClosed_le hc1 continuous_const).inter <|
          (isClosed_le continuous_const hc2).inter (isClosed_le hc2 continuous_const)
  refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) R).of_isClosed_subset hcl
    fun y hy ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right, ← Real.sqrt_sq (norm_nonneg y), norm_sq_eq_three]
  exact Real.sqrt_le_iff.2 ⟨hR,
    hbd y hy.2.1 hy.2.2.1 hy.2.2.2.1 hy.2.2.2.2.1 hy.2.2.2.2.2.1 hy.2.2.2.2.2.2⟩

private lemma hasGradientAt_mem_innerFrechetSubdiff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → ℝ} {g x : H} (hf : HasGradientAt f g x) :
    g ∈ VariationalAnalysis.innerFrechetSubdiff (fun z ↦ (f z : EReal)) x := by
  rw [VariationalAnalysis.mem_innerFrechetSubdiff_iff_exists_pos]
  refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun ε hε ↦ ?_⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (hf.hasFDerivAt.isLittleO.bound hε)
  refine ⟨δ, hδ, fun y hy ↦ ?_⟩
  have hb : ‖f y - f x - (InnerProductSpace.toDual ℝ H g) (y - x)‖ ≤ ε * ‖y - x‖ :=
    hball (Metric.mem_ball.2 (by rwa [dist_eq_norm]))
  rw [Real.norm_eq_abs, InnerProductSpace.toDual_apply_apply] at hb
  rw [EReal.toReal_coe, EReal.coe_le_coe_iff]; linarith [(abs_le.1 hb).1]

/-! ### Differentiable Recourse with Unbounded Curvature -/

/-- Second-stage feasible set `{y ∈ ℝ³ | y₁ ≤ y₂², -5 ≤ y₀ ≤ 5, -5 ≤ y₁ ≤ 5, 0 ≤ y₂ ≤ 10}` for
the first synthetic two-stage problem. -/
def example1SecondStageSet : Set (EuclideanSpace ℝ (Fin 3)) :=
  {y | y 1 ≤ (y 2) ^ 2 ∧ -5 ≤ y 0 ∧ y 0 ≤ 5 ∧ -5 ≤ y 1 ∧ y 1 ≤ 5 ∧ 0 ≤ y 2 ∧ y 2 ≤ 10}
/-- Definitional unfolding of `example1SecondStageSet`. -/
theorem example1SecondStageSet_def :
    example1SecondStageSet =
      {y : EuclideanSpace ℝ (Fin 3) |
        y 1 ≤ (y 2) ^ 2 ∧ -5 ≤ y 0 ∧ y 0 ≤ 5 ∧ -5 ≤ y 1 ∧ y 1 ≤ 5 ∧ 0 ≤ y 2 ∧ y 2 ≤ 10} := by
  rfl
/-- Coordinate membership characterization of `example1SecondStageSet`. -/
@[grind =] theorem mem_example1SecondStageSet_iff {y : EuclideanSpace ℝ (Fin 3)} :
    y ∈ example1SecondStageSet ↔
      y 1 ≤ (y 2) ^ 2 ∧ -5 ≤ y 0 ∧ y 0 ≤ 5 ∧ -5 ≤ y 1 ∧ y 1 ≤ 5 ∧ 0 ≤ y 2 ∧ y 2 ≤ 10 := by
  rfl

private lemma mem_example1SecondStageSet_toLp {a b c : ℝ} :
    (WithLp.toLp 2 ![a, b, c] : EuclideanSpace ℝ (Fin 3)) ∈ example1SecondStageSet ↔
      b ≤ c ^ 2 ∧ -5 ≤ a ∧ a ≤ 5 ∧ -5 ≤ b ∧ b ≤ 5 ∧ 0 ≤ c ∧ c ≤ 10 := Iff.rfl

/-- Second-stage squared-distance recourse function `sqDistToSet example1SecondStageSet`. -/
noncomputable def example1Recourse : EuclideanSpace ℝ (Fin 3) → ℝ :=
  sqDistToSet example1SecondStageSet
/-- Definitional unfolding of `example1Recourse`. -/
theorem example1Recourse_def : example1Recourse = sqDistToSet example1SecondStageSet := by rfl
/-- Pointwise evaluation of `example1Recourse`. -/
theorem example1Recourse_apply (x : EuclideanSpace ℝ (Fin 3)) :
    example1Recourse x = sqDistToSet example1SecondStageSet x := by rfl

/-- First-stage feasible box `[-5, 5] × [0, 50] × [-1, 10]` in `EuclideanSpace ℝ (Fin 3)`. -/
def example1FirstStageSet : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | -5 ≤ x 0 ∧ x 0 ≤ 5 ∧ 0 ≤ x 1 ∧ x 1 ≤ 50 ∧ -1 ≤ x 2 ∧ x 2 ≤ 10}
/-- Definitional unfolding of `example1FirstStageSet`. -/
theorem example1FirstStageSet_def :
    example1FirstStageSet =
      {x : EuclideanSpace ℝ (Fin 3) |
        -5 ≤ x 0 ∧ x 0 ≤ 5 ∧ 0 ≤ x 1 ∧ x 1 ≤ 50 ∧ -1 ≤ x 2 ∧ x 2 ≤ 10} := by rfl
/-- Coordinate membership characterization of `example1FirstStageSet`. -/
@[grind =] theorem mem_example1FirstStageSet_iff {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ example1FirstStageSet ↔
      -5 ≤ x 0 ∧ x 0 ≤ 5 ∧ 0 ≤ x 1 ∧ x 1 ≤ 50 ∧ -1 ≤ x 2 ∧ x 2 ≤ 10 := by rfl

private lemma mem_example1FirstStageSet_toLp {a b c : ℝ} :
    (WithLp.toLp 2 ![a, b, c] : EuclideanSpace ℝ (Fin 3)) ∈ example1FirstStageSet ↔
      -5 ≤ a ∧ a ≤ 5 ∧ 0 ≤ b ∧ b ≤ 50 ∧ -1 ≤ c ∧ c ≤ 10 := Iff.rfl

/-- First-stage objective `f(x₀) + 10⁵ ((x₁ - 1/2)² + x₂²) + example1Recourse(x)`. -/
noncomputable def example1Obj (f : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  f (x 0) + (10 ^ 5 : ℝ) * ((x 1 - 1 / 2) ^ 2 + (x 2) ^ 2) + example1Recourse x
/-- Definitional unfolding of `example1Obj`. -/
theorem example1Obj_def (f : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    example1Obj f x =
      f (x 0) + (10 ^ 5 : ℝ) * ((x 1 - 1 / 2) ^ 2 + (x 2) ^ 2) + example1Recourse x := by rfl
/-- Pointwise evaluation of `example1Obj`. -/
@[simp, grind =] theorem example1Obj_apply (f : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    example1Obj f x =
      f (x 0) + (10 ^ 5 : ℝ) * ((x 1 - 1 / 2) ^ 2 + (x 2) ^ 2) + example1Recourse x := by rfl

/-- Critical locus `x1 ↦ (x1, 1 / 2, 0)` in `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def example1Tilde (x1 : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![x1, 1 / 2, 0]
/-- Definitional unfolding of `example1Tilde`. -/
theorem example1Tilde_def (x1 : ℝ) : example1Tilde x1 = WithLp.toLp 2 ![x1, 1 / 2, 0] := by rfl
/-- First coordinate of `example1Tilde x1`. -/
@[simp, grind =] theorem example1Tilde_zero (x1 : ℝ) : example1Tilde x1 0 = x1 := by rfl
/-- Second coordinate of `example1Tilde x1`. -/
@[simp, grind =] theorem example1Tilde_one (x1 : ℝ) : example1Tilde x1 1 = 1 / 2 := by rfl
/-- Third coordinate of `example1Tilde x1`. -/
@[simp, grind =] theorem example1Tilde_two (x1 : ℝ) : example1Tilde x1 2 = 0 := by rfl

/-- The origin belongs to `example1SecondStageSet`. -/
theorem zero_mem_example1SecondStageSet : (0 : EuclideanSpace ℝ (Fin 3)) ∈ example1SecondStageSet :=
  by simp [mem_example1SecondStageSet_iff]
/-- `example1SecondStageSet` is nonempty. -/
theorem nonempty_example1SecondStageSet : example1SecondStageSet.Nonempty :=
  ⟨0, zero_mem_example1SecondStageSet⟩
/-- `example1SecondStageSet` is compact in `EuclideanSpace ℝ (Fin 3)`. -/
theorem isCompact_example1SecondStageSet : IsCompact example1SecondStageSet :=
  isCompact_parabolaBox (-5) 5 (-5) 5 0 10 13 (by norm_num) fun _ _ _ _ _ _ _ ↦ by nlinarith

/-- `example1Recourse` is globally `2`-weakly concave (`upper-C^2`). -/
theorem isWeaklyConcave_example1Recourse :
    NonsmoothOptimization.IsWeaklyConcave 2 example1Recourse :=
  isWeaklyConcave_sqDistToSet nonempty_example1SecondStageSet

/-- `example1Recourse` is Lipschitz on `example1FirstStageSet` (with Lipschitz constant `104`). -/
theorem lipschitzOnWith_example1Recourse_example1FirstStageSet :
    LipschitzOnWith 104 example1Recourse example1FirstStageSet := by
  have hsub : example1FirstStageSet ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) (52 : ℝ≥0) :=
    fun x hx ↦ by
      rw [mem_example1FirstStageSet_iff] at hx
      rw [Metric.mem_closedBall, dist_zero_right, ← Real.sqrt_sq (norm_nonneg x), norm_sq_eq_three]
      exact Real.sqrt_le_iff.2 ⟨by positivity, by push_cast; nlinarith⟩
  rw [example1Recourse_def, show (104 : ℝ≥0) = 2 * (52 : ℝ≥0) by norm_num]
  exact lipschitzOnWith_sqDistToSet_of_subset_closedBall zero_mem_example1SecondStageSet hsub

/-- For every `x1 ∈ [-5, 5]`, `example1Tilde x1` lies in `example1FirstStageSet`. -/
theorem example1Tilde_mem_example1FirstStageSet {x1 : ℝ} (hx1 : x1 ∈ Set.Icc (-5) 5) :
    example1Tilde x1 ∈ example1FirstStageSet :=
  mem_example1FirstStageSet_toLp.2 ⟨hx1.1, hx1.2, by norm_num, by norm_num, by norm_num,
    by norm_num⟩

/-- For every `x1 ∈ [-5, 5]`, `example1Recourse (example1Tilde x1) = 1 / 4`. -/
theorem example1Recourse_example1Tilde {x1 : ℝ} (hx1 : x1 ∈ Set.Icc (-5) 5) :
    example1Recourse (example1Tilde x1) = 1 / 4 := by
  rw [example1Recourse_apply]
  refine le_antisymm ?_ ?_
  · have hy0 : (WithLp.toLp 2 ![x1, 0, 0] : EuclideanSpace ℝ (Fin 3)) ∈ example1SecondStageSet :=
      mem_example1SecondStageSet_toLp.2
        ⟨by norm_num, hx1.1, hx1.2, by norm_num, by norm_num, by norm_num, by norm_num⟩
    refine (sqDistToSet_le_of_mem _ hy0).trans_eq ?_
    rw [example1Tilde_def, norm_toLp_sub_toLp_sq]; ring
  · refine le_sqDistToSet_of_forall_le nonempty_example1SecondStageSet fun y hy ↦ ?_
    rw [mem_example1SecondStageSet_iff] at hy; rw [example1Tilde_def, norm_toLp_sub_sq]
    have hident : (x1 - y 0) ^ 2 + (1 / 2 - y 1) ^ 2 + (0 - y 2) ^ 2 - 1 / 4 =
        (x1 - y 0) ^ 2 + (y 1) ^ 2 + ((y 2) ^ 2 - y 1) := by ring
    nlinarith [sq_nonneg (x1 - y 0), sq_nonneg (y 1), hy.1]

/-- For every `x1 ∈ [-5, 5]`, `WithLp.toLp 2 ![x1, 0, 0]` is the unique second-stage minimizer
attaining `example1Recourse (example1Tilde x1) = 1 / 4`. -/
theorem unique_minimizer_example1Recourse_example1Tilde {x1 : ℝ} (hx1 : x1 ∈ Set.Icc (-5) 5) :
    WithLp.toLp 2 ![x1, 0, 0] ∈ example1SecondStageSet ∧
      (∀ y ∈ example1SecondStageSet,
        ‖example1Tilde x1 - y‖ ^ 2 = 1 / 4 ↔ y = WithLp.toLp 2 ![x1, 0, 0]) := by
  refine ⟨mem_example1SecondStageSet_toLp.2
    ⟨by norm_num, hx1.1, hx1.2, by norm_num, by norm_num, by norm_num, by norm_num⟩,
    fun y hy ↦ ?_⟩
  rw [mem_example1SecondStageSet_iff] at hy
  constructor
  · intro heq
    rw [example1Tilde_def, norm_toLp_sub_sq] at heq
    have hsum : (x1 - y 0) ^ 2 + (y 1) ^ 2 + ((y 2) ^ 2 - y 1) = 0 := by linarith
    have hy0 : y 0 = x1 := by nlinarith [sq_nonneg (x1 - y 0), sq_nonneg (y 1), hy.1]
    have hy1 : y 1 = 0 := by nlinarith [sq_nonneg (x1 - y 0), sq_nonneg (y 1), hy.1]
    have hy2_sq : (y 2) ^ 2 = 0 := by rw [hy0, hy1] at hsum; linarith
    have hy2 : y 2 = 0 := sq_eq_zero_iff.1 hy2_sq
    ext i; fin_cases i
    · exact hy0
    · exact hy1
    · exact hy2
  · rintro rfl; rw [example1Tilde_def, norm_toLp_sub_toLp_sq]; ring

/-- For `x1 ∈ [-5, 5]` and `ε ∈ [-1, 0]`,
`example1Recourse (WithLp.toLp 2 ![x1, 1 / 2, ε]) = 1 / 4 + ε ^ 2`. -/
theorem example1Recourse_neg_slice {x1 ε : ℝ} (hx1 : x1 ∈ Set.Icc (-5) 5)
    (hε : ε ∈ Set.Icc (-1) 0) :
    example1Recourse (WithLp.toLp 2 ![x1, 1 / 2, ε]) = 1 / 4 + ε ^ 2 := by
  rw [example1Recourse_apply]
  refine le_antisymm ?_ ?_
  · have hy0 : (WithLp.toLp 2 ![x1, 0, 0] : EuclideanSpace ℝ (Fin 3)) ∈ example1SecondStageSet :=
      (unique_minimizer_example1Recourse_example1Tilde hx1).1
    refine (sqDistToSet_le_of_mem _ hy0).trans_eq ?_; rw [norm_toLp_sub_toLp_sq]; ring
  · refine le_sqDistToSet_of_forall_le nonempty_example1SecondStageSet fun y hy ↦ ?_
    rw [mem_example1SecondStageSet_iff] at hy; rw [norm_toLp_sub_sq]
    have hident : (x1 - y 0) ^ 2 + (1 / 2 - y 1) ^ 2 + (ε - y 2) ^ 2 - (1 / 4 + ε ^ 2) =
        (x1 - y 0) ^ 2 + (y 1) ^ 2 + ((y 2) ^ 2 - y 1) + (-2 * ε * y 2) := by ring
    have hprod_nn : 0 ≤ -2 * ε * y 2 := mul_nonneg (by linarith [hε.2]) hy.2.2.2.2.2.1
    nlinarith [sq_nonneg (x1 - y 0), sq_nonneg (y 1), hy.1]

/-- For `x1 ∈ [-5, 5]` and `ε ∈ (0, 1 / 4]`,
`example1Recourse (WithLp.toLp 2 ![x1, 1 / 2, ε]) = 1 / 4 + ε ^ 2 - 3 * (ε / 2) ^ (4 / 3)`. -/
theorem example1Recourse_pos_slice {x1 ε : ℝ} (hx1 : x1 ∈ Set.Icc (-5) 5)
    (hε : ε ∈ Set.Ioc 0 (1 / 4)) :
    example1Recourse (WithLp.toLp 2 ![x1, 1 / 2, ε]) =
      1 / 4 + ε ^ 2 - 3 * (ε / 2) ^ ((4 : ℝ) / 3) := by
  set t : ℝ := (ε / 2) ^ ((1 : ℝ) / 3)
  have hε_pos : 0 < ε := hε.1
  have ht_pos : 0 < t := Real.rpow_pos_of_pos (by positivity) _
  have ht3 : t ^ 3 = ε / 2 := by
    dsimp only [t]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have hε_eq : ε = 2 * t ^ 3 := by linarith
  have ht4 : t ^ 4 = (ε / 2) ^ ((4 : ℝ) / 3) := by
    dsimp only [t]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have ht_le_half : t ≤ 1 / 2 := by
    by_contra hlt; push Not at hlt
    have hcube : (1 / 2 : ℝ) ^ 3 < t ^ 3 := pow_lt_pow_left₀ hlt (by norm_num) (by decide)
    linarith [hε.2]
  rw [example1Recourse_apply, ← ht4]
  refine le_antisymm ?_ ?_
  · have hyStar :
        (WithLp.toLp 2 ![x1, t ^ 2, t] : EuclideanSpace ℝ (Fin 3)) ∈ example1SecondStageSet :=
      mem_example1SecondStageSet_toLp.2
        ⟨le_rfl, hx1.1, hx1.2, by nlinarith, by nlinarith, ht_pos.le, by linarith⟩
    refine (sqDistToSet_le_of_mem _ hyStar).trans_eq ?_; rw [norm_toLp_sub_toLp_sq, hε_eq]; ring
  · refine le_sqDistToSet_of_forall_le nonempty_example1SecondStageSet fun y hy ↦ ?_
    rw [mem_example1SecondStageSet_iff] at hy; rw [norm_toLp_sub_sq, hε_eq]
    have hident :
        (x1 - y 0) ^ 2 + (1 / 2 - y 1) ^ 2 + (2 * t ^ 3 - y 2) ^ 2 -
            (1 / 4 + (2 * t ^ 3) ^ 2 - 3 * t ^ 4) =
          (x1 - y 0) ^ 2 + (y 1 - t ^ 2) ^ 2 + 2 * t ^ 2 * (y 2 - t) ^ 2 +
            (1 - 2 * t ^ 2) * ((y 2) ^ 2 - y 1) := by ring
    have hprod : 0 ≤ (1 - 2 * t ^ 2) * ((y 2) ^ 2 - y 1) :=
      mul_nonneg (by nlinarith) (sub_nonneg.2 hy.1)
    have hmid : 0 ≤ 2 * t ^ 2 * (y 2 - t) ^ 2 := by positivity
    nlinarith [sq_nonneg (x1 - y 0), sq_nonneg (y 1 - t ^ 2)]

private lemma example1Recourse_pos_cube_slice {x1 t : ℝ} (hx1 : x1 ∈ Set.Icc (-5) 5)
    (ht : t ∈ Set.Ioc 0 (1 / 2)) :
    example1Recourse (WithLp.toLp 2 ![x1, 1 / 2, 2 * t ^ 3]) =
      1 / 4 + 4 * t ^ 6 - 3 * t ^ 4 := by
  have ht_pos : 0 < t := ht.1
  have hε_qtr : 2 * t ^ 3 ≤ 1 / 4 := by
    have : t ^ 3 ≤ (1 / 2 : ℝ) ^ 3 := pow_le_pow_left₀ ht_pos.le ht.2 3; linarith
  rw [example1Recourse_pos_slice hx1 ⟨by positivity, hε_qtr⟩]
  have ht4 : (2 * t ^ 3 / 2) ^ ((4 : ℝ) / 3) = t ^ 4 := by
    rw [show 2 * t ^ 3 / 2 = t ^ ((3 : ℕ) : ℝ) by rw [Real.rpow_natCast]; ring,
      ← Real.rpow_mul ht_pos.le]; norm_num
  rw [ht4]; ring

/-- For every `x1 ∈ [-5, 5]`, `example1Recourse` is Fréchet differentiable at `example1Tilde x1`
with gradient `WithLp.toLp 2 ![0, 1, 0]`. -/
theorem hasGradientAt_example1Recourse_example1Tilde {x1 : ℝ} (hx1 : x1 ∈ Set.Icc (-5) 5) :
    HasGradientAt example1Recourse (WithLp.toLp 2 ![0, 1, 0]) (example1Tilde x1) := by
  rw [hasGradientAt_iff_hasFDerivAt, hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  set c' : ℝ := min c (1 / 2)
  have hc' : 0 < c' := lt_min hc (by norm_num)
  have hc'_le_c : c' ≤ c := min_le_left _ _
  have hc'_le_half : c' ≤ 1 / 2 := min_le_right _ _
  let δ : ℝ := min (c' / 16) (c' ^ 3 / 16)
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin 3)) hδ] with h hh
  by_cases hh0 : h = 0
  · subst hh0; simp
  have hnorm_pos : 0 < ‖h‖ := norm_pos_iff.2 hh0
  have hnorm_lt : ‖h‖ < δ := by simpa [Metric.mem_ball, dist_zero_right] using hh
  have hnorm_lt1 : ‖h‖ < c' / 16 := hnorm_lt.trans_le (min_le_left _ _)
  have hnorm_lt2 : ‖h‖ < c' ^ 3 / 16 := hnorm_lt.trans_le (min_le_right _ _)
  have hinner :
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3)) (WithLp.toLp 2 ![0, 1, 0])) h =
        h 1 := by rw [InnerProductSpace.toDual_apply_apply, inner_toLp_left]; ring
  rw [hinner, example1Recourse_example1Tilde hx1, Real.norm_eq_abs]
  have hhi : example1Recourse (example1Tilde x1 + h) - 1 / 4 - h 1 ≤ c' * ‖h‖ := by
    have hy0 : (WithLp.toLp 2 ![x1, 0, 0] : EuclideanSpace ℝ (Fin 3)) ∈ example1SecondStageSet :=
      (unique_minimizer_example1Recourse_example1Tilde hx1).1
    have hle_pt : example1Recourse (example1Tilde x1 + h) ≤
        ‖(example1Tilde x1 + h) - WithLp.toLp 2 ![x1, 0, 0]‖ ^ 2 := sqDistToSet_le_of_mem _ hy0
    have hpt_eq :
        ‖(example1Tilde x1 + h) - WithLp.toLp 2 ![x1, 0, 0]‖ ^ 2 = 1 / 4 + h 1 + ‖h‖ ^ 2 := by
      rw [norm_sub_toLp_sq, norm_sq_eq_three]
      change (x1 + h 0 - x1) ^ 2 + (1 / 2 + h 1 - 0) ^ 2 + (0 + h 2 - 0) ^ 2 =
        1 / 4 + h 1 + ((h 0) ^ 2 + (h 1) ^ 2 + (h 2) ^ 2)
      ring
    nlinarith
  have hlo : -(c' * ‖h‖) ≤ example1Recourse (example1Tilde x1 + h) - 1 / 4 - h 1 := by
    set η : ℝ := Real.sqrt (c' * ‖h‖)
    have hη_pos : 0 < η := Real.sqrt_pos.2 (mul_pos hc' hnorm_pos)
    have hη_sq : η ^ 2 = c' * ‖h‖ := Real.sq_sqrt (mul_pos hc' hnorm_pos).le
    have hη_lt_one : η < 1 := by
      have hsq_lt : η ^ 2 < 1 ^ 2 := by nlinarith
      nlinarith
    have hh1_sq : (h 1) ^ 2 ≤ ‖h‖ ^ 2 := by
      rw [norm_sq_eq_three]; nlinarith [sq_nonneg (h 0), sq_nonneg (h 2)]
    have hh2_sq : (h 2) ^ 2 ≤ ‖h‖ ^ 2 := by
      rw [norm_sq_eq_three]; nlinarith [sq_nonneg (h 0), sq_nonneg (h 1)]
    have hbd1 : (η + 2 * h 1) ^ 2 / 4 ≤ (9 / 16 : ℝ) * (c' * ‖h‖) := by
      have h4h1_abs : |4 * h 1| ≤ η := by
        rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hη_pos.le]
        exact Real.sqrt_le_sqrt (by nlinarith)
      have habs_le := abs_le.1 h4h1_abs; nlinarith
    have hbd2 : (h 2) ^ 2 / η ≤ (7 / 16 : ℝ) * (c' * ‖h‖) := by
      rw [div_le_iff₀ hη_pos]
      have hsq_cmp : (16 * ‖h‖ ^ 2) ^ 2 ≤ (7 * c' * ‖h‖ * η) ^ 2 := by
        have hc3 : 0 < c' ^ 3 := by positivity
        calc (16 * ‖h‖ ^ 2) ^ 2 = (256 * ‖h‖) * ‖h‖ ^ 3 := by ring
          _ ≤ (49 * c' ^ 3) * ‖h‖ ^ 3 :=
              mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          _ = 49 * c' ^ 2 * ‖h‖ ^ 2 * (c' * ‖h‖) := by ring
          _ = 49 * c' ^ 2 * ‖h‖ ^ 2 * η ^ 2 := by rw [← hη_sq]
          _ = (7 * c' * ‖h‖ * η) ^ 2 := by ring
      have h16 : 16 * ‖h‖ ^ 2 ≤ 7 * c' * ‖h‖ * η := by
        rw [← Real.sqrt_sq (by positivity : 0 ≤ 16 * ‖h‖ ^ 2),
          ← Real.sqrt_sq (by positivity : 0 ≤ 7 * c' * ‖h‖ * η)]
        exact Real.sqrt_le_sqrt hsq_cmp
      nlinarith
    suffices hge : 1 / 4 + h 1 - c' * ‖h‖ ≤ example1Recourse (example1Tilde x1 + h) by linarith
    rw [example1Recourse_apply]
    refine le_sqDistToSet_of_forall_le nonempty_example1SecondStageSet fun y hy ↦ ?_
    rw [mem_example1SecondStageSet_iff] at hy; rw [norm_sub_sq_eq_three]
    change 1 / 4 + h 1 - c' * ‖h‖ ≤
      (x1 + h 0 - y 0) ^ 2 + (1 / 2 + h 1 - y 1) ^ 2 + (0 + h 2 - y 2) ^ 2
    have hident :
        (x1 + h 0 - y 0) ^ 2 + (1 / 2 + h 1 - y 1) ^ 2 + (0 + h 2 - y 2) ^ 2 -
            (1 / 4 + h 1 - (η + 2 * h 1) ^ 2 / 4 - (h 2) ^ 2 / η) =
          (x1 + h 0 - y 0) ^ 2 + (h 1) ^ 2 + (h 2) ^ 2 + (1 - η) * ((y 2) ^ 2 - y 1) +
            (y 1 - (η + 2 * h 1) / 2) ^ 2 + η * (y 2 - h 2 / η) ^ 2 := by
      field_simp [hη_pos.ne']; ring
    have hterm1 : 0 ≤ (1 - η) * ((y 2) ^ 2 - y 1) := mul_nonneg (by linarith) (sub_nonneg.2 hy.1)
    have hterm2 : 0 ≤ η * (y 2 - h 2 / η) ^ 2 := mul_nonneg hη_pos.le (sq_nonneg _)
    nlinarith [sq_nonneg (x1 + h 0 - y 0), sq_nonneg (h 1), sq_nonneg (h 2),
      sq_nonneg (y 1 - (η + 2 * h 1) / 2)]
  exact (abs_le.2 ⟨hlo, hhi⟩).trans (mul_le_mul_of_nonneg_right hc'_le_c (norm_nonneg h))

/-- Specialization of `hasGradientAt_example1Recourse_example1Tilde` to `x1 ∈ (-5, 5)`. -/
theorem hasGradientAt_example1Recourse_example1Tilde_of_mem_Ioo {x1 : ℝ}
    (hx1 : x1 ∈ Set.Ioo (-5) 5) :
    HasGradientAt example1Recourse (WithLp.toLp 2 ![0, 1, 0]) (example1Tilde x1) :=
  hasGradientAt_example1Recourse_example1Tilde (Set.Ioo_subset_Icc_self hx1)

/-- For every `x1 ∈ [-5, 5]`, `example1Recourse` has relative Fréchet derivative representing
`(0, 1, 0)` within `example1FirstStageSet` at `example1Tilde x1`. -/
theorem hasFDerivWithinAt_example1Recourse_example1Tilde {x1 : ℝ} (hx1 : x1 ∈ Set.Icc (-5) 5) :
    HasFDerivWithinAt example1Recourse
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3)) (WithLp.toLp 2 ![0, 1, 0]))
      example1FirstStageSet (example1Tilde x1) :=
  (hasGradientAt_example1Recourse_example1Tilde hx1).hasFDerivAt.hasFDerivWithinAt

/-- At `example1Tilde x1` (`x1 ∈ [-5, 5]`), `example1Recourse` is not `ρ`-weakly convex on any
neighborhood `U ∈ 𝓝 (example1Tilde x1)` for any modulus `ρ : ℝ`. -/
theorem not_isWeaklyConvexOn_example1Recourse_example1Tilde {x1 : ℝ}
    (hx1 : x1 ∈ Set.Icc (-5) 5) (U : Set (EuclideanSpace ℝ (Fin 3)))
    (hU : U ∈ 𝓝 (example1Tilde x1)) (ρ : ℝ) :
    ¬ NonsmoothOptimization.IsWeaklyConvexOn ρ U example1Recourse := by
  intro hwc; rw [NonsmoothOptimization.isWeaklyConvexOn_iff] at hwc
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hU
  let t : ℝ := min (1 / 2) (min ((min δ 1) / 4) (1 / (2 * (|ρ| + 3))))
  have ht_pos : 0 < t :=
    lt_min (by norm_num) (lt_min (div_pos (lt_min hδ zero_lt_one) (by norm_num)) (by positivity))
  have ht_le_half : t ≤ 1 / 2 := min_le_left _ _
  have ht_le_δ4 : t ≤ (min δ 1) / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have ht_le_ρ : t ≤ 1 / (2 * (|ρ| + 3)) := (min_le_right _ _).trans (min_le_right _ _)
  set ε : ℝ := 2 * t ^ 3
  have hε_pos : 0 < ε := by positivity
  have hε_le_qtr : ε ≤ 1 / 4 := by
    have : t ^ 3 ≤ (1 / 2 : ℝ) ^ 3 := pow_le_pow_left₀ ht_pos.le ht_le_half 3; linarith
  have hε_lt_δ : ε < δ := by
    have ht3_le : t ^ 3 ≤ t := by nlinarith [sq_nonneg t]
    have h2 : min δ 1 ≤ δ := min_le_left _ _; linarith
  have hpPos_U : (WithLp.toLp 2 ![x1, 1 / 2, ε] : EuclideanSpace ℝ (Fin 3)) ∈ U :=
    hball <| Metric.mem_ball.2 <| by
      rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _), example1Tilde_def, norm_toLp_sub_toLp_sq,
        show (x1 - x1) ^ 2 + (1 / 2 - 1 / 2) ^ 2 + (ε - 0) ^ 2 = ε ^ 2 by ring,
        Real.sqrt_sq hε_pos.le]; exact hε_lt_δ
  have hpNeg_U : (WithLp.toLp 2 ![x1, 1 / 2, -ε] : EuclideanSpace ℝ (Fin 3)) ∈ U :=
    hball <| Metric.mem_ball.2 <| by
      rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _), example1Tilde_def, norm_toLp_sub_toLp_sq,
        show (x1 - x1) ^ 2 + (1 / 2 - 1 / 2) ^ 2 + (-ε - 0) ^ 2 = ε ^ 2 by ring,
        Real.sqrt_sq hε_pos.le]; exact hε_lt_δ
  have hcvx := hwc.2 hpPos_U hpNeg_U (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  rw [midpoint_toLp_pm, ← example1Tilde_def] at hcvx; simp only [smul_eq_mul] at hcvx
  have hr_pos := example1Recourse_pos_cube_slice hx1 ⟨ht_pos, ht_le_half⟩
  have hr_neg : example1Recourse (WithLp.toLp 2 ![x1, 1 / 2, -ε]) = 1 / 4 + 4 * t ^ 6 := by
    rw [example1Recourse_neg_slice hx1 ⟨by linarith, by linarith⟩]; dsimp [ε]; ring
  have hnorm_pos_sq :
      ‖(WithLp.toLp 2 ![x1, 1 / 2, ε] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 =
        x1 ^ 2 + 1 / 4 + 4 * t ^ 6 := by rw [norm_toLp_sq]; dsimp [ε]; ring
  have hnorm_neg_sq :
      ‖(WithLp.toLp 2 ![x1, 1 / 2, -ε] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 =
        x1 ^ 2 + 1 / 4 + 4 * t ^ 6 := by rw [norm_toLp_sq]; dsimp [ε]; ring
  have hnorm_mid_sq : ‖example1Tilde x1‖ ^ 2 = x1 ^ 2 + 1 / 4 := by
    rw [example1Tilde_def, norm_toLp_sq]; ring
  rw [example1Recourse_example1Tilde hx1, hr_pos, hr_neg, hnorm_pos_sq, hnorm_neg_sq,
    hnorm_mid_sq] at hcvx
  have hle_t2 : 3 / 2 * t ^ 4 ≤ (4 + 2 * ρ) * t ^ 6 := by linarith
  have hdiv : 3 / 2 ≤ (4 + 2 * ρ) * t ^ 2 := by
    have hp4 : 0 < t ^ 4 := by positivity
    nlinarith [show (4 + 2 * ρ) * t ^ 6 = ((4 + 2 * ρ) * t ^ 2) * t ^ 4 by ring]
  have habs_ρ : ρ ≤ |ρ| := le_abs_self ρ
  have ht_bd : (2 * (|ρ| + 3)) * t ≤ 1 :=
    (le_div_iff₀' (by positivity : 0 < 2 * (|ρ| + 3))).1 (by simpa [one_div] using ht_le_ρ)
  have ht2_bd : (4 + 2 * ρ) * t ^ 2 ≤ 1 := by
    calc (4 + 2 * ρ) * t ^ 2 ≤ (2 * (|ρ| + 3)) * t ^ 2 :=
          mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg t)
      _ ≤ (2 * (|ρ| + 3)) * (t * 1) :=
          mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
      _ ≤ 1 := by simpa using ht_bd
  linarith

/-- At `example1Tilde x1` (`x1 ∈ [-5, 5]`), `x ↦ (example1Recourse x : EReal)` is not
prox-regular. -/
theorem not_isProxRegularAt_example1Recourse_example1Tilde {x1 : ℝ}
    (hx1 : x1 ∈ Set.Icc (-5) 5) :
    ¬ VariationalAnalysis.IsProxRegularAt
      (fun x ↦ (example1Recourse x : EReal)) (example1Tilde x1) := by
  intro hprox
  have hg0_lim : (WithLp.toLp 2 ![0, 1, 0] : EuclideanSpace ℝ (Fin 3)) ∈
      VariationalAnalysis.innerLimitingSubdiff
        (fun x ↦ (example1Recourse x : EReal)) (example1Tilde x1) :=
    VariationalAnalysis.innerFrechetSubdiff_subset_innerLimitingSubdiff _ _
      (hasGradientAt_mem_innerFrechetSubdiff (hasGradientAt_example1Recourse_example1Tilde hx1))
  have hfor := hprox.for_mem hg0_lim
  rw [VariationalAnalysis.isProxRegularAtFor_iff] at hfor
  rcases hfor with ⟨_, _, ε₀, hε₀, r, hr, hquad⟩
  let t : ℝ := min (1 / 2) (min (min ε₀ 1 / 2) (1 / (2 * r + 4)))
  have ht_pos : 0 < t :=
    lt_min (by norm_num) (lt_min (div_pos (lt_min hε₀ zero_lt_one) (by norm_num)) (by positivity))
  have ht_le_half : t ≤ 1 / 2 := min_le_left _ _
  have ht_le_ε₀ : t ≤ min ε₀ 1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have ht_le_r : t ≤ 1 / (2 * r + 4) := (min_le_right _ _).trans (min_le_right _ _)
  set ε : ℝ := 2 * t ^ 3
  have hε_pos : 0 < ε := by positivity
  have hε_le_ε₀ : ε ≤ ε₀ := by
    have ht3_le : t ^ 3 ≤ t := by nlinarith [sq_nonneg t]
    have h2 : min ε₀ 1 ≤ ε₀ := min_le_left _ _; linarith
  have hx'_norm_sq :
      ‖(WithLp.toLp 2 ![x1, 1 / 2, ε] : EuclideanSpace ℝ (Fin 3)) - example1Tilde x1‖ ^ 2 =
        ε ^ 2 := by rw [example1Tilde_def, norm_toLp_sub_toLp_sq]; ring
  have hx'_ball :
      (WithLp.toLp 2 ![x1, 1 / 2, ε] : EuclideanSpace ℝ (Fin 3)) ∈
        Metric.closedBall (example1Tilde x1) ε₀ := Metric.mem_closedBall.2 <| by
    rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _), hx'_norm_sq, Real.sqrt_sq hε_pos.le]
    exact hε_le_ε₀
  have hval_le : (example1Recourse (example1Tilde x1) : EReal) ≤
      ((((example1Recourse (example1Tilde x1) : EReal).toReal + ε₀ : ℝ)) : EReal) := by
    rw [EReal.toReal_coe, EReal.coe_le_coe_iff]; linarith
  have hineq := hquad (example1Tilde x1) (Metric.mem_closedBall_self hε₀.le)
    (WithLp.toLp 2 ![x1, 1 / 2, ε]) hx'_ball hval_le
    (WithLp.toLp 2 ![0, 1, 0]) ⟨hg0_lim, Metric.mem_closedBall_self hε₀.le⟩
  rw [EReal.toReal_coe, EReal.coe_le_coe_iff, hx'_norm_sq, example1Recourse_example1Tilde hx1,
    example1Recourse_pos_cube_slice hx1 ⟨ht_pos, ht_le_half⟩] at hineq
  have hinner0 :
      ⟪(WithLp.toLp 2 ![0, 1, 0] : EuclideanSpace ℝ (Fin 3)),
        (WithLp.toLp 2 ![x1, 1 / 2, ε] : EuclideanSpace ℝ (Fin 3)) - example1Tilde x1⟫_ℝ = 0 := by
    rw [example1Tilde_def, inner_toLp_sub_toLp]; ring
  rw [hinner0] at hineq
  have hle_t : 3 * t ^ 4 ≤ (2 * r + 4) * t ^ 6 := by dsimp [ε] at hineq; linarith
  have hdiv : 3 ≤ (2 * r + 4) * t ^ 2 := by
    have hp4 : 0 < t ^ 4 := by positivity
    nlinarith [show (2 * r + 4) * t ^ 6 = ((2 * r + 4) * t ^ 2) * t ^ 4 by ring]
  have ht_bd : (2 * r + 4) * t ≤ 1 :=
    (le_div_iff₀' (by linarith : 0 < 2 * r + 4)).1 (by simpa [one_div] using ht_le_r)
  have ht2_bd : (2 * r + 4) * t ^ 2 ≤ 1 := by
    calc (2 * r + 4) * t ^ 2 ≤ (2 * r + 4) * (t * 1) :=
          mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
      _ ≤ 1 := by simpa using ht_bd
  linarith

/-- Unbounded second-order Taylor ratio of `example1Recourse` at `example1Tilde x1` within
`example1FirstStageSet` for every `x1 ∈ [-5, 5]`. -/
theorem exists_quadratic_taylor_ratio_gt_example1Recourse {x1 : ℝ}
    (hx1 : x1 ∈ Set.Icc (-5) 5) (M : ℝ) :
    ∃ x ∈ example1FirstStageSet, x ≠ example1Tilde x1 ∧
      |example1Recourse x - example1Recourse (example1Tilde x1) -
        ⟪WithLp.toLp 2 ![0, 1, 0], x - example1Tilde x1⟫_ℝ| >
          M * ‖x - example1Tilde x1‖ ^ 2 := by
  let t : ℝ := min (1 / 2) (1 / (2 * (|M| + 1)))
  have ht_pos : 0 < t := lt_min (by norm_num) (by positivity)
  have ht_le_half : t ≤ 1 / 2 := min_le_left _ _
  have ht_le_M : t ≤ 1 / (2 * (|M| + 1)) := min_le_right _ _
  set ε : ℝ := 2 * t ^ 3
  have hε_pos : 0 < ε := by positivity
  have hε_le_qtr : ε ≤ 1 / 4 := by
    have : t ^ 3 ≤ (1 / 2 : ℝ) ^ 3 := pow_le_pow_left₀ ht_pos.le ht_le_half 3; linarith
  refine ⟨WithLp.toLp 2 ![x1, 1 / 2, ε],
    mem_example1FirstStageSet_toLp.2
      ⟨hx1.1, hx1.2, by norm_num, by norm_num, by linarith, by linarith⟩, ?_, ?_⟩
  · intro heq
    have h2 : (WithLp.toLp 2 ![x1, 1 / 2, ε] : EuclideanSpace ℝ (Fin 3)) 2 =
        example1Tilde x1 2 := congrArg (fun v ↦ v 2) heq
    change ε = 0 at h2; linarith
  · have hnorm_sq :
        ‖(WithLp.toLp 2 ![x1, 1 / 2, ε] : EuclideanSpace ℝ (Fin 3)) - example1Tilde x1‖ ^ 2 =
          4 * t ^ 6 := by rw [example1Tilde_def, norm_toLp_sub_toLp_sq]; dsimp [ε]; ring
    have hinner0 :
        ⟪(WithLp.toLp 2 ![0, 1, 0] : EuclideanSpace ℝ (Fin 3)),
          (WithLp.toLp 2 ![x1, 1 / 2, ε] : EuclideanSpace ℝ (Fin 3)) - example1Tilde x1⟫_ℝ = 0 := by
      rw [example1Tilde_def, inner_toLp_sub_toLp]; ring
    rw [example1Recourse_pos_cube_slice hx1 ⟨ht_pos, ht_le_half⟩,
      example1Recourse_example1Tilde hx1, hinner0, hnorm_sq]
    have hval : 1 / 4 + 4 * t ^ 6 - 3 * t ^ 4 - 1 / 4 - 0 = -(3 * t ^ 4 - 4 * t ^ 6) := by ring
    have h4t2 : 4 * t ^ 2 ≤ 1 := by nlinarith
    have hlow : 2 * t ^ 4 ≤ 3 * t ^ 4 - 4 * t ^ 6 := by
      have hp4 : 0 < t ^ 4 := by positivity
      nlinarith [show 4 * t ^ 6 = (4 * t ^ 2) * t ^ 4 by ring]
    have hnn : 0 ≤ 3 * t ^ 4 - 4 * t ^ 6 := le_trans (by positivity) hlow
    rw [hval, abs_neg, abs_of_nonneg hnn]
    have ht_bd : (2 * (|M| + 1)) * t ≤ 1 :=
      (le_div_iff₀' (by positivity : 0 < 2 * (|M| + 1))).1 (by simpa [one_div] using ht_le_M)
    have hM_lt : 4 * M * t ^ 6 < 2 * t ^ 4 := by
      have hM_le : M ≤ |M| := le_abs_self M
      have h2Mt2 : 2 * M * t ^ 2 < 1 := by
        calc 2 * M * t ^ 2 ≤ 2 * |M| * t ^ 2 :=
              mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg t)
          _ < (2 * (|M| + 1)) * t ^ 2 :=
              mul_lt_mul_of_pos_right (by linarith) (sq_pos_of_pos ht_pos)
          _ ≤ (2 * (|M| + 1)) * (t * 1) :=
              mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
          _ ≤ 1 := by simpa using ht_bd
      have hp4 : 0 < 2 * t ^ 4 := by positivity
      nlinarith [show 4 * M * t ^ 6 = (2 * M * t ^ 2) * (2 * t ^ 4) by ring]
    linarith

/-! ### Nondifferentiable Recourse with Multiple Second-Stage Minimizers -/

/-- Second-stage feasible set `{y ∈ ℝ³ | y₁ ≤ y₂², -5 ≤ y₀ ≤ 5, -5 ≤ y₁ ≤ 5, -5 ≤ y₂ ≤ 5}` for
the second synthetic two-stage problem. -/
def example2SecondStageSet : Set (EuclideanSpace ℝ (Fin 3)) :=
  {y | y 1 ≤ (y 2) ^ 2 ∧ -5 ≤ y 0 ∧ y 0 ≤ 5 ∧ -5 ≤ y 1 ∧ y 1 ≤ 5 ∧ -5 ≤ y 2 ∧ y 2 ≤ 5}
/-- Definitional unfolding of `example2SecondStageSet`. -/
theorem example2SecondStageSet_def :
    example2SecondStageSet =
      {y : EuclideanSpace ℝ (Fin 3) |
        y 1 ≤ (y 2) ^ 2 ∧ -5 ≤ y 0 ∧ y 0 ≤ 5 ∧ -5 ≤ y 1 ∧ y 1 ≤ 5 ∧ -5 ≤ y 2 ∧ y 2 ≤ 5} := by
  rfl
/-- Coordinate membership characterization of `example2SecondStageSet`. -/
@[grind =] theorem mem_example2SecondStageSet_iff {y : EuclideanSpace ℝ (Fin 3)} :
    y ∈ example2SecondStageSet ↔
      y 1 ≤ (y 2) ^ 2 ∧ -5 ≤ y 0 ∧ y 0 ≤ 5 ∧ -5 ≤ y 1 ∧ y 1 ≤ 5 ∧ -5 ≤ y 2 ∧ y 2 ≤ 5 := by
  rfl

private lemma mem_example2SecondStageSet_toLp {a b c : ℝ} :
    (WithLp.toLp 2 ![a, b, c] : EuclideanSpace ℝ (Fin 3)) ∈ example2SecondStageSet ↔
      b ≤ c ^ 2 ∧ -5 ≤ a ∧ a ≤ 5 ∧ -5 ≤ b ∧ b ≤ 5 ∧ -5 ≤ c ∧ c ≤ 5 := Iff.rfl

/-- Second-stage squared-distance recourse function `sqDistToSet example2SecondStageSet`. -/
noncomputable def example2Recourse : EuclideanSpace ℝ (Fin 3) → ℝ :=
  sqDistToSet example2SecondStageSet
/-- Definitional unfolding of `example2Recourse`. -/
theorem example2Recourse_def : example2Recourse = sqDistToSet example2SecondStageSet := by rfl
/-- Pointwise evaluation of `example2Recourse`. -/
theorem example2Recourse_apply (x : EuclideanSpace ℝ (Fin 3)) :
    example2Recourse x = sqDistToSet example2SecondStageSet x := by rfl

/-- First-stage feasible box `[-5, 5] × [0, 50] × [-5, 5]` in `EuclideanSpace ℝ (Fin 3)`. -/
def example2FirstStageSet : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | -5 ≤ x 0 ∧ x 0 ≤ 5 ∧ 0 ≤ x 1 ∧ x 1 ≤ 50 ∧ -5 ≤ x 2 ∧ x 2 ≤ 5}
/-- Definitional unfolding of `example2FirstStageSet`. -/
theorem example2FirstStageSet_def :
    example2FirstStageSet =
      {x : EuclideanSpace ℝ (Fin 3) |
        -5 ≤ x 0 ∧ x 0 ≤ 5 ∧ 0 ≤ x 1 ∧ x 1 ≤ 50 ∧ -5 ≤ x 2 ∧ x 2 ≤ 5} := by rfl
/-- Coordinate membership characterization of `example2FirstStageSet`. -/
@[grind =] theorem mem_example2FirstStageSet_iff {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ example2FirstStageSet ↔
      -5 ≤ x 0 ∧ x 0 ≤ 5 ∧ 0 ≤ x 1 ∧ x 1 ≤ 50 ∧ -5 ≤ x 2 ∧ x 2 ≤ 5 := by rfl

/-- First-stage objective `f(x₀) + 10⁵ ((x₁ - 1/2)² + x₂²) + example2Recourse(x)`. -/
noncomputable def example2Obj (f : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  f (x 0) + (10 ^ 5 : ℝ) * ((x 1 - 1 / 2) ^ 2 + (x 2) ^ 2) + example2Recourse x
/-- Definitional unfolding of `example2Obj`. -/
theorem example2Obj_def (f : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    example2Obj f x =
      f (x 0) + (10 ^ 5 : ℝ) * ((x 1 - 1 / 2) ^ 2 + (x 2) ^ 2) + example2Recourse x := by rfl
/-- Pointwise evaluation of `example2Obj`. -/
@[simp, grind =] theorem example2Obj_apply (f : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    example2Obj f x =
      f (x 0) + (10 ^ 5 : ℝ) * ((x 1 - 1 / 2) ^ 2 + (x 2) ^ 2) + example2Recourse x := by rfl

/-- The origin belongs to `example2SecondStageSet`. -/
theorem zero_mem_example2SecondStageSet : (0 : EuclideanSpace ℝ (Fin 3)) ∈ example2SecondStageSet :=
  by simp [mem_example2SecondStageSet_iff]
/-- `example2SecondStageSet` is nonempty. -/
theorem nonempty_example2SecondStageSet : example2SecondStageSet.Nonempty :=
  ⟨0, zero_mem_example2SecondStageSet⟩
/-- `example2SecondStageSet` is compact in `EuclideanSpace ℝ (Fin 3)`. -/
theorem isCompact_example2SecondStageSet : IsCompact example2SecondStageSet :=
  isCompact_parabolaBox (-5) 5 (-5) 5 (-5) 5 9 (by norm_num) fun _ _ _ _ _ _ _ ↦ by nlinarith

/-- `example2Recourse` is globally `2`-weakly concave (`upper-C^2`). -/
theorem isWeaklyConcave_example2Recourse :
    NonsmoothOptimization.IsWeaklyConcave 2 example2Recourse :=
  isWeaklyConcave_sqDistToSet nonempty_example2SecondStageSet

/-- `example2Recourse` is Lipschitz on `example2FirstStageSet` (with Lipschitz constant `102`). -/
theorem lipschitzOnWith_example2Recourse_example2FirstStageSet :
    LipschitzOnWith 102 example2Recourse example2FirstStageSet := by
  have hsub : example2FirstStageSet ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) (51 : ℝ≥0) :=
    fun x hx ↦ by
      rw [mem_example2FirstStageSet_iff] at hx
      rw [Metric.mem_closedBall, dist_zero_right, ← Real.sqrt_sq (norm_nonneg x), norm_sq_eq_three]
      exact Real.sqrt_le_iff.2 ⟨by positivity, by push_cast; nlinarith⟩
  rw [example2Recourse_def, show (102 : ℝ≥0) = 2 * (51 : ℝ≥0) by norm_num]
  exact lipschitzOnWith_sqDistToSet_of_subset_closedBall zero_mem_example2SecondStageSet hsub

private lemma example2_symmetric_minimizer_mem {x1 x2 : ℝ}
    (hx1 : x1 ∈ Set.Icc (-5) 5) (hx2 : x2 ∈ Set.Ioo (1 / 2) (11 / 2)) :
    let s := Real.sqrt (x2 - 1 / 2)
    (WithLp.toLp 2 ![x1, x2 - 1 / 2, s] : EuclideanSpace ℝ (Fin 3)) ∈ example2SecondStageSet ∧
      (WithLp.toLp 2 ![x1, x2 - 1 / 2, -s] : EuclideanSpace ℝ (Fin 3)) ∈ example2SecondStageSet ∧
      (WithLp.toLp 2 ![x1, x2 - 1 / 2, s] : EuclideanSpace ℝ (Fin 3)) ≠
        WithLp.toLp 2 ![x1, x2 - 1 / 2, -s] := by
  intro s
  have ha_pos : 0 < x2 - 1 / 2 := by linarith [hx2.1]
  have ha_lt : x2 - 1 / 2 < 5 := by linarith [hx2.2]
  have hs_pos : 0 < s := Real.sqrt_pos.2 ha_pos
  have hs_sq : s ^ 2 = x2 - 1 / 2 := Real.sq_sqrt ha_pos.le
  have hs_le : s ≤ 5 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
  refine ⟨mem_example2SecondStageSet_toLp.2
      ⟨hs_sq.symm.le, hx1.1, hx1.2, by linarith, by linarith, by linarith, hs_le⟩,
    mem_example2SecondStageSet_toLp.2
      ⟨by nlinarith, hx1.1, hx1.2, by linarith, by linarith, by linarith, by linarith⟩, ?_⟩
  intro heq
  have h2 : (WithLp.toLp 2 ![x1, x2 - 1 / 2, s] : EuclideanSpace ℝ (Fin 3)) 2 =
      (WithLp.toLp 2 ![x1, x2 - 1 / 2, -s] : EuclideanSpace ℝ (Fin 3)) 2 :=
    congrArg (fun v ↦ v 2) heq
  change s = -s at h2; linarith

/-- For all `x1 ∈ [-5, 5]` and `x2 ∈ (1 / 2, 11 / 2)`,
`example2Recourse (WithLp.toLp 2 ![x1, x2, 0]) = x2 - 1 / 4`. -/
theorem example2Recourse_zero_slice {x1 x2 : ℝ}
    (hx1 : x1 ∈ Set.Icc (-5) 5) (hx2 : x2 ∈ Set.Ioo (1 / 2) (11 / 2)) :
    example2Recourse (WithLp.toLp 2 ![x1, x2, 0]) = x2 - 1 / 4 := by
  obtain ⟨hyPos, _, _⟩ := example2_symmetric_minimizer_mem hx1 hx2
  have ha_pos : 0 < x2 - 1 / 2 := by linarith [hx2.1]
  have hs_sq : Real.sqrt (x2 - 1 / 2) ^ 2 = x2 - 1 / 2 := Real.sq_sqrt ha_pos.le
  rw [example2Recourse_apply]
  refine le_antisymm ((sqDistToSet_le_of_mem _ hyPos).trans_eq
      (by rw [norm_toLp_sub_toLp_sq]; nlinarith)) ?_
  refine le_sqDistToSet_of_forall_le nonempty_example2SecondStageSet fun y hy ↦ ?_
  rw [mem_example2SecondStageSet_iff] at hy; rw [norm_toLp_sub_sq]
  have hident : (x1 - y 0) ^ 2 + (x2 - y 1) ^ 2 + (0 - y 2) ^ 2 - (x2 - 1 / 4) =
      (x1 - y 0) ^ 2 + (y 1 - (x2 - 1 / 2)) ^ 2 + ((y 2) ^ 2 - y 1) := by ring
  nlinarith [sq_nonneg (x1 - y 0), sq_nonneg (y 1 - (x2 - 1 / 2)), hy.1]

/-- For all `x1 ∈ [-5, 5]` and `x2 ∈ (1 / 2, 11 / 2)`, both distinct points
`WithLp.toLp 2 ![x1, x2 - 1 / 2, √(x2 - 1 / 2)]` and
`WithLp.toLp 2 ![x1, x2 - 1 / 2, -√(x2 - 1 / 2)]` lie in `example2SecondStageSet` and attain
`example2Recourse (WithLp.toLp 2 ![x1, x2, 0]) = x2 - 1 / 4`. -/
theorem two_minimizers_example2Recourse_zero_slice {x1 x2 : ℝ}
    (hx1 : x1 ∈ Set.Icc (-5) 5) (hx2 : x2 ∈ Set.Ioo (1 / 2) (11 / 2)) :
    let x := WithLp.toLp 2 ![x1, x2, 0]
    let yPos := WithLp.toLp 2 ![x1, x2 - 1 / 2, Real.sqrt (x2 - 1 / 2)]
    let yNeg := WithLp.toLp 2 ![x1, x2 - 1 / 2, -Real.sqrt (x2 - 1 / 2)]
    yPos ≠ yNeg ∧ yPos ∈ example2SecondStageSet ∧ yNeg ∈ example2SecondStageSet ∧
      example2Recourse x = x2 - 1 / 4 ∧
      ‖x - yPos‖ ^ 2 = example2Recourse x ∧ ‖x - yNeg‖ ^ 2 = example2Recourse x ∧
      IsLeast ((fun z ↦ ‖x - z‖ ^ 2) '' example2SecondStageSet) (example2Recourse x) := by
  intro x yPos yNeg
  obtain ⟨hyPos, hyNeg, hne⟩ := example2_symmetric_minimizer_mem hx1 hx2
  have hval := example2Recourse_zero_slice hx1 hx2
  have ha_pos : 0 < x2 - 1 / 2 := by linarith [hx2.1]
  have hs_sq : Real.sqrt (x2 - 1 / 2) ^ 2 = x2 - 1 / 2 := Real.sq_sqrt ha_pos.le
  have hdPos : ‖x - yPos‖ ^ 2 = x2 - 1 / 4 := by
    dsimp only [x, yPos]; rw [norm_toLp_sub_toLp_sq]; nlinarith
  have hdNeg : ‖x - yNeg‖ ^ 2 = x2 - 1 / 4 := by
    dsimp only [x, yNeg]; rw [norm_toLp_sub_toLp_sq]; nlinarith
  exact ⟨hne, hyPos, hyNeg, hval, hdPos.trans hval.symm, hdNeg.trans hval.symm,
    ⟨⟨yPos, hyPos, hdPos.trans hval.symm⟩, fun _ ⟨z, hz, h⟩ ↦ h ▸ sqDistToSet_le_of_mem x hz⟩⟩

private lemma example2Recourse_slice_upper_bound {x1 x2 : ℝ}
    (hx1 : x1 ∈ Set.Icc (-5) 5) (hx2 : x2 ∈ Set.Ioo (1 / 2) (11 / 2)) (t : ℝ) :
    let x : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![x1, x2, 0]
    let e2 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 1]
    let s := Real.sqrt (x2 - 1 / 2)
    example2Recourse (x + t • e2) ≤ example2Recourse x - 2 * s * t + t ^ 2 ∧
      example2Recourse (x - t • e2) ≤ example2Recourse x - 2 * s * t + t ^ 2 := by
  intro x e2 s
  obtain ⟨hyPos, hyNeg, _⟩ := example2_symmetric_minimizer_mem hx1 hx2
  have ha_pos : 0 < x2 - 1 / 2 := by linarith [hx2.1]
  have hs_sq : s ^ 2 = x2 - 1 / 2 := Real.sq_sqrt ha_pos.le
  have hval : example2Recourse x = x2 - 1 / 4 := example2Recourse_zero_slice hx1 hx2
  refine ⟨?_, ?_⟩
  · have hle : example2Recourse (x + t • e2) ≤
        ‖(x + t • e2) - WithLp.toLp 2 ![x1, x2 - 1 / 2, s]‖ ^ 2 := sqDistToSet_le_of_mem _ hyPos
    dsimp only [x, e2] at hle ⊢
    rw [toLp_add_smul_e2, norm_toLp_sub_toLp_sq] at hle
    rw [show example2Recourse (WithLp.toLp 2 ![x1, x2, 0]) = x2 - 1 / 4 from hval,
      toLp_add_smul_e2]; nlinarith
  · have hle : example2Recourse (x - t • e2) ≤
        ‖(x - t • e2) - WithLp.toLp 2 ![x1, x2 - 1 / 2, -s]‖ ^ 2 := sqDistToSet_le_of_mem _ hyNeg
    dsimp only [x, e2] at hle ⊢
    rw [toLp_sub_smul_e2, norm_toLp_sub_toLp_sq] at hle
    rw [show example2Recourse (WithLp.toLp 2 ![x1, x2, 0]) = x2 - 1 / 4 from hval,
      toLp_sub_smul_e2]; nlinarith

/-- For all `x1 ∈ [-5, 5]` and `x2 ∈ (1 / 2, 11 / 2)`, the Fréchet subdifferential of
`example2Recourse` at `WithLp.toLp 2 ![x1, x2, 0]` is empty. -/
theorem innerFrechetSubdiff_example2Recourse_zero_slice_eq_empty {x1 x2 : ℝ}
    (hx1 : x1 ∈ Set.Icc (-5) 5) (hx2 : x2 ∈ Set.Ioo (1 / 2) (11 / 2)) :
    VariationalAnalysis.innerFrechetSubdiff
      (fun z ↦ (example2Recourse z : EReal)) (WithLp.toLp 2 ![x1, x2, 0]) = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun v hv ↦ ?_
  rw [VariationalAnalysis.mem_innerFrechetSubdiff_iff_exists_pos] at hv
  set s : ℝ := Real.sqrt (x2 - 1 / 2)
  have hs_pos : 0 < s := Real.sqrt_pos.2 (by linarith [hx2.1])
  obtain ⟨δ, hδ, hball⟩ := hv.2.2 (s / 2) (half_pos hs_pos)
  let t : ℝ := min (δ / 2) (s / 2)
  have ht_pos : 0 < t := lt_min (half_pos hδ) (half_pos hs_pos)
  have ht_lt_δ : t < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  have ht_le_s2 : t ≤ s / 2 := min_le_right _ _
  let x : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![x1, x2, 0]
  let e2 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 1]
  have he2_norm : ‖e2‖ = 1 := by rw [← Real.sqrt_sq (norm_nonneg e2), norm_toLp_sq]; norm_num
  have hnorm_pos : ‖(x + t • e2) - x‖ = t := by
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_pos.le, he2_norm, mul_one]
  have hnorm_neg : ‖(x - t • e2) - x‖ = t := by
    rw [sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg ht_pos.le, he2_norm, mul_one]
  have hb_pos := hball (x + t • e2) (hnorm_pos.symm ▸ ht_lt_δ)
  have hb_neg := hball (x - t • e2) (hnorm_neg.symm ▸ ht_lt_δ)
  rw [EReal.toReal_coe, EReal.coe_le_coe_iff, hnorm_pos, add_sub_cancel_left,
    real_inner_smul_right] at hb_pos
  rw [EReal.toReal_coe, EReal.coe_le_coe_iff, hnorm_neg, sub_sub_cancel_left, inner_neg_right,
    real_inner_smul_right] at hb_neg
  obtain ⟨hup_pos, hup_neg⟩ := example2Recourse_slice_upper_bound hx1 hx2 t
  nlinarith

/-- For all `x1 ∈ [-5, 5]` and `x2 ∈ (1 / 2, 11 / 2)`, `example2Recourse` is not Fréchet
differentiable at `WithLp.toLp 2 ![x1, x2, 0]`. -/
theorem not_differentiableAt_example2Recourse_zero_slice {x1 x2 : ℝ}
    (hx1 : x1 ∈ Set.Icc (-5) 5) (hx2 : x2 ∈ Set.Ioo (1 / 2) (11 / 2)) :
    ¬ DifferentiableAt ℝ example2Recourse (WithLp.toLp 2 ![x1, x2, 0]) := by
  intro hdiff
  have hmem := hasGradientAt_mem_innerFrechetSubdiff hdiff.hasGradientAt
  rw [innerFrechetSubdiff_example2Recourse_zero_slice_eq_empty hx1 hx2] at hmem
  exact hmem

/-- For all `x1 ∈ [-5, 5]` and `x2 ∈ (1 / 2, 11 / 2)`, `example2Recourse` is not `ρ`-weakly convex
on any neighborhood `U ∈ 𝓝 (WithLp.toLp 2 ![x1, x2, 0])` for any modulus `ρ : ℝ`. -/
theorem not_isWeaklyConvexOn_example2Recourse_zero_slice {x1 x2 : ℝ}
    (hx1 : x1 ∈ Set.Icc (-5) 5) (hx2 : x2 ∈ Set.Ioo (1 / 2) (11 / 2))
    (U : Set (EuclideanSpace ℝ (Fin 3)))
    (hU : U ∈ 𝓝 (WithLp.toLp 2 ![x1, x2, 0])) (ρ : ℝ) :
    ¬ NonsmoothOptimization.IsWeaklyConvexOn ρ U example2Recourse := by
  intro hwc; rw [NonsmoothOptimization.isWeaklyConvexOn_iff] at hwc
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hU
  set s : ℝ := Real.sqrt (x2 - 1 / 2)
  have hs_pos : 0 < s := Real.sqrt_pos.2 (by linarith [hx2.1])
  let t : ℝ := min (δ / 2) (s / (|ρ| + 2))
  have ht_pos : 0 < t := lt_min (half_pos hδ) (div_pos hs_pos (by positivity))
  have ht_lt_δ : t < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  have ht_le_ρ : t ≤ s / (|ρ| + 2) := min_le_right _ _
  let x : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![x1, x2, 0]
  let e2 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 1]
  have he2_norm : ‖e2‖ = 1 := by rw [← Real.sqrt_sq (norm_nonneg e2), norm_toLp_sq]; norm_num
  have hp_pos : x + t • e2 ∈ U := hball <| Metric.mem_ball.2 <| by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_pos.le, he2_norm,
      mul_one]; exact ht_lt_δ
  have hp_neg : x - t • e2 ∈ U := hball <| Metric.mem_ball.2 <| by
    rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg ht_pos.le,
      he2_norm, mul_one]; exact ht_lt_δ
  have hmid : (1 / 2 : ℝ) • (x + t • e2) + (1 / 2 : ℝ) • (x - t • e2) = x := by
    dsimp only [x, e2]; rw [toLp_add_smul_e2, toLp_sub_smul_e2, midpoint_toLp_pm]
  have hcvx := hwc.2 hp_pos hp_neg (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  rw [hmid] at hcvx; simp only [smul_eq_mul] at hcvx
  have hnorm_pos_sq : ‖x + t • e2‖ ^ 2 = x1 ^ 2 + x2 ^ 2 + t ^ 2 := by
    dsimp only [x, e2]; rw [toLp_add_smul_e2, norm_toLp_sq]
  have hnorm_neg_sq : ‖x - t • e2‖ ^ 2 = x1 ^ 2 + x2 ^ 2 + t ^ 2 := by
    dsimp only [x, e2]; rw [toLp_sub_smul_e2, norm_toLp_sq]; ring
  have hnorm_x_sq : ‖x‖ ^ 2 = x1 ^ 2 + x2 ^ 2 := by dsimp only [x]; rw [norm_toLp_sq]; ring
  obtain ⟨hup_pos, hup_neg⟩ := example2Recourse_slice_upper_bound hx1 hx2 t
  rw [hnorm_pos_sq, hnorm_neg_sq, hnorm_x_sq] at hcvx
  have hle_t : 2 * s * t ≤ (1 + ρ / 2) * t ^ 2 := by linarith
  have hdiv : 2 * s ≤ (1 + ρ / 2) * t := by nlinarith
  have hρ_bd : (|ρ| + 2) * t ≤ s := (le_div_iff₀' (by positivity : 0 < |ρ| + 2)).1 ht_le_ρ
  have hcmp : (1 + ρ / 2) * t ≤ (|ρ| + 2) * t :=
    mul_le_mul_of_nonneg_right (by linarith [le_abs_self ρ, abs_nonneg ρ]) ht_pos.le
  linarith

/-- For all `x1 ∈ [-5, 5]` and `x2 ∈ (1 / 2, 11 / 2)`, `x ↦ (example2Recourse x : EReal)` is not
prox-regular at `WithLp.toLp 2 ![x1, x2, 0]`. -/
theorem not_isProxRegularAt_example2Recourse_zero_slice {x1 x2 : ℝ}
    (hx1 : x1 ∈ Set.Icc (-5) 5) (hx2 : x2 ∈ Set.Ioo (1 / 2) (11 / 2)) :
    ¬ VariationalAnalysis.IsProxRegularAt
      (fun z ↦ (example2Recourse z : EReal)) (WithLp.toLp 2 ![x1, x2, 0]) := by
  intro hprox
  let x : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![x1, x2, 0]
  have hlip : VariationalAnalysis.IsLocallyLipschitzAt example2Recourse x :=
    isLocallyLipschitzAt_sqDistToSet nonempty_example2SecondStageSet x
  obtain ⟨g, hg⟩ := hlip.nonempty_clarkeGradSubdiff
  rw [← hprox.innerLimitingSubdiff_eq_clarkeGradSubdiff hlip,
    hprox.innerLimitingSubdiff_eq_innerFrechetSubdiff,
    innerFrechetSubdiff_example2Recourse_zero_slice_eq_empty hx1 hx2] at hg
  exact hg

/-! ### Canonical Problem Formulations, Box Shifts, and Standing Assumptions -/

section ProblemFormulationConnections

/-- First synthetic two-stage optimization problem with non-negative second-stage third coordinate,
expressed as a `GeneralUpperC2Problem 3 0 6`. -/
noncomputable def example1Problem (f : ℝ → ℝ) : GeneralUpperC2Problem 3 0 6 where
  f x := f (x 0) + (10 ^ 5 : ℝ) * ((x 1 - 1 / 2) ^ 2 + (x 2) ^ 2)
  r := example1Recourse
  c _ := 0
  d x := ![x 0 + 5, 5 - x 0, x 1, 50 - x 1, x 2 + 1, 10 - x 2]

/-- Total objective of `example1Problem f` coincides with `example1Obj f`. -/
@[grind =] theorem example1Problem_totalObj (f : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    (example1Problem f).totalObj x = example1Obj f x := by
  rw [GeneralUpperC2Problem.totalObj_apply]; rfl
/-- Feasibility of `example1Problem f` coincides with membership in `example1FirstStageSet`. -/
@[grind =]
theorem example1Problem_isFeasible_iff (f : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    (example1Problem f).IsFeasible x ↔ x ∈ example1FirstStageSet := by
  rw [GeneralUpperC2Problem.isFeasible_iff, mem_example1FirstStageSet_iff]
  refine ⟨fun ⟨_, hd⟩ ↦ ?_, fun ⟨_, _, _, _, _, _⟩ ↦
      ⟨funext fun j ↦ j.elim0, fun k ↦ by fin_cases k <;> simp [example1Problem] <;> linarith⟩⟩
  have h0 : 0 ≤ x 0 + 5 := hd 0; have h1 : 0 ≤ 5 - x 0 := hd 1; have h2 : 0 ≤ x 1 := hd 2
  have h3 : 0 ≤ 50 - x 1 := hd 3; have h4 : 0 ≤ x 2 + 1 := hd 4; have h5 : 0 ≤ 10 - x 2 := hd 5
  exact ⟨by linarith, by linarith, h2, by linarith, by linarith, by linarith⟩
/-- Feasible set of `example1Problem f` equals `example1FirstStageSet`. -/
@[simp] theorem example1Problem_feasibleSet (f : ℝ → ℝ) :
    (example1Problem f).feasibleSet = example1FirstStageSet := by
  ext x; rw [GeneralUpperC2Problem.mem_feasibleSet_iff]; exact example1Problem_isFeasible_iff f x

/-- Second synthetic two-stage optimization problem with symmetric second-stage box bounds,
expressed as a `GeneralUpperC2Problem 3 0 6`. -/
noncomputable def example2Problem (f : ℝ → ℝ) : GeneralUpperC2Problem 3 0 6 where
  f x := f (x 0) + (10 ^ 5 : ℝ) * ((x 1 - 1 / 2) ^ 2 + (x 2) ^ 2)
  r := example2Recourse
  c _ := 0
  d x := ![x 0 + 5, 5 - x 0, x 1, 50 - x 1, x 2 + 5, 5 - x 2]
/-- Total objective of `example2Problem f` coincides with `example2Obj f`. -/
@[grind =] theorem example2Problem_totalObj (f : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    (example2Problem f).totalObj x = example2Obj f x := by
  rw [GeneralUpperC2Problem.totalObj_apply]; rfl
/-- Feasibility of `example2Problem f` coincides with membership in `example2FirstStageSet`. -/
@[grind =]
theorem example2Problem_isFeasible_iff (f : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    (example2Problem f).IsFeasible x ↔ x ∈ example2FirstStageSet := by
  rw [GeneralUpperC2Problem.isFeasible_iff, mem_example2FirstStageSet_iff]
  refine ⟨fun ⟨_, hd⟩ ↦ ?_, fun ⟨_, _, _, _, _, _⟩ ↦
      ⟨funext fun j ↦ j.elim0, fun k ↦ by fin_cases k <;> simp [example2Problem] <;> linarith⟩⟩
  have h0 : 0 ≤ x 0 + 5 := hd 0; have h1 : 0 ≤ 5 - x 0 := hd 1; have h2 : 0 ≤ x 1 := hd 2
  have h3 : 0 ≤ 50 - x 1 := hd 3; have h4 : 0 ≤ x 2 + 5 := hd 4; have h5 : 0 ≤ 5 - x 2 := hd 5
  exact ⟨by linarith, by linarith, h2, by linarith, by linarith, by linarith⟩
/-- Feasible set of `example2Problem f` equals `example2FirstStageSet`. -/
@[simp] theorem example2Problem_feasibleSet (f : ℝ → ℝ) :
    (example2Problem f).feasibleSet = example2FirstStageSet := by
  ext x; rw [GeneralUpperC2Problem.mem_feasibleSet_iff]; exact example2Problem_isFeasible_iff f x

/-- Translation vector `(-5, 0, -1)` mapping `zeroBox example1BoxUpper` onto
`example1FirstStageSet`. -/
noncomputable def example1Shift : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![-5, 0, -1]
theorem example1Shift_def : example1Shift = WithLp.toLp 2 ![-5, 0, -1] := by rfl
/-- Coordinate upper bound `(10, 50, 11)` of the shifted box reformulation of `example1Problem`. -/
noncomputable def example1BoxUpper : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![10, 50, 11]
theorem example1BoxUpper_def : example1BoxUpper = WithLp.toLp 2 ![10, 50, 11] := by rfl
/-- Shifted `BoxEqProblem 3 0` formulation of `example1Problem` over `zeroBox example1BoxUpper`. -/
noncomputable def example1BoxProblem (f : ℝ → ℝ) : BoxEqProblem 3 0 where
  r y := example1Obj f (example1Shift + y)
  c _ j := j.elim0
  xUpper := example1BoxUpper
theorem example1BoxProblem_r (f : ℝ → ℝ) :
    (example1BoxProblem f).r = fun y ↦ example1Obj f (example1Shift + y) := by rfl

/-- Box-shift equivalence for `example1BoxProblem`: `y ∈ zeroBox example1BoxUpper` iff
`example1Shift + y ∈ example1FirstStageSet`. -/
theorem mem_zeroBox_example1BoxUpper_iff {y : EuclideanSpace ℝ (Fin 3)} :
    y ∈ zeroBox example1BoxUpper ↔ example1Shift + y ∈ example1FirstStageSet := by
  rw [mem_zeroBox_iff, mem_example1FirstStageSet_iff]
  refine ⟨fun h ↦ ?_, fun h i ↦ ?_⟩
  · have h0 := h 0; have h1 := h 1; have h2 := h 2
    change 0 ≤ y 0 ∧ y 0 ≤ 10 at h0; change 0 ≤ y 1 ∧ y 1 ≤ 50 at h1
    change 0 ≤ y 2 ∧ y 2 ≤ 11 at h2
    change -5 ≤ -5 + y 0 ∧ -5 + y 0 ≤ 5 ∧ 0 ≤ 0 + y 1 ∧ 0 + y 1 ≤ 50 ∧
      -1 ≤ -1 + y 2 ∧ -1 + y 2 ≤ 10
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · change -5 ≤ -5 + y 0 ∧ -5 + y 0 ≤ 5 ∧ 0 ≤ 0 + y 1 ∧ 0 + y 1 ≤ 50 ∧
      -1 ≤ -1 + y 2 ∧ -1 + y 2 ≤ 10 at h
    fin_cases i
    · change 0 ≤ y 0 ∧ y 0 ≤ 10; exact ⟨by linarith, by linarith⟩
    · change 0 ≤ y 1 ∧ y 1 ≤ 50; exact ⟨by linarith, by linarith⟩
    · change 0 ≤ y 2 ∧ y 2 ≤ 11; exact ⟨by linarith, by linarith⟩

/-- Translation vector `(-5, 0, -5)` mapping `zeroBox example2BoxUpper` onto
`example2FirstStageSet`. -/
noncomputable def example2Shift : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![-5, 0, -5]
theorem example2Shift_def : example2Shift = WithLp.toLp 2 ![-5, 0, -5] := by rfl
/-- Coordinate upper bound `(10, 50, 10)` of the shifted box reformulation of `example2Problem`. -/
noncomputable def example2BoxUpper : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![10, 50, 10]
theorem example2BoxUpper_def : example2BoxUpper = WithLp.toLp 2 ![10, 50, 10] := by rfl
/-- Shifted `BoxEqProblem 3 0` formulation of `example2Problem` over `zeroBox example2BoxUpper`. -/
noncomputable def example2BoxProblem (f : ℝ → ℝ) : BoxEqProblem 3 0 where
  r y := example2Obj f (example2Shift + y)
  c _ j := j.elim0
  xUpper := example2BoxUpper
theorem example2BoxProblem_r (f : ℝ → ℝ) :
    (example2BoxProblem f).r = fun y ↦ example2Obj f (example2Shift + y) := by rfl

/-- Box-shift equivalence for `example2BoxProblem`: `y ∈ zeroBox example2BoxUpper` iff
`example2Shift + y ∈ example2FirstStageSet`. -/
theorem mem_zeroBox_example2BoxUpper_iff {y : EuclideanSpace ℝ (Fin 3)} :
    y ∈ zeroBox example2BoxUpper ↔ example2Shift + y ∈ example2FirstStageSet := by
  rw [mem_zeroBox_iff, mem_example2FirstStageSet_iff]
  refine ⟨fun h ↦ ?_, fun h i ↦ ?_⟩
  · have h0 := h 0; have h1 := h 1; have h2 := h 2
    change 0 ≤ y 0 ∧ y 0 ≤ 10 at h0; change 0 ≤ y 1 ∧ y 1 ≤ 50 at h1
    change 0 ≤ y 2 ∧ y 2 ≤ 10 at h2
    change -5 ≤ -5 + y 0 ∧ -5 + y 0 ≤ 5 ∧ 0 ≤ 0 + y 1 ∧ 0 + y 1 ≤ 50 ∧
      -5 ≤ -5 + y 2 ∧ -5 + y 2 ≤ 5
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · change -5 ≤ -5 + y 0 ∧ -5 + y 0 ≤ 5 ∧ 0 ≤ 0 + y 1 ∧ 0 + y 1 ≤ 50 ∧
      -5 ≤ -5 + y 2 ∧ -5 + y 2 ≤ 5 at h
    fin_cases i
    · change 0 ≤ y 0 ∧ y 0 ≤ 10; exact ⟨by linarith, by linarith⟩
    · change 0 ≤ y 1 ∧ y 1 ≤ 50; exact ⟨by linarith, by linarith⟩
    · change 0 ≤ y 2 ∧ y 2 ≤ 10; exact ⟨by linarith, by linarith⟩

/-- Any equality-free `BoxEqProblem n 0` trivially satisfies `HasBoundedConstraintHessian 0`. -/
theorem hasBoundedConstraintHessian_zero_of_m_zero {n : ℕ} (P : BoxEqProblem n 0) :
    P.HasBoundedConstraintHessian 0 :=
  (BoxEqProblem.hasBoundedConstraintHessian_iff P 0).2
    ⟨le_rfl, fun j ↦ j.elim0, fun j ↦ j.elim0, fun j ↦ j.elim0⟩

/-- Any equality-free `BoxEqProblem n 0` with strictly positive coordinate upper bounds satisfies
LICQ at every point `x : EuclideanSpace ℝ (Fin n)`. -/
theorem hasLICQ_of_xUpper_pos_m_zero {n : ℕ} {P : BoxEqProblem n 0}
    (hpos : ∀ i : Fin n, 0 < P.xUpper i) (x : EuclideanSpace ℝ (Fin n)) :
    P.toNonlinearProgram.HasLICQ x := by
  rw [P.toNonlinearProgram_hasLICQ_iff_forall_sum_eq_zero]
  intro lam zetaL zetaU hL hU hsum
  have hlam : lam = 0 := funext fun j ↦ j.elim0
  rw [Fin.sum_univ_zero, zero_add] at hsum
  have hL0 : zetaL = 0 := by
    ext i
    by_cases h0 : x i = 0
    · have hU0 := hU i (by linarith [hpos i])
      have hcoord : (zetaL - zetaU) i = 0 := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) hsum
      simp only [PiLp.sub_apply, hU0, sub_zero] at hcoord; exact hcoord
    · exact hL i h0
  have hU0 : zetaU = 0 := by
    ext i
    have hcoord : (zetaL - zetaU) i = 0 := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) hsum
    have hLi : zetaL i = 0 := by rw [hL0]; rfl
    simp only [PiLp.sub_apply, hLi, zero_sub, neg_eq_zero] at hcoord; exact hcoord
  exact ⟨hlam, hL0, hU0⟩

private lemma isWeaklyConcave_comp_add {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ρ : ℝ} {r : E → ℝ} (hr : NonsmoothOptimization.IsWeaklyConcave ρ r) (a : E) :
    NonsmoothOptimization.IsWeaklyConcave ρ (fun y ↦ r (a + y)) := by
  rw [NonsmoothOptimization.isWeaklyConcave_iff, NonsmoothOptimization.isWeaklyConvex_iff] at hr ⊢
  have hcomp : ConvexOn ℝ Set.univ (fun y : E ↦ -r (a + y) + (ρ / 2) * ‖a + y‖ ^ 2) := by
    refine ⟨convex_univ, fun x _ y _ t₁ t₂ ht₁ ht₂ ht12 ↦ ?_⟩
    have ha : a + (t₁ • x + t₂ • y) = t₁ • (a + x) + t₂ • (a + y) := by
      calc a + (t₁ • x + t₂ • y) = (t₁ + t₂) • a + (t₁ • x + t₂ • y) := by rw [ht12, one_smul]
        _ = t₁ • (a + x) + t₂ • (a + y) := by rw [add_smul, smul_add, smul_add]; abel
    simpa only [Pi.neg_apply, ha] using
      hr.2 (Set.mem_univ (a + x)) (Set.mem_univ (a + y)) ht₁ ht₂ ht12
  have haff : ConvexOn ℝ Set.univ (fun y : E ↦ -ρ * ⟪a, y⟫_ℝ - (ρ / 2) * ‖a‖ ^ 2) := by
    refine ⟨convex_univ, fun x _ y _ t₁ t₂ _ _ ht12 ↦ ?_⟩
    simp only [smul_eq_mul, inner_add_right, inner_smul_right]
    have hc : (ρ / 2) * ‖a‖ ^ 2 = (t₁ + t₂) * ((ρ / 2) * ‖a‖ ^ 2) := by rw [ht12, one_mul]
    nlinarith
  refine (hcomp.add haff).congr fun y _ ↦ ?_
  dsimp only [Pi.add_apply, Pi.neg_apply]; rw [norm_add_sq_real]; ring

private lemma locallyLipschitz_deriv_of_contDiff_two {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    LocallyLipschitz (deriv f) := by
  have hfd : ContDiff ℝ 1 (fderiv ℝ f) := (contDiff_succ_iff_fderiv.1 hf).2.2
  rw [show deriv f = fun t ↦ fderiv ℝ f t 1 from funext fun _ ↦ rfl]
  exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).lipschitzWith.locallyLipschitz.comp
    hfd.locallyLipschitz

private lemma exists_isUpperC2OnBox_shifted_smooth_add_sqDist
    {xUpper shift : EuclideanSpace ℝ (Fin 3)}
    {S : Set (EuclideanSpace ℝ (Fin 3))} (hS0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ S)
    {f : ℝ → ℝ} (hf_diff : Differentiable ℝ f) (hf_lip : LocallyLipschitz (deriv f))
    {R : ℝ} (hR : 0 < R) (hbox_sub : ∀ y ∈ zeroBox xUpper, ‖y‖ < R) :
    ∃ C > (0 : ℝ), ∃ L : NNReal,
      IsUpperC2OnBox xUpper C L
        (fun y ↦ f ((shift + y) 0) + (10 ^ 5 : ℝ) * (((shift + y) 1 - 1 / 2) ^ 2 +
          ((shift + y) 2) ^ 2) + sqDistToSet S (shift + y)) := by
  let g₁ : EuclideanSpace ℝ (Fin 3) → ℝ := fun y ↦ f ((shift + y) 0)
  let g₂ : EuclideanSpace ℝ (Fin 3) → ℝ := fun y ↦
    (10 ^ 5 : ℝ) * (((shift + y) 1 - 1 / 2) ^ 2 + ((shift + y) 2) ^ 2)
  let g : EuclideanSpace ℝ (Fin 3) → ℝ := fun y ↦ g₁ y + g₂ y
  let q : EuclideanSpace ℝ (Fin 3) → ℝ := fun y ↦ sqDistToSet S (shift + y)
  let p₀ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)
  have hg₁_fd : ∀ y, HasFDerivAt g₁ (deriv f ((shift + y) 0) • p₀) y := fun y ↦
    (hf_diff ((shift + y) 0)).hasDerivAt.comp_hasFDerivAt y
      (by rw [show (fun x : EuclideanSpace ℝ (Fin 3) ↦ (shift + x) 0) =
          fun x ↦ shift 0 + p₀ x from funext fun x ↦ by simp [p₀]]
          exact p₀.hasFDerivAt.const_add (shift 0))
  have hg₁_diff : Differentiable ℝ g₁ := fun y ↦ (hg₁_fd y).differentiableAt
  have hcoord0_lip : LipschitzWith 1 (fun y : EuclideanSpace ℝ (Fin 3) ↦ (shift + y) 0) :=
    LipschitzWith.of_dist_le_mul fun y z ↦ by
      rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm,
        show (shift + y) 0 - (shift + z) 0 = (y - z) 0 by simp]
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (y - z) 0
  have hg₁_lip : LocallyLipschitz (fderiv ℝ g₁) := by
    rw [show fderiv ℝ g₁ = fun y ↦ deriv f ((shift + y) 0) • p₀ from
      funext fun y ↦ (hg₁_fd y).fderiv]
    exact (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ)
      p₀).lipschitzWith.locallyLipschitz.comp (hf_lip.comp hcoord0_lip.locallyLipschitz)
  have hg₂_cd : ContDiff ℝ 2 g₂ := by
    have hadd : ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin 3) ↦ shift + y) :=
      contDiff_const.add contDiff_id
    have hc1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.comp hadd
    have hc2 := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp hadd
    exact contDiff_const.mul (((hc1.sub contDiff_const).pow 2).add (hc2.pow 2))
  have hg₂_diff : Differentiable ℝ g₂ := hg₂_cd.differentiable (by norm_num)
  have hg_diff : Differentiable ℝ g := fun y ↦ (hg₁_diff y).add (hg₂_diff y)
  have hg_lip : LocallyLipschitz (fderiv ℝ g) := by
    rw [show fderiv ℝ g = fderiv ℝ g₁ + fderiv ℝ g₂ from
      funext fun y ↦ fderiv_add (hg₁_diff y) (hg₂_diff y)]
    exact hg₁_lip.add ((contDiff_succ_iff_fderiv.1 hg₂_cd).2.2).locallyLipschitz
  let D : Set (EuclideanSpace ℝ (Fin 3)) := Metric.closedBall 0 (R + 1)
  let O : Set (EuclideanSpace ℝ (Fin 3)) := Metric.ball 0 R
  have hD_comp : IsCompact D := isCompact_closedBall 0 (R + 1)
  have hD_conv : Convex ℝ D := convex_closedBall 0 (R + 1)
  have hO_sub_D : O ⊆ D := Metric.ball_subset_closedBall.trans
    (Metric.closedBall_subset_closedBall (by linarith))
  have hbox_sub_O : zeroBox xUpper ⊆ O := fun y hy ↦ by
    rw [Metric.mem_ball, dist_zero_right]; exact hbox_sub y hy
  obtain ⟨ρ₁, hρ₁, hwc₁_D⟩ :=
    exists_pos_isWeaklyConcaveOn_of_locallyLipschitz_fderiv hD_comp hD_conv hg_diff hg_lip
  have hwc₁_O : NonsmoothOptimization.IsWeaklyConcaveOn ρ₁ O g :=
    ⟨convex_ball 0 R, fun x hx y hy a b ha hb hab ↦
      hwc₁_D.2 (hO_sub_D hx) (hO_sub_D hy) ha hb hab⟩
  have hwc₂_O : NonsmoothOptimization.IsWeaklyConcaveOn 2 O q :=
    (isWeaklyConcave_comp_add (isWeaklyConcave_sqDistToSet ⟨0, hS0⟩) shift).isWeaklyConcaveOn
      (convex_ball 0 R)
  have hwc_O : NonsmoothOptimization.IsWeaklyConcaveOn (ρ₁ + 2) O (g + q) := by
    have hneg := (hwc₁_O.neg.add hwc₂_O.neg).neg
    have hfn : -(-g + -q) = g + q := by ext y; simp; ring
    rwa [hfn] at hneg
  obtain ⟨y₀, _, hmax_fd⟩ := hD_comp.exists_isMaxOn ⟨0, Metric.mem_closedBall_self (by positivity)⟩
    (continuous_norm.comp hg_lip.continuous).continuousOn
  let Kg : NNReal := Real.toNNReal ‖fderiv ℝ g y₀‖
  have hlip_g : LipschitzOnWith Kg g D := LipschitzOnWith.of_dist_le_mul fun y hy z hz ↦ by
    rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ (ContinuousLinearMap.opNorm_nonneg _)]
    simpa [Real.norm_eq_abs] using hD_conv.norm_image_sub_le_of_norm_fderiv_le
      (fun w _ ↦ hg_diff w) (fun w hw ↦ hmax_fd hw) hz hy
  let B : NNReal := Real.toNNReal (‖shift‖ + (R + 1))
  have hsub_S : (fun y ↦ shift + y) '' D ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) B := by
    rintro _ ⟨y, hy, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, Real.coe_toNNReal _ (by positivity)]
    have hy_le : ‖y‖ ≤ R + 1 := by simpa [D, Metric.mem_closedBall, dist_zero_right] using hy
    exact (norm_add_le shift y).trans (by linarith)
  have hlip_q : LipschitzOnWith (2 * B) q D := LipschitzOnWith.of_dist_le_mul fun y hy z hz ↦ by
    have hsq := (lipschitzOnWith_sqDistToSet_of_subset_closedBall hS0 hsub_S).dist_le_mul
      (shift + y) ⟨y, hy, rfl⟩ (shift + z) ⟨z, hz, rfl⟩
    simpa [q, dist_eq_norm] using hsq
  have hlip_sum : LipschitzOnWith (Kg + 2 * B) (g + q) D := hlip_g.add hlip_q
  have hloc_ball : ∀ x ∈ O, ∃ U ∈ 𝓝 x, ∀ y ∈ U, ∀ z ∈ U,
      |(g + q) y - (g + q) z| ≤ ((Kg + 2 * B : NNReal) : ℝ) * ‖y - z‖ := fun x hx ↦
    ⟨O, Metric.isOpen_ball.mem_nhds hx, fun y hy z hz ↦ by
      have hd := hlip_sum.dist_le_mul y (hO_sub_D hy) z (hO_sub_D hz)
      rwa [Real.dist_eq, dist_eq_norm] at hd⟩
  have hloc : ∀ x ∈ O, VariationalAnalysis.IsLocallyLipschitzAt (g + q) x := fun x hx ↦
    ⟨((Kg + 2 * B : NNReal) : ℝ), NNReal.coe_nonneg _, hloc_ball x hx⟩
  refine ⟨(ρ₁ + 2) / 2, by positivity, Kg + 2 * B, ?_⟩
  refine (isUpperC2OnBox_iff xUpper ((ρ₁ + 2) / 2) (Kg + 2 * B) (g + q)).2
    ⟨by positivity, hlip_sum.mono (hbox_sub_O.trans hO_sub_D),
      fun x hx ↦ ⟨NNReal.coe_nonneg _, hloc_ball x (hbox_sub_O hx)⟩,
      fun x hx y hy gx hgx ↦
        sub_inner_le_half_sq_of_isWeaklyConcaveOn Metric.isOpen_ball (convex_ball 0 R) hloc hwc_O
          (hbox_sub_O hx) (hbox_sub_O hy) hgx⟩

private lemma norm_lt_55_of_mem_zeroBox {y xUpper : EuclideanSpace ℝ (Fin 3)}
    (hy : y ∈ zeroBox xUpper) (h0 : xUpper 0 ≤ 10) (h1 : xUpper 1 ≤ 50) (h2 : xUpper 2 ≤ 11) :
    ‖y‖ < 55 := by
  rw [mem_zeroBox_iff] at hy
  have hy0 := hy 0; have hy1 := hy 1; have hy2 := hy 2
  rw [← Real.sqrt_sq (norm_nonneg y), norm_sq_eq_three]
  exact (Real.sqrt_lt' (by norm_num)).2 (by nlinarith)

/-- For any $C^{1+}$ function `f : ℝ → ℝ` (differentiable everywhere with locally Lipschitz
derivative), `(example1BoxProblem f).r` satisfies `IsUpperC2OnBox` on `zeroBox example1BoxUpper`.
-/
theorem exists_isUpperC2OnBox_example1BoxProblem_of_locallyLipschitz_deriv {f : ℝ → ℝ}
    (hf_diff : Differentiable ℝ f) (hf_lip : LocallyLipschitz (deriv f)) :
    ∃ C > (0 : ℝ), ∃ L : NNReal,
      IsUpperC2OnBox example1BoxUpper C L (example1BoxProblem f).r :=
  exists_isUpperC2OnBox_shifted_smooth_add_sqDist zero_mem_example1SecondStageSet
    hf_diff hf_lip (R := 55) (by norm_num) fun _ hy ↦
      norm_lt_55_of_mem_zeroBox hy (by norm_num [example1BoxUpper])
        (by norm_num [example1BoxUpper]) (by norm_num [example1BoxUpper])

/-- For any $C^2$ function `f : ℝ → ℝ`, `(example1BoxProblem f).r` satisfies `IsUpperC2OnBox` on
`zeroBox example1BoxUpper`. -/
theorem exists_isUpperC2OnBox_example1BoxProblem {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    ∃ C > (0 : ℝ), ∃ L : NNReal,
      IsUpperC2OnBox example1BoxUpper C L (example1BoxProblem f).r :=
  exists_isUpperC2OnBox_example1BoxProblem_of_locallyLipschitz_deriv
    (hf.differentiable (by norm_num)) (locallyLipschitz_deriv_of_contDiff_two hf)

/-- For any $C^{1+}$ function `f : ℝ → ℝ` (differentiable everywhere with locally Lipschitz
derivative), `(example2BoxProblem f).r` satisfies `IsUpperC2OnBox` on `zeroBox example2BoxUpper`.
-/
theorem exists_isUpperC2OnBox_example2BoxProblem_of_locallyLipschitz_deriv {f : ℝ → ℝ}
    (hf_diff : Differentiable ℝ f) (hf_lip : LocallyLipschitz (deriv f)) :
    ∃ C > (0 : ℝ), ∃ L : NNReal,
      IsUpperC2OnBox example2BoxUpper C L (example2BoxProblem f).r :=
  exists_isUpperC2OnBox_shifted_smooth_add_sqDist zero_mem_example2SecondStageSet
    hf_diff hf_lip (R := 55) (by norm_num) fun _ hy ↦
      norm_lt_55_of_mem_zeroBox hy (by norm_num [example2BoxUpper])
        (by norm_num [example2BoxUpper]) (by norm_num [example2BoxUpper])

/-- For any $C^2$ function `f : ℝ → ℝ`, `(example2BoxProblem f).r` satisfies `IsUpperC2OnBox` on
`zeroBox example2BoxUpper`. -/
theorem exists_isUpperC2OnBox_example2BoxProblem {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    ∃ C > (0 : ℝ), ∃ L : NNReal,
      IsUpperC2OnBox example2BoxUpper C L (example2BoxProblem f).r :=
  exists_isUpperC2OnBox_example2BoxProblem_of_locallyLipschitz_deriv
    (hf.differentiable (by norm_num)) (locallyLipschitz_deriv_of_contDiff_two hf)

end ProblemFormulationConnections

end Papers.arxiv_2204_09631
