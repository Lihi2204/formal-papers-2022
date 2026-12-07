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

public import Papers.arxiv_2204_09631.BundleConvergence
public import Papers.arxiv_2204_09631.ConsistencyRestoration
public import Papers.arxiv_2204_09631.Counterexamples

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Penalty Stabilization Counterexamples and Convergence Non-Vacuity Witnesses (`arXiv:2204.09631v1`)

Constructs two-variable box-constrained equality optimization trajectories on
`EuclideanSpace ℝ (Fin 2)` under standard Lean axioms for `arXiv:2204.09631v1`
(`Sections_journal/Algorithm2.tex`):

1. **Intended-domain joint non-vacuity witnesses and strict penalty non-stabilization
   (`stabProblem`, `stabBundleTraj`, `stabCombinedTraj`)**:
   On `stabProblem : BoxEqProblem 2 1` (`r(x) = (1 / 2) * (x_0 - 1)^2 - (3 - x_0) * (x_1 - 1)`,
   `c_0(x) = x_1 - 1`, box `[0, 3]^2`), every feasible point satisfies `HasLICQ`, the unique global
   minimizer `stabLimit = (1, 1)` satisfies `IsCalmAt` and `IsClarkeKKTPoint`, `IsUpperC2OnBox`
   holds with `(C, L) = (1, 10)`, and `HasBoundedConstraintHessian 0` holds.
   - `stabBundleTraj` is a valid `IsBundleRun` with infinitely many distinct iterates
     `x_k = (1 + (3 / 4)^k, 1) → (1, 1)` satisfying `HasMixedTrialLICQ` at every accumulation
     pair of `(x_k, x_k + d_k)` (jointly inhabiting
     `IsBundleRun.bounded_multipliers_of_hasMixedTrialLICQ` and
     `IsBundleRun.isClarkeKKTPoint_of_hasMixedTrialLICQ`), yet `‖λ^{k+1}‖ = 2 - (3 / 4)^k`
     approaches `2` strictly from below so `θ_k` increases strictly (`θ_0 = 0`,
     `θ_{k+1} = 3 - (3 / 4)^k → 3`) and never eventually stabilizes.
   - `stabCombinedTraj` is a valid infinite-restoration run under the permissive
     `IsCombinedBundleRun` specification (matching the regime assumed in `Algorithm2.tex:1618–1620`,
     invoking restoration at every step on the consistent linear constraint `x_1 - 1 = 0`, rather
     than under `UsesStrictInconsistencyTrigger`) with `{k | inRestoration k = true} = Set.univ`
     and `HasMixedTrialLICQ` at every accumulation pair of `(x_k, x_k + d_k)`, yet `π_0 = 2`,
     `π_{k+1} = 3 - (3 / 4)^k → 3` increases strictly for all `k ≥ 1` and never eventually
     stabilizes.
2. **Combined-algorithm counterexamples under accumulation-point `HasLICQ` (`ceProblem`,
   `ceTraj.toCombined`, `ceCombinedTraj`)**:
   - `ceTraj.toCombined` satisfies `IsCombinedBundleRun`, `UsesStrictInconsistencyTrigger`, and
     `{k | inRestoration k = true}.Finite` with `HasLICQ` at every accumulation point of `x_k`, yet
     converges to the infeasible non-KKT point `ceLimit`.
   - `ceCombinedTraj` satisfies the permissive `IsCombinedBundleRun` specification (matching the
     infinite-restoration regime of `Algorithm2.tex:1618–1620`; it invokes restoration at odd `k`
     even though `(3.4)` remains consistent, so it does not satisfy
     `UsesStrictInconsistencyTrigger`), alternates normal (`k = 2m`) and restoration (`k = 2m + 1`)
     steps infinitely often on `ceProblem`, satisfies `HasLICQ` at every accumulation point of
     `x_k`, yet drives `ceCombinedTraj.π k → +∞` while converging to the infeasible non-KKT point
     `ceLimit`. Under `UsesStrictInconsistencyTrigger`, `ConsistencyConvergence.lean` independently
     proves `IsCombinedBundleRun.tendsto_π_atTop_of_strictTrigger_infinite` and
     `IsCombinedBundleRun.finite_restoration_of_strictTrigger`.

## Main declarations
- **Smooth 2D problem**: `stabProblem`, `stabLimit`, `stabGradR`,
  `clarkeGradSubdiff_stabProblem_r`, `gradient_stabProblem_c`, `isUpperC2OnBox_stabProblem`,
  `hasBoundedConstraintHessian_stabProblem`, `isFeasible_stabLimit`,
  `nonempty_feasibleSet_stabProblem`, `isCompact_feasibleSet_stabProblem`,
  `hasLICQ_of_mem_feasibleSet_stabProblem`, `isCalmAt_stabLimit`,
  `isCalmAt_of_isLocalMinOn_stabProblem`, `isClarkeKKTPoint_stabLimit`.
- **Bundle witness & `θ_k` non-stabilization**: `stabBundleTraj`, `isBundleRun_stabBundleTraj`,
  `infinite_range_stabBundleTraj_x`, `hasMixedTrialLICQ_of_mapClusterPt_stabBundleTraj`,
  `strictMono_stabBundleTraj_θ`, `not_exists_eventually_const_stabBundleTraj_θ`,
  `counterexample_theta_stabilization_and_witness_bundleConvergence`.
- **Infinite-restoration witness & `π_k` non-stabilization**: `stabCombinedThresholds`,
  `stabCombinedTraj`, `isCombinedBundleRun_stabCombinedTraj`,
  `infinite_inRestoration_stabCombinedTraj`, `hasMixedTrialLICQ_of_mapClusterPt_stabCombinedTraj`,
  `not_exists_eventually_const_stabCombinedTraj_π`,
  `counterexample_pi_stabilization_and_witness_infiniteRestoration`.
- **Combined counterexamples on `ceProblem`**: `counterexample_theorem_consistency_finite`,
  `ceMAlt`, `ceCombinedTraj`, `isCombinedBundleRun_ceCombinedTraj`,
  `infinite_inRestoration_ceCombinedTraj`, `infinite_not_inRestoration_ceCombinedTraj`,
  `tendsto_ceCombinedTraj_π_atTop`, `not_exists_eventually_const_ceCombinedTraj_π`,
  `counterexample_lemma_bounded_penalty_and_theorem_consistency_bounded`.

## Source correspondence
Anchored to `arXiv:2204.09631v1`, `Sections_journal/Algorithm2.tex` (under standard Lean axioms):
- Lemma 3.7 (lines 678–713), Theorem 3.8 (lines 716–779):
  `counterexample_theta_stabilization_and_witness_bundleConvergence`.
- Lemma 3.14 (lines 1543–1579), Theorem 3.16 (lines 1598–1641):
  `counterexample_pi_stabilization_and_witness_infiniteRestoration`,
  `counterexample_lemma_bounded_penalty_and_theorem_consistency_bounded`.
- Theorem 3.15 (lines 1588–1593): `counterexample_theorem_consistency_finite`.

## Formalization notes
In `arXiv:2204.09631v1` (`Sections_journal/Algorithm2.tex`), Lemma 3.7 and Lemma 3.14 infer from
boundedness of `‖λ^{k+1}‖_∞` that `θ_t = θ_k` and `π_t = π_k` hold for all `t ≥ k`; when
`‖λ^{k+1}‖_∞` approaches its supremum strictly from below, `θ_k` and `π_k` instead increase
strictly at infinitely many steps while converging to a finite limit (`stabBundleTraj`, and
`stabCombinedTraj` under permissive `IsCombinedBundleRun`). Furthermore, Lemma 3.14, Theorem 3.15,
and Theorem 3.16 inherit the trial-point active-set gap from Lemma 3.7 under ordinary
accumulation-point `HasLICQ` (`ceTraj.toCombined` under `UsesStrictInconsistencyTrigger`, and
`ceCombinedTraj` under permissive `IsCombinedBundleRun`). See `README.md#formalization-notes`.
-/

public section

open Filter Set
open scoped Topology BigOperators Gradient InnerProductSpace ContDiff NNReal

namespace Papers.arxiv_2204_09631

open Optimization VariationalAnalysis NonsmoothOptimization

private lemma toLp_two_zero (a b : ℝ) :
    (WithLp.toLp 2 ![a, b] : EuclideanSpace ℝ (Fin 2)) 0 = a := by rfl
private lemma toLp_two_one (a b : ℝ) :
    (WithLp.toLp 2 ![a, b] : EuclideanSpace ℝ (Fin 2)) 1 = b := by rfl

private lemma sub_coord_abs_le_norm (y z : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    |y i - z i| ≤ ‖y - z‖ := by
  simpa [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (y - z) i

private lemma norm_const_fin_one (a : ℝ) : ‖(fun _ : Fin 1 ↦ a)‖ = |a| := by
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (abs_nonneg a)).2 fun _ ↦ le_rfl) ?_
  have h0 := norm_le_pi_norm (fun _ : Fin 1 ↦ a) 0; rwa [Real.norm_eq_abs] at h0

private lemma inner_withLp_two (a b c d : ℝ) :
    ⟪(WithLp.toLp 2 ![a, b] : EuclideanSpace ℝ (Fin 2)),
      WithLp.toLp 2 ![c, d]⟫_ℝ = a * c + b * d := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two]
  change c * a + d * b = a * c + b * d; ring

/-! ### 1. Smooth 2D Problem `stabProblem` and Standing Regularity Verification -/

section StabProblem

/-- Smooth nonconvex two-variable single-equality box problem on `[0, 3]^2` with objective
`r(x) = (1 / 2) * (x_0 - 1)^2 - (3 - x_0) * (x_1 - 1)` and constraint `c_0(x) = x_1 - 1`. -/
noncomputable def stabProblem : BoxEqProblem 2 1 where
  r x := (1 / 2 : ℝ) * (x 0 - 1) ^ 2 - (3 - x 0) * (x 1 - 1)
  c x _ := x 1 - 1
  xUpper := WithLp.toLp 2 ![3, 3]

theorem stabProblem_def : stabProblem =
    { r := fun x ↦ (1 / 2 : ℝ) * (x 0 - 1) ^ 2 - (3 - x 0) * (x 1 - 1)
      c := fun x _ ↦ x 1 - 1, xUpper := WithLp.toLp 2 ![3, 3] } := by
  ext <;> rfl
@[simp, grind =] theorem stabProblem_r (x : EuclideanSpace ℝ (Fin 2)) :
    stabProblem.r x = (1 / 2 : ℝ) * (x 0 - 1) ^ 2 - (3 - x 0) * (x 1 - 1) := by rfl
@[simp, grind =] theorem stabProblem_c (x : EuclideanSpace ℝ (Fin 2)) (j : Fin 1) :
    stabProblem.c x j = x 1 - 1 := by rfl
@[simp, grind =] theorem stabProblem_xUpper : stabProblem.xUpper = WithLp.toLp 2 ![3, 3] := by rfl

/-- Unique global minimizer and Clarke KKT point `(1, 1)` of `stabProblem`. -/
noncomputable def stabLimit : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
theorem stabLimit_def : stabLimit = WithLp.toLp 2 ![1, 1] := by rfl
@[simp, grind =] theorem stabLimit_zero : stabLimit 0 = 1 := by rfl
@[simp, grind =] theorem stabLimit_one : stabLimit 1 = 1 := by rfl

/-- Exact Euclidean gradient `(x_0 + x_1 - 2, x_0 - 3)` of `stabProblem.r` at `x`. -/
noncomputable def stabGradR (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x 0 + x 1 - 2, x 0 - 3]
theorem stabGradR_def (x : EuclideanSpace ℝ (Fin 2)) :
    stabGradR x = WithLp.toLp 2 ![x 0 + x 1 - 2, x 0 - 3] := by rfl
@[simp, grind =] theorem stabGradR_zero (x : EuclideanSpace ℝ (Fin 2)) :
    stabGradR x 0 = x 0 + x 1 - 2 := by rfl
@[simp, grind =] theorem stabGradR_one (x : EuclideanSpace ℝ (Fin 2)) :
    stabGradR x 1 = x 0 - 3 := by rfl

private lemma stabProblem_r_taylor (x y : EuclideanSpace ℝ (Fin 2)) :
    stabProblem.r y - stabProblem.r x - ⟪stabGradR x, y - x⟫_ℝ =
      (1 / 2 : ℝ) * (y 0 - x 0) ^ 2 + (y 0 - x 0) * (y 1 - x 1) := by
  simp only [stabProblem_r, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
    Fin.sum_univ_two, stabGradR_zero, stabGradR_one, PiLp.sub_apply]; ring

private lemma hasStrictFDerivAt_stabProblem_r (x : EuclideanSpace ℝ (Fin 2)) :
    HasStrictFDerivAt stabProblem.r (innerSL ℝ (stabGradR x)) x := by
  rw [hasStrictFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]; intro ε hε
  filter_upwards [Metric.ball_mem_nhds (x, x) (div_pos hε (by norm_num : (0 : ℝ) < 8))] with p hp
  rcases p with ⟨y, z⟩; dsimp only at hp ⊢
  have hp_lt : max (dist y x) (dist z x) < ε / 8 := by
    simpa [Metric.mem_ball, Prod.dist_eq] using hp
  have hyx : ‖y - x‖ ≤ ε / 8 := dist_eq_norm y x ▸ (le_max_left _ _).trans hp_lt.le
  have hzx : ‖z - x‖ ≤ ε / 8 := dist_eq_norm z x ▸ (le_max_right _ _).trans hp_lt.le
  have hyz_le : ‖y - z‖ ≤ ε / 4 := by
    have htr := norm_sub_le (y - x) (z - x); rw [sub_sub_sub_cancel_right] at htr; linarith
  have h0_yz := sub_coord_abs_le_norm y z 0; have h1_yz := sub_coord_abs_le_norm y z 1
  have h0_zx := sub_coord_abs_le_norm z x 0; have h1_zx := sub_coord_abs_le_norm z x 1
  have hdecomp : stabProblem.r y - stabProblem.r z - (innerSL ℝ (stabGradR x)) (y - z) =
      ((1 / 2 : ℝ) * (y 0 - z 0) + (y 1 - z 1) + (z 0 - x 0) + (z 1 - x 1)) * (y 0 - z 0) +
        (z 0 - x 0) * (y 1 - z 1) := by
    have ht := stabProblem_r_taylor z y
    simp only [innerSL_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      dotProduct, Fin.sum_univ_two, stabGradR_zero, stabGradR_one, PiLp.sub_apply] at ht ⊢
    linarith [show ((1 / 2 : ℝ) * (y 0 - z 0) + (y 1 - z 1) + (z 0 - x 0) + (z 1 - x 1)) *
        (y 0 - z 0) + (z 0 - x 0) * (y 1 - z 1) =
        ((y 0 - z 0) * (z 0 + z 1 - 2) + (y 1 - z 1) * (z 0 - 3)) +
          ((1 / 2 : ℝ) * (y 0 - z 0) ^ 2 + (y 0 - z 0) * (y 1 - z 1)) -
          ((y 0 - z 0) * (x 0 + x 1 - 2) + (y 1 - z 1) * (x 0 - 3)) by ring]
  rw [Real.norm_eq_abs, hdecomp]
  have hc1 : |(1 / 2 : ℝ) * (y 0 - z 0) + (y 1 - z 1) + (z 0 - x 0) + (z 1 - x 1)| ≤
      (5 / 8 : ℝ) * ε := by
    have := abs_le.1 h0_yz; have := abs_le.1 h1_yz; have := abs_le.1 h0_zx; have := abs_le.1 h1_zx
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hsum_abs := abs_add_le
    (((1 / 2 : ℝ) * (y 0 - z 0) + (y 1 - z 1) + (z 0 - x 0) + (z 1 - x 1)) * (y 0 - z 0))
    ((z 0 - x 0) * (y 1 - z 1))
  rw [abs_mul, abs_mul] at hsum_abs
  have hm1 := mul_le_mul hc1 h0_yz (abs_nonneg _) (by positivity)
  have hm2 := mul_le_mul (by linarith [abs_le.1 h0_zx] : |z 0 - x 0| ≤ (1 / 8 : ℝ) * ε) h1_yz
    (abs_nonneg _) (by positivity)
  linarith [mul_nonneg hε.le (norm_nonneg (y - z))]

/-- Exact Clarke generalized gradient singleton `{stabGradR x}` of `stabProblem.r` at every `x`. -/
theorem clarkeGradSubdiff_stabProblem_r (x : EuclideanSpace ℝ (Fin 2)) :
    clarkeGradSubdiff stabProblem.r x = {stabGradR x} :=
  (hasStrictFDerivAt_stabProblem_r x).clarkeGradSubdiff_eq_singleton

private lemma hasFDerivAt_stabProblem_c (x : EuclideanSpace ℝ (Fin 2)) (j : Fin 1) :
    HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ stabProblem.c z j)
      (innerSL ℝ (WithLp.toLp 2 ![0, 1])) x := by
  let L1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := innerSL ℝ (WithLp.toLp 2 ![0, 1])
  have hfun : (fun z : EuclideanSpace ℝ (Fin 2) ↦ stabProblem.c z j) = fun z ↦ L1 z - 1 := by
    ext z; simp [L1, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  rw [hfun]; simpa using L1.hasFDerivAt.sub_const (1 : ℝ)

/-- Exact constant gradient `(0, 1)` of `stabProblem.c` at every `x`. -/
theorem gradient_stabProblem_c (x : EuclideanSpace ℝ (Fin 2)) (j : Fin 1) :
    ∇ (fun z : EuclideanSpace ℝ (Fin 2) ↦ stabProblem.c z j) x = WithLp.toLp 2 ![0, 1] := by
  refine HasGradientAt.gradient (hasGradientAt_iff_hasFDerivAt.2 ?_)
  convert hasFDerivAt_stabProblem_c x j using 1
  ext v; simp [InnerProductSpace.toDual_apply_apply]

/-- `stabProblem.r` satisfies `IsUpperC2OnBox` on `zeroBox stabProblem.xUpper` with `(1, 10)`. -/
theorem isUpperC2OnBox_stabProblem : IsUpperC2OnBox stabProblem.xUpper 1 10 stabProblem.r := by
  rw [isUpperC2OnBox_iff]
  let U : Set (EuclideanSpace ℝ (Fin 2)) := {w | -1 < w 0 ∧ w 0 < 4 ∧ -1 < w 1 ∧ w 1 < 4}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0)).inter <|
      (isOpen_lt (PiLp.continuous_apply 2 _ 0) continuous_const).inter <|
        (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 1)).inter
          (isOpen_lt (PiLp.continuous_apply 2 _ 1) continuous_const)
  have hbox_sub : zeroBox stabProblem.xUpper ⊆ U := fun x hx ↦ by
    have h0 := (mem_zeroBox_iff.1 hx) 0; have h1 := (mem_zeroBox_iff.1 hx) 1
    simp only [stabProblem_xUpper, toLp_two_zero, toLp_two_one] at h0 h1
    exact ⟨by linarith [h0.1], by linarith [h0.2], by linarith [h1.1], by linarith [h1.2]⟩
  have hlipU : ∀ y ∈ U, ∀ z ∈ U, |stabProblem.r y - stabProblem.r z| ≤ 10 * ‖y - z‖ := by
    intro y hy z hz
    have hdiff : stabProblem.r y - stabProblem.r z =
        ((1 / 2 : ℝ) * (y 0 + z 0) + y 1 - 2) * (y 0 - z 0) + (z 0 - 3) * (y 1 - z 1) := by
      simp only [stabProblem_r]; ring
    have hc1 : |(1 / 2 : ℝ) * (y 0 + z 0) + y 1 - 2| ≤ 6 :=
      abs_le.2 ⟨by linarith [hy.1, hz.1, hy.2.2.1], by linarith [hy.2.1, hz.2.1, hy.2.2.2]⟩
    have hc2 : |z 0 - 3| ≤ 4 := abs_le.2 ⟨by linarith [hz.1], by linarith [hz.2.1]⟩
    have hsum := abs_add_le (((1 / 2 : ℝ) * (y 0 + z 0) + y 1 - 2) * (y 0 - z 0))
      ((z 0 - 3) * (y 1 - z 1))
    rw [abs_mul, abs_mul] at hsum
    have hm1 := mul_le_mul hc1 (sub_coord_abs_le_norm y z 0) (abs_nonneg _) (by positivity)
    have hm2 := mul_le_mul hc2 (sub_coord_abs_le_norm y z 1) (abs_nonneg _) (by positivity)
    rw [hdiff]; linarith
  refine ⟨one_pos, LipschitzOnWith.of_dist_le_mul fun y hy z hz ↦ ?_,
    fun x hx ↦ ⟨by positivity, U, hU_open.mem_nhds (hbox_sub hx), hlipU⟩, fun x _ y _ g hg ↦ ?_⟩
  · simpa [Real.dist_eq, dist_eq_norm] using hlipU y (hbox_sub hy) z (hbox_sub hz)
  · rw [clarkeGradSubdiff_stabProblem_r, Set.mem_singleton_iff] at hg; subst hg
    rw [stabProblem_r_taylor, one_mul, EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg ((y 0 - x 0) - (y 1 - x 1)), sq_nonneg (y 1 - x 1)]

/-- Exact zero constraint-Hessian bound `stabProblem.HasBoundedConstraintHessian 0`. -/
theorem hasBoundedConstraintHessian_stabProblem : stabProblem.HasBoundedConstraintHessian 0 := by
  rw [BoxEqProblem.hasBoundedConstraintHessian_iff]
  have hfderiv : ∀ j : Fin 1, fderiv ℝ (fun x ↦ stabProblem.c x j) =
      fun _ ↦ innerSL ℝ (WithLp.toLp 2 ![0, 1]) := fun j ↦
    funext fun x ↦ (hasFDerivAt_stabProblem_c x j).fderiv
  refine ⟨le_rfl, fun j x ↦ (hasFDerivAt_stabProblem_c x j).differentiableAt,
    fun j ↦ by rw [hfderiv j]; exact differentiable_const _, fun j z _ d ↦ ?_⟩
  rw [hfderiv j, fderiv_const_apply]; simp

/-- Primal feasibility of `stabLimit = (1, 1)` for `stabProblem`. -/
theorem isFeasible_stabLimit : stabProblem.IsFeasible stabLimit := by
  rw [BoxEqProblem.isFeasible_iff, mem_zeroBox_iff]
  exact ⟨funext fun _ ↦ by simp, fun i ↦ by fin_cases i <;> simp⟩

/-- Membership `stabLimit ∈ stabProblem.feasibleSet`. -/
theorem mem_feasibleSet_stabLimit : stabLimit ∈ stabProblem.feasibleSet :=
  (BoxEqProblem.mem_feasibleSet_iff stabProblem).2 isFeasible_stabLimit

/-- Nonemptiness of `stabProblem.feasibleSet`. -/
theorem nonempty_feasibleSet_stabProblem : stabProblem.feasibleSet.Nonempty :=
  ⟨stabLimit, mem_feasibleSet_stabLimit⟩

/-- Compactness of `stabProblem.feasibleSet`. -/
theorem isCompact_feasibleSet_stabProblem : IsCompact stabProblem.feasibleSet := by
  have hclosed : IsClosed stabProblem.feasibleSet := by
    have heq : stabProblem.feasibleSet =
        {x : EuclideanSpace ℝ (Fin 2) | stabProblem.c x 0 = 0} ∩ zeroBox stabProblem.xUpper := by
      ext x; rw [BoxEqProblem.mem_feasibleSet_iff, BoxEqProblem.isFeasible_iff, Set.mem_inter_iff,
        Set.mem_ofPred_eq]
      exact and_congr_left fun _ ↦ ⟨fun h ↦ congr_fun h 0, fun h ↦ funext fun j ↦ by
        fin_cases j; exact h⟩
    rw [heq]
    exact (isClosed_eq ((PiLp.continuous_apply 2 _ 1).sub continuous_const) continuous_const).inter
      (isClosed_zeroBox stabProblem.xUpper)
  exact (isCompact_zeroBox stabProblem.xUpper).of_isClosed_subset hclosed fun x hx ↦
    ((BoxEqProblem.isFeasible_iff stabProblem x).1
      ((BoxEqProblem.mem_feasibleSet_iff stabProblem).1 hx)).2

/-- Every feasible point `x ∈ stabProblem.feasibleSet` satisfies `HasLICQ`. -/
theorem hasLICQ_of_mem_feasibleSet_stabProblem {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ stabProblem.feasibleSet) : stabProblem.toNonlinearProgram.HasLICQ x := by
  have hx1 : x 1 = 1 := by
    have h := congr_fun ((BoxEqProblem.isFeasible_iff stabProblem x).1
      ((BoxEqProblem.mem_feasibleSet_iff stabProblem).1 hx)).1 0
    simp only [stabProblem_c, Pi.zero_apply] at h; linarith
  rw [stabProblem.toNonlinearProgram_hasLICQ_iff_forall_sum_eq_zero]
  intro lam zetaL zetaU hL hU hsum
  have hzL1 : zetaL 1 = 0 := hL 1 (by simp [hx1])
  have hzU1 : zetaU 1 = 0 := hU 1 (by change 3 - x 1 ≠ 0; linarith)
  have hc1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hsum
  simp only [Fin.sum_univ_one, gradient_stabProblem_c, PiLp.sub_apply, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul, hzL1, hzU1, add_zero, sub_zero, PiLp.zero_apply] at hc1
  change lam 0 * 1 = 0 at hc1
  have hlam0 : lam 0 = 0 := by linarith
  have hlam : lam = 0 := funext fun j ↦ by fin_cases j; exact hlam0
  have hc0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hsum
  simp only [hlam, Pi.zero_apply, zero_smul, Finset.sum_const_zero, zero_add,
    PiLp.sub_apply, PiLp.zero_apply] at hc0
  have hz0_eq : zetaL 0 = zetaU 0 := sub_eq_zero.1 hc0
  have hzL0 : zetaL 0 = 0 := by
    by_cases hx0 : x 0 = 0
    · exact hz0_eq.trans (hU 0 (by change 3 - x 0 ≠ 0; linarith))
    · exact hL 0 hx0
  have hzU0 : zetaU 0 = 0 := hz0_eq.symm.trans hzL0
  exact ⟨hlam, by ext i; fin_cases i <;> assumption, by ext i; fin_cases i <;> assumption⟩

/-- Global and local Clarke calmness (`IsCalmAt`) of `stabProblem` at `stabLimit = (1, 1)`. -/
theorem isCalmAt_stabLimit : stabProblem.IsCalmAt stabLimit := by
  rw [BoxEqProblem.isCalmAt_iff]
  refine ⟨isFeasible_stabLimit, 3, by norm_num, eventually_nhdsWithin_iff.2 <|
    Eventually.of_forall fun y hy ↦ ?_⟩
  have hy0 := (mem_zeroBox_iff.1 hy) 0
  simp only [stabProblem_xUpper, toLp_two_zero] at hy0
  rw [stabProblem_r, stabLimit_zero, stabLimit_one, stabProblem_r, PaperLib.Matrix.vecL1Norm_def,
    Fin.sum_univ_one, stabProblem_c]
  have hmul : (3 - y 0) * (y 1 - 1) ≤ 3 * |y 1 - 1| :=
    (mul_le_mul_of_nonneg_left (le_abs_self _) (by linarith [hy0.2])).trans
      (mul_le_mul_of_nonneg_right (by linarith [hy0.1]) (abs_nonneg _))
  linarith [show 0 ≤ (1 / 2 : ℝ) * (y 0 - 1) ^ 2 by positivity]

/-- Every local minimizer of `stabProblem` on `stabProblem.feasibleSet` satisfies `IsCalmAt`. -/
theorem isCalmAt_of_isLocalMinOn_stabProblem {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ stabProblem.feasibleSet)
    (hmin : IsLocalMinOn stabProblem.r stabProblem.feasibleSet x) : stabProblem.IsCalmAt x := by
  have hfeas := (BoxEqProblem.mem_feasibleSet_iff stabProblem).1 hx
  have hfeas' := (BoxEqProblem.isFeasible_iff stabProblem x).1 hfeas
  have hlip : IsLocallyLipschitzAt stabProblem.r x :=
    ⟨10, ((isUpperC2OnBox_iff _ _ _ _).1 isUpperC2OnBox_stabProblem).2.2.1 x hfeas'.2⟩
  have hc1 : ∀ j : Fin 1, ContDiffAt ℝ 1 (fun z ↦ stabProblem.c z j) x := fun _ ↦
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.sub contDiff_const).contDiffAt
  exact stabProblem.isCalmAt_of_isLocalMinOn_hasLICQ hmin hfeas hlip hc1
    (hasLICQ_of_mem_feasibleSet_stabProblem hx)

/-- Explicit Clarke KKT tuple `(lam = 2, zetaL = 0, zetaU = 0)` at `stabLimit = (1, 1)`. -/
theorem isClarkeKKTAt_stabLimit : stabProblem.IsClarkeKKTAt stabLimit (fun _ ↦ 2) 0 0 := by
  rw [BoxEqProblem.isClarkeKKTAt_iff]
  refine ⟨⟨stabGradR stabLimit,
      clarkeGradSubdiff_stabProblem_r stabLimit ▸ Set.mem_singleton _, ?_⟩,
    fun _ ↦ by simp, fun _ ↦ by simp, fun _ ↦ by simp, fun _ ↦ by simp,
    fun i ↦ by fin_cases i <;> simp⟩
  rw [Fin.sum_univ_one, gradient_stabProblem_c]; ext i; fin_cases i <;> simp <;> norm_num

/-- `stabLimit = (1, 1)` is a Clarke KKT point of `stabProblem`. -/
theorem isClarkeKKTPoint_stabLimit : stabProblem.IsClarkeKKTPoint stabLimit :=
  (stabProblem.isClarkeKKTPoint_iff stabLimit).2 ⟨fun _ ↦ 2, 0, 0, isClarkeKKTAt_stabLimit⟩

end StabProblem

/-! ### 2. Bundle Trajectory `stabBundleTraj`: Convergence Witness and `θ_k` Non-Stabilization -/

section StabBundleTraj

/-- Infinite-step bundle trajectory on `stabProblem` with iterates `x_k = (1 + (3 / 4)^k, 1)`,
bounded multipliers `lam_k = (3 / 4)^k - 2`, and strictly increasing `θ_k → 3`. -/
noncomputable def stabBundleTraj : BundleTrajectory 2 1 where
  x k := WithLp.toLp 2 ![1 + (3 / 4 : ℝ) ^ k, 1]
  g k := WithLp.toLp 2 ![(3 / 4 : ℝ) ^ k, (3 / 4 : ℝ) ^ k - 2]
  α _ := 4
  θ | 0 => 0 | k + 1 => 3 - (3 / 4 : ℝ) ^ k
  d k := WithLp.toLp 2 ![-(1 / 4 : ℝ) * (3 / 4 : ℝ) ^ k, 0]
  lam k _ := (3 / 4 : ℝ) ^ k - 2
  zetaL _ := 0
  zetaU _ := 0
  β _ := 1
  isSerious _ := true

@[simp, grind =] theorem stabBundleTraj_x (k : ℕ) :
    stabBundleTraj.x k = WithLp.toLp 2 ![1 + (3 / 4 : ℝ) ^ k, 1] := by rfl
@[simp, grind =] theorem stabBundleTraj_g (k : ℕ) :
    stabBundleTraj.g k = WithLp.toLp 2 ![(3 / 4 : ℝ) ^ k, (3 / 4 : ℝ) ^ k - 2] := by rfl
@[simp, grind =] theorem stabBundleTraj_α (k : ℕ) : stabBundleTraj.α k = 4 := by rfl
@[simp, grind =] theorem stabBundleTraj_θ_zero : stabBundleTraj.θ 0 = 0 := by rfl
@[simp, grind =] theorem stabBundleTraj_θ_succ (k : ℕ) :
    stabBundleTraj.θ (k + 1) = 3 - (3 / 4 : ℝ) ^ k := by rfl
@[simp, grind =] theorem stabBundleTraj_d (k : ℕ) :
    stabBundleTraj.d k = WithLp.toLp 2 ![-(1 / 4 : ℝ) * (3 / 4 : ℝ) ^ k, 0] := by rfl
@[simp, grind =] theorem stabBundleTraj_lam (k : ℕ) (j : Fin 1) :
    stabBundleTraj.lam k j = (3 / 4 : ℝ) ^ k - 2 := by rfl
@[simp, grind =] theorem stabBundleTraj_zetaL (k : ℕ) : stabBundleTraj.zetaL k = 0 := by rfl
@[simp, grind =] theorem stabBundleTraj_zetaU (k : ℕ) : stabBundleTraj.zetaU k = 0 := by rfl
@[simp, grind =] theorem stabBundleTraj_β (k : ℕ) : stabBundleTraj.β k = 1 := by rfl
@[simp, grind =] theorem stabBundleTraj_isSerious (k : ℕ) :
    stabBundleTraj.isSerious k = true := by rfl

private lemma three_quarters_pow_mem_Ioc (k : ℕ) : (3 / 4 : ℝ) ^ k ∈ Ioc (0 : ℝ) 1 :=
  ⟨by positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩

private lemma three_quarters_pow_succ_lt (k : ℕ) : (3 / 4 : ℝ) ^ (k + 1) < (3 / 4 : ℝ) ^ k := by
  rw [pow_succ]; nlinarith [(three_quarters_pow_mem_Ioc k).1]

private lemma norm_stabBundleTraj_lam_eq (k : ℕ) :
    ‖stabBundleTraj.lam k‖ = 2 - (3 / 4 : ℝ) ^ k := by
  have hfun : stabBundleTraj.lam k = fun _ : Fin 1 ↦ (3 / 4 : ℝ) ^ k - 2 := by ext; simp
  rw [hfun, norm_const_fin_one, abs_of_neg (by linarith [(three_quarters_pow_mem_Ioc k).2])]; ring

private lemma stab_ratio_pos (k : ℕ) :
    0 < bundleRatio stabProblem.r (stabBundleTraj.x k) (stabBundleTraj.g k)
      (stabBundleTraj.d k) 4 1 1 ∧
    0 ≤ bundleStepRatio stabProblem.r (stabBundleTraj.x k) (stabBundleTraj.g k)
      (stabBundleTraj.d k) 4 1 1 1 := by
  have hq : 0 < (3 / 4 : ℝ) ^ k := (three_quarters_pow_mem_Ioc k).1
  have hpred : bundlePredChange (stabBundleTraj.g k) 4 (stabBundleTraj.d k) =
      (1 / 8 : ℝ) * ((3 / 4 : ℝ) ^ k) ^ 2 := by
    rw [bundlePredChange_apply, EuclideanSpace.norm_sq_eq, stabBundleTraj_g, stabBundleTraj_d,
      inner_withLp_two]; simp [Fin.sum_univ_two]; ring
  have hr_diff : stabProblem.r (stabBundleTraj.x k) -
      stabProblem.r (stabBundleTraj.x k + stabBundleTraj.d k) =
      (7 / 32 : ℝ) * ((3 / 4 : ℝ) ^ k) ^ 2 := by simp; ring
  have hrho : 0 < bundleRatio stabProblem.r (stabBundleTraj.x k) (stabBundleTraj.g k)
      (stabBundleTraj.d k) 4 1 1 := by
    rw [bundleRatio_def]; dsimp only; rw [hpred, hr_diff]; split_ifs with h0
    · nlinarith [sq_pos_of_pos hq]
    · exact absurd (by positivity) h0
  have hstep_eq : bundleStepRatio stabProblem.r (stabBundleTraj.x k) (stabBundleTraj.g k)
      (stabBundleTraj.d k) 4 1 1 1 =
      bundleRatio stabProblem.r (stabBundleTraj.x k) (stabBundleTraj.g k)
        (stabBundleTraj.d k) 4 1 1 := by
    rw [bundleStepRatio_def, bundleRatio_def, bundleStepPredChange_def, one_smul]
  exact ⟨hrho, hstep_eq ▸ hrho.le⟩

private lemma stab_c_lin_zero (k : ℕ) (j : Fin 1) :
    stabProblem.c (stabBundleTraj.x k) j +
      ⟪∇ (fun z ↦ stabProblem.c z j) (stabBundleTraj.x k), stabBundleTraj.d k⟫_ℝ = 0 := by
  rw [stabProblem_c, gradient_stabProblem_c, stabBundleTraj_d, inner_withLp_two]; simp

private lemma stab_c_zero (k : ℕ) : stabProblem.c (stabBundleTraj.x k) = 0 := by ext j; simp
private lemma stab_c_add_zero (k : ℕ) :
    stabProblem.c (stabBundleTraj.x k + stabBundleTraj.d k) = 0 := by ext j; simp

/-- `stabBundleTraj` is a valid infinite-step bundle execution on `stabProblem`. -/
theorem isBundleRun_stabBundleTraj : IsBundleRun stabProblem ceThresholds stabBundleTraj := by
  rw [isBundleRun_def]
  refine ⟨by change (0 : ℝ) < 4; norm_num, le_rfl, ?_, fun k ↦ ?_⟩
  · rw [mem_zeroBox_iff, Fin.forall_fin_two]; refine ⟨?_, by simp⟩
    simp only [stabBundleTraj_x, stabProblem_xUpper, toLp_two_zero]; norm_num
  · have hq := three_quarters_pow_mem_Ioc k
    have hd_ne : stabBundleTraj.d k ≠ 0 := fun hd0 ↦ by
      have h0 : (stabBundleTraj.d k) 0 = 0 := by rw [hd0]; simp
      simp only [stabBundleTraj_d, toLp_two_zero] at h0; linarith [hq.1]
    have hrat := stab_ratio_pos k
    refine ⟨?_, by change (0 : ℝ) < 4; norm_num, hd_ne, ?_, ?_,
      fun _ ↦ ⟨0, by simp, ?_, fun _ hi ↦ by omega⟩,
      fun _ ↦ ⟨by simpa using hrat.1, by simpa using hrat.2, ?_, by simp⟩,
      fun hfalse ↦ Bool.noConfusion ((stabBundleTraj_isSerious k).symm.trans hfalse)⟩
    · rw [clarkeGradSubdiff_stabProblem_r, Set.mem_singleton_iff]
      ext i; fin_cases i <;> simp <;> ring
    · rw [isBundleSubproblemKKT_iff]
      refine ⟨?_, fun _ ↦ by simp, fun _ ↦ by simp, fun j ↦ by rw [stab_c_lin_zero k j, mul_zero],
        fun i ↦ ?_, stab_c_lin_zero k⟩
      · rw [Fin.sum_univ_one, gradient_stabProblem_c]; ext i; fin_cases i <;> simp
      · revert i; rw [Fin.forall_fin_two]; refine ⟨?_, by simp⟩
        refine ⟨le_rfl, le_rfl, ?_, ?_⟩
        · change 0 ≤ -(1 / 4 : ℝ) * (3 / 4 : ℝ) ^ k - -(1 + (3 / 4 : ℝ) ^ k); linarith [hq.1]
        · change 0 ≤ (3 : ℝ) - (1 + (3 / 4 : ℝ) ^ k) - -(1 / 4 : ℝ) * (3 / 4 : ℝ) ^ k
          linarith [hq.2]
    · rw [ceThresholds_ηgm, ceThresholds_γ, one_mul, norm_stabBundleTraj_lam_eq,
        stabBundleTraj_θ_succ]
      cases k with
      | zero => simp only [stabBundleTraj_θ_zero, pow_zero]; norm_num
      | succ m =>
          rw [stabBundleTraj_θ_succ, max_eq_right (by linarith [three_quarters_pow_succ_lt m])]
          ring
    · rw [isAltBundleLineSearchStep_iff, stabBundleTraj_β, one_smul, ceThresholds_ηgm,
        ceThresholds_ηβ, stabBundleTraj_α, stab_c_zero, stab_c_add_zero]
      simp [PaperLib.Matrix.vecL1Norm_def]
    · ext i; revert i; rw [Fin.forall_fin_two]; refine ⟨?_, by simp⟩
      change 1 + (3 / 4 : ℝ) ^ (k + 1) =
        1 + (3 / 4 : ℝ) ^ k + (1 : ℝ) * (-(1 / 4 : ℝ) * (3 / 4 : ℝ) ^ k)
      ring

/-- Infinitely many distinct iterates are visited along `stabBundleTraj.x`. -/
theorem infinite_range_stabBundleTraj_x : (Set.range stabBundleTraj.x).Infinite := by
  have hanti : StrictAnti (fun k : ℕ ↦ stabBundleTraj.x k 0) :=
    strictAnti_nat_of_succ_lt fun k ↦ by
      simp only [stabBundleTraj_x, toLp_two_zero]; linarith [three_quarters_pow_succ_lt k]
  exact Set.infinite_range_of_injective fun _ _ hab ↦ hanti.injective (congr_arg (· 0) hab)

/-- Convergence `stabBundleTraj.x k → stabLimit` as `k → ∞`. -/
theorem tendsto_stabBundleTraj_x : Tendsto stabBundleTraj.x atTop (𝓝 stabLimit) := by
  have hpow : Tendsto (fun k : ℕ ↦ (3 / 4 : ℝ) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have heq : stabBundleTraj.x =
      fun k ↦ stabLimit + ((3 / 4 : ℝ) ^ k) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
    ext k i; fin_cases i <;> simp
  rw [heq]
  simpa using tendsto_const_nhds.add (hpow.smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)))

/-- Joint primal/trial convergence `(stabBundleTraj.x k, stabBundleTraj.x k + stabBundleTraj.d k) →
(stabLimit, stabLimit)`. -/
theorem tendsto_stabBundleTraj_pair :
    Tendsto (fun k ↦ (stabBundleTraj.x k, stabBundleTraj.x k + stabBundleTraj.d k))
      atTop (𝓝 (stabLimit, stabLimit)) := by
  have hpow : Tendsto (fun k : ℕ ↦ (3 / 4 : ℝ) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hd : Tendsto stabBundleTraj.d atTop (𝓝 0) := by
    have heq : stabBundleTraj.d =
        fun k ↦ (-(1 / 4 : ℝ) * (3 / 4 : ℝ) ^ k) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
      ext k i; fin_cases i <;> simp
    rw [heq]; simpa using (hpow.const_mul (-(1 / 4 : ℝ))).smul_const
      (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
  simpa using tendsto_stabBundleTraj_x.prodMk_nhds (tendsto_stabBundleTraj_x.add hd)

/-- Every accumulation pair `(xBar, yBar)` of `(stabBundleTraj.x k, stabBundleTraj.x k +
stabBundleTraj.d k)` satisfies `stabProblem.HasMixedTrialLICQ xBar yBar`. -/
theorem hasMixedTrialLICQ_of_mapClusterPt_stabBundleTraj {xBar yBar : EuclideanSpace ℝ (Fin 2)}
    (hcl : MapClusterPt (xBar, yBar) atTop
      (fun k ↦ (stabBundleTraj.x k, stabBundleTraj.x k + stabBundleTraj.d k))) :
    stabProblem.HasMixedTrialLICQ xBar yBar := by
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj
    (eq_of_nhds_neBot (NeBot.mono hcl (inf_le_inf_left _ tendsto_stabBundleTraj_pair)))
  exact (stabProblem.hasMixedTrialLICQ_self_iff stabLimit).2
    (hasLICQ_of_mem_feasibleSet_stabProblem mem_feasibleSet_stabLimit)

/-- Every accumulation point `xBar` of `stabBundleTraj.x` satisfies `HasLICQ`. -/
theorem hasLICQ_of_mapClusterPt_stabBundleTraj_x {xBar : EuclideanSpace ℝ (Fin 2)}
    (hcl : MapClusterPt xBar atTop stabBundleTraj.x) :
    stabProblem.toNonlinearProgram.HasLICQ xBar := by
  have hx : xBar = stabLimit :=
    eq_of_nhds_neBot (NeBot.mono hcl (inf_le_inf_left _ tendsto_stabBundleTraj_x))
  exact hx ▸ hasLICQ_of_mem_feasibleSet_stabProblem mem_feasibleSet_stabLimit

/-- Strict monotonicity of the exact penalty sequence `stabBundleTraj.θ`. -/
theorem strictMono_stabBundleTraj_θ : StrictMono stabBundleTraj.θ :=
  strictMono_nat_of_lt_succ fun k ↦ by
    cases k with
    | zero => simp
    | succ m =>
        rw [stabBundleTraj_θ_succ, stabBundleTraj_θ_succ]; linarith [three_quarters_pow_succ_lt m]

/-- Non-stabilization of `stabBundleTraj.θ`: for no index `k` does `θ t = θ k` hold for all `t ≥ k`.
-/
theorem not_exists_eventually_const_stabBundleTraj_θ :
    ¬ ∃ k : ℕ, ∀ t ≥ k, stabBundleTraj.θ t = stabBundleTraj.θ k := by
  rintro ⟨k, hk⟩
  exact (strictMono_stabBundleTraj_θ (Nat.lt_succ_self k)).ne' (hk (k + 1) (Nat.le_succ k))

/-- Joint non-vacuity witness for `IsBundleRun.bounded_multipliers_of_hasMixedTrialLICQ` and
`IsBundleRun.isClarkeKKTPoint_of_hasMixedTrialLICQ` that simultaneously refutes finite-step
stabilization of `θ_k`: `stabBundleTraj` satisfies all standing and mixed-LICQ hypotheses with
infinitely many distinct iterates and bounded multipliers `‖lam_k‖ ≤ 2`, yet `θ_k` is strictly
increasing (`θ_k → 3`) and never eventually constant. -/
theorem counterexample_theta_stabilization_and_witness_bundleConvergence :
    IsUpperC2OnBox stabProblem.xUpper 1 10 stabProblem.r ∧
    stabProblem.HasBoundedConstraintHessian 0 ∧
    stabProblem.feasibleSet.Nonempty ∧
    IsCompact stabProblem.feasibleSet ∧
    (∀ x ∈ stabProblem.feasibleSet, stabProblem.toNonlinearProgram.HasLICQ x) ∧
    stabProblem.IsCalmAt stabLimit ∧
    IsBundleRun stabProblem ceThresholds stabBundleTraj ∧
    (Set.range stabBundleTraj.x).Infinite ∧
    (∀ xBar yBar, MapClusterPt (xBar, yBar) atTop
      (fun k ↦ (stabBundleTraj.x k, stabBundleTraj.x k + stabBundleTraj.d k)) →
      stabProblem.HasMixedTrialLICQ xBar yBar) ∧
    (∀ k : ℕ, ‖stabBundleTraj.lam k‖ ≤ 2 ∧ stabBundleTraj.θ k ≤ 3) ∧
    Tendsto stabBundleTraj.θ atTop (𝓝 3) ∧
    StrictMono stabBundleTraj.θ ∧
    ¬ (∃ k : ℕ, ∀ t ≥ k, stabBundleTraj.θ t = stabBundleTraj.θ k) := by
  refine ⟨isUpperC2OnBox_stabProblem, hasBoundedConstraintHessian_stabProblem,
    nonempty_feasibleSet_stabProblem, isCompact_feasibleSet_stabProblem,
    fun _ hx ↦ hasLICQ_of_mem_feasibleSet_stabProblem hx, isCalmAt_stabLimit,
    isBundleRun_stabBundleTraj, infinite_range_stabBundleTraj_x,
    fun _ _ hcl ↦ hasMixedTrialLICQ_of_mapClusterPt_stabBundleTraj hcl, fun k ↦ ⟨?_, ?_⟩, ?_,
    strictMono_stabBundleTraj_θ, not_exists_eventually_const_stabBundleTraj_θ⟩
  · rw [norm_stabBundleTraj_lam_eq]; linarith [(three_quarters_pow_mem_Ioc k).1]
  · cases k with
    | zero => simp
    | succ m => rw [stabBundleTraj_θ_succ]; linarith [(three_quarters_pow_mem_Ioc m).1]
  · rw [← tendsto_add_atTop_iff_nat 1]
    have hpow : Tendsto (fun k : ℕ ↦ (3 / 4 : ℝ) ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa [stabBundleTraj_θ_succ] using tendsto_const_nhds.sub hpow

end StabBundleTraj

/-! ### 3. Combined Trajectory `stabCombinedTraj`: Infinite Restoration and `π_k` Non-Stabilization
-/

section StabCombinedTraj

/-- Combined algorithm scalar configuration `(base := ceThresholds, γf := 1)`. -/
noncomputable def stabCombinedThresholds : CombinedBundleThresholds where
  base := ceThresholds
  γf := 1
  γf_pos := one_pos

@[simp, grind =] theorem stabCombinedThresholds_base :
    stabCombinedThresholds.base = ceThresholds := by rfl
@[simp, grind =] theorem stabCombinedThresholds_γf : stabCombinedThresholds.γf = 1 := by rfl

private noncomputable def stabPi : ℕ → ℝ
  | 0 => 2
  | k + 1 => 3 - (3 / 4 : ℝ) ^ k

private lemma two_le_stabPi (k : ℕ) : 2 ≤ stabPi k := by
  cases k with
  | zero => exact le_rfl
  | succ m => change 2 ≤ 3 - (3 / 4 : ℝ) ^ m; linarith [(three_quarters_pow_mem_Ioc m).2]

/-- Infinite-restoration combined trajectory on `stabProblem` with `inRestoration _ = true`,
bounded multipliers `lam_k = 2 - (3 / 4)^k`, and `π_0 = 2`, `π_{k+1} = 3 - (3 / 4)^k → 3`. -/
noncomputable def stabCombinedTraj : CombinedBundleTrajectory 2 1 where
  x := stabBundleTraj.x
  g := stabBundleTraj.g
  α _ := 4
  θ _ := 0
  π := stabPi
  d := stabBundleTraj.d
  v _ := 0
  w _ := 0
  lam k _ := 2 - (3 / 4 : ℝ) ^ k
  pSlack k _ := stabPi k - (2 - (3 / 4 : ℝ) ^ k)
  qSlack k _ := stabPi k + (2 - (3 / 4 : ℝ) ^ k)
  zetaL _ := 0
  zetaU _ := 0
  β _ := 1
  inRestoration _ := true
  isSerious _ := true

@[simp, grind =] theorem stabCombinedTraj_x : stabCombinedTraj.x = stabBundleTraj.x := by rfl
@[simp, grind =] theorem stabCombinedTraj_g : stabCombinedTraj.g = stabBundleTraj.g := by rfl
@[simp, grind =] theorem stabCombinedTraj_d : stabCombinedTraj.d = stabBundleTraj.d := by rfl
@[simp, grind =] theorem stabCombinedTraj_π_zero : stabCombinedTraj.π 0 = 2 := by rfl
@[simp, grind =] theorem stabCombinedTraj_π_succ (k : ℕ) :
    stabCombinedTraj.π (k + 1) = 3 - (3 / 4 : ℝ) ^ k := by rfl
@[simp, grind =] theorem stabCombinedTraj_lam (k : ℕ) (j : Fin 1) :
    stabCombinedTraj.lam k j = 2 - (3 / 4 : ℝ) ^ k := by rfl
@[simp, grind =] theorem stabCombinedTraj_inRestoration (k : ℕ) :
    stabCombinedTraj.inRestoration k = true := by rfl

private lemma norm_stabCombinedTraj_lam_eq (k : ℕ) :
    ‖stabCombinedTraj.lam k‖ = 2 - (3 / 4 : ℝ) ^ k := by
  have hfun : stabCombinedTraj.lam k = fun _ : Fin 1 ↦ 2 - (3 / 4 : ℝ) ^ k := by ext; simp
  rw [hfun, norm_const_fin_one, abs_of_pos (by linarith [(three_quarters_pow_mem_Ioc k).2])]

/-- `stabCombinedTraj` is a valid infinite-step combined execution on `stabProblem`. -/
theorem isCombinedBundleRun_stabCombinedTraj :
    IsCombinedBundleRun stabProblem stabCombinedThresholds stabCombinedTraj := by
  rw [isCombinedBundleRun_def]
  have hbase := isBundleRun_stabBundleTraj; rw [isBundleRun_def] at hbase
  refine ⟨by change (0 : ℝ) < 4; norm_num, le_rfl, by change (0 : ℝ) < 2; norm_num,
    by change (0 : ℝ) ≤ 2; norm_num, hbase.2.2.1, fun k ↦ ?_⟩
  have hbk := hbase.2.2.2 k; have hq := three_quarters_pow_mem_Ioc k
  have hπ_ge : 2 ≤ stabPi k := two_le_stabPi k; have hrat := stab_ratio_pos k
  have hx_eq : stabBundleTraj.x (k + 1) = stabBundleTraj.x k + stabBundleTraj.d k := by
    ext i; revert i; rw [Fin.forall_fin_two]; refine ⟨?_, by simp⟩
    change 1 + (3 / 4 : ℝ) ^ (k + 1) = 1 + (3 / 4 : ℝ) ^ k + -(1 / 4 : ℝ) * (3 / 4 : ℝ) ^ k
    ring
  refine ⟨hbk.1, by change (0 : ℝ) < 4; norm_num, hbk.2.2.1, fun _ ↦ rfl, Bool.noConfusion,
    fun _ ↦ ⟨?_, ?_, rfl, fun _ ↦ ⟨0, rfl, ?_, fun _ hi ↦ by omega⟩,
      fun _ ↦ ⟨hrat.1, hrat.2, by simpa [stabCombinedTraj] using hx_eq, rfl⟩, Bool.noConfusion⟩⟩
  · rw [isPenaltySubproblemKKT_iff]
    refine ⟨?_,
      fun j ↦ by
        simp only [stabCombinedTraj, Pi.zero_apply, sub_zero, add_zero]
        rw [mul_eq_zero]; right; exact stab_c_lin_zero k j,
      fun j ↦ by simpa [stabCombinedTraj] using stab_c_lin_zero k j,
      fun _ ↦ by simp [stabCombinedTraj], fun _ ↦ by simp [stabCombinedTraj], fun i ↦ ?_,
      fun _ ↦ by simp [stabCombinedTraj],
      fun _ ↦ by simp [stabCombinedTraj],
      fun _ ↦ by simp [stabCombinedTraj],
      fun _ ↦ by
        simp only [stabCombinedTraj, Pi.zero_apply]
        exact ⟨le_rfl, le_rfl, by linarith [hq.1, hπ_ge], by linarith [hq.2, hπ_ge]⟩⟩
    · rw [Fin.sum_univ_one, gradient_stabProblem_c]
      ext i; fin_cases i <;> simp [stabCombinedTraj]
    · revert i; rw [Fin.forall_fin_two]; refine ⟨?_, by simp [stabCombinedTraj]⟩
      refine ⟨le_rfl, le_rfl, ?_, ?_⟩
      · change 0 ≤ -(1 / 4 : ℝ) * (3 / 4 : ℝ) ^ k + (1 + (3 / 4 : ℝ) ^ k); linarith [hq.1]
      · change 0 ≤ (3 : ℝ) - (1 + (3 / 4 : ℝ) ^ k) - -(1 / 4 : ℝ) * (3 / 4 : ℝ) ^ k
        linarith [hq.2]
  · rw [norm_stabCombinedTraj_lam_eq, stabCombinedThresholds_γf]
    change stabPi (k + 1) = max (stabPi k) (max 0 (2 - (3 / 4 : ℝ) ^ k + 1))
    rw [show max (0 : ℝ) (2 - (3 / 4 : ℝ) ^ k + 1) = 2 - (3 / 4 : ℝ) ^ k + 1 from
      max_eq_right (by linarith [hq.1, hq.2])]
    cases k with
    | zero => rw [show stabPi 0 = 2 by rfl, show stabPi 1 = 3 - (3 / 4 : ℝ) ^ 0 by rfl]; norm_num
    | succ m =>
        rw [show stabPi (m + 1) = 3 - (3 / 4 : ℝ) ^ m by rfl,
          show stabPi (m + 2) = 3 - (3 / 4 : ℝ) ^ (m + 1) by rfl,
          max_eq_right (by linarith [three_quarters_pow_succ_lt m])]
        ring
  · have hπ_pos : 0 < stabCombinedTraj.π k := by change 0 < stabPi k; linarith
    rw [stabCombinedTraj_x, stabCombinedTraj_d, stabCombinedThresholds_base, ceThresholds_ηβ,
      show stabCombinedTraj.α k = 4 by rfl, show stabCombinedTraj.β k = 1 by rfl,
      isPenaltyLineSearchStep_iff_mul_of_pos _ _ _ _ hπ_pos, one_smul, Fin.sum_univ_one,
      stab_c_zero, stab_c_add_zero, gradient_stabProblem_c, stabBundleTraj_d, inner_withLp_two]
    simp [PaperLib.Matrix.vecL1Norm_def]

/-- Consistency restoration is invoked at infinitely many iterations along `stabCombinedTraj`. -/
theorem infinite_inRestoration_stabCombinedTraj :
    {k : ℕ | stabCombinedTraj.inRestoration k = true}.Infinite := by
  simpa using Set.infinite_univ

/-- Every accumulation pair `(xBar, yBar)` of `(stabCombinedTraj.x k, stabCombinedTraj.x k +
stabCombinedTraj.d k)` satisfies `stabProblem.HasMixedTrialLICQ xBar yBar`. -/
theorem hasMixedTrialLICQ_of_mapClusterPt_stabCombinedTraj {xBar yBar : EuclideanSpace ℝ (Fin 2)}
    (hcl : MapClusterPt (xBar, yBar) atTop
      (fun k ↦ (stabCombinedTraj.x k, stabCombinedTraj.x k + stabCombinedTraj.d k))) :
    stabProblem.HasMixedTrialLICQ xBar yBar :=
  hasMixedTrialLICQ_of_mapClusterPt_stabBundleTraj (by simpa using hcl)

/-- Strict growth `stabCombinedTraj.π k < stabCombinedTraj.π (k + 1)` for every `k ≥ 1`. -/
theorem stabCombinedTraj_π_lt_succ {k : ℕ} (hk : 1 ≤ k) :
    stabCombinedTraj.π k < stabCombinedTraj.π (k + 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [stabCombinedTraj_π_succ, stabCombinedTraj_π_succ]; linarith [three_quarters_pow_succ_lt m]

/-- Non-stabilization of `stabCombinedTraj.π`: for no index `k` does `π t = π k` hold for all
`t ≥ k`. -/
theorem not_exists_eventually_const_stabCombinedTraj_π :
    ¬ ∃ k : ℕ, ∀ t ≥ k, stabCombinedTraj.π t = stabCombinedTraj.π k := by
  rintro ⟨k, hk⟩; let m : ℕ := max k 1
  have hm1 : stabCombinedTraj.π m = stabCombinedTraj.π k := hk m (le_max_left k 1)
  have hm2 : stabCombinedTraj.π (m + 1) = stabCombinedTraj.π k :=
    hk (m + 1) ((le_max_left k 1).trans (Nat.le_succ m))
  exact (stabCombinedTraj_π_lt_succ (le_max_right k 1)).ne (hm1.trans hm2.symm)

/-- Joint non-vacuity witness for infinite-restoration convergence under `HasMixedTrialLICQ` that
simultaneously refutes finite-step stabilization of `π_k`: `stabCombinedTraj` satisfies all
standing, infinite-restoration, and mixed-LICQ hypotheses with bounded `‖lam_k‖ ≤ 2` and
`π_k ≤ 3` (`π_k → 3`), yet `π_k < π_{k+1}` for all `k ≥ 1`. -/
theorem counterexample_pi_stabilization_and_witness_infiniteRestoration :
    IsUpperC2OnBox stabProblem.xUpper 1 10 stabProblem.r ∧
    stabProblem.HasBoundedConstraintHessian 0 ∧
    stabProblem.feasibleSet.Nonempty ∧
    IsCompact stabProblem.feasibleSet ∧
    (∀ x ∈ stabProblem.feasibleSet, stabProblem.toNonlinearProgram.HasLICQ x) ∧
    stabProblem.IsCalmAt stabLimit ∧
    IsCombinedBundleRun stabProblem stabCombinedThresholds stabCombinedTraj ∧
    {k : ℕ | stabCombinedTraj.inRestoration k = true}.Infinite ∧
    (Set.range stabCombinedTraj.x).Infinite ∧
    (∀ xBar yBar, MapClusterPt (xBar, yBar) atTop
      (fun k ↦ (stabCombinedTraj.x k, stabCombinedTraj.x k + stabCombinedTraj.d k)) →
      stabProblem.HasMixedTrialLICQ xBar yBar) ∧
    (∀ k : ℕ, ‖stabCombinedTraj.lam k‖ ≤ 2 ∧ stabCombinedTraj.π k ≤ 3) ∧
    Tendsto stabCombinedTraj.π atTop (𝓝 3) ∧
    (∀ k ≥ 1, stabCombinedTraj.π k < stabCombinedTraj.π (k + 1)) ∧
    ¬ (∃ k : ℕ, ∀ t ≥ k, stabCombinedTraj.π t = stabCombinedTraj.π k) := by
  refine ⟨isUpperC2OnBox_stabProblem, hasBoundedConstraintHessian_stabProblem,
    nonempty_feasibleSet_stabProblem, isCompact_feasibleSet_stabProblem,
    fun _ hx ↦ hasLICQ_of_mem_feasibleSet_stabProblem hx, isCalmAt_stabLimit,
    isCombinedBundleRun_stabCombinedTraj, infinite_inRestoration_stabCombinedTraj,
    by simpa using infinite_range_stabBundleTraj_x,
    fun _ _ hcl ↦ hasMixedTrialLICQ_of_mapClusterPt_stabCombinedTraj hcl, fun k ↦ ⟨?_, ?_⟩, ?_,
    fun _ hk ↦ stabCombinedTraj_π_lt_succ hk, not_exists_eventually_const_stabCombinedTraj_π⟩
  · rw [norm_stabCombinedTraj_lam_eq]; linarith [(three_quarters_pow_mem_Ioc k).1]
  · cases k with
    | zero => simp; norm_num
    | succ m => rw [stabCombinedTraj_π_succ]; linarith [(three_quarters_pow_mem_Ioc m).1]
  · rw [← tendsto_add_atTop_iff_nat 1]
    have hpow : Tendsto (fun k : ℕ ↦ (3 / 4 : ℝ) ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa [stabCombinedTraj_π_succ] using tendsto_const_nhds.sub hpow

end StabCombinedTraj

/-! ### 4. Combined Counterexamples on `ceProblem` Under Ordinary Accumulation-Point `HasLICQ` -/

section CombinedCounterexamples

/-- Counterexample witness for finite-restoration combined runs under ordinary accumulation-point
`HasLICQ`: `ceTraj.toCombined` satisfies `IsCombinedBundleRun`, `UsesStrictInconsistencyTrigger`,
and `{k | inRestoration k = true}.Finite`, yet accumulates at the infeasible non-KKT point
`ceLimit`. -/
theorem counterexample_theorem_consistency_finite :
    IsUpperC2OnBox ceProblem.xUpper 1 0 ceProblem.r ∧
    (∃ Hc ≥ 0, ceProblem.HasBoundedConstraintHessian Hc) ∧
    ceProblem.feasibleSet.Nonempty ∧
    IsCompact ceProblem.feasibleSet ∧
    (∀ x ∈ ceProblem.feasibleSet,
      ceProblem.toNonlinearProgram.HasLICQ x ∧ ceProblem.IsCalmAt x) ∧
    IsCombinedBundleRun ceProblem stabCombinedThresholds ceTraj.toCombined ∧
    UsesStrictInconsistencyTrigger ceProblem ceTraj.toCombined ∧
    {k : ℕ | ceTraj.toCombined.inRestoration k = true}.Finite ∧
    (∀ xBar, MapClusterPt xBar atTop ceTraj.toCombined.x →
      ceProblem.toNonlinearProgram.HasLICQ xBar) ∧
    MapClusterPt ceLimit atTop ceTraj.toCombined.x ∧
    ¬ ceProblem.IsFeasible ceLimit ∧
    ¬ ceProblem.IsClarkeKKTPoint ceLimit := by
  obtain ⟨hrun, htrig⟩ := isBundleRun_ceTraj.toCombinedBundleRun (cfg := stabCombinedThresholds)
  exact ⟨isUpperC2OnBox_ceProblem, exists_hasBoundedConstraintHessian_ceProblem,
    nonempty_feasibleSet_ceProblem, isCompact_feasibleSet_ceProblem,
    fun _ hx ↦ hasLICQ_and_isCalmAt_of_mem_feasibleSet_ceProblem hx, hrun, htrig,
    by simp, fun _ hx ↦ hasLICQ_of_mapClusterPt_ceTraj_x (by simpa using hx),
    by simpa using mapClusterPt_ceLimit_ceTraj_x, not_isFeasible_ceLimit,
    not_isClarkeKKTPoint_ceLimit⟩

/-- Geometrically growing multiplier scale `2 * 64 ^ (k + 4)` for `ceCombinedTraj`. -/
noncomputable def ceMAlt (k : ℕ) : ℝ := 2 * (64 : ℝ) ^ (k + 4)
theorem ceMAlt_def (k : ℕ) : ceMAlt k = 2 * (64 : ℝ) ^ (k + 4) := by rfl

private lemma two_le_ceMAlt (k : ℕ) : 2 ≤ ceMAlt k := by
  rw [ceMAlt_def]; linarith [show (1 : ℝ) ≤ (64 : ℝ) ^ (k + 4) from one_le_pow₀ (by norm_num)]

private lemma natCast_le_sixty_four_pow : ∀ n : ℕ, (n : ℝ) ≤ (64 : ℝ) ^ n
  | 0 => by simp
  | m + 1 => by
      push_cast; rw [pow_succ]
      linarith [natCast_le_sixty_four_pow m, show (1 : ℝ) ≤ (64 : ℝ) ^ m from
        one_le_pow₀ (by norm_num)]

private noncomputable def ceAltLevel (m : ℕ) : ℝ := ceUSeq (2 * m) + ceMAlt (2 * m) + 1

private lemma two_lt_ceAltLevel (m : ℕ) : 2 < ceAltLevel m := by
  dsimp [ceAltLevel]; linarith [ceUSeq_pos (2 * m), two_le_ceMAlt (2 * m)]

private lemma ceAltLevel_add_one_lt_succ (m : ℕ) : ceAltLevel m + 1 < ceAltLevel (m + 1) := by
  dsimp [ceAltLevel]
  have hpow : ceMAlt (2 * (m + 1)) = 4096 * ceMAlt (2 * m) := by
    rw [ceMAlt_def, ceMAlt_def, show 2 * (m + 1) + 4 = (2 * m + 4) + 2 by omega, pow_add]; ring
  linarith [ceUSeq_le_one (2 * m), ceUSeq_pos (2 * (m + 1)), two_le_ceMAlt (2 * m), hpow]

private lemma ceMAlt_even_mul_odd_ceBeta_cube (m : ℕ) :
    ceMAlt (2 * m) * ((1 / 4 : ℝ) * ceBeta (2 * m + 1)) ^ 3 = 2 := by
  rw [ceMAlt_def, ceBeta_eq_quarter_pow]
  have h1 : (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ (2 * m + 1 + 2) = (1 / 4 : ℝ) ^ (2 * m + 4) := by
    rw [show 2 * m + 4 = (2 * m + 1 + 2) + 1 by omega, pow_succ]; ring
  rw [h1, ← pow_mul, show (2 * m + 4) * 3 = 3 * (2 * m + 4) by ring, pow_mul,
    show (1 / 4 : ℝ) ^ 3 = 1 / 64 by norm_num, mul_assoc, ← mul_pow]; norm_num

private noncomputable def ceAltTheta : ℕ → ℝ
  | 0 => 0
  | k + 1 => ceAltLevel (k / 2)

private noncomputable def ceAltPi : ℕ → ℝ
  | 0 => 1
  | k + 1 => if k % 2 = 0 then ceAltLevel (k / 2) else ceAltLevel (k / 2) + 1

private lemma ceAltPi_odd (m : ℕ) : ceAltPi (2 * m + 1) = ceAltLevel m := by
  change (if (2 * m) % 2 = 0 then ceAltLevel ((2 * m) / 2)
    else ceAltLevel ((2 * m) / 2) + 1) = ceAltLevel m
  have h0 : (2 * m) % 2 = 0 := by omega
  simp [h0]

private lemma ceAltPi_even_succ (m : ℕ) : ceAltPi (2 * (m + 1)) = ceAltLevel m + 1 := by
  change (if (2 * m + 1) % 2 = 0 then ceAltLevel ((2 * m + 1) / 2)
    else ceAltLevel ((2 * m + 1) / 2) + 1) = ceAltLevel m + 1
  split_ifs with h
  · omega
  · rw [show (2 * m + 1) / 2 = m by omega]

/-- Alternating combined trajectory on `ceProblem` invoking normal bundle steps at even `k` and
consistency-restoration steps at odd `k`, with `ceCombinedTraj.x = ceTraj.x → ceLimit` and
`ceCombinedTraj.π k → +∞`. -/
noncomputable def ceCombinedTraj : CombinedBundleTrajectory 2 1 where
  x := ceTraj.x
  g _ := 0
  α _ := 1
  θ := ceAltTheta
  π := ceAltPi
  d := ceTraj.d
  v _ := 0
  w _ := 0
  lam k _ := if k % 2 = 1 then ceAltPi k else -ceUSeq k - ceMAlt k
  pSlack _ := 0
  qSlack k _ := if k % 2 = 1 then 2 * ceAltPi k else 0
  zetaL k :=
    if k % 2 = 1 then WithLp.toLp 2 ![ceAltPi k - ceUSeq k, 0] else WithLp.toLp 2 ![ceMAlt k, 0]
  zetaU _ := 0
  β := ceBeta
  inRestoration k := decide (k % 2 = 1)
  isSerious _ := true

@[simp, grind =] theorem ceCombinedTraj_x : ceCombinedTraj.x = ceTraj.x := by rfl
@[simp, grind =] theorem ceCombinedTraj_d : ceCombinedTraj.d = ceTraj.d := by rfl
@[simp, grind =] theorem ceCombinedTraj_π_zero : ceCombinedTraj.π 0 = 1 := by rfl
@[simp, grind =] theorem ceCombinedTraj_inRestoration (k : ℕ) :
    ceCombinedTraj.inRestoration k = decide (k % 2 = 1) := by rfl

private lemma gradient_ceProblem_c_xk (k : ℕ) (j : Fin 1) :
    ∇ (fun z : EuclideanSpace ℝ (Fin 2) ↦ ceProblem.c z j) (ceTraj.x k) =
      WithLp.toLp 2 ![1, 0] := by
  let L0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := innerSL ℝ (WithLp.toLp 2 ![1, 0])
  let L1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := innerSL ℝ (WithLp.toLp 2 ![0, 1])
  have hp0 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) L0 (ceTraj.x k) := by
    have hfun : (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) = L0 := by
      ext z; simp [L0, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    exact hfun ▸ L0.hasFDerivAt
  have hp1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) L1 (ceTraj.x k) := by
    have hfun : (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) = L1 := by
      ext z; simp [L1, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    exact hfun ▸ L1.hasFDerivAt
  have hkink : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ ceCubicKink (z 0))
      ((1 : ℝ) • L0) (ceTraj.x k) := by
    have hx0 : (ceTraj.x k) 0 = ceUSeq k := by rw [ceTraj_x]; rfl
    have hd := hasDerivAt_ceCubicKink ((ceTraj.x k) 0)
    have hderiv : 1 - 3 * max 0 (ceULimit - (ceTraj.x k) 0) ^ 2 = 1 := by
      rw [hx0, max_eq_left (sub_nonpos.2 (ceULimit_lt_ceUSeq k).le)]
      ring
    exact (hderiv ▸ hd).comp_hasFDerivAt (ceTraj.x k) hp0
  have hsq : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ (z 1) ^ 2)
      ((0 : ℝ) • L1) (ceTraj.x k) := by
    have hd2 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * (0 : ℝ)) ((ceTraj.x k) 1) := by
      simpa [ceTraj_x] using hasDerivAt_pow 2 (0 : ℝ)
    rw [mul_zero] at hd2; exact hd2.comp_hasFDerivAt (ceTraj.x k) hp1
  have hfn : (fun z : EuclideanSpace ℝ (Fin 2) ↦ ceProblem.c z j) =
      fun z ↦ ceCubicKink (z 0) - z 1 ^ 2 := funext fun z ↦ ceProblem_c z j
  have hfd : fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦ ceProblem.c z j) (ceTraj.x k) =
      (1 : ℝ) • L0 - (0 : ℝ) • L1 := by
    rw [hfn]; exact (hkink.fun_sub hsq).fderiv
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [inner_gradient_left, hfd]
  simp only [sub_apply, smul_apply, L0, L1, innerSL_apply_apply, smul_eq_mul,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two]
  change 1 * (v 0 * 1 + v 1 * 0) - 0 * (v 0 * 0 + v 1 * 1) = v 0 * 1 + v 1 * 0
  ring

private lemma vecL1Norm_ceProblem_xk (k : ℕ) :
    PaperLib.Matrix.vecL1Norm (ceProblem.c (ceTraj.x k)) = ceUSeq k := by
  rw [PaperLib.Matrix.vecL1Norm_def, Fin.sum_univ_one, ceProblem_c]
  simp [ceTraj_x, ceCubicKink_eq_self_of_le (ceULimit_lt_ceUSeq k).le, abs_of_pos (ceUSeq_pos k)]

private lemma vecL1Norm_ceProblem_step (k : ℕ) {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    PaperLib.Matrix.vecL1Norm (ceProblem.c (ceTraj.x k + b • ceTraj.d k)) =
      (1 - b) * ceUSeq k + (max 0 (ceULimit - (1 - b) * ceUSeq k)) ^ 3 := by
  have hmem : (1 - b) * ceUSeq k ∈ Icc 0 2 :=
    ⟨mul_nonneg (sub_nonneg.2 hb1) (ceUSeq_pos k).le, by
      linarith [mul_le_mul (by linarith : 1 - b ≤ 1) (ceUSeq_le_one k)
        (ceUSeq_pos k).le zero_le_one]⟩
  rw [PaperLib.Matrix.vecL1Norm_def, Fin.sum_univ_one, ceProblem_c]
  have hs0 : (ceTraj.x k + b • ceTraj.d k) 0 = (1 - b) * ceUSeq k := by
    simp [ceTraj_x, ceTraj_d]; ring
  have hs1 : (ceTraj.x k + b • ceTraj.d k) 1 = 0 := by simp [ceTraj_x, ceTraj_d]
  rw [hs0, hs1, sq, mul_zero, sub_zero, abs_of_pos (ceCubicKink_pos_of_mem_Icc hmem),
    ceCubicKink_def]

private lemma norm_sq_ceTraj_d (k : ℕ) : ‖ceTraj.d k‖ ^ 2 = (ceUSeq k) ^ 2 := by
  rw [ceTraj_d, EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two]

private lemma ceAlt_even_ls_iff (m : ℕ) {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    IsAltBundleLineSearchStep ceProblem (ceTraj.x (2 * m)) (ceTraj.d (2 * m))
      (fun _ ↦ -ceUSeq (2 * m) - ceMAlt (2 * m)) (ceAltLevel m) 1 b 1 (1 / 2) ↔
      ceAltLevel m * (max 0 (ceULimit - (1 - b) * ceUSeq (2 * m))) ^ 3 ≤
        b * ceUSeq (2 * m) + (1 / 4 : ℝ) * b * (ceUSeq (2 * m)) ^ 2 := by
  rw [isAltBundleLineSearchStep_iff, vecL1Norm_ceProblem_xk, vecL1Norm_ceProblem_step _ hb0 hb1,
    norm_sq_ceTraj_d]
  have hu_pos := ceUSeq_pos (2 * m)
  have hM_nn : 0 ≤ ceMAlt (2 * m) := (by norm_num : (0 : ℝ) ≤ 2).trans (two_le_ceMAlt (2 * m))
  have hdot : |(fun _ : Fin 1 ↦ -ceUSeq (2 * m) - ceMAlt (2 * m)) ⬝ᵥ
      ceProblem.c (ceTraj.x (2 * m))| = (ceUSeq (2 * m) + ceMAlt (2 * m)) * ceUSeq (2 * m) := by
    simp only [dotProduct, Fin.sum_univ_one, ceProblem_c, ceTraj_x]
    change |(-ceUSeq (2 * m) - ceMAlt (2 * m)) * (ceCubicKink (ceUSeq (2 * m)) - 0 ^ 2)| = _
    rw [ceCubicKink_eq_self_of_le (ceULimit_lt_ceUSeq (2 * m)).le, sq, mul_zero, sub_zero,
      show (-ceUSeq (2 * m) - ceMAlt (2 * m)) * ceUSeq (2 * m) =
        -((ceUSeq (2 * m) + ceMAlt (2 * m)) * ceUSeq (2 * m)) by ring, abs_neg]
    exact abs_of_nonneg (mul_nonneg (by positivity) hu_pos.le)
  rw [hdot]; dsimp [ceAltLevel]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private lemma ceAlt_odd_ls_iff (m : ℕ) {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    IsPenaltyLineSearchStep ceProblem (ceTraj.x (2 * m + 1)) (ceTraj.d (2 * m + 1))
      (fun _ ↦ ceAltPi (2 * m + 1)) (ceAltPi (2 * m + 1)) 1 b (1 / 2) ↔
      ceAltPi (2 * m + 1) * (max 0 (ceULimit - (1 - b) * ceUSeq (2 * m + 1))) ^ 3 ≤
        (1 / 4 : ℝ) * b * (ceUSeq (2 * m + 1)) ^ 2 := by
  have hπ_pos : 0 < ceAltPi (2 * m + 1) := by rw [ceAltPi_odd]; linarith [two_lt_ceAltLevel m]
  rw [isPenaltyLineSearchStep_iff_mul_of_pos _ _ _ _ hπ_pos, Fin.sum_univ_one,
    vecL1Norm_ceProblem_xk, vecL1Norm_ceProblem_step _ hb0 hb1, norm_sq_ceTraj_d,
    gradient_ceProblem_c_xk, ceTraj_d, inner_withLp_two]
  simp only [mul_zero, add_zero, mul_one]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private lemma ceCombined_ls_fail_of_sep {k m : ℕ} {b c1 c2 : ℝ} (hc1_le : c1 ≤ 1)
    (hc2_le : c2 ≤ 1) (hsep : (1 / 4 : ℝ) * ceBeta (2 * m + 1) ≤ ceULimit - (1 - b) * ceUSeq k) :
    ¬ ceAltLevel m * (max 0 (ceULimit - (1 - b) * ceUSeq k)) ^ 3 ≤
        c1 * ceUSeq k + (1 / 4 : ℝ) * c2 * (ceUSeq k) ^ 2 := by
  have hq_pos : 0 < (1 / 4 : ℝ) * ceBeta (2 * m + 1) := by linarith [ceBeta_pos (2 * m + 1)]
  have hcube_ge := pow_le_pow_left₀ hq_pos.le (hsep.trans (le_max_right 0 _)) 3
  have h1 := mul_lt_mul_of_pos_right (by dsimp [ceAltLevel]; linarith [ceUSeq_pos (2 * m)] :
    ceMAlt (2 * m) < ceAltLevel m) (pow_pos hq_pos 3)
  have h2 := mul_le_mul_of_nonneg_left hcube_ge
    (by linarith [two_lt_ceAltLevel m] : 0 ≤ ceAltLevel m)
  have hu_le1 := ceUSeq_le_one k; have hu_pos := ceUSeq_pos k
  have ht1 := mul_le_mul hc1_le hu_le1 hu_pos.le zero_le_one
  have ht2 := mul_le_mul hc2_le (pow_le_one₀ hu_pos.le hu_le1 : (ceUSeq k) ^ 2 ≤ 1)
    (sq_nonneg _) zero_le_one
  linarith [ceMAlt_even_mul_odd_ceBeta_cube m]

/-- `ceCombinedTraj` is a valid infinite-step combined bundle-restoration run on `ceProblem`. -/
theorem isCombinedBundleRun_ceCombinedTraj :
    IsCombinedBundleRun ceProblem stabCombinedThresholds ceCombinedTraj := by
  rw [isCombinedBundleRun_def]
  have hbase := isBundleRun_ceTraj; rw [isBundleRun_def] at hbase
  refine ⟨one_pos, le_rfl, one_pos, zero_le_one, hbase.2.2.1, fun k ↦ ?_⟩
  have hbk := hbase.2.2.2 k; have hser_k := hbk.2.2.2.2.2.2.1 (by simp)
  have hu_pos := ceUSeq_pos k
  have hkkt_k := (isBundleSubproblemKKT_iff _ _ _ _ _ _ _ _).1 hbk.2.2.2.1
  have hlin : ∀ j : Fin 1, ceProblem.c (ceTraj.x k) j +
      ⟪∇ (fun z ↦ ceProblem.c z j) (ceTraj.x k), ceTraj.d k⟫_ℝ = 0 := hkkt_k.2.2.2.2.2
  have hgx : ∀ t, ceCombinedTraj.g t = ceTraj.g t := fun t ↦ by rw [ceTraj_g]; rfl
  have hαx : ∀ t, ceCombinedTraj.α t = ceTraj.α t := fun t ↦ by rw [ceTraj_α]; rfl
  have hβx : ∀ t, ceCombinedTraj.β t = ceTraj.β t := fun t ↦ by rw [ceTraj_β]; rfl
  refine ⟨by rw [ceCombinedTraj_x, hgx]; exact hbk.1,
    by rw [hαx, ceTraj_α]; exact one_pos,
    by rw [ceCombinedTraj_d]; exact hbk.2.2.1,
    fun hinc ↦ False.elim
      (by rw [ceCombinedTraj_x] at hinc; exact hinc ⟨ceTraj.d k, hbk.2.2.2.1.feasible⟩),
    fun hmode ↦ ?_, fun hmode ↦ ?_⟩
  · obtain ⟨m, rfl⟩ : ∃ m, k = 2 * m := ⟨k / 2, by have := of_decide_eq_false hmode; omega⟩
    have hM_nn : 0 ≤ ceMAlt (2 * m) := (by norm_num : (0 : ℝ) ≤ 2).trans (two_le_ceMAlt (2 * m))
    have hlam_eq : ceCombinedTraj.lam (2 * m) = fun _ ↦ -ceUSeq (2 * m) - ceMAlt (2 * m) := by
      ext; simp [ceCombinedTraj]
    have hnorm_lam : ‖ceCombinedTraj.lam (2 * m)‖ = ceUSeq (2 * m) + ceMAlt (2 * m) := by
      rw [hlam_eq, norm_const_fin_one,
        show -ceUSeq (2 * m) - ceMAlt (2 * m) = -(ceUSeq (2 * m) + ceMAlt (2 * m)) by ring,
        abs_neg, abs_of_nonneg (by positivity)]
    have hθ_succ : ceCombinedTraj.θ (2 * m + 1) = ceAltLevel m := by
      change ceAltLevel ((2 * m) / 2) = ceAltLevel m; simp
    have hπ_succ : ceCombinedTraj.π (2 * m + 1) = ceAltLevel m := ceAltPi_odd m
    refine ⟨?_, ?_, ?_,
      fun _ ↦ ⟨2 * (2 * m + 2), by rw [hβx, ceTraj_β, ceBeta_def], ?_, fun i hi ↦ ?_⟩,
      fun _ ↦ ?_, Bool.noConfusion⟩
    · rw [isBundleSubproblemKKT_iff]
      refine ⟨?_, fun _ ↦ by simp [ceCombinedTraj], fun i ↦ ?_,
        fun j ↦ by simp only [ceCombinedTraj]; rw [mul_eq_zero]; right; exact hlin j,
        fun i ↦ ?_, fun j ↦ by simpa [ceCombinedTraj] using hlin j⟩
      · rw [Fin.sum_univ_one]
        change 0 + (1 : ℝ) • ceTraj.d (2 * m) -
            ceCombinedTraj.lam (2 * m) 0 • ∇ (fun z ↦ ceProblem.c z 0) (ceTraj.x (2 * m)) -
            ceCombinedTraj.zetaL (2 * m) + 0 = 0
        rw [gradient_ceProblem_c_xk]; ext i; fin_cases i <;> simp [ceCombinedTraj, ceTraj_d]
      · fin_cases i <;> simp [ceCombinedTraj, ceTraj_d, ceTraj_x]
      · revert i; rw [Fin.forall_fin_two]; refine ⟨?_, by simp [ceCombinedTraj, ceTraj_d, ceTraj_x]⟩
        have hzeta0 : ceCombinedTraj.zetaL (2 * m) 0 = ceMAlt (2 * m) := by simp [ceCombinedTraj]
        rw [hzeta0]
        refine ⟨hM_nn, le_rfl, ?_, ?_⟩
        · rw [ceCombinedTraj_d, ceCombinedTraj_x, ceTraj_d, ceTraj_x]
          change 0 ≤ -ceUSeq (2 * m) - -ceUSeq (2 * m); linarith
        · rw [ceProblem_xUpper, ceCombinedTraj_d, ceCombinedTraj_x, ceTraj_d, ceTraj_x]
          change 0 ≤ (2 : ℝ) - ceUSeq (2 * m) - -ceUSeq (2 * m); linarith
    · rw [hθ_succ, stabCombinedThresholds_base, ceThresholds_ηgm, ceThresholds_γ, one_mul,
        hnorm_lam]
      cases m with
      | zero =>
          simp only [Nat.mul_zero, lt_self_iff_false, false_and, ↓reduceIte]
          change ceAltLevel 0 = max 0 (ceUSeq 0 + ceMAlt 0 + 1)
          rw [max_eq_right (by linarith [two_lt_ceAltLevel 0])]; rfl
      | succ r =>
          have hcond : 0 < 2 * (r + 1) ∧
              ceCombinedTraj.inRestoration (2 * (r + 1) - 1) = true :=
            ⟨by omega, by
              rw [ceCombinedTraj_inRestoration, show 2 * (r + 1) - 1 = 2 * r + 1 by omega]
              exact decide_eq_true (by omega)⟩
          simp only [hcond, and_self, ↓reduceIte]
          change ceAltLevel (r + 1) = max (ceAltPi (2 * (r + 1))) (ceAltLevel (r + 1))
          rw [ceAltPi_even_succ r, max_eq_right (ceAltLevel_add_one_lt_succ r).le]
    · rw [hπ_succ, hθ_succ]
      cases m with
      | zero => rw [ceCombinedTraj_π_zero, max_eq_right (by linarith [two_lt_ceAltLevel 0])]
      | succ r =>
          change ceAltLevel (r + 1) = max (ceAltPi (2 * (r + 1))) (ceAltLevel (r + 1))
          rw [ceAltPi_even_succ r, max_eq_right (ceAltLevel_add_one_lt_succ r).le]
    · rw [hθ_succ, hlam_eq, stabCombinedThresholds_base, ceThresholds_ηgm, ceThresholds_ηβ]
      change IsAltBundleLineSearchStep ceProblem (ceTraj.x (2 * m)) (ceTraj.d (2 * m))
        (fun _ ↦ -ceUSeq (2 * m) - ceMAlt (2 * m)) (ceAltLevel m) 1 (ceBeta (2 * m)) 1 (1 / 2)
      rw [ceAlt_even_ls_iff m (ceBeta_pos (2 * m)).le (ceBeta_lt_one (2 * m)).le,
        show (1 - ceBeta (2 * m)) * ceUSeq (2 * m) = ceUSeq (2 * m + 1) from
          (ceUSeq_succ (2 * m)).symm,
        max_eq_left (sub_nonpos.2 (ceULimit_lt_ceUSeq (2 * m + 1)).le)]
      nlinarith [ceBeta_pos (2 * m), hu_pos]
    · rw [hθ_succ, hlam_eq, stabCombinedThresholds_base, ceThresholds_ηgm, ceThresholds_ηβ]
      let b : ℝ := (1 / 2 : ℝ) ^ i
      change ¬ IsAltBundleLineSearchStep ceProblem (ceTraj.x (2 * m)) (ceTraj.d (2 * m))
        (fun _ ↦ -ceUSeq (2 * m) - ceMAlt (2 * m)) (ceAltLevel m) 1 b 1 (1 / 2)
      have hb1 : b ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      rw [ceAlt_even_ls_iff m (by positivity) hb1]
      have hsep : (1 / 4 : ℝ) * ceBeta (2 * m + 1) ≤ ceULimit - (1 - b) * ceUSeq (2 * m) := by
        have hbeta : ceBeta (2 * m + 1) ≤ ceBeta (2 * m) := by
          rw [ceBeta_eq_quarter_pow, ceBeta_eq_quarter_pow]
          exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        linarith [halving_step_le_ceULimit_sub hi]
      exact ceCombined_ls_fail_of_sep hb1 hb1 hsep
    · rw [ceCombinedTraj_x, hgx, ceCombinedTraj_d, hαx, hβx, stabCombinedThresholds_base]
      exact ⟨hser_k.1, hser_k.2.1, hser_k.2.2.1, by rw [hαx]; exact hser_k.2.2.2⟩
  · have hpar : k % 2 = 1 := of_decide_eq_true hmode
    obtain ⟨m, rfl⟩ : ∃ m, k = 2 * m + 1 := ⟨k / 2, by omega⟩
    have hπ_eq : ceAltPi (2 * m + 1) = ceAltLevel m := ceAltPi_odd m
    have hθ_eq : ceAltTheta (2 * m + 1) = ceAltLevel m := by
      change ceAltLevel ((2 * m) / 2) = ceAltLevel m; simp
    have hπ_gt2 : 2 < ceAltPi (2 * m + 1) := hπ_eq ▸ two_lt_ceAltLevel m
    have hlam_eq : ceCombinedTraj.lam (2 * m + 1) = fun _ ↦ ceAltPi (2 * m + 1) := by
      ext; simp [ceCombinedTraj, hpar]
    refine ⟨?_, ?_, ?_,
      fun _ ↦ ⟨2 * ((2 * m + 1) + 2), by rw [hβx, ceTraj_β, ceBeta_def], ?_, fun i hi ↦ ?_⟩,
      fun _ ↦ ?_, Bool.noConfusion⟩
    · rw [isPenaltySubproblemKKT_iff]
      have hres : ∀ j : Fin 1, ceProblem.c (ceTraj.x (2 * m + 1)) j +
          ⟪∇ (fun z ↦ ceProblem.c z j) (ceTraj.x (2 * m + 1)), ceTraj.d (2 * m + 1)⟫_ℝ -
          0 + 0 = 0 := fun j ↦ by rw [sub_zero, add_zero]; exact hlin j
      refine ⟨?_, fun j ↦ by simp only [ceCombinedTraj]; rw [mul_eq_zero]; right; exact hres j,
        fun j ↦ by simpa [ceCombinedTraj] using hres j, fun _ ↦ by simp [ceCombinedTraj],
        fun i ↦ ?_, fun i ↦ ?_, fun _ ↦ by simp [ceCombinedTraj, hpar],
        fun _ ↦ by simp only [ceCombinedTraj, hpar, ↓reduceIte]; ring,
        fun _ ↦ by simp [ceCombinedTraj],
        fun _ ↦ by
          simp only [ceCombinedTraj, hpar, ↓reduceIte, Pi.zero_apply]
          exact ⟨le_rfl, le_rfl, le_rfl, by linarith⟩⟩
      · rw [Fin.sum_univ_one]
        change 0 + (1 : ℝ) • ceTraj.d (2 * m + 1) +
            ceCombinedTraj.lam (2 * m + 1) 0 •
              ∇ (fun z ↦ ceProblem.c z 0) (ceTraj.x (2 * m + 1)) -
            ceCombinedTraj.zetaL (2 * m + 1) + 0 = 0
        rw [gradient_ceProblem_c_xk]
        ext i; revert i; rw [Fin.forall_fin_two]
        refine ⟨?_, by simp [ceCombinedTraj, hpar, ceTraj_d]⟩
        simp only [ceCombinedTraj, hpar, ↓reduceIte, PiLp.add_apply, PiLp.sub_apply,
          PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul, one_mul, zero_add, add_zero, ceTraj_d,
          Matrix.cons_val_zero]
        ring
      · fin_cases i <;> simp [ceCombinedTraj, ceTraj_d, ceTraj_x]
      · revert i; rw [Fin.forall_fin_two]; refine ⟨?_, by simp [ceCombinedTraj, ceTraj_d, ceTraj_x]⟩
        have hzeta0 : ceCombinedTraj.zetaL (2 * m + 1) 0 =
            ceAltPi (2 * m + 1) - ceUSeq (2 * m + 1) := by simp [ceCombinedTraj, hpar]
        rw [hzeta0]
        refine ⟨le_rfl, by linarith [ceUSeq_le_one (2 * m + 1)], ?_, ?_⟩
        · rw [ceCombinedTraj_d, ceCombinedTraj_x, ceTraj_d, ceTraj_x]
          change 0 ≤ -ceUSeq (2 * m + 1) + ceUSeq (2 * m + 1); linarith
        · rw [ceProblem_xUpper, ceCombinedTraj_d, ceCombinedTraj_x, ceTraj_d, ceTraj_x]
          change 0 ≤ (2 : ℝ) - ceUSeq (2 * m + 1) - -ceUSeq (2 * m + 1); linarith
    · rw [hlam_eq, norm_const_fin_one, abs_of_pos (by linarith), stabCombinedThresholds_γf]
      change ceAltPi (2 * (m + 1)) =
        max (ceAltPi (2 * m + 1)) (max (ceAltTheta (2 * m + 1)) (ceAltPi (2 * m + 1) + 1))
      rw [ceAltPi_even_succ m, hπ_eq, hθ_eq, max_eq_right (le_max_of_le_right (by linarith)),
        max_eq_right (by linarith)]
    · change ceAltLevel ((2 * m + 1) / 2) = ceAltTheta (2 * m + 1)
      rw [show (2 * m + 1) / 2 = m by omega, hθ_eq]
    · rw [hlam_eq, stabCombinedThresholds_base, ceThresholds_ηβ]
      change IsPenaltyLineSearchStep ceProblem (ceTraj.x (2 * m + 1)) (ceTraj.d (2 * m + 1))
        (fun _ ↦ ceAltPi (2 * m + 1)) (ceAltPi (2 * m + 1)) 1 (ceBeta (2 * m + 1)) (1 / 2)
      rw [ceAlt_odd_ls_iff m (ceBeta_pos (2 * m + 1)).le (ceBeta_lt_one (2 * m + 1)).le,
        show (1 - ceBeta (2 * m + 1)) * ceUSeq (2 * m + 1) = ceUSeq (2 * m + 2) from
          (ceUSeq_succ (2 * m + 1)).symm,
        max_eq_left (sub_nonpos.2 (ceULimit_lt_ceUSeq (2 * m + 2)).le)]
      nlinarith [ceBeta_pos (2 * m + 1), sq_pos_of_pos hu_pos]
    · rw [hlam_eq, stabCombinedThresholds_base, ceThresholds_ηβ]
      let b : ℝ := (1 / 2 : ℝ) ^ i
      change ¬ IsPenaltyLineSearchStep ceProblem (ceTraj.x (2 * m + 1)) (ceTraj.d (2 * m + 1))
        (fun _ ↦ ceAltPi (2 * m + 1)) (ceAltPi (2 * m + 1)) 1 b (1 / 2)
      have hb1 : b ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      rw [ceAlt_odd_ls_iff m (by positivity) hb1, hπ_eq]
      have hfail := ceCombined_ls_fail_of_sep (zero_le_one : (0 : ℝ) ≤ 1) hb1
        (by linarith [halving_step_le_ceULimit_sub hi] :
          (1 / 4 : ℝ) * ceBeta (2 * m + 1) ≤ ceULimit - (1 - b) * ceUSeq (2 * m + 1))
      simpa only [zero_mul, zero_add] using hfail
    · rw [ceCombinedTraj_x, hgx, ceCombinedTraj_d, hαx, hβx]
      rw [ceThresholds_ηlp, ceThresholds_ηlm, ceThresholds_ηgp, ceThresholds_ηgm] at hser_k
      exact ⟨hser_k.1, hser_k.2.1, hser_k.2.2.1, by rw [hαx]; exact hser_k.2.2.2⟩

/-- Consistency restoration is invoked infinitely often along `ceCombinedTraj`. -/
theorem infinite_inRestoration_ceCombinedTraj :
    {k : ℕ | ceCombinedTraj.inRestoration k = true}.Infinite :=
  Set.infinite_of_injective_forall_mem (f := fun m : ℕ ↦ 2 * m + 1)
    (fun _ _ (h : _ = _) ↦ by dsimp only at h; omega) fun m ↦ by simp

/-- Normal bundle mode is also invoked infinitely often along `ceCombinedTraj`. -/
theorem infinite_not_inRestoration_ceCombinedTraj :
    {k : ℕ | ceCombinedTraj.inRestoration k = false}.Infinite :=
  Set.infinite_of_injective_forall_mem (f := fun m : ℕ ↦ 2 * m)
    (fun _ _ (h : _ = _) ↦ by dsimp only at h; omega) fun m ↦ by simp

/-- Divergence `ceCombinedTraj.π k → +∞` of the restoration penalty parameter along
`ceCombinedTraj`. -/
theorem tendsto_ceCombinedTraj_π_atTop : Tendsto ceCombinedTraj.π atTop atTop :=
  tendsto_atTop_mono (fun k ↦ by
    cases k with
    | zero => simp
    | succ r =>
        change ((r + 1 : ℕ) : ℝ) ≤
          if r % 2 = 0 then ceAltLevel (r / 2) else ceAltLevel (r / 2) + 1
        have hge : ceAltLevel (r / 2) ≤
            (if r % 2 = 0 then ceAltLevel (r / 2) else ceAltLevel (r / 2) + 1) := by
          split_ifs <;> linarith
        have hpow : (64 : ℝ) ^ (r + 1) ≤ (64 : ℝ) ^ (2 * (r / 2) + 4) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        have hcast := natCast_le_sixty_four_pow (r + 1)
        have hlt : ((r + 1 : ℕ) : ℝ) ≤ ceAltLevel (r / 2) := by
          dsimp [ceAltLevel]; rw [ceMAlt_def]; linarith [ceUSeq_pos (2 * (r / 2))]
        exact hlt.trans hge) tendsto_natCast_atTop_atTop

/-- Non-stabilization of `ceCombinedTraj.π`: for no index `k` does `π t = π k` hold for all `t ≥ k`.
-/
theorem not_exists_eventually_const_ceCombinedTraj_π :
    ¬ ∃ k : ℕ, ∀ t ≥ k, ceCombinedTraj.π t = ceCombinedTraj.π k := by
  rintro ⟨k, hk⟩
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
    (tendsto_ceCombinedTraj_π_atTop.eventually_gt_atTop (ceCombinedTraj.π k))
  exact (hN (max k N) (le_max_right k N)).ne' (hk (max k N) (le_max_left k N))

/-- Headline counterexample witness for infinite-restoration combined runs under ordinary
accumulation-point `HasLICQ`: on `ceProblem`, `ceCombinedTraj` invokes both normal and
consistency-restoration modes infinitely often and satisfies `HasLICQ` at every accumulation point
of `ceCombinedTraj.x`, yet `ceCombinedTraj.π k → +∞` (never stabilizing) and `ceCombinedTraj.x`
accumulates at `ceLimit`, which is neither feasible nor a Clarke KKT point. -/
theorem counterexample_lemma_bounded_penalty_and_theorem_consistency_bounded :
    IsUpperC2OnBox ceProblem.xUpper 1 0 ceProblem.r ∧
    (∃ Hc ≥ 0, ceProblem.HasBoundedConstraintHessian Hc) ∧
    ceProblem.feasibleSet.Nonempty ∧
    IsCompact ceProblem.feasibleSet ∧
    (∀ x ∈ ceProblem.feasibleSet,
      ceProblem.toNonlinearProgram.HasLICQ x ∧ ceProblem.IsCalmAt x) ∧
    IsCombinedBundleRun ceProblem stabCombinedThresholds ceCombinedTraj ∧
    {k : ℕ | ceCombinedTraj.inRestoration k = true}.Infinite ∧
    {k : ℕ | ceCombinedTraj.inRestoration k = false}.Infinite ∧
    (∀ xBar, MapClusterPt xBar atTop ceCombinedTraj.x →
      ceProblem.toNonlinearProgram.HasLICQ xBar) ∧
    Tendsto ceCombinedTraj.π atTop atTop ∧
    ¬ (∃ k : ℕ, ∀ t ≥ k, ceCombinedTraj.π t = ceCombinedTraj.π k) ∧
    MapClusterPt ceLimit atTop ceCombinedTraj.x ∧
    ¬ ceProblem.IsFeasible ceLimit ∧
    ¬ ceProblem.IsClarkeKKTPoint ceLimit :=
  ⟨isUpperC2OnBox_ceProblem, exists_hasBoundedConstraintHessian_ceProblem,
    nonempty_feasibleSet_ceProblem, isCompact_feasibleSet_ceProblem,
    fun _ hx ↦ hasLICQ_and_isCalmAt_of_mem_feasibleSet_ceProblem hx,
    isCombinedBundleRun_ceCombinedTraj, infinite_inRestoration_ceCombinedTraj,
    infinite_not_inRestoration_ceCombinedTraj,
    fun _ hx ↦ hasLICQ_of_mapClusterPt_ceTraj_x (by simpa using hx),
    tendsto_ceCombinedTraj_π_atTop, not_exists_eventually_const_ceCombinedTraj_π,
    by simpa using mapClusterPt_ceLimit_ceTraj_x, not_isFeasible_ceLimit,
    not_isClarkeKKTPoint_ceLimit⟩

end CombinedCounterexamples

end Papers.arxiv_2204_09631
