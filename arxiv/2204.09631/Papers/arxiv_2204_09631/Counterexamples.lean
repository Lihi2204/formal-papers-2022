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

public import Papers.arxiv_2204_09631.Examples
public import Papers.arxiv_2204_09631.Problem
public import Papers.arxiv_2204_09631.Subdifferential

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Counterexamples for Multiplier Boundedness, KKT Accumulation, and $C^1$ Examples

This module constructs:

1. An explicit two-variable, single-equality box-constrained problem
   `ceProblem : BoxEqProblem 2 1` on `EuclideanSpace ℝ (Fin 2)` together with an infinite-step
   execution `ceTraj : BundleTrajectory 2 1` of the simplified bundle method (`IsBundleRun`) that
   satisfies all standing and local assumptions of `arXiv:2204.09631v1` while exhibiting:
   - **Unbounded subproblem multipliers and non-stabilizing exact penalty parameters**:
     `‖ceTraj.lam k‖ → ∞`, `‖ceTraj.zetaL k‖ → ∞`, and `ceTraj.θ k → ∞` as `k → ∞`, even though
     the linear independence constraint qualification (`HasLICQ`) holds at the unique accumulation
     point `ceLimit` of `ceTraj.x` (as well as at every feasible point of `ceProblem`).
   - **Infeasible, non-KKT serious-step accumulation**:
     `ceTraj.x k → ceLimit = (ceULimit, 0)` with `ceProblem.c ceLimit 0 = ceULimit > 3 / 4`, so
     the unique accumulation point violates equality feasibility and is not a Clarke KKT point.
2. Direct counterexamples showing that instantiating the synthetic two-stage problems of
   `Examples.tex` (`example1BoxProblem`, `example2BoxProblem`) with the globally $C^1$ function
   `c1NotUpperC2Fn` (`t ↦ max 0 t * Real.sqrt t`) fails `IsUpperC2OnBox` for every curvature and
   Lipschitz constant (`not_isUpperC2OnBox_example1BoxProblem_c1NotUpperC2Fn`,
   `not_isUpperC2OnBox_example2BoxProblem_c1NotUpperC2Fn`).

Mathematically, in the quadratic subproblem KKT conditions (`IsBundleSubproblemKKT`), bound
complementarity `zetaL_i * (x_k + d_k)_i = 0` is active at the **trial point** `x_k + d_k` rather
than at the **serious point** `x_k`. Along `x_k = (u_k, 0)` with `d_k = (-u_k, 0)`, the trial point
`x_k + d_k = (0, 0)` activates the lower bound `x_0 ≥ 0` whose unit normal `e_0` is colinear with
`∇ c_0(x_k) = e_0`, permitting arbitrarily large canceling multipliers `lam_k` and `zetaL_k`;
meanwhile, rapidly geometrically decaying backtracking step sizes `β_k = (1 / 2) ^ (2 * (k + 2))`
keep the serious iterates strictly bounded away from `x_0 = 0` (`ceULimit > 3 / 4`), where only
`x_1 ≥ 0` (`e_1`) is active and `{∇ c_0(ceLimit), e_1} = {e_0, e_1}` satisfies LICQ. Because the
linearized subproblem is feasible at every iteration, zero consistency-restoration steps are
invoked.

## Main declarations

- **Step-size schedule and serious-coordinate limit**:
  `Papers.«arxiv-2204.09631».ceBeta`, `Papers.«arxiv-2204.09631».ceUSeq`,
  `Papers.«arxiv-2204.09631».strictAnti_ceUSeq`,
  `Papers.«arxiv-2204.09631».three_quarters_lt_ceUSeq`, `Papers.«arxiv-2204.09631».ceULimit`,
  `Papers.«arxiv-2204.09631».tendsto_ceUSeq`,
  `Papers.«arxiv-2204.09631».three_quarters_lt_ceULimit`,
  `Papers.«arxiv-2204.09631».ceULimit_lt_one`, `Papers.«arxiv-2204.09631».ceULimit_lt_ceUSeq`,
  `Papers.«arxiv-2204.09631».halving_step_le_ceULimit_sub`.
- **$C^2$ cubic-kink constraint and problem verification**:
  `Papers.«arxiv-2204.09631».ceCubicKink`, `Papers.«arxiv-2204.09631».contDiff_ceCubicKink`,
  `Papers.«arxiv-2204.09631».ceProblem`, `Papers.«arxiv-2204.09631».nonempty_feasibleSet_ceProblem`,
  `Papers.«arxiv-2204.09631».isCompact_feasibleSet_ceProblem`,
  `Papers.«arxiv-2204.09631».hasLICQ_and_isCalmAt_of_mem_feasibleSet_ceProblem`,
  `Papers.«arxiv-2204.09631».isUpperC2OnBox_ceProblem`,
  `Papers.«arxiv-2204.09631».contDiff_ceProblem_c`,
  `Papers.«arxiv-2204.09631».exists_hasBoundedConstraintHessian_ceProblem`.
- **Valid infinite-step bundle execution**:
  `Papers.«arxiv-2204.09631».ceThresholds`, `Papers.«arxiv-2204.09631».ceM`,
  `Papers.«arxiv-2204.09631».ceTraj`, `Papers.«arxiv-2204.09631».isBundleRun_ceTraj`.
- **Accumulation analysis and headline counterexample theorems**:
  `Papers.«arxiv-2204.09631».ceLimit`, `Papers.«arxiv-2204.09631».tendsto_ceTraj_x`,
  `Papers.«arxiv-2204.09631».mapClusterPt_ceTraj_x_iff`,
  `Papers.«arxiv-2204.09631».hasLICQ_ceLimit`,
  `Papers.«arxiv-2204.09631».hasLICQ_of_mapClusterPt_ceTraj_x`,
  `Papers.«arxiv-2204.09631».tendsto_norm_ceTraj_lam_atTop`,
  `Papers.«arxiv-2204.09631».tendsto_norm_ceTraj_zetaL_atTop`,
  `Papers.«arxiv-2204.09631».tendsto_ceTraj_θ_atTop`,
  `Papers.«arxiv-2204.09631».not_exists_eventually_const_ceTraj_θ`,
  `Papers.«arxiv-2204.09631».not_isFeasible_ceLimit`,
  `Papers.«arxiv-2204.09631».not_isClarkeKKTPoint_ceLimit`,
  `Papers.«arxiv-2204.09631».counterexample_lemma_bounded_lp`,
  `Papers.«arxiv-2204.09631».counterexample_theorem_simp_KKT`.
- **$C^1$ non-upper-$C^2$ refutations for Examples 1 and 2**:
  `Papers.«arxiv-2204.09631».not_isUpperC2OnBox_example1BoxProblem_c1NotUpperC2Fn`,
  `Papers.«arxiv-2204.09631».not_isUpperC2OnBox_example2BoxProblem_c1NotUpperC2Fn`.

## Source correspondence

Anchored to `arXiv:2204.09631v1`, `Sections_journal/Algorithm2.tex` and
`Sections_journal/Examples.tex`:
- Lemma 3.7 (lines 678–713): examined by `counterexample_lemma_bounded_lp`.
- Theorem 3.8 (lines 716–779) and Theorem 3.15 (lines 1588–1593, with zero
  consistency-restoration invocations): examined by `counterexample_theorem_simp_KKT`.
- `Examples.tex` (lines 17–22 and 66–72): examined by
  `not_isUpperC2OnBox_example1BoxProblem_c1NotUpperC2Fn` and
  `not_isUpperC2OnBox_example2BoxProblem_c1NotUpperC2Fn`.

## Formalization notes

In `arXiv:2204.09631v1` (`Sections_journal/Algorithm2.tex`), Lemma 3.7 assumes LICQ
at accumulation points `\bar{x}` of `{x_k}` and treats the subproblem bound multipliers as
supported on bounds active at `\bar{x}`, whereas Eq. (3.10) enforces bound
complementarity at the trial point `x_k + d_k`. When `‖d_k‖` does not vanish, bounds active at
`x_k + d_k` need not be active at `\bar{x}`, allowing `‖λ^{k+1}‖_∞`, `‖ζ_l^{k+1}‖`, and `θ_k` to
diverge (`counterexample_lemma_bounded_lp`) and allowing `x_k` to converge via summable line-search
steps `β_k` to an infeasible point satisfying LICQ (`counterexample_theorem_simp_KKT`). Adding a
trial-point active-set qualification (or `d_k → 0` / boundedness of `θ_k`) restores both results;
see `Papers/arxiv_2204_09631/BundleConvergence.lean` and `README.md#formalization-notes`.

Likewise, `Sections_journal/Examples.tex` (lines 17–22 and 66–72) assumes only $C^1$ regularity
for the first-stage term `f`; instantiating `example1BoxProblem` and `example2BoxProblem` with
`c1NotUpperC2Fn` refutes `IsUpperC2OnBox` for every `(C, L)`.
-/

public section

open Filter Set
open scoped Topology BigOperators Gradient InnerProductSpace ContDiff NNReal

namespace Papers.arxiv_2204_09631

open Optimization VariationalAnalysis NonsmoothOptimization

/-! ### 1. Geometric Step-Size Schedule `ceBeta`, Sequence `ceUSeq`, and Limit `ceULimit` -/

section StepSequence

/-- Dyadic backtracking step-size schedule `(1 / 2) ^ (2 * (k + 2)) = (1 / 4) ^ (k + 2)`. -/
noncomputable def ceBeta (k : ℕ) : ℝ := (1 / 2 : ℝ) ^ (2 * (k + 2))

/-- Definitional unfolding of `ceBeta`. -/
theorem ceBeta_def (k : ℕ) : ceBeta k = (1 / 2 : ℝ) ^ (2 * (k + 2)) := by rfl

/-- Base-`1/4` representation `ceBeta k = (1 / 4) ^ (k + 2)`. -/
theorem ceBeta_eq_quarter_pow (k : ℕ) : ceBeta k = (1 / 4 : ℝ) ^ (k + 2) := by
  rw [ceBeta_def, pow_mul]; norm_num

/-- Strict positivity `0 < ceBeta k` for every iteration `k`. -/
theorem ceBeta_pos (k : ℕ) : 0 < ceBeta k := by
  rw [ceBeta_def]; positivity

/-- Upper bound `ceBeta k ≤ 1 / 16` for every iteration `k`. -/
theorem ceBeta_le_one_sixteenth (k : ℕ) : ceBeta k ≤ 1 / 16 := by
  rw [ceBeta_eq_quarter_pow]
  calc (1 / 4 : ℝ) ^ (k + 2)
      ≤ (1 / 4 : ℝ) ^ 2 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    _ = 1 / 16 := by norm_num

/-- Strict upper bound `ceBeta k < 1` for every iteration `k`. -/
theorem ceBeta_lt_one (k : ℕ) : ceBeta k < 1 :=
  (ceBeta_le_one_sixteenth k).trans_lt (by norm_num)

/-- Multiplicative serious-step first-coordinate sequence `u_0 = 1`,
`u_{k+1} = (1 - ceBeta k) * u_k`. -/
noncomputable def ceUSeq : ℕ → ℝ
  | 0 => 1
  | k + 1 => (1 - ceBeta k) * ceUSeq k

@[simp, grind =] theorem ceUSeq_zero : ceUSeq 0 = 1 := by rfl
@[simp, grind =] theorem ceUSeq_succ (k : ℕ) : ceUSeq (k + 1) = (1 - ceBeta k) * ceUSeq k := by
  rfl

/-- Strict positivity `0 < ceUSeq k` for all `k : ℕ`. -/
theorem ceUSeq_pos (k : ℕ) : 0 < ceUSeq k := by
  induction k with
  | zero => simp
  | succ k ih => rw [ceUSeq_succ]; exact mul_pos (sub_pos.2 (ceBeta_lt_one k)) ih

/-- The sequence `ceUSeq` is strictly decreasing. -/
theorem strictAnti_ceUSeq : StrictAnti ceUSeq :=
  strictAnti_nat_of_succ_lt fun k ↦ by
    rw [ceUSeq_succ]
    nlinarith [ceUSeq_pos k, ceBeta_pos k]

/-- Upper bound `ceUSeq k ≤ 1` for all `k : ℕ`. -/
theorem ceUSeq_le_one (k : ℕ) : ceUSeq k ≤ 1 :=
  ceUSeq_zero ▸ strictAnti_ceUSeq.antitone (Nat.zero_le k)

private lemma ceUSeq_add_ge_mul_one_sub_sum (a N : ℕ) :
    ceUSeq a * (1 - ∑ t ∈ Finset.range N, ceBeta (a + t)) ≤ ceUSeq (a + N) := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [Finset.sum_range_succ, ← Nat.add_assoc, ceUSeq_succ]
      have h1 : 0 < 1 - ceBeta (a + N) := sub_pos.2 (ceBeta_lt_one (a + N))
      have hmul := mul_le_mul_of_nonneg_left ih h1.le
      have hsum_nn : 0 ≤ ∑ t ∈ Finset.range N, ceBeta (a + t) :=
        Finset.sum_nonneg fun t _ ↦ (ceBeta_pos (a + t)).le
      have hprod_nn : 0 ≤ ceUSeq a * ceBeta (a + N) * ∑ t ∈ Finset.range N, ceBeta (a + t) :=
        mul_nonneg (mul_nonneg (ceUSeq_pos a).le (ceBeta_pos (a + N)).le) hsum_nn
      linarith

private lemma sum_quarter_pow_le (N : ℕ) :
    ∑ t ∈ Finset.range N, (1 / 4 : ℝ) ^ t ≤ 4 / 3 := by
  have htel : (3 / 4 : ℝ) * ∑ t ∈ Finset.range N, (1 / 4 : ℝ) ^ t = 1 - (1 / 4 : ℝ) ^ N := by
    induction N with
    | zero => simp
    | succ N ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ]; ring
  have hpow_nn : 0 ≤ (1 / 4 : ℝ) ^ N := by positivity
  linarith

private lemma sum_ceBeta_le (a N : ℕ) :
    ∑ t ∈ Finset.range N, ceBeta (a + t) ≤ (1 / 3 : ℝ) * (1 / 4 : ℝ) ^ (a + 1) := by
  have hfac : ∑ t ∈ Finset.range N, ceBeta (a + t) =
      (1 / 4 : ℝ) ^ (a + 2) * ∑ t ∈ Finset.range N, (1 / 4 : ℝ) ^ t := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [ceBeta_eq_quarter_pow, show a + t + 2 = (a + 2) + t by omega, pow_add]
  rw [hfac]
  calc (1 / 4 : ℝ) ^ (a + 2) * ∑ t ∈ Finset.range N, (1 / 4 : ℝ) ^ t
      ≤ (1 / 4 : ℝ) ^ (a + 2) * (4 / 3 : ℝ) :=
        mul_le_mul_of_nonneg_left (sum_quarter_pow_le N) (by positivity)
    _ = (1 / 3 : ℝ) * (1 / 4 : ℝ) ^ (a + 1) := by
        rw [show a + 2 = (a + 1) + 1 by omega, pow_succ]; ring

/-- Uniform positive lower bound `3 / 4 < ceUSeq k` for all `k : ℕ`. -/
theorem three_quarters_lt_ceUSeq (k : ℕ) : (3 / 4 : ℝ) < ceUSeq k := by
  have hge := ceUSeq_add_ge_mul_one_sub_sum 0 k
  have hsum := sum_ceBeta_le 0 k
  simp only [Nat.zero_add, ceUSeq_zero, one_mul] at hge hsum
  linarith

private lemma bddBelow_range_ceUSeq : BddBelow (Set.range ceUSeq) :=
  ⟨3 / 4, by rintro _ ⟨k, rfl⟩; exact (three_quarters_lt_ceUSeq k).le⟩

/-- Positive limit `⨅ k : ℕ, ceUSeq k` of the serious-step first-coordinate sequence `ceUSeq`. -/
noncomputable def ceULimit : ℝ := ⨅ k : ℕ, ceUSeq k

/-- Definitional unfolding of `ceULimit`. -/
theorem ceULimit_def : ceULimit = ⨅ k : ℕ, ceUSeq k := by rfl

/-- Convergence `ceUSeq k → ceULimit` as `k → ∞`. -/
theorem tendsto_ceUSeq : Filter.Tendsto ceUSeq Filter.atTop (𝓝 ceULimit) :=
  ceULimit_def ▸ tendsto_atTop_ciInf strictAnti_ceUSeq.antitone bddBelow_range_ceUSeq

/-- Strict lower bound `3 / 4 < ceULimit`. -/
theorem three_quarters_lt_ceULimit : (3 / 4 : ℝ) < ceULimit := by
  have hle : (11 / 12 : ℝ) ≤ ceULimit := by
    rw [ceULimit_def]
    refine le_ciInf fun k ↦ ?_
    have hge := ceUSeq_add_ge_mul_one_sub_sum 0 k
    have hsum := sum_ceBeta_le 0 k
    simp only [Nat.zero_add, ceUSeq_zero, one_mul] at hge hsum
    linarith
  linarith

/-- Every iterate `ceUSeq k` lies strictly above its limit `ceULimit`. -/
theorem ceULimit_lt_ceUSeq (k : ℕ) : ceULimit < ceUSeq k := by
  rw [ceULimit_def]
  exact (ciInf_le bddBelow_range_ceUSeq (k + 1)).trans_lt (strictAnti_ceUSeq (Nat.lt_succ_self k))

/-- Strict upper bound `ceULimit < 1`. -/
theorem ceULimit_lt_one : ceULimit < 1 :=
  ceUSeq_zero ▸ ceULimit_lt_ceUSeq 0

private lemma one_sub_four_thirds_ceBeta_mul_le_ceULimit (k : ℕ) :
    (1 - (4 / 3 : ℝ) * ceBeta k) * ceUSeq k ≤ ceULimit := by
  rw [ceULimit_def]
  refine le_ciInf fun m ↦ ?_
  rcases le_or_gt m k with hmk | hkm
  · have hm := strictAnti_ceUSeq.antitone (Nat.le_succ_of_le hmk)
    rw [ceUSeq_succ] at hm
    nlinarith [(ceBeta_pos k).le, (ceUSeq_pos k).le]
  · obtain ⟨N, rfl⟩ : ∃ N, m = (k + 1) + N := ⟨m - (k + 1), by omega⟩
    have hge := ceUSeq_add_ge_mul_one_sub_sum (k + 1) N
    have hsum : ∑ t ∈ Finset.range N, ceBeta (k + 1 + t) ≤ (1 / 3 : ℝ) * ceBeta k := by
      simpa [ceBeta_eq_quarter_pow] using sum_ceBeta_le (k + 1) N
    have hstep := mul_le_mul_of_nonneg_left (by linarith : 1 - (1 / 3 : ℝ) * ceBeta k ≤
      1 - ∑ t ∈ Finset.range N, ceBeta (k + 1 + t)) (ceUSeq_pos (k + 1)).le
    have hquad : (1 - (4 / 3 : ℝ) * ceBeta k) * ceUSeq k ≤
        ceUSeq (k + 1) * (1 - (1 / 3 : ℝ) * ceBeta k) := by
      rw [ceUSeq_succ]
      have hsq : 0 ≤ (ceBeta k) ^ 2 * ceUSeq k := mul_nonneg (sq_nonneg _) (ceUSeq_pos k).le
      nlinarith
    exact hquad.trans (hstep.trans hge)

/-- Uniform separation below `ceULimit` for every earlier backtracking candidate `i < 2 * (k + 2)`:
`(1 - (1 / 2) ^ i) * ceUSeq k ≤ ceULimit - (1 / 4) * ceBeta k`. -/
theorem halving_step_le_ceULimit_sub {k i : ℕ} (hi : i < 2 * (k + 2)) :
    (1 - (1 / 2 : ℝ) ^ i) * ceUSeq k ≤ ceULimit - (1 / 4 : ℝ) * ceBeta k := by
  have hpow : ceBeta k ≤ (1 / 2 : ℝ) ^ (i + 1) := by
    rw [ceBeta_def]; exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  rw [pow_succ] at hpow
  have hu_pos := ceUSeq_pos k
  have h1 : (1 - (1 / 2 : ℝ) ^ i) * ceUSeq k ≤ (1 - 2 * ceBeta k) * ceUSeq k :=
    mul_le_mul_of_nonneg_right (by linarith) hu_pos.le
  nlinarith [three_quarters_lt_ceUSeq k, ceBeta_pos k, one_sub_four_thirds_ceBeta_mul_le_ceULimit k]

end StepSequence

/-! ### 2. $C^2$ Cubic-Kink Constraint `ceCubicKink` and Problem `ceProblem` -/

section ProblemConstruction

private lemma hasDerivAt_max_zero_pow_three (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (max 0 s) ^ 3) (3 * (max 0 t) ^ 2) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hev : (fun s : ℝ ↦ (max 0 s) ^ 3) =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds ht] with s hs; simp [max_eq_left hs.le]
    rw [max_eq_left ht.le]
    simpa using (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
  · rw [max_self, hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro ε hε
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (lt_min one_pos hε)] with h hh
    have hh_lt : |h| < min 1 ε := by simpa [Metric.mem_ball, Real.dist_eq] using hh
    have hh1 : |h| ≤ 1 := hh_lt.le.trans (min_le_left _ _)
    have hhε : |h| ≤ ε := hh_lt.le.trans (min_le_right _ _)
    have hmax_le : max 0 h ≤ |h| := max_le (abs_nonneg h) (le_abs_self h)
    have hmax_nn : 0 ≤ max 0 h := le_max_left 0 h
    change ‖(max 0 (0 + h)) ^ 3 - (max 0 (0 : ℝ)) ^ 3 - h • (3 * (0 : ℝ) ^ 2)‖ ≤ ε * ‖h‖
    have hlhs : ‖(max 0 (0 + h)) ^ 3 - (max 0 (0 : ℝ)) ^ 3 - h • (3 * (0 : ℝ) ^ 2)‖ =
        (max 0 h) ^ 3 := by
      have hsub : (max 0 (0 + h)) ^ 3 - (max 0 (0 : ℝ)) ^ 3 - h • (3 * (0 : ℝ) ^ 2) =
          (max 0 h) ^ 3 := by rw [zero_add, max_self, smul_eq_mul]; ring
      rw [hsub, Real.norm_of_nonneg (pow_nonneg hmax_nn 3)]
    rw [hlhs, Real.norm_eq_abs]
    calc (max 0 h) ^ 3
        ≤ |h| ^ 3 := pow_le_pow_left₀ hmax_nn hmax_le 3
      _ = (|h| * |h|) * |h| := by ring
      _ ≤ (ε * 1) * |h| := by gcongr
      _ = ε * |h| := by ring
  · have hev : (fun s : ℝ ↦ (max 0 s) ^ 3) =ᶠ[𝓝 t] fun s : ℝ ↦ s ^ 3 := by
      filter_upwards [Ioi_mem_nhds ht] with s hs; simp [max_eq_right hs.le]
    rw [max_eq_right ht.le]
    exact (by simpa using hasDerivAt_pow 3 t :
      HasDerivAt (fun s : ℝ ↦ s ^ 3) (3 * t ^ 2) t).congr_of_eventuallyEq hev

private lemma hasDerivAt_three_mul_max_zero_sq (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ 3 * (max 0 s) ^ 2) (6 * max 0 t) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hev : (fun s : ℝ ↦ 3 * (max 0 s) ^ 2) =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds ht] with s hs; simp [max_eq_left hs.le]
    rw [max_eq_left ht.le, mul_zero]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
  · rw [max_self, mul_zero, hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro ε hε
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (div_pos hε (by norm_num : (0 : ℝ) < 3))]
      with h hh
    have hh_lt : |h| < ε / 3 := by simpa [Metric.mem_ball, Real.dist_eq] using hh
    have hmax_le : max 0 h ≤ |h| := max_le (abs_nonneg h) (le_abs_self h)
    have hmax_nn : 0 ≤ max 0 h := le_max_left 0 h
    change ‖3 * (max 0 (0 + h)) ^ 2 - 3 * (max 0 (0 : ℝ)) ^ 2 - h • (0 : ℝ)‖ ≤ ε * ‖h‖
    have hlhs : ‖3 * (max 0 (0 + h)) ^ 2 - 3 * (max 0 (0 : ℝ)) ^ 2 - h • (0 : ℝ)‖ =
        3 * (max 0 h) ^ 2 := by
      have hsub : 3 * (max 0 (0 + h)) ^ 2 - 3 * (max 0 (0 : ℝ)) ^ 2 - h • (0 : ℝ) =
          3 * (max 0 h) ^ 2 := by rw [zero_add, max_self, smul_zero]; ring
      rw [hsub, Real.norm_of_nonneg (by positivity)]
    rw [hlhs, Real.norm_eq_abs]
    calc 3 * (max 0 h) ^ 2
        ≤ 3 * |h| ^ 2 := by gcongr
      _ = (3 * |h|) * |h| := by ring
      _ ≤ ε * |h| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg h)
  · have hev : (fun s : ℝ ↦ 3 * (max 0 s) ^ 2) =ᶠ[𝓝 t] fun s : ℝ ↦ 3 * s ^ 2 := by
      filter_upwards [Ioi_mem_nhds ht] with s hs; simp [max_eq_right hs.le]
    rw [max_eq_right ht.le]
    have hpow : HasDerivAt (fun s : ℝ ↦ 3 * s ^ 2) (6 * t) t := by
      convert (hasDerivAt_pow 2 t).const_mul 3 using 1; ring
    exact hpow.congr_of_eventuallyEq hev

private lemma contDiff_max_zero_pow_three : ContDiff ℝ 2 (fun s : ℝ ↦ (max 0 s) ^ 3) := by
  have h1 : ContDiff ℝ 1 (fun s : ℝ ↦ 3 * (max 0 s) ^ 2) := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun t ↦ (hasDerivAt_three_mul_max_zero_sq t).differentiableAt, ?_⟩
    rw [show deriv (fun s : ℝ ↦ 3 * (max 0 s) ^ 2) = fun t ↦ 6 * max 0 t from
      funext fun t ↦ (hasDerivAt_three_mul_max_zero_sq t).deriv]
    exact continuous_const.mul (continuous_const.max continuous_id)
  have h2 : ContDiff ℝ (1 + 1) (fun s : ℝ ↦ (max 0 s) ^ 3) := by
    rw [contDiff_succ_iff_deriv]
    refine ⟨fun t ↦ (hasDerivAt_max_zero_pow_three t).differentiableAt, by simp, ?_⟩
    rwa [show deriv (fun s : ℝ ↦ (max 0 s) ^ 3) = fun t ↦ 3 * (max 0 t) ^ 2 from
      funext fun t ↦ (hasDerivAt_max_zero_pow_three t).deriv]
  exact h2

/-- Globally $C^2$ scalar constraint profile `u + (max 0 (ceULimit - u)) ^ 3` that coincides with
`u` on `[ceULimit, ∞)` and strictly exceeds `u` on `(-∞, ceULimit)`. -/
noncomputable def ceCubicKink (u : ℝ) : ℝ := u + (max 0 (ceULimit - u)) ^ 3

/-- Definitional unfolding of `ceCubicKink`. -/
theorem ceCubicKink_def (u : ℝ) : ceCubicKink u = u + (max 0 (ceULimit - u)) ^ 3 := by rfl

/-- Global $C^2$ smoothness of `ceCubicKink` on `ℝ`. -/
theorem contDiff_ceCubicKink : ContDiff ℝ 2 ceCubicKink :=
  contDiff_id.add (contDiff_max_zero_pow_three.comp (contDiff_const.sub contDiff_id))

/-- Exact pointwise derivative of `ceCubicKink` at any `u : ℝ`. -/
theorem hasDerivAt_ceCubicKink (u : ℝ) :
    HasDerivAt ceCubicKink (1 - 3 * (max 0 (ceULimit - u)) ^ 2) u := by
  have hinner : HasDerivAt (fun s : ℝ ↦ ceULimit - s) (-1) u := by
    simpa using (hasDerivAt_id u).const_sub ceULimit
  have hcomp : HasDerivAt (fun s : ℝ ↦ (max 0 (ceULimit - s)) ^ 3)
      (3 * (max 0 (ceULimit - u)) ^ 2 * (-1)) u :=
    (hasDerivAt_max_zero_pow_three (ceULimit - u)).comp u hinner
  rw [show 1 - 3 * (max 0 (ceULimit - u)) ^ 2 = 1 + 3 * (max 0 (ceULimit - u)) ^ 2 * (-1) by ring]
  exact (hasDerivAt_id u).fun_add hcomp

/-- Closed-form formula for `deriv ceCubicKink u`. -/
theorem deriv_ceCubicKink (u : ℝ) :
    deriv ceCubicKink u = 1 - 3 * (max 0 (ceULimit - u)) ^ 2 :=
  (hasDerivAt_ceCubicKink u).deriv

/-- On `[ceULimit, ∞)`, `ceCubicKink u = u`. -/
theorem ceCubicKink_eq_self_of_le {u : ℝ} (hu : ceULimit ≤ u) : ceCubicKink u = u := by
  rw [ceCubicKink_def, max_eq_left (sub_nonpos.2 hu)]; ring

/-- On `[ceULimit, ∞)`, `deriv ceCubicKink u = 1`. -/
theorem deriv_ceCubicKink_eq_one_of_le {u : ℝ} (hu : ceULimit ≤ u) :
    deriv ceCubicKink u = 1 := by
  rw [deriv_ceCubicKink, max_eq_left (sub_nonpos.2 hu)]; ring

/-- On `(-∞, ceULimit]`, `ceCubicKink u = u + (ceULimit - u) ^ 3`. -/
theorem ceCubicKink_eq_add_cube_of_le {u : ℝ} (hu : u ≤ ceULimit) :
    ceCubicKink u = u + (ceULimit - u) ^ 3 := by
  rw [ceCubicKink_def, max_eq_right (sub_nonneg.2 hu)]

/-- Strict excess `u < ceCubicKink u` whenever `u < ceULimit`. -/
theorem lt_ceCubicKink_of_lt {u : ℝ} (hu : u < ceULimit) : u < ceCubicKink u := by
  rw [ceCubicKink_eq_add_cube_of_le hu.le]
  linarith [pow_pos (sub_pos.2 hu) 3]

/-- Strict positivity `0 < ceCubicKink u` for every `u ∈ [0, 2]`. -/
theorem ceCubicKink_pos_of_mem_Icc {u : ℝ} (hu : u ∈ Set.Icc 0 2) : 0 < ceCubicKink u := by
  rcases eq_or_lt_of_le hu.1 with rfl | hu_pos
  · rw [ceCubicKink_eq_add_cube_of_le ((three_quarters_lt_ceULimit).trans' (by norm_num)).le]
    have hlim : 0 < ceULimit := (by norm_num : (0 : ℝ) < 3 / 4).trans three_quarters_lt_ceULimit
    simp only [sub_zero, zero_add]; positivity
  · rw [ceCubicKink_def]
    linarith [pow_nonneg (le_max_left 0 (ceULimit - u)) 3]

/-- Upper bound `ceCubicKink u ≤ 2` for every `u ∈ [0, 2]`. -/
theorem ceCubicKink_le_two_of_mem_Icc {u : ℝ} (hu : u ∈ Set.Icc 0 2) : ceCubicKink u ≤ 2 := by
  rcases le_or_gt u ceULimit with hle | hgt
  · rw [ceCubicKink_eq_add_cube_of_le hle]
    have hlim1 : ceULimit < 1 := ceULimit_lt_one
    have hcube : (ceULimit - u) ^ 3 ≤ 1 := pow_le_one₀ (sub_nonneg.2 hle) (by linarith [hu.1])
    linarith
  · rw [ceCubicKink_eq_self_of_le hgt.le]; exact hu.2

/-- Two-variable, single-equality box-constrained problem
`min {0 | ceCubicKink (x_0) - x_1 ^ 2 = 0, 0 ≤ x ≤ (2, 2)}` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def ceProblem : BoxEqProblem 2 1 where
  r _ := 0
  c x _ := ceCubicKink (x 0) - (x 1) ^ 2
  xUpper := WithLp.toLp 2 ![2, 2]

/-- Definitional unfolding of `ceProblem`. -/
theorem ceProblem_def :
    ceProblem =
      { r := fun _ ↦ 0
        c := fun x _ ↦ ceCubicKink (x 0) - (x 1) ^ 2
        xUpper := WithLp.toLp 2 ![2, 2] } := by rfl

@[simp, grind =] theorem ceProblem_r (x : EuclideanSpace ℝ (Fin 2)) : ceProblem.r x = 0 := by rfl
@[simp, grind =] theorem ceProblem_xUpper : ceProblem.xUpper = WithLp.toLp 2 ![2, 2] := by rfl
@[simp, grind =] theorem ceProblem_c (x : EuclideanSpace ℝ (Fin 2)) (j : Fin 1) :
    ceProblem.c x j = ceCubicKink (x 0) - (x 1) ^ 2 := by rfl

private lemma gradient_ceProblem_c (x : EuclideanSpace ℝ (Fin 2)) (j : Fin 1) :
    ∇ (fun z : EuclideanSpace ℝ (Fin 2) ↦ ceProblem.c z j) x =
      WithLp.toLp 2 ![deriv ceCubicKink (x 0), -2 * x 1] := by
  let L0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := innerSL ℝ (WithLp.toLp 2 ![1, 0])
  let L1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := innerSL ℝ (WithLp.toLp 2 ![0, 1])
  have hp0 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) L0 x := by
    have hfun : (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) = L0 := by
      ext z; simp only [L0, innerSL_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
        star_trivial, dotProduct, Fin.sum_univ_two]
      change z 0 = z 0 * 1 + z 1 * 0; ring
    rw [hfun]; exact L0.hasFDerivAt
  have hp1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) L1 x := by
    have hfun : (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) = L1 := by
      ext z; simp only [L1, innerSL_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
        star_trivial, dotProduct, Fin.sum_univ_two]
      change z 1 = z 0 * 0 + z 1 * 1; ring
    rw [hfun]; exact L1.hasFDerivAt
  have hkink : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ ceCubicKink (z 0))
      (deriv ceCubicKink (x 0) • L0) x := by
    have hd : HasDerivAt ceCubicKink (deriv ceCubicKink (x 0)) (x 0) :=
      deriv_ceCubicKink (x 0) ▸ hasDerivAt_ceCubicKink (x 0)
    exact hd.comp_hasFDerivAt x hp0
  have hsq : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ (z 1) ^ 2) ((2 * x 1) • L1) x := by
    have hd2 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * x 1) (x 1) := by
      simpa using hasDerivAt_pow 2 (x 1)
    exact hd2.comp_hasFDerivAt x hp1
  have hfd : fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦ ceProblem.c z j) x =
      deriv ceCubicKink (x 0) • L0 - (2 * x 1) • L1 := (hkink.fun_sub hsq).fderiv
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [inner_gradient_left, hfd]
  simp only [sub_apply, smul_apply, L0, L1, innerSL_apply_apply, smul_eq_mul,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two]
  change deriv ceCubicKink (x 0) * (v 0 * 1 + v 1 * 0) - (2 * x 1) * (v 0 * 0 + v 1 * 1) =
    v 0 * deriv ceCubicKink (x 0) + v 1 * (-2 * x 1)
  ring

/-- Explicit interior-coordinate feasible witness `(1, 1) ∈ ceProblem.feasibleSet`. -/
theorem mem_feasibleSet_ceProblem_ones :
    WithLp.toLp 2 ![1, 1] ∈ ceProblem.feasibleSet := by
  rw [BoxEqProblem.mem_feasibleSet_iff, BoxEqProblem.isFeasible_iff, mem_zeroBox_iff]
  refine ⟨funext fun j ↦ ?_, fun i ↦ ?_⟩
  · simp only [ceProblem_c, Pi.zero_apply]
    change ceCubicKink 1 - 1 ^ 2 = 0
    rw [ceCubicKink_eq_self_of_le ceULimit_lt_one.le]; norm_num
  · fin_cases i <;> simp [ceProblem_xUpper]

/-- Nonemptiness of the feasible set `ceProblem.feasibleSet`. -/
theorem nonempty_feasibleSet_ceProblem : ceProblem.feasibleSet.Nonempty :=
  ⟨WithLp.toLp 2 ![1, 1], mem_feasibleSet_ceProblem_ones⟩

/-- Global $C^2$ smoothness of every equality constraint component of `ceProblem`. -/
theorem contDiff_ceProblem_c (j : Fin 1) :
    ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin 2) ↦ ceProblem.c x j) := by
  have hp0 : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have hp1 : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  exact (contDiff_ceCubicKink.comp hp0).sub (hp1.pow 2)

/-- Compactness of the feasible set `ceProblem.feasibleSet`. -/
theorem isCompact_feasibleSet_ceProblem : IsCompact ceProblem.feasibleSet := by
  have hclosed : IsClosed ceProblem.feasibleSet := by
    have heq : ceProblem.feasibleSet =
        {x : EuclideanSpace ℝ (Fin 2) | ceProblem.c x 0 = 0} ∩ zeroBox ceProblem.xUpper := by
      ext x
      rw [BoxEqProblem.mem_feasibleSet_iff, BoxEqProblem.isFeasible_iff, Set.mem_inter_iff,
        Set.mem_ofPred_eq]
      refine and_congr_left fun _ ↦ ⟨fun h ↦ congr_fun h 0, fun h ↦ funext fun j ↦ ?_⟩
      fin_cases j; exact h
    rw [heq]
    exact (isClosed_eq (contDiff_ceProblem_c 0).continuous continuous_const).inter
      (isClosed_zeroBox ceProblem.xUpper)
  exact (isCompact_zeroBox ceProblem.xUpper).of_isClosed_subset hclosed fun x hx ↦
    ((BoxEqProblem.isFeasible_iff ceProblem x).1
      ((BoxEqProblem.mem_feasibleSet_iff ceProblem).1 hx)).2

/-- Every feasible point of `ceProblem` satisfies both LICQ (`HasLICQ`) and Clarke calmness
(`IsCalmAt`). -/
theorem hasLICQ_and_isCalmAt_of_mem_feasibleSet_ceProblem {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ ceProblem.feasibleSet) :
    ceProblem.toNonlinearProgram.HasLICQ x ∧ ceProblem.IsCalmAt x := by
  have hfeas : ceProblem.IsFeasible x := (BoxEqProblem.mem_feasibleSet_iff ceProblem).1 hx
  have hfeas' := (BoxEqProblem.isFeasible_iff ceProblem x).1 hfeas
  have hbox : ∀ i : Fin 2, 0 ≤ x i ∧ x i ≤ ceProblem.xUpper i := mem_zeroBox_iff.1 hfeas'.2
  have hx0_mem : x 0 ∈ Set.Icc 0 2 := ⟨(hbox 0).1, by simpa [ceProblem_xUpper] using (hbox 0).2⟩
  have hc0 : ceCubicKink (x 0) - (x 1) ^ 2 = 0 := by
    simpa [ceProblem_c] using congr_fun hfeas'.1 0
  have hx1_sq : (x 1) ^ 2 = ceCubicKink (x 0) := by linarith
  have hx1_sq_pos : 0 < (x 1) ^ 2 := hx1_sq ▸ ceCubicKink_pos_of_mem_Icc hx0_mem
  have hx1_sq_le : (x 1) ^ 2 ≤ 2 := hx1_sq ▸ ceCubicKink_le_two_of_mem_Icc hx0_mem
  have hx1_pos : 0 < x 1 := by
    rcases eq_or_lt_of_le (hbox 1).1 with h0 | hpos
    · exfalso; rw [← h0] at hx1_sq_pos; norm_num at hx1_sq_pos
    · exact hpos
  have hx1_lt_two : x 1 < 2 := by nlinarith [(hbox 1).1]
  refine ⟨?_, ?_⟩
  · rw [ceProblem.toNonlinearProgram_hasLICQ_iff_forall_sum_eq_zero]
    intro lam zetaL zetaU hL hU hsum
    have hzL1 : zetaL 1 = 0 := hL 1 hx1_pos.ne'
    have hzU1 : zetaU 1 = 0 := hU 1 (by change 2 - x 1 ≠ 0; linarith)
    have hcoord1 : (∑ j : Fin 1, lam j • ∇ (fun z ↦ ceProblem.c z j) x + zetaL - zetaU) 1 = 0 := by
      rw [hsum]; rfl
    simp only [Fin.sum_univ_one, gradient_ceProblem_c, PiLp.sub_apply, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, hzL1, hzU1, add_zero, sub_zero] at hcoord1
    change lam 0 * (-2 * x 1) = 0 at hcoord1
    have hlam0 : lam 0 = 0 := (mul_eq_zero.1 hcoord1).resolve_right (by linarith)
    have hlam : lam = 0 := funext fun j ↦ by fin_cases j; exact hlam0
    have hcoord0 : (∑ j : Fin 1, lam j • ∇ (fun z ↦ ceProblem.c z j) x + zetaL - zetaU) 0 = 0 := by
      rw [hsum]; rfl
    simp only [hlam, Pi.zero_apply, zero_smul, Finset.sum_const_zero, zero_add,
      PiLp.sub_apply] at hcoord0
    have hz0_eq : zetaL 0 = zetaU 0 := sub_eq_zero.1 hcoord0
    have hzL0 : zetaL 0 = 0 := by
      by_cases hx0 : x 0 = 0
      · exact hz0_eq.trans (hU 0 (by change 2 - x 0 ≠ 0; linarith))
      · exact hL 0 hx0
    have hzU0 : zetaU 0 = 0 := hz0_eq.symm.trans hzL0
    exact ⟨hlam, by ext i; fin_cases i <;> assumption, by ext i; fin_cases i <;> assumption⟩
  · rw [BoxEqProblem.isCalmAt_iff]
    exact ⟨hfeas, 0, le_rfl, Filter.Eventually.of_forall fun y ↦ by simp⟩

/-- The objective `ceProblem.r = 0` is `0`-Lipschitz and `1`-upper-$C^2$ on
`zeroBox ceProblem.xUpper`. -/
theorem isUpperC2OnBox_ceProblem : IsUpperC2OnBox ceProblem.xUpper 1 0 ceProblem.r := by
  rw [isUpperC2OnBox_iff]
  refine ⟨one_pos, (LipschitzWith.const (0 : ℝ)).lipschitzOnWith,
    fun _ _ ↦ ⟨le_rfl, Set.univ, Filter.univ_mem, fun _ _ _ _ ↦ by simp⟩,
    fun x _ y _ g hg ↦ ?_⟩
  have hmem : g ∈ VariationalAnalysis.clarkeGradSubdiff (fun _ ↦ (0 : ℝ)) x := hg
  rw [VariationalAnalysis.clarkeGradSubdiff_const, Set.mem_singleton_iff] at hmem
  subst hmem; simp

/-- Uniform constraint Hessian bound `HasBoundedConstraintHessian` on `zeroBox ceProblem.xUpper`
for `ceProblem`. -/
theorem exists_hasBoundedConstraintHessian_ceProblem :
    ∃ Hc ≥ 0, ceProblem.HasBoundedConstraintHessian Hc :=
  ceProblem.exists_hasBoundedConstraintHessian_of_contDiff contDiff_ceProblem_c

end ProblemConstruction

/-! ### 3. Valid Infinite-Step Bundle Execution `ceThresholds`, `ceM`, and `ceTraj` -/

section TrajectoryConstruction

/-- Valid algorithm scalar thresholds `(ηlp, ηlm, ηgp, ηgm, ηβ, ηα, γ) = (1, 1, 1, 1, 1/2, 2, 1)`.
-/
noncomputable def ceThresholds : BundleThresholds where
  ηlp := 1
  ηlm := 1
  ηgp := 1
  ηgm := 1
  ηβ := 1 / 2
  ηα := 2
  γ := 1
  ηlp_pos := by norm_num
  ηlp_le_one := by norm_num
  ηlm_ge_one := by norm_num
  ηβ_pos := by norm_num
  ηβ_lt_ηgp := by norm_num
  ηgp_le_one := by norm_num
  ηgm_ge_one := by norm_num
  ηα_gt_one := by norm_num
  γ_pos := by norm_num

@[simp, grind =] theorem ceThresholds_ηlp : ceThresholds.ηlp = 1 := by rfl
@[simp, grind =] theorem ceThresholds_ηlm : ceThresholds.ηlm = 1 := by rfl
@[simp, grind =] theorem ceThresholds_ηgp : ceThresholds.ηgp = 1 := by rfl
@[simp, grind =] theorem ceThresholds_ηgm : ceThresholds.ηgm = 1 := by rfl
@[simp, grind =] theorem ceThresholds_ηβ : ceThresholds.ηβ = 1 / 2 := by rfl
@[simp, grind =] theorem ceThresholds_ηα : ceThresholds.ηα = 2 := by rfl
@[simp, grind =] theorem ceThresholds_γ : ceThresholds.γ = 1 := by rfl

/-- Geometrically growing lower-bound multiplier magnitude `ceM k = 2 * 64 ^ (k + 3)`. -/
noncomputable def ceM (k : ℕ) : ℝ := 2 * (64 : ℝ) ^ (k + 3)

/-- Definitional unfolding of `ceM`. -/
theorem ceM_def (k : ℕ) : ceM k = 2 * (64 : ℝ) ^ (k + 3) := by rfl

/-- Nonnegativity `0 ≤ ceM k` for every `k : ℕ`. -/
theorem ceM_nonneg (k : ℕ) : 0 ≤ ceM k := by rw [ceM_def]; positivity

private lemma ceM_add_one_le_succ (k : ℕ) : ceM k + 1 ≤ ceM (k + 1) := by
  have hpow : (64 : ℝ) ^ (k + 1 + 3) = 64 * (64 : ℝ) ^ (k + 3) := by
    rw [show k + 1 + 3 = 1 + (k + 3) by omega, pow_add, pow_one]
  rw [ceM_def, ceM_def, hpow]
  have h1 : (1 : ℝ) ≤ (64 : ℝ) ^ (k + 3) := one_le_pow₀ (by norm_num)
  linarith

/-- Strict monotonicity of `ceM`. -/
theorem strictMono_ceM : StrictMono ceM :=
  strictMono_nat_of_lt_succ fun k ↦ by linarith [ceM_add_one_le_succ k]

/-- Linear growth lower bound `(k : ℝ) ≤ ceM k` for all `k : ℕ`. -/
theorem natCast_le_ceM (k : ℕ) : (k : ℝ) ≤ ceM k := by
  induction k with
  | zero => simpa using ceM_nonneg 0
  | succ k ih => push_cast; linarith [ceM_add_one_le_succ k]

private lemma ceM_mul_quarter_ceBeta_cube (k : ℕ) :
    ceM k * ((1 / 4 : ℝ) * ceBeta k) ^ 3 = 2 := by
  rw [ceM_def, ceBeta_eq_quarter_pow]
  have h1 : (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ (k + 2) = (1 / 4 : ℝ) ^ (k + 3) := by
    rw [show k + 3 = (k + 2) + 1 by omega, pow_succ]; ring
  rw [h1, ← pow_mul, show (k + 3) * 3 = 3 * (k + 3) by ring, pow_mul]
  rw [show (1 / 4 : ℝ) ^ 3 = 1 / 64 by norm_num, mul_assoc, ← mul_pow]; norm_num

/-- Infinite-step bundle trajectory on `ceProblem` starting at `(1, 0)` with all serious steps
`x_k = (ceUSeq k, 0)`, trial steps `d_k = (-ceUSeq k, 0)`, and diverging multipliers
`lam_k = -ceUSeq k - ceM k`, `zetaL_k = (ceM k, 0)`. -/
noncomputable def ceTraj : BundleTrajectory 2 1 where
  x k := WithLp.toLp 2 ![ceUSeq k, 0]
  g _ := 0
  α _ := 1
  θ
    | 0 => 0
    | k + 1 => ceUSeq k + ceM k + 1
  d k := WithLp.toLp 2 ![-ceUSeq k, 0]
  lam k _ := -ceUSeq k - ceM k
  zetaL k := WithLp.toLp 2 ![ceM k, 0]
  zetaU _ := 0
  β k := ceBeta k
  isSerious _ := true

@[simp, grind =] theorem ceTraj_x (k : ℕ) : ceTraj.x k = WithLp.toLp 2 ![ceUSeq k, 0] := by rfl
@[simp, grind =] theorem ceTraj_g (k : ℕ) : ceTraj.g k = 0 := by rfl
@[simp, grind =] theorem ceTraj_α (k : ℕ) : ceTraj.α k = 1 := by rfl
@[simp, grind =] theorem ceTraj_θ_zero : ceTraj.θ 0 = 0 := by rfl
@[simp, grind =] theorem ceTraj_θ_succ (k : ℕ) : ceTraj.θ (k + 1) = ceUSeq k + ceM k + 1 := by
  rfl
@[simp, grind =] theorem ceTraj_d (k : ℕ) : ceTraj.d k = WithLp.toLp 2 ![-ceUSeq k, 0] := by rfl
@[simp, grind =] theorem ceTraj_lam (k : ℕ) (j : Fin 1) :
    ceTraj.lam k j = -ceUSeq k - ceM k := by rfl
@[simp, grind =] theorem ceTraj_zetaL (k : ℕ) : ceTraj.zetaL k = WithLp.toLp 2 ![ceM k, 0] := by
  rfl
@[simp, grind =] theorem ceTraj_zetaU (k : ℕ) : ceTraj.zetaU k = 0 := by rfl
@[simp, grind =] theorem ceTraj_β (k : ℕ) : ceTraj.β k = ceBeta k := by rfl
@[simp, grind =] theorem ceTraj_isSerious (k : ℕ) : ceTraj.isSerious k = true := by rfl

private lemma norm_sq_toLp_first (a : ℝ) :
    ‖(WithLp.toLp 2 ![a, 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = a ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two]

private lemma norm_ceTraj_lam (k : ℕ) : ‖ceTraj.lam k‖ = ceUSeq k + ceM k := by
  have hsum_nn : 0 ≤ ceUSeq k + ceM k := add_nonneg (ceUSeq_pos k).le (ceM_nonneg k)
  have habs : |-ceUSeq k - ceM k| = ceUSeq k + ceM k := by
    rw [show -ceUSeq k - ceM k = -(ceUSeq k + ceM k) by ring, abs_neg, abs_of_nonneg hsum_nn]
  refine le_antisymm ((pi_norm_le_iff_of_nonneg hsum_nn).2 fun j ↦ ?_) ?_
  · rw [ceTraj_lam, Real.norm_eq_abs, habs]
  · have h0 := norm_le_pi_norm (ceTraj.lam k) 0
    rwa [ceTraj_lam, Real.norm_eq_abs, habs] at h0

private lemma isBundleSubproblemKKT_ceTraj (k : ℕ) :
    IsBundleSubproblemKKT ceProblem (ceTraj.x k) (ceTraj.g k) (ceTraj.d k) (ceTraj.α k)
      (ceTraj.lam k) (ceTraj.zetaL k) (ceTraj.zetaU k) := by
  rw [isBundleSubproblemKKT_iff]
  have hu_ge : ceULimit ≤ ceUSeq k := (ceULimit_lt_ceUSeq k).le
  have hu_le2 : ceUSeq k ≤ 2 := (ceUSeq_le_one k).trans (by norm_num)
  have hM_nn : 0 ≤ ceM k := ceM_nonneg k
  have hx0 : (ceTraj.x k) 0 = ceUSeq k := rfl
  have hx1 : (ceTraj.x k) 1 = 0 := rfl
  have hlin_c : ∀ j : Fin 1,
      ceProblem.c (ceTraj.x k) j + ⟪∇ (fun z ↦ ceProblem.c z j) (ceTraj.x k), ceTraj.d k⟫_ℝ =
        0 := fun j ↦ by
    rw [ceProblem_c, gradient_ceProblem_c, hx0, hx1, ceCubicKink_eq_self_of_le hu_ge,
      deriv_ceCubicKink_eq_one_of_le hu_ge, ceTraj_d]
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  refine ⟨?_, fun _ ↦ by simp, fun i ↦ ?_, fun j ↦ by rw [hlin_c j, mul_zero], fun i ↦ ?_, hlin_c⟩
  · ext i
    fin_cases i
    · simp only [Fin.sum_univ_one, gradient_ceProblem_c, hx0, hx1,
        deriv_ceCubicKink_eq_one_of_le hu_ge, ceTraj_g, ceTraj_α, ceTraj_d, ceTraj_lam,
        ceTraj_zetaL, ceTraj_zetaU, one_smul, zero_add, add_zero, PiLp.sub_apply, PiLp.smul_apply,
        PiLp.zero_apply, smul_eq_mul]
      change -ceUSeq k - (-ceUSeq k - ceM k) * 1 - ceM k = 0; ring
    · rw [Fin.sum_univ_one, gradient_ceProblem_c]; simp
  · fin_cases i
    · change ceM k * (-ceUSeq k - (-ceUSeq k)) = 0; ring
    · simp
  · fin_cases i
    · change 0 ≤ ceM k ∧ 0 ≤ (0 : ℝ) ∧ 0 ≤ -ceUSeq k - (-ceUSeq k) ∧
        0 ≤ 2 - ceUSeq k - (-ceUSeq k)
      exact ⟨hM_nn, le_rfl, by ring_nf; exact le_rfl, by linarith⟩
    · change 0 ≤ (0 : ℝ) ∧ 0 ≤ (0 : ℝ) ∧ 0 ≤ (0 : ℝ) - -(0 : ℝ) ∧ 0 ≤ 2 - 0 - 0; norm_num

private lemma altLineSearch_ceTraj_iff (k : ℕ) {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    IsAltBundleLineSearchStep ceProblem (ceTraj.x k) (ceTraj.d k) (ceTraj.lam k)
      (ceTraj.θ (k + 1)) (ceTraj.α k) b ceThresholds.ηgm ceThresholds.ηβ ↔
      (ceUSeq k + ceM k + 1) * (max 0 (ceULimit - (1 - b) * ceUSeq k)) ^ 3 ≤
        b * ceUSeq k + (1 / 4 : ℝ) * b * (ceUSeq k) ^ 2 := by
  rw [isAltBundleLineSearchStep_iff]
  have hu_pos : 0 < ceUSeq k := ceUSeq_pos k
  have hu_ge : ceULimit ≤ ceUSeq k := (ceULimit_lt_ceUSeq k).le
  have hu_le1 : ceUSeq k ≤ 1 := ceUSeq_le_one k
  have hM_nn : 0 ≤ ceM k := ceM_nonneg k
  have hstep_mem : (1 - b) * ceUSeq k ∈ Set.Icc 0 2 :=
    ⟨mul_nonneg (sub_nonneg.2 hb1) hu_pos.le, by
      linarith [mul_le_mul (by linarith : 1 - b ≤ 1) hu_le1 hu_pos.le zero_le_one]⟩
  have hx0 : (ceTraj.x k) 0 = ceUSeq k := rfl
  have hx1 : (ceTraj.x k) 1 = 0 := rfl
  have hc_xk : PaperLib.Matrix.vecL1Norm (ceProblem.c (ceTraj.x k)) = ceUSeq k := by
    rw [PaperLib.Matrix.vecL1Norm_def, Fin.sum_univ_one, ceProblem_c, hx0, hx1,
      ceCubicKink_eq_self_of_le hu_ge]
    simp [abs_of_pos hu_pos]
  have hdot : |ceTraj.lam k ⬝ᵥ ceProblem.c (ceTraj.x k)| = (ceUSeq k + ceM k) * ceUSeq k := by
    simp only [dotProduct, Fin.sum_univ_one, ceTraj_lam, ceProblem_c]
    rw [hx0, hx1, ceCubicKink_eq_self_of_le hu_ge, sq, mul_zero, sub_zero,
      show (-ceUSeq k - ceM k) * ceUSeq k = -((ceUSeq k + ceM k) * ceUSeq k) by ring, abs_neg]
    exact abs_of_nonneg (mul_nonneg (by positivity) hu_pos.le)
  have hc_step : PaperLib.Matrix.vecL1Norm (ceProblem.c (ceTraj.x k + b • ceTraj.d k)) =
      (1 - b) * ceUSeq k + (max 0 (ceULimit - (1 - b) * ceUSeq k)) ^ 3 := by
    rw [PaperLib.Matrix.vecL1Norm_def, Fin.sum_univ_one, ceProblem_c]
    have hs0 : (ceTraj.x k + b • ceTraj.d k) 0 = (1 - b) * ceUSeq k := by
      simp only [ceTraj_x, ceTraj_d, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      change ceUSeq k + b * (-ceUSeq k) = (1 - b) * ceUSeq k; ring
    have hs1 : (ceTraj.x k + b • ceTraj.d k) 1 = 0 := by simp [ceTraj_x, ceTraj_d]
    rw [hs0, hs1, sq, mul_zero, sub_zero,
      abs_of_pos (ceCubicKink_pos_of_mem_Icc hstep_mem), ceCubicKink_def]
  have hd_norm : ‖ceTraj.d k‖ ^ 2 = (ceUSeq k) ^ 2 := by
    rw [ceTraj_d, norm_sq_toLp_first, neg_sq]
  rw [hc_xk, hdot, hc_step, hd_norm, ceTraj_θ_succ, ceTraj_α, ceThresholds_ηgm, ceThresholds_ηβ]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- `ceTraj` is a valid infinite-step execution (`IsBundleRun`) of the simplified bundle algorithm
on `ceProblem` with scalar thresholds `ceThresholds`. -/
theorem isBundleRun_ceTraj : IsBundleRun ceProblem ceThresholds ceTraj := by
  rw [isBundleRun_def]
  refine ⟨by simp, by simp, ?_, fun k ↦ ?_⟩
  · rw [mem_zeroBox_iff]; intro i; fin_cases i <;> simp [ceProblem_xUpper]
  · have hu_pos : 0 < ceUSeq k := ceUSeq_pos k
    have hd_norm_sq : ‖ceTraj.d k‖ ^ 2 = (ceUSeq k) ^ 2 := by
      rw [ceTraj_d, norm_sq_toLp_first, neg_sq]
    have hd_ne : ceTraj.d k ≠ 0 := fun hd0 ↦ by
      have h0 : (ceTraj.d k) 0 = 0 := by rw [hd0]; rfl
      change -ceUSeq k = 0 at h0; linarith
    have hrho_pos : 0 < bundleRatio ceProblem.r (ceTraj.x k) (ceTraj.g k) (ceTraj.d k)
        (ceTraj.α k) ceThresholds.ηlp ceThresholds.ηlm := by
      rw [bundleRatio_def]; dsimp only
      rw [bundlePredChange_apply, ceTraj_g, ceTraj_α, ceThresholds_ηlp, ceThresholds_ηlm,
        ceProblem_r, ceProblem_r, hd_norm_sq]
      simp only [inner_zero_left, neg_zero, zero_sub, one_mul, ite_self, neg_neg]; positivity
    have hstep_ratio_nn : 0 ≤ bundleStepRatio ceProblem.r (ceTraj.x k) (ceTraj.g k) (ceTraj.d k)
        (ceTraj.α k) (ceTraj.β k) ceThresholds.ηgp ceThresholds.ηgm := by
      rw [bundleStepRatio_def]; dsimp only
      rw [ceTraj_β, bundleStepPredChange_eq_of_nonneg _ _ (ceBeta_pos k).le,
        ceTraj_g, ceTraj_α, ceThresholds_ηgp, ceThresholds_ηgm, ceProblem_r, ceProblem_r,
        hd_norm_sq]
      simp only [inner_zero_left, mul_zero, neg_zero, zero_sub, mul_one, one_mul, ite_self, neg_neg]
      have hb : 0 < ceBeta k := ceBeta_pos k; positivity
    refine ⟨?_, by simp, hd_ne, isBundleSubproblemKKT_ceTraj k, ?_, fun _ ↦ ?_, fun _ ↦ ?_,
      fun hfalse ↦ Bool.noConfusion (ceTraj_isSerious k ▸ hfalse)⟩
    · change (0 : EuclideanSpace ℝ (Fin 2)) ∈
        VariationalAnalysis.clarkeGradSubdiff (fun _ ↦ (0 : ℝ)) (ceTraj.x k)
      rw [VariationalAnalysis.clarkeGradSubdiff_const]; exact Set.mem_singleton 0
    · rw [ceThresholds_ηgm, ceThresholds_γ, one_mul, norm_ceTraj_lam, ceTraj_θ_succ]
      cases k with
      | zero => rw [ceTraj_θ_zero, max_eq_right]; linarith [ceM_nonneg 0, ceUSeq_pos 0]
      | succ m =>
          rw [ceTraj_θ_succ, max_eq_right]
          linarith [ceUSeq_le_one m, ceUSeq_pos (m + 1), ceM_add_one_le_succ m]
    · refine ⟨2 * (k + 2), rfl, ?_, fun i hi ↦ ?_⟩
      · rw [ceTraj_β, altLineSearch_ceTraj_iff k (ceBeta_pos k).le (ceBeta_lt_one k).le]
        rw [show (1 - ceBeta k) * ceUSeq k = ceUSeq (k + 1) from (ceUSeq_succ k).symm,
          max_eq_left (sub_nonpos.2 (ceULimit_lt_ceUSeq (k + 1)).le),
          show (ceUSeq k + ceM k + 1) * (0 : ℝ) ^ 3 = 0 by ring]
        have hb : 0 < ceBeta k := ceBeta_pos k; positivity
      · have hb0 : 0 ≤ (1 / 2 : ℝ) ^ i := by positivity
        have hb1 : (1 / 2 : ℝ) ^ i ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        rw [altLineSearch_ceTraj_iff k hb0 hb1]; push Not
        have hsep : (1 / 4 : ℝ) * ceBeta k ≤ ceULimit - (1 - (1 / 2 : ℝ) ^ i) * ceUSeq k := by
          linarith [halving_step_le_ceULimit_sub hi]
        have hq_pos : 0 < (1 / 4 : ℝ) * ceBeta k := by linarith [ceBeta_pos k]
        have hcube_ge : ((1 / 4 : ℝ) * ceBeta k) ^ 3 ≤
            (max 0 (ceULimit - (1 - (1 / 2 : ℝ) ^ i) * ceUSeq k)) ^ 3 :=
          pow_le_pow_left₀ hq_pos.le (hsep.trans (le_max_right 0 _)) 3
        have hlhs_ge : 2 < (ceUSeq k + ceM k + 1) *
            (max 0 (ceULimit - (1 - (1 / 2 : ℝ) ^ i) * ceUSeq k)) ^ 3 := by
          have h1 := mul_lt_mul_of_pos_right
            (by linarith : ceM k < ceUSeq k + ceM k + 1) (pow_pos hq_pos 3)
          have h2 := mul_le_mul_of_nonneg_left hcube_ge
            (by linarith [ceM_nonneg k] : 0 ≤ ceUSeq k + ceM k + 1)
          linarith [ceM_mul_quarter_ceBeta_cube k]
        have hu1 : ceUSeq k ≤ 1 := ceUSeq_le_one k
        have ht1 := mul_le_mul hb1 hu1 hu_pos.le zero_le_one
        have ht2 := mul_le_mul hb1 (pow_le_one₀ hu_pos.le hu1 : (ceUSeq k) ^ 2 ≤ 1)
          (sq_nonneg _) zero_le_one
        linarith
    · refine ⟨hrho_pos, hstep_ratio_nn, ?_, rfl⟩
      ext i; fin_cases i
      · simp only [ceTraj_x, ceTraj_β, ceTraj_d, ceUSeq_succ, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul]
        change (1 - ceBeta k) * ceUSeq k = ceUSeq k + ceBeta k * (-ceUSeq k); ring
      · simp [ceTraj_x, ceTraj_d]

end TrajectoryConstruction

/-! ### 4. Accumulation Limit, LICQ Verification, and Headline Counterexample Theorems -/

section CounterexampleTheorems

/-- Serious-step limit point `(ceULimit, 0) ∈ EuclideanSpace ℝ (Fin 2)` of `ceTraj.x`. -/
noncomputable def ceLimit : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![ceULimit, 0]

/-- Definitional unfolding of `ceLimit`. -/
theorem ceLimit_def : ceLimit = WithLp.toLp 2 ![ceULimit, 0] := by rfl

/-- Convergence `ceTraj.x k → ceLimit` in `EuclideanSpace ℝ (Fin 2)`. -/
theorem tendsto_ceTraj_x : Filter.Tendsto ceTraj.x Filter.atTop (𝓝 ceLimit) := by
  have heq : ceTraj.x = fun k ↦ ceUSeq k • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
    ext k i; fin_cases i <;> simp [ceTraj_x]
  have hlim : ceLimit = ceULimit • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
    ext i; fin_cases i <;> simp [ceLimit_def]
  rw [heq, hlim]
  exact tendsto_ceUSeq.smul_const _

/-- Unique accumulation-point characterization: `MapClusterPt xBar atTop ceTraj.x ↔ xBar = ceLimit`.
-/
theorem mapClusterPt_ceTraj_x_iff (xBar : EuclideanSpace ℝ (Fin 2)) :
    MapClusterPt xBar Filter.atTop ceTraj.x ↔ xBar = ceLimit := by
  refine ⟨fun hcl ↦ eq_of_nhds_neBot
    (Filter.NeBot.mono hcl (inf_le_inf_left (𝓝 xBar) tendsto_ceTraj_x)), ?_⟩
  rintro rfl
  rw [MapClusterPt, ClusterPt, inf_of_le_right tendsto_ceTraj_x]
  exact Filter.map_neBot

/-- `ceLimit` is an accumulation point of the serious-step sequence `ceTraj.x`. -/
theorem mapClusterPt_ceLimit_ceTraj_x : MapClusterPt ceLimit Filter.atTop ceTraj.x :=
  (mapClusterPt_ceTraj_x_iff ceLimit).2 rfl

/-- The nonlinear program `ceProblem.toNonlinearProgram` satisfies LICQ at `ceLimit = (ceULimit, 0)`
(where `∇ c_0(ceLimit) = e_0` and the unique active bound constraint `x_1 ≥ 0` has gradient `e_1`).
-/
theorem hasLICQ_ceLimit : ceProblem.toNonlinearProgram.HasLICQ ceLimit := by
  rw [ceProblem.toNonlinearProgram_hasLICQ_iff_forall_sum_eq_zero]
  intro lam zetaL zetaU hL hU hsum
  have hlim_pos : 0 < ceULimit :=
    (by norm_num : (0 : ℝ) < 3 / 4).trans three_quarters_lt_ceULimit
  have hlim_lt1 : ceULimit < 1 := ceULimit_lt_one
  have hzL0 : zetaL 0 = 0 := hL 0 (by change ceULimit ≠ 0; exact hlim_pos.ne')
  have hzU0 : zetaU 0 = 0 := hU 0 (by change 2 - ceULimit ≠ 0; linarith)
  have hzU1 : zetaU 1 = 0 := hU 1 (by change (2 : ℝ) - 0 ≠ 0; norm_num)
  have hcoord0 :
      (∑ j : Fin 1, lam j • ∇ (fun z ↦ ceProblem.c z j) ceLimit + zetaL - zetaU) 0 = 0 := by
    rw [hsum]; rfl
  simp only [Fin.sum_univ_one, gradient_ceProblem_c, PiLp.sub_apply, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul, hzL0, hzU0, add_zero, sub_zero] at hcoord0
  change lam 0 * deriv ceCubicKink ceULimit = 0 at hcoord0
  rw [deriv_ceCubicKink_eq_one_of_le le_rfl, mul_one] at hcoord0
  have hlam : lam = 0 := funext fun j ↦ by fin_cases j; exact hcoord0
  have hcoord1 :
      (∑ j : Fin 1, lam j • ∇ (fun z ↦ ceProblem.c z j) ceLimit + zetaL - zetaU) 1 = 0 := by
    rw [hsum]; rfl
  simp only [hlam, Pi.zero_apply, zero_smul, Finset.sum_const_zero, zero_add,
    PiLp.sub_apply, hzU1, sub_zero] at hcoord1
  exact ⟨hlam, by ext i; fin_cases i <;> assumption, by ext i; fin_cases i <;> assumption⟩

/-- Every accumulation point of `ceTraj.x` satisfies LICQ for `ceProblem.toNonlinearProgram`. -/
theorem hasLICQ_of_mapClusterPt_ceTraj_x {xBar : EuclideanSpace ℝ (Fin 2)}
    (hx : MapClusterPt xBar Filter.atTop ceTraj.x) :
    ceProblem.toNonlinearProgram.HasLICQ xBar := by
  rw [(mapClusterPt_ceTraj_x_iff xBar).1 hx]; exact hasLICQ_ceLimit

/-- Divergence `‖ceTraj.lam k‖ → ∞` of the subproblem equality multipliers along `ceTraj`. -/
theorem tendsto_norm_ceTraj_lam_atTop :
    Filter.Tendsto (fun k ↦ ‖ceTraj.lam k‖) Filter.atTop Filter.atTop :=
  tendsto_atTop_mono (fun k ↦ by
    rw [norm_ceTraj_lam]; linarith [ceUSeq_pos k, natCast_le_ceM k]) tendsto_natCast_atTop_atTop

/-- Divergence `‖ceTraj.zetaL k‖ → ∞` of the subproblem lower-bound multipliers along `ceTraj`. -/
theorem tendsto_norm_ceTraj_zetaL_atTop :
    Filter.Tendsto (fun k ↦ ‖ceTraj.zetaL k‖) Filter.atTop Filter.atTop :=
  tendsto_atTop_mono (fun k ↦ by
    have hsq : ‖ceTraj.zetaL k‖ ^ 2 = (ceM k) ^ 2 := by rw [ceTraj_zetaL, norm_sq_toLp_first]
    have hnorm : ‖ceTraj.zetaL k‖ = ceM k := by
      nlinarith [norm_nonneg (ceTraj.zetaL k), ceM_nonneg k]
    rw [hnorm]; exact natCast_le_ceM k) tendsto_natCast_atTop_atTop

/-- Divergence `ceTraj.θ k → ∞` of the exact $\ell_1$-merit penalty parameter along `ceTraj`. -/
theorem tendsto_ceTraj_θ_atTop : Filter.Tendsto ceTraj.θ Filter.atTop Filter.atTop :=
  tendsto_atTop_mono (fun k ↦ by
    cases k with
    | zero => simp
    | succ m => rw [ceTraj_θ_succ]; push_cast; linarith [ceUSeq_pos m, natCast_le_ceM m])
    tendsto_natCast_atTop_atTop

/-- Non-stabilization of the penalty parameter sequence `ceTraj.θ`: for no index `k` does
`ceTraj.θ t = ceTraj.θ k` hold for all `t ≥ k`. -/
theorem not_exists_eventually_const_ceTraj_θ :
    ¬ ∃ k : ℕ, ∀ t ≥ k, ceTraj.θ t = ceTraj.θ k := by
  rintro ⟨k, hk⟩
  have heq := hk (k + 1) (Nat.le_succ k)
  cases k with
  | zero => rw [ceTraj_θ_zero, ceTraj_θ_succ] at heq; linarith [ceUSeq_pos 0, ceM_nonneg 0]
  | succ m =>
      rw [ceTraj_θ_succ, ceTraj_θ_succ] at heq
      linarith [ceUSeq_le_one m, ceUSeq_pos (m + 1), ceM_add_one_le_succ m]

/-- Explicit equality-constraint residual `ceProblem.c ceLimit 0 = ceULimit` at `ceLimit`. -/
theorem ceProblem_c_ceLimit : ceProblem.c ceLimit 0 = ceULimit := by
  rw [ceProblem_c]
  have hx0 : ceLimit 0 = ceULimit := rfl
  have hx1 : ceLimit 1 = 0 := rfl
  rw [hx0, hx1, ceCubicKink_eq_self_of_le le_rfl]; ring

/-- Nonvanishing equality residual `ceProblem.c ceLimit 0 ≠ 0` at `ceLimit`. -/
theorem ceProblem_c_ceLimit_ne_zero : ceProblem.c ceLimit 0 ≠ 0 := by
  rw [ceProblem_c_ceLimit]; linarith [three_quarters_lt_ceULimit]

/-- The accumulation point `ceLimit` is infeasible for `ceProblem`. -/
theorem not_isFeasible_ceLimit : ¬ ceProblem.IsFeasible ceLimit :=
  fun hfeas ↦ ceProblem_c_ceLimit_ne_zero
    (congr_fun ((BoxEqProblem.isFeasible_iff _ _).1 hfeas).1 0)

/-- The accumulation point `ceLimit` is not a Clarke KKT point of `ceProblem`. -/
theorem not_isClarkeKKTPoint_ceLimit : ¬ ceProblem.IsClarkeKKTPoint ceLimit :=
  fun hkkt ↦ not_isFeasible_ceLimit hkkt.isFeasible

/-- Complete counterexample witness showing that under all standing assumptions on `ceProblem`
(upper-$C^2$ Lipschitz objective, $C^2$ equality constraints with bounded Hessian, nonempty compact
feasible set satisfying LICQ and calmness at every feasible point), a valid infinite-step bundle
execution `ceTraj` can satisfy LICQ at every accumulation point of `ceTraj.x` while its subproblem
multipliers `ceTraj.lam`, `ceTraj.zetaL` and exact penalty parameters `ceTraj.θ` diverge to `+∞`
and `ceTraj.θ` never stabilizes. -/
theorem counterexample_lemma_bounded_lp :
    IsUpperC2OnBox ceProblem.xUpper 1 0 ceProblem.r ∧
    (∃ Hc ≥ 0, ceProblem.HasBoundedConstraintHessian Hc) ∧
    ceProblem.feasibleSet.Nonempty ∧
    IsCompact ceProblem.feasibleSet ∧
    (∀ x ∈ ceProblem.feasibleSet,
      ceProblem.toNonlinearProgram.HasLICQ x ∧ ceProblem.IsCalmAt x) ∧
    IsBundleRun ceProblem ceThresholds ceTraj ∧
    (∀ xBar, MapClusterPt xBar Filter.atTop ceTraj.x →
      ceProblem.toNonlinearProgram.HasLICQ xBar) ∧
    Filter.Tendsto (fun k ↦ ‖ceTraj.lam k‖) Filter.atTop Filter.atTop ∧
    Filter.Tendsto (fun k ↦ ‖ceTraj.zetaL k‖) Filter.atTop Filter.atTop ∧
    Filter.Tendsto ceTraj.θ Filter.atTop Filter.atTop ∧
    ¬ (∃ k : ℕ, ∀ t ≥ k, ceTraj.θ t = ceTraj.θ k) :=
  ⟨isUpperC2OnBox_ceProblem, exists_hasBoundedConstraintHessian_ceProblem,
    nonempty_feasibleSet_ceProblem, isCompact_feasibleSet_ceProblem,
    fun _ hx ↦ hasLICQ_and_isCalmAt_of_mem_feasibleSet_ceProblem hx, isBundleRun_ceTraj,
    fun _ hx ↦ hasLICQ_of_mapClusterPt_ceTraj_x hx, tendsto_norm_ceTraj_lam_atTop,
    tendsto_norm_ceTraj_zetaL_atTop, tendsto_ceTraj_θ_atTop,
    not_exists_eventually_const_ceTraj_θ⟩

/-- Complete counterexample witness showing that under all standing assumptions on `ceProblem` and
LICQ at every accumulation point of `ceTraj.x` (with zero consistency-restoration invocations), the
valid infinite-step bundle execution `ceTraj` converges to `ceLimit` where `ceProblem.c ceLimit 0 =
ceULimit ≠ 0`, refuting primal feasibility and Clarke KKT stationarity at the accumulation point.
-/
theorem counterexample_theorem_simp_KKT :
    IsUpperC2OnBox ceProblem.xUpper 1 0 ceProblem.r ∧
    (∃ Hc ≥ 0, ceProblem.HasBoundedConstraintHessian Hc) ∧
    ceProblem.feasibleSet.Nonempty ∧
    IsCompact ceProblem.feasibleSet ∧
    (∀ x ∈ ceProblem.feasibleSet,
      ceProblem.toNonlinearProgram.HasLICQ x ∧ ceProblem.IsCalmAt x) ∧
    IsBundleRun ceProblem ceThresholds ceTraj ∧
    (∀ xBar, MapClusterPt xBar Filter.atTop ceTraj.x →
      ceProblem.toNonlinearProgram.HasLICQ xBar) ∧
    MapClusterPt ceLimit Filter.atTop ceTraj.x ∧
    ceProblem.c ceLimit 0 = ceULimit ∧
    ceProblem.c ceLimit 0 ≠ 0 ∧
    ¬ ceProblem.IsFeasible ceLimit ∧
    ¬ ceProblem.IsClarkeKKTPoint ceLimit :=
  ⟨isUpperC2OnBox_ceProblem, exists_hasBoundedConstraintHessian_ceProblem,
    nonempty_feasibleSet_ceProblem, isCompact_feasibleSet_ceProblem,
    fun _ hx ↦ hasLICQ_and_isCalmAt_of_mem_feasibleSet_ceProblem hx, isBundleRun_ceTraj,
    fun _ hx ↦ hasLICQ_of_mapClusterPt_ceTraj_x hx, mapClusterPt_ceLimit_ceTraj_x,
    ceProblem_c_ceLimit, ceProblem_c_ceLimit_ne_zero, not_isFeasible_ceLimit,
    not_isClarkeKKTPoint_ceLimit⟩

end CounterexampleTheorems

/-! ### 8. Direct $C^1$ Refutations for Examples 1 and 2 (`Examples.tex:17-21, 66-71`) -/

section C1ExampleRefutations

private lemma not_isUpperC2OnBox_shifted_c1NotUpperC2Fn
    {xUpper shift y₀ : EuclideanSpace ℝ (Fin 3)} {S : Set (EuclideanSpace ℝ (Fin 3))}
    (hy₀0 : (shift + y₀) 0 = 0)
    (hbox : ∀ h : ℝ, 0 ≤ h → h ≤ 1 / 4 → y₀ + WithLp.toLp 2 ![h, 0, 0] ∈ zeroBox xUpper)
    (hball_S : Metric.ball (shift + y₀) (1 / 2) ⊆ S) :
    ∀ C : ℝ, ∀ L : NNReal, ¬ IsUpperC2OnBox xUpper C L
      (fun y ↦ c1NotUpperC2Fn ((shift + y) 0) + (10 ^ 5 : ℝ) * (((shift + y) 1 - 1 / 2) ^ 2 +
        ((shift + y) 2) ^ 2) + sqDistToSet S (shift + y)) := by
  intro C L huc
  let r : EuclideanSpace ℝ (Fin 3) → ℝ := fun y ↦ c1NotUpperC2Fn ((shift + y) 0) +
    (10 ^ 5 : ℝ) * (((shift + y) 1 - 1 / 2) ^ 2 + ((shift + y) 2) ^ 2) + sqDistToSet S (shift + y)
  let gSmooth : EuclideanSpace ℝ (Fin 3) → ℝ := fun y ↦
    c1NotUpperC2Fn ((shift + y) 0) + (10 ^ 5 : ℝ) * (((shift + y) 1 - 1 / 2) ^ 2 +
      ((shift + y) 2) ^ 2)
  have hg_cd : ContDiff ℝ 1 gSmooth := by
    have ha : ContDiff ℝ 1 (fun y : EuclideanSpace ℝ (Fin 3) ↦ shift + y) :=
      contDiff_const.add contDiff_id
    have hc0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.comp ha
    have hc1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.comp ha
    have hc2 := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp ha
    exact (contDiff_one_c1NotUpperC2Fn.comp hc0).add
      (contDiff_const.mul (((hc1.sub contDiff_const).pow 2).add (hc2.pow 2)))
  have hsq0 : ∀ y ∈ Metric.ball y₀ (1 / 2), sqDistToSet S (shift + y) = 0 := fun y hy ↦
    sqDistToSet_of_mem <| hball_S <| by
      simpa [Metric.mem_ball, dist_eq_norm, add_sub_add_left_eq_sub] using hy
  have hev : r =ᶠ[𝓝 y₀] gSmooth := by
    filter_upwards [Metric.ball_mem_nhds y₀ (by norm_num : (0 : ℝ) < 1 / 2)] with y hy
    dsimp only [r, gSmooth]; rw [hsq0 y hy, add_zero]
  let g₀ : EuclideanSpace ℝ (Fin 3) := (InnerProductSpace.toDual ℝ _).symm (fderiv ℝ gSmooth y₀)
  have hr_strict : HasStrictFDerivAt r (innerSL ℝ g₀) y₀ := by
    have hs := (hg_cd.contDiffAt.hasStrictFDerivAt_fderiv one_ne_zero).congr_of_eventuallyEq
      hev.symm
    rwa [show fderiv ℝ gSmooth y₀ = innerSL ℝ g₀ by ext v; simp [g₀, innerSL_apply_apply]] at hs
  have hg₀ : g₀ ∈ VariationalAnalysis.clarkeGradSubdiff r y₀ := by
    rw [hr_strict.clarkeGradSubdiff_eq_singleton]; rfl
  let e₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
  have he₀_norm : ‖e₀‖ = 1 := by
    rw [← Real.sqrt_sq (norm_nonneg e₀), EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [e₀]
  have hge0 : ⟪g₀, e₀⟫_ℝ = 0 := by
    have hline : HasDerivAt (fun t : ℝ ↦ y₀ + t • e₀) e₀ 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e₀).const_add y₀
    have hr0 : HasFDerivAt r (innerSL ℝ g₀) (y₀ + (0 : ℝ) • e₀) := by
      simpa only [zero_smul, add_zero] using hr_strict.hasFDerivAt
    have hd0 : HasDerivAt (fun t : ℝ ↦ r (y₀ + t • e₀)) ⟪g₀, e₀⟫_ℝ 0 := by
      simpa only [Function.comp_def, innerSL_apply_apply] using hr0.comp_hasDerivAt 0 hline
    have hev_neg : (fun t : ℝ ↦ r (y₀ + t • e₀)) =ᶠ[𝓝[<] (0 : ℝ)] fun _ ↦ r y₀ := by
      filter_upwards [Ioo_mem_nhdsLT (by norm_num : (-1 / 2 : ℝ) < 0)] with t ht
      have ht_ball : y₀ + t • e₀ ∈ Metric.ball y₀ (1 / 2) := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          he₀_norm, mul_one, abs_of_neg ht.2]; linarith [ht.1]
      have hy₀_ball : y₀ ∈ Metric.ball y₀ (1 / 2) := Metric.mem_ball_self (by norm_num)
      have hc0 : (shift + (y₀ + t • e₀)) 0 = t := by
        change shift 0 + (y₀ 0 + t * 1) = t; change shift 0 + y₀ 0 = 0 at hy₀0; linarith
      have hc1 : (shift + (y₀ + t • e₀)) 1 = (shift + y₀) 1 := by
        change shift 1 + (y₀ 1 + t * 0) = shift 1 + y₀ 1; ring
      have hc2 : (shift + (y₀ + t • e₀)) 2 = (shift + y₀) 2 := by
        change shift 2 + (y₀ 2 + t * 0) = shift 2 + y₀ 2; ring
      have hneg_fn : c1NotUpperC2Fn t = 0 := by
        rw [c1NotUpperC2Fn_apply, max_eq_left ht.2.le, zero_mul]
      have hzero_fn : c1NotUpperC2Fn 0 = 0 := by rw [c1NotUpperC2Fn_apply]; simp
      dsimp only [r]
      rw [hsq0 _ ht_ball, hsq0 _ hy₀_ball, hc0, hy₀0, hc1, hc2, hneg_fn, hzero_fn]
    have hd_neg : HasDerivWithinAt (fun t : ℝ ↦ r (y₀ + t • e₀)) 0 (Set.Iio 0) 0 :=
      (hasDerivWithinAt_const (0 : ℝ) (Set.Iio (0 : ℝ)) (r y₀)).congr_of_eventuallyEq
        hev_neg (by simp)
    exact (hd0.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iio 0)).symm.trans
      (hd_neg.derivWithin (uniqueDiffWithinAt_Iio 0))
  let u : ℝ := 1 / (2 * (max C 0 + 2))
  have hu_pos : 0 < u := by positivity
  have hu_lt : u < 1 / 2 := by
    dsimp [u]; rw [div_lt_div_iff₀ (by positivity) two_pos]; linarith [le_max_right C 0]
  have hu2_le : u ^ 2 ≤ 1 / 4 := by nlinarith
  let y₁ : EuclideanSpace ℝ (Fin 3) := y₀ + (u ^ 2) • e₀
  have hy₁_ball : y₁ ∈ Metric.ball y₀ (1 / 2) := by
    rw [Metric.mem_ball, dist_eq_norm, show y₁ - y₀ = (u ^ 2) • e₀ by dsimp [y₁]; abel,
      norm_smul, Real.norm_of_nonneg (sq_nonneg u), he₀_norm, mul_one]; linarith
  have hy₀_box : y₀ ∈ zeroBox xUpper := by
    convert hbox 0 le_rfl (by norm_num); ext i; fin_cases i <;> simp
  have hy₁_box : y₁ ∈ zeroBox xUpper := by
    convert hbox (u ^ 2) (sq_nonneg u) hu2_le using 1; ext i; fin_cases i <;> simp [y₁, e₀]
  have hq_ineq := ((isUpperC2OnBox_iff _ _ _ _).1 huc).2.2.2 y₀ hy₀_box y₁ hy₁_box g₀ hg₀
  have hinner0 : ⟪g₀, y₁ - y₀⟫_ℝ = 0 := by
    rw [show y₁ - y₀ = (u ^ 2) • e₀ by dsimp [y₁]; abel, inner_smul_right, hge0, mul_zero]
  have hdiff_val : r y₁ - r y₀ = u ^ 3 := by
    have hc0 : (shift + y₁) 0 = u ^ 2 := by
      change shift 0 + (y₀ 0 + u ^ 2 * 1) = u ^ 2; change shift 0 + y₀ 0 = 0 at hy₀0; linarith
    have hc1 : (shift + y₁) 1 = (shift + y₀) 1 := by
      change shift 1 + (y₀ 1 + u ^ 2 * 0) = shift 1 + y₀ 1; ring
    have hc2 : (shift + y₁) 2 = (shift + y₀) 2 := by
      change shift 2 + (y₀ 2 + u ^ 2 * 0) = shift 2 + y₀ 2; ring
    dsimp only [r]
    rw [hc0, hc1, hc2, hsq0 y₁ hy₁_ball, hy₀0, hsq0 y₀ (Metric.mem_ball_self (by norm_num))]
    rw [c1NotUpperC2Fn_apply, c1NotUpperC2Fn_apply]
    simp [max_eq_right (sq_nonneg u), Real.sqrt_sq hu_pos.le]; ring
  have hnorm_val : ‖y₁ - y₀‖ ^ 2 = u ^ 4 := by
    rw [show y₁ - y₀ = (u ^ 2) • e₀ by dsimp [y₁]; abel, norm_smul,
      Real.norm_of_nonneg (sq_nonneg u), he₀_norm, mul_one]; ring
  rw [hdiff_val, hinner0, sub_zero, hnorm_val] at hq_ineq
  have hCu : C * u ≤ 1 / 2 := by
    have h2 : max C 0 * u ≤ 1 / 2 := by
      dsimp [u]; rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) two_pos]
      linarith [le_max_right C 0]
    nlinarith [le_max_left C 0]
  have hpow : C * u ^ 4 ≤ (1 / 2 : ℝ) * u ^ 3 :=
    calc C * u ^ 4 = (C * u) * u ^ 3 := by ring
      _ ≤ (1 / 2 : ℝ) * u ^ 3 := mul_le_mul_of_nonneg_right hCu (by positivity)
  linarith [show (0 : ℝ) < u ^ 3 by positivity]

/-- The globally $C^1$ witness `c1NotUpperC2Fn` fails `IsUpperC2OnBox` for `example1BoxProblem`
for every `C : ℝ` and `L : NNReal`. -/
theorem not_isUpperC2OnBox_example1BoxProblem_c1NotUpperC2Fn (C : ℝ) (L : NNReal) :
    ¬ IsUpperC2OnBox example1BoxUpper C L (example1BoxProblem c1NotUpperC2Fn).r := by
  rw [example1BoxProblem_r]
  simp only [example1Obj_apply, example1Recourse_apply]
  let y₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![5, 1, 3]
  refine not_isUpperC2OnBox_shifted_c1NotUpperC2Fn (shift := example1Shift) (y₀ := y₀)
    (by rw [PiLp.add_apply, example1Shift_def]; change (-5 : ℝ) + 5 = 0; norm_num)
    (fun h hh0 hh4 i ↦ ?_) (fun z hz ↦ ?_) C L
  · rw [example1BoxUpper_def]
    fin_cases i
    · change 0 ≤ (5 + h : ℝ) ∧ (5 + h : ℝ) ≤ 10; constructor <;> linarith
    · change 0 ≤ (1 + 0 : ℝ) ∧ (1 + 0 : ℝ) ≤ 50; norm_num
    · change 0 ≤ (3 + 0 : ℝ) ∧ (3 + 0 : ℝ) ≤ 11; norm_num
  · rw [Metric.mem_ball, dist_eq_norm] at hz
    have hc : ∀ i : Fin 3, |z i - (example1Shift + y₀) i| < 1 / 2 := fun i ↦ by
      have hle : |z i - (example1Shift + y₀) i| ≤ ‖z - (example1Shift + y₀)‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (z - (example1Shift + y₀)) i
      exact hle.trans_lt hz
    have h0 := abs_lt.1 (hc 0); have h1 := abs_lt.1 (hc 1); have h2 := abs_lt.1 (hc 2)
    have hs0 : (example1Shift + y₀) 0 = 0 := by
      rw [PiLp.add_apply, example1Shift_def]; change (-5 : ℝ) + 5 = 0; norm_num
    have hs1 : (example1Shift + y₀) 1 = 1 := by
      rw [PiLp.add_apply, example1Shift_def]; change (0 : ℝ) + 1 = 1; norm_num
    have hs2 : (example1Shift + y₀) 2 = 2 := by
      rw [PiLp.add_apply, example1Shift_def]; change (-1 : ℝ) + 3 = 2; norm_num
    rw [hs0] at h0; rw [hs1] at h1; rw [hs2] at h2
    exact mem_example1SecondStageSet_iff.2
      ⟨by nlinarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- The globally $C^1$ witness `c1NotUpperC2Fn` fails `IsUpperC2OnBox` for `example2BoxProblem`
for every `C : ℝ` and `L : NNReal`. -/
theorem not_isUpperC2OnBox_example2BoxProblem_c1NotUpperC2Fn (C : ℝ) (L : NNReal) :
    ¬ IsUpperC2OnBox example2BoxUpper C L (example2BoxProblem c1NotUpperC2Fn).r := by
  rw [example2BoxProblem_r]
  simp only [example2Obj_apply, example2Recourse_apply]
  let y₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![5, 1, 7]
  refine not_isUpperC2OnBox_shifted_c1NotUpperC2Fn (shift := example2Shift) (y₀ := y₀)
    (by rw [PiLp.add_apply, example2Shift_def]; change (-5 : ℝ) + 5 = 0; norm_num)
    (fun h hh0 hh4 i ↦ ?_) (fun z hz ↦ ?_) C L
  · rw [example2BoxUpper_def]
    fin_cases i
    · change 0 ≤ (5 + h : ℝ) ∧ (5 + h : ℝ) ≤ 10; constructor <;> linarith
    · change 0 ≤ (1 + 0 : ℝ) ∧ (1 + 0 : ℝ) ≤ 50; norm_num
    · change 0 ≤ (7 + 0 : ℝ) ∧ (7 + 0 : ℝ) ≤ 10; norm_num
  · rw [Metric.mem_ball, dist_eq_norm] at hz
    have hc : ∀ i : Fin 3, |z i - (example2Shift + y₀) i| < 1 / 2 := fun i ↦ by
      have hle : |z i - (example2Shift + y₀) i| ≤ ‖z - (example2Shift + y₀)‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (z - (example2Shift + y₀)) i
      exact hle.trans_lt hz
    have h0 := abs_lt.1 (hc 0); have h1 := abs_lt.1 (hc 1); have h2 := abs_lt.1 (hc 2)
    have hs0 : (example2Shift + y₀) 0 = 0 := by
      rw [PiLp.add_apply, example2Shift_def]; change (-5 : ℝ) + 5 = 0; norm_num
    have hs1 : (example2Shift + y₀) 1 = 1 := by
      rw [PiLp.add_apply, example2Shift_def]; change (0 : ℝ) + 1 = 1; norm_num
    have hs2 : (example2Shift + y₀) 2 = 2 := by
      rw [PiLp.add_apply, example2Shift_def]; change (-5 : ℝ) + 7 = 2; norm_num
    rw [hs0] at h0; rw [hs1] at h1; rw [hs2] at h2
    exact mem_example2SecondStageSet_iff.2
      ⟨by nlinarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

end C1ExampleRefutations

end Papers.arxiv_2204_09631
