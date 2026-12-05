module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Isha Slavin and Daniel McKenzie, "Adapting Zeroth Order Algorithms for Comparison-Based
Optimization", arXiv:2210.05824 (2022), https://arxiv.org/abs/2210.05824. Original paper copyright
(c) 2022 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical definitions, algorithms, statements, and proofs formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2210_05824.CompAlgorithms
public import Papers.arxiv_2210_05824.TestProblems

/-!
# Direct-Search Comparison-Based Algorithms: `STP` and `GLD`

Formalization of the two direct-search optimization algorithms adapted from zeroth-order to
comparison-based optimization via `ComparisonOnlyIter` and `QueryComplexity.OracleAlg` in
Isha Slavin and Daniel McKenzie, *Adapting Zeroth Order Algorithms for Comparison-Based
Optimization* (`arXiv:2210.05824`, `main.tex`):

- **Part A — Stochastic Three Point (`STP`, Algorithms 2.3 and A.1)**:
  Candidate triple `stpCandidates`, `ComparisonOnlyIter` representation `stpIter`, single-step ZOO
  and CBO updates (`stpStepZOO`, `stpStepCBO`), multi-step rollouts (`stpRolloutZOO`,
  `stpRolloutCBO`), trajectories (`stpTrajectoryZOO`, `stpTrajectoryCBO`) and rollout equivalence,
  exact query counts (`3` ZOO evaluations and `2` CBO queries per step, `2 * T` queries over `T`
  steps), three-point minimization identity, trajectory antitonicity, invariance under strictly
  monotone objective rescalings, the Lipschitz-gradient quadratic upper bound
  (`f_sub_le_of_lipschitzGrad`) via FTC on `[0, 1]`, and STP descent and strict-descent guarantees
  specialized to `nonSparseQuadratic`, `paperNonSparseQuadratic`, and `paperSparseQuadratic`.
- **Part B — Gradientless Descent with Binary Search (`GLD`, Algorithm A.2)**:
  Binary-search radius schedule `gldRadius`, logarithmic scale count `gldNumScales`, radius bounds
  (`gldRadius_pos`, `gldRadius_antitone`, `gldRadius_le`, `gldRadius_gldNumScales_le`,
  `lt_gldRadius_gldNumScales`), candidate tuple `gldCandidates`, `ComparisonOnlyIter`
  representation `gldIter`, single-step updates (`gldStepZOO`, `gldStepCBO`), multi-step rollouts
  (`gldRolloutZOO`, `gldRolloutCBO`) and trajectories (`gldTrajectoryZOO`, `gldTrajectoryCBO`),
  exact query counts (`K + 2` ZOO evaluations and `K + 1` CBO queries per step, `T * (K + 1)`
  queries over `T` steps), trial-point optimality, trajectory antitonicity, strictly monotone
  invariance, and a concrete multi-scale witness on `paperNonSparseQuadratic`.

## Main declarations

- **Part A (`STP`)** (in `namespace Papers.arxiv_2210_05824`): `stpCandidates`, `stpIter`,
  `stpStepZOO`, `stpStepCBO`, `stpRolloutZOO`, `stpRolloutCBO`, `stpTrajectoryZOO`,
  `stpTrajectoryCBO`, `stpStepZOO_queries`, `stpStepCBO_queries`, `stpTrajectoryCBO_queries`,
  `f_stpStepCBO_eq_min`, `f_stpStepCBO_eq_f_stpStepZOO`, `f_stpStepCBO_le`,
  `antitone_stpTrajectoryCBO`, `stpStepCBO_comp_strictMono`, `f_sub_le_of_lipschitzGrad`,
  `f_stpStepCBO_le_of_lipschitzGrad`, `f_stpStepCBO_lt_of_lipschitzGrad`,
  `f_stpStepCBO_nonSparseQuadratic_le`, `stpStepCBO_paperNonSparseQuadratic_witness`,
  `stpStepCBO_paperSparseQuadratic_witness`.
- **Part B (`GLD`)** (in `namespace Papers.arxiv_2210_05824`): `gldRadius`, `gldNumScales`,
  `gldRadius_pos`, `gldRadius_antitone`, `gldRadius_le`, `gldRadius_gldNumScales_le`,
  `gldCandidates`, `gldIter`, `gldStepZOO`, `gldStepCBO`, `gldRolloutZOO`, `gldRolloutCBO`,
  `gldTrajectoryZOO`, `gldTrajectoryCBO`, `gldStepZOO_queries`, `gldStepCBO_queries`,
  `gldTrajectoryCBO_queries`, `f_gldStepCBO_le`, `f_gldStepCBO_le_trial`, `f_gldStepCBO_eq_inf'`,
  `antitone_gldTrajectoryCBO`, `gldStepCBO_comp_strictMono`,
  `gldStepCBO_paperNonSparseQuadratic_witness`.

## Source correspondence

- `main.tex` (`arXiv:2210.05824`):
  - Section 2, Algorithm 2.3 (`\label{alg:stp original_2}`, lines 295–315)
    and Appendix A, Algorithm A.1 (`\label{alg:stp original_3}`,
    lines 742–755): `stpCandidates`, `stpIter`, `stpStepZOO`, `stpStepCBO`, `stpRolloutCBO`,
    `stpTrajectoryCBO`, and the STP query, descent, and invariance theorems.
  - Appendix A, Algorithm A.2 (`\label{alg:gld original}`,
    lines 758–782): `gldRadius`, `gldNumScales`, `gldCandidates`, `gldIter`, `gldStepZOO`,
    `gldStepCBO`, `gldRolloutCBO`, `gldTrajectoryCBO`, and the GLD radius, query, optimality,
    and invariance theorems (with base-2 ceiling `Nat.ceil (Real.logb 2 (R / r))` ensuring
    `gldRadius R (gldNumScales R r) ≤ r` and executing `T` iterations).

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set
open scoped Gradient InnerProductSpace

namespace Papers.arxiv_2210_05824

open QueryComplexity

private lemma comparisonOnlyZOORollout_succ_run {E : Type*} (T : ℕ)
    (step : ℕ → E → ComparisonOnlyIter E E) (x₀ : E) (f : E → ℝ) :
    (comparisonOnlyZOORollout (T + 1) (fun t x ↦ step t.val x) x₀).run f =
      (step T ((comparisonOnlyZOORollout T (fun t x ↦ step t.val x) x₀).run f)).toZOOAlg.run
        f := by
  rw [comparisonOnlyZOORollout_def, comparisonOnlyZOORollout_def, OracleAlg.foldFin_succ_last,
    OracleAlg.run_bind, Fin.val_last]
  simp only [Fin.val_castSucc]

private lemma comparisonOnlyRollout_succ_run {E : Type*} (T : ℕ)
    (step : ℕ → E → ComparisonOnlyIter E E) (x₀ : E) (tieCoin : ℕ → ℕ → Bool) (O : E × E → ℤ) :
    (comparisonOnlyRollout (T + 1) (fun t x ↦ step t.val x) x₀ (fun t ↦ tieCoin t.val)).run O =
      ((step T ((comparisonOnlyRollout T (fun t x ↦ step t.val x) x₀
        (fun t ↦ tieCoin t.val)).run O)).toCBOAlg (tieCoin T)).run O := by
  rw [comparisonOnlyRollout_def, comparisonOnlyRollout_def, OracleAlg.foldFin_succ_last,
    OracleAlg.run_bind, Fin.val_last]
  simp only [Fin.val_castSucc]

/-! ### Part A: Stochastic Three Point (`STP`) -/

section STP

section Core

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Candidate triple `(x - α • s, x + α • s, x)` evaluated at one step of Stochastic Three
Point (`STP`). -/
def stpCandidates (x s : E) (α : ℝ) : Fin 3 → E := ![x - α • s, x + α • s, x]

/-- Definitional unfolding of `Papers.arxiv_2210_05824.stpCandidates`. -/
theorem stpCandidates_def (x s : E) (α : ℝ) :
    stpCandidates x s α = ![x - α • s, x + α • s, x] := by unfold stpCandidates; rfl

/-- Zeroth candidate of `stpCandidates x s α` is `x - α • s`. -/
@[simp, grind =]
theorem stpCandidates_zero (x s : E) (α : ℝ) : stpCandidates x s α 0 = x - α • s := by
  unfold stpCandidates; rfl

/-- First candidate of `stpCandidates x s α` is `x + α • s`. -/
@[simp, grind =]
theorem stpCandidates_one (x s : E) (α : ℝ) : stpCandidates x s α 1 = x + α • s := by
  unfold stpCandidates; rfl

/-- Second candidate of `stpCandidates x s α` is `x`. -/
@[simp, grind =]
theorem stpCandidates_two (x s : E) (α : ℝ) : stpCandidates x s α 2 = x := by
  unfold stpCandidates; rfl

/-- Single `STP` iteration packaged as a `ComparisonOnlyIter` taking the argmin over the three
candidates `x - α • s`, `x + α • s`, and `x`. -/
def stpIter (x s : E) (α : ℝ) : ComparisonOnlyIter E E :=
  .argmin 3 (stpCandidates x s α) (stpCandidates x s α)

/-- Definitional unfolding of `Papers.arxiv_2210_05824.stpIter`. -/
theorem stpIter_def (x s : E) (α : ℝ) :
    stpIter x s α = .argmin 3 (stpCandidates x s α) (stpCandidates x s α) := by
  unfold stpIter; rfl

/-- One zeroth-order step of `STP` (minimizing exact objective values over `stpCandidates`) on
objective `f : E → ℝ`. -/
noncomputable def stpStepZOO (f : E → ℝ) (x s : E) (α : ℝ) : E :=
  (stpIter x s α).toZOOAlg.run f

/-- Definitional unfolding of `Papers.arxiv_2210_05824.stpStepZOO`. -/
theorem stpStepZOO_def (f : E → ℝ) (x s : E) (α : ℝ) :
    stpStepZOO f x s α = (stpIter x s α).toZOOAlg.run f := by unfold stpStepZOO; rfl

/-- One comparison-based step of `STP` driven by `comparisonOracle f` with tie-breaking choice
`tieCoin : ℕ → Bool`. -/
noncomputable def stpStepCBO (f : E → ℝ) (x s : E) (α : ℝ)
    (tieCoin : ℕ → Bool := fun _ ↦ true) : E :=
  ((stpIter x s α).toCBOAlg tieCoin).run (fun p ↦ comparisonOracle f p.1 p.2)

/-- Definitional unfolding of `Papers.arxiv_2210_05824.stpStepCBO`. -/
theorem stpStepCBO_def (f : E → ℝ) (x s : E) (α : ℝ) (tieCoin : ℕ → Bool) :
    stpStepCBO f x s α tieCoin =
      ((stpIter x s α).toCBOAlg tieCoin).run (fun p ↦ comparisonOracle f p.1 p.2) := by
  unfold stpStepCBO; rfl

/-- `T`-step zeroth-order `STP` rollout as a `QueryComplexity.OracleAlg` decision tree via
`comparisonOnlyZOORollout`. -/
noncomputable def stpRolloutZOO (T : ℕ) (x₀ : E) (s : ℕ → E) (α : ℕ → ℝ) :
    OracleAlg E (fun _ ↦ ℝ) E :=
  comparisonOnlyZOORollout T (fun t x ↦ stpIter x (s t.val) (α t.val)) x₀

/-- Definitional unfolding of `Papers.arxiv_2210_05824.stpRolloutZOO`. -/
theorem stpRolloutZOO_def (T : ℕ) (x₀ : E) (s : ℕ → E) (α : ℕ → ℝ) :
    stpRolloutZOO T x₀ s α =
      comparisonOnlyZOORollout T (fun t x ↦ stpIter x (s t.val) (α t.val)) x₀ := by
  unfold stpRolloutZOO; rfl

/-- `T`-step comparison-based `STP` rollout as a `QueryComplexity.OracleAlg` decision tree via
`comparisonOnlyRollout`. -/
def stpRolloutCBO (T : ℕ) (x₀ : E) (s : ℕ → E) (α : ℕ → ℝ)
    (tieCoin : ℕ → ℕ → Bool := fun _ _ ↦ true) : OracleAlg (E × E) (fun _ ↦ ℤ) E :=
  comparisonOnlyRollout T (fun t x ↦ stpIter x (s t.val) (α t.val)) x₀ (fun t ↦ tieCoin t.val)

/-- Definitional unfolding of `Papers.arxiv_2210_05824.stpRolloutCBO`. -/
theorem stpRolloutCBO_def (T : ℕ) (x₀ : E) (s : ℕ → E) (α : ℕ → ℝ) (tieCoin : ℕ → ℕ → Bool) :
    stpRolloutCBO T x₀ s α tieCoin =
      comparisonOnlyRollout T (fun t x ↦ stpIter x (s t.val) (α t.val)) x₀
        (fun t ↦ tieCoin t.val) := by
  unfold stpRolloutCBO; rfl

/-- Recursive `ℕ`-indexed trajectory of zeroth-order `STP` starting from `x₀`. -/
noncomputable def stpTrajectoryZOO (f : E → ℝ) (x₀ : E) (s : ℕ → E) (α : ℕ → ℝ) : ℕ → E
  | 0 => x₀
  | k + 1 => stpStepZOO f (stpTrajectoryZOO f x₀ s α k) (s k) (α k)

/-- Initial iterate of `stpTrajectoryZOO` equals `x₀`. -/
@[simp, grind =]
theorem stpTrajectoryZOO_zero (f : E → ℝ) (x₀ : E) (s : ℕ → E) (α : ℕ → ℝ) :
    stpTrajectoryZOO f x₀ s α 0 = x₀ := by unfold stpTrajectoryZOO; rfl

/-- Successor iterate of `stpTrajectoryZOO` applies `stpStepZOO`. -/
@[simp, grind =]
theorem stpTrajectoryZOO_succ (f : E → ℝ) (x₀ : E) (s : ℕ → E) (α : ℕ → ℝ) (k : ℕ) :
    stpTrajectoryZOO f x₀ s α (k + 1) =
      stpStepZOO f (stpTrajectoryZOO f x₀ s α k) (s k) (α k) := by
  conv_lhs => unfold stpTrajectoryZOO

/-- Recursive `ℕ`-indexed trajectory of comparison-based `STP` starting from `x₀`. -/
noncomputable def stpTrajectoryCBO (f : E → ℝ) (x₀ : E) (s : ℕ → E) (α : ℕ → ℝ)
    (tieCoin : ℕ → ℕ → Bool := fun _ _ ↦ true) : ℕ → E
  | 0 => x₀
  | k + 1 => stpStepCBO f (stpTrajectoryCBO f x₀ s α tieCoin k) (s k) (α k) (tieCoin k)

/-- Initial iterate of `stpTrajectoryCBO` equals `x₀`. -/
@[simp, grind =]
theorem stpTrajectoryCBO_zero (f : E → ℝ) (x₀ : E) (s : ℕ → E) (α : ℕ → ℝ)
    (tieCoin : ℕ → ℕ → Bool) : stpTrajectoryCBO f x₀ s α tieCoin 0 = x₀ := by
  unfold stpTrajectoryCBO; rfl

/-- Successor iterate of `stpTrajectoryCBO` applies `stpStepCBO`. -/
@[simp, grind =]
theorem stpTrajectoryCBO_succ (f : E → ℝ) (x₀ : E) (s : ℕ → E) (α : ℕ → ℝ)
    (tieCoin : ℕ → ℕ → Bool) (k : ℕ) :
    stpTrajectoryCBO f x₀ s α tieCoin (k + 1) =
      stpStepCBO f (stpTrajectoryCBO f x₀ s α tieCoin k) (s k) (α k) (tieCoin k) := by
  conv_lhs => unfold stpTrajectoryCBO

/-- Equivalence between `stpTrajectoryZOO` at step `T` and executing `stpRolloutZOO T` against
`f`. -/
theorem stpTrajectoryZOO_eq_rollout (f : E → ℝ) (x₀ : E) (s : ℕ → E) (α : ℕ → ℝ) (T : ℕ) :
    stpTrajectoryZOO f x₀ s α T = (stpRolloutZOO T x₀ s α).run f := by
  induction T with
  | zero =>
    rw [stpTrajectoryZOO_zero, stpRolloutZOO_def, comparisonOnlyZOORollout_def,
      OracleAlg.foldFin_zero, OracleAlg.run_pure]
  | succ k ih =>
    rw [stpTrajectoryZOO_succ, ih, stpRolloutZOO_def, stpRolloutZOO_def]
    exact (comparisonOnlyZOORollout_succ_run k (fun t x ↦ stpIter x (s t) (α t)) x₀ f).symm

/-- Equivalence between `stpTrajectoryCBO` at step `T` and executing `stpRolloutCBO T` against
`comparisonOracle f`. -/
theorem stpTrajectoryCBO_eq_rollout (f : E → ℝ) (x₀ : E) (s : ℕ → E) (α : ℕ → ℝ)
    (tieCoin : ℕ → ℕ → Bool) (T : ℕ) :
    stpTrajectoryCBO f x₀ s α tieCoin T =
      (stpRolloutCBO T x₀ s α tieCoin).run (fun p ↦ comparisonOracle f p.1 p.2) := by
  induction T with
  | zero =>
    rw [stpTrajectoryCBO_zero, stpRolloutCBO_def, comparisonOnlyRollout_def,
      OracleAlg.foldFin_zero, OracleAlg.run_pure]
  | succ k ih =>
    rw [stpTrajectoryCBO_succ, ih, stpRolloutCBO_def, stpRolloutCBO_def]
    exact (comparisonOnlyRollout_succ_run k (fun t x ↦ stpIter x (s t) (α t)) x₀ tieCoin
      (fun p ↦ comparisonOracle f p.1 p.2)).symm

/-- One zeroth-order `STP` step issues exactly `3` function evaluations against any `f : E → ℝ`. -/
theorem stpStepZOO_queries (f : E → ℝ) (x s : E) (α : ℝ) :
    (stpIter x s α).toZOOAlg.queries f = 3 := by
  rw [stpIter_def, toZOOAlg_queries, ComparisonOnlyIter.zooM_argmin]

/-- One comparison-based `STP` step issues exactly `2` oracle queries against every oracle
`O : E × E → ℤ`. -/
theorem stpStepCBO_queries (x s : E) (α : ℝ) (tieCoin : ℕ → Bool) (O : E × E → ℤ) :
    ((stpIter x s α).toCBOAlg tieCoin).queries O = 2 := by
  rw [stpIter_def, toCBOAlg_argmin_queries]

/-- `T` steps of zeroth-order `STP` issue exactly `3 * T` function evaluations against `f`. -/
theorem stpTrajectoryZOO_queries (T : ℕ) (x₀ : E) (s : ℕ → E) (α : ℕ → ℝ) (f : E → ℝ) :
    (stpRolloutZOO T x₀ s α).queries f = 3 * T := by
  rw [stpRolloutZOO_def, comparisonOnlyZOORollout_def, OracleAlg.queries_foldFin_eq_sum]
  simp only [stpStepZOO_queries, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  ring

/-- `T` steps of comparison-based `STP` issue exactly `2 * T` oracle queries against every
oracle `O : E × E → ℤ`. -/
theorem stpTrajectoryCBO_queries (T : ℕ) (x₀ : E) (s : ℕ → E) (α : ℕ → ℝ)
    (tieCoin : ℕ → ℕ → Bool) (O : E × E → ℤ) :
    (stpRolloutCBO T x₀ s α tieCoin).queries O = 2 * T := by
  rw [stpRolloutCBO_def, comparisonOnlyRollout_def, OracleAlg.queries_foldFin_eq_sum]
  simp only [stpStepCBO_queries, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  ring

/-- Objective value of `stpStepCBO` equals the infimum of `f` over `stpCandidates x s α`. -/
theorem f_stpStepCBO_eq_inf' (f : E → ℝ) (x s : E) (α : ℝ) (tieCoin : ℕ → Bool) :
    f (stpStepCBO f x s α tieCoin) =
      Finset.univ.inf' Finset.univ_nonempty (f ∘ stpCandidates x s α) := by
  rw [stpStepCBO_def, stpIter_def, ComparisonOnlyIter.toCBOAlg_argmin, OracleAlg.run_map]
  exact f_compMinAlg_run_eq_inf' (stpCandidates x s α) (fun k ↦ tieCoin k.val) f

/-- Objective value of `stpStepZOO` equals the infimum of `f` over `stpCandidates x s α`. -/
theorem f_stpStepZOO_eq_inf' (f : E → ℝ) (x s : E) (α : ℝ) :
    f (stpStepZOO f x s α) =
      Finset.univ.inf' Finset.univ_nonempty (f ∘ stpCandidates x s α) := by
  rw [stpStepZOO_def, stpIter_def, ComparisonOnlyIter.toZOOAlg_argmin, OracleAlg.run_map,
    zooEvalAlg_run]
  exact apply_canonicalArgmin (f ∘ stpCandidates x s α)

private lemma inf_fin3_eq_min (v : Fin 3 → ℝ) :
    Finset.univ.inf' Finset.univ_nonempty v = min (min (v 0) (v 1)) (v 2) := by
  refine le_antisymm (le_min (le_min (Finset.inf'_le v (Finset.mem_univ 0))
    (Finset.inf'_le v (Finset.mem_univ 1))) (Finset.inf'_le v (Finset.mem_univ 2))) ?_
  refine Finset.le_inf' Finset.univ_nonempty v fun i _ ↦ ?_
  fin_cases i
  · exact (min_le_left _ _).trans (min_le_left _ _)
  · exact (min_le_left _ _).trans (min_le_right _ _)
  · exact min_le_right _ _

/-- Exact three-point minimization identity for `stpStepCBO`:
`f (stpStepCBO f x s α tieCoin) = min (min (f (x - α • s)) (f (x + α • s))) (f x)`. -/
theorem f_stpStepCBO_eq_min (f : E → ℝ) (x s : E) (α : ℝ) (tieCoin : ℕ → Bool) :
    f (stpStepCBO f x s α tieCoin) = min (min (f (x - α • s)) (f (x + α • s))) (f x) := by
  rw [f_stpStepCBO_eq_inf' f x s α tieCoin, inf_fin3_eq_min]
  simp only [Function.comp_apply, stpCandidates_zero, stpCandidates_one, stpCandidates_two]

/-- Exact three-point minimization identity for `stpStepZOO`:
`f (stpStepZOO f x s α) = min (min (f (x - α • s)) (f (x + α • s))) (f x)`. -/
theorem f_stpStepZOO_eq_min (f : E → ℝ) (x s : E) (α : ℝ) :
    f (stpStepZOO f x s α) = min (min (f (x - α • s)) (f (x + α • s))) (f x) := by
  rw [f_stpStepZOO_eq_inf' f x s α, inf_fin3_eq_min]
  simp only [Function.comp_apply, stpCandidates_zero, stpCandidates_one, stpCandidates_two]

/-- Regardless of tie-breaking, `stpStepCBO` attains the exact same objective value as
`stpStepZOO`. -/
theorem f_stpStepCBO_eq_f_stpStepZOO (f : E → ℝ) (x s : E) (α : ℝ) (tieCoin : ℕ → Bool) :
    f (stpStepCBO f x s α tieCoin) = f (stpStepZOO f x s α) :=
  (f_stpStepCBO_eq_inf' f x s α tieCoin).trans (f_stpStepZOO_eq_inf' f x s α).symm

/-- When `f` is injective on the three `STP` candidates, `stpStepCBO` returns the exact same point
in `E` as `stpStepZOO`. -/
theorem stpStepCBO_eq_stpStepZOO_of_injective (f : E → ℝ) (x s : E) (α : ℝ)
    (tieCoin : ℕ → Bool) (hinj : Function.Injective (f ∘ stpCandidates x s α)) :
    stpStepCBO f x s α tieCoin = stpStepZOO f x s α := by
  rw [stpStepCBO_def, stpStepZOO_def]
  refine comparisonOnlyIter_cbo_run_eq_of_injective (stpIter x s α) f tieCoin ?_
  rwa [stpIter_def, ComparisonOnlyIter.candidates_argmin]

/-- Non-increase at the current iterate: `f (stpStepCBO f x s α tieCoin) ≤ f x`. -/
theorem f_stpStepCBO_le_self (f : E → ℝ) (x s : E) (α : ℝ) (tieCoin : ℕ → Bool) :
    f (stpStepCBO f x s α tieCoin) ≤ f x := by
  rw [f_stpStepCBO_eq_min f x s α tieCoin]; exact min_le_right _ _

/-- Upper bound by the negative step: `f (stpStepCBO f x s α tieCoin) ≤ f (x - α • s)`. -/
theorem f_stpStepCBO_le_sub (f : E → ℝ) (x s : E) (α : ℝ) (tieCoin : ℕ → Bool) :
    f (stpStepCBO f x s α tieCoin) ≤ f (x - α • s) := by
  rw [f_stpStepCBO_eq_min f x s α tieCoin]; exact (min_le_left _ _).trans (min_le_left _ _)

/-- Upper bound by the positive step: `f (stpStepCBO f x s α tieCoin) ≤ f (x + α • s)`. -/
theorem f_stpStepCBO_le_add (f : E → ℝ) (x s : E) (α : ℝ) (tieCoin : ℕ → Bool) :
    f (stpStepCBO f x s α tieCoin) ≤ f (x + α • s) := by
  rw [f_stpStepCBO_eq_min f x s α tieCoin]; exact (min_le_left _ _).trans (min_le_right _ _)

/-- Combined three-point upper bound for `stpStepCBO`: the next iterate achieves objective value
at most `f x`, `f (x - α • s)`, and `f (x + α • s)`. -/
theorem f_stpStepCBO_le (f : E → ℝ) (x s : E) (α : ℝ) (tieCoin : ℕ → Bool) :
    f (stpStepCBO f x s α tieCoin) ≤ f x ∧
      f (stpStepCBO f x s α tieCoin) ≤ f (x - α • s) ∧
      f (stpStepCBO f x s α tieCoin) ≤ f (x + α • s) :=
  ⟨f_stpStepCBO_le_self f x s α tieCoin, f_stpStepCBO_le_sub f x s α tieCoin,
    f_stpStepCBO_le_add f x s α tieCoin⟩

/-- Objective values along any comparison-based `STP` trajectory are nonincreasing over `ℕ`. -/
theorem antitone_stpTrajectoryCBO (f : E → ℝ) (x₀ : E) (dir : ℕ → E) (α : ℕ → ℝ)
    (tieCoin : ℕ → ℕ → Bool) :
    Antitone (fun k ↦ f (stpTrajectoryCBO f x₀ dir α tieCoin k)) :=
  antitone_nat_of_succ_le fun k ↦ f_stpStepCBO_le_self f _ (dir k) (α k) (tieCoin k)

/-- Objective values along any zeroth-order `STP` trajectory are nonincreasing over `ℕ`. -/
theorem antitone_stpTrajectoryZOO (f : E → ℝ) (x₀ : E) (dir : ℕ → E) (α : ℕ → ℝ) :
    Antitone (fun k ↦ f (stpTrajectoryZOO f x₀ dir α k)) :=
  antitone_nat_of_succ_le fun k ↦ by
    rw [stpTrajectoryZOO_succ, ← f_stpStepCBO_eq_f_stpStepZOO f _ (dir k) (α k) (fun _ ↦ true)]
    exact f_stpStepCBO_le_self f _ (dir k) (α k) (fun _ ↦ true)

/-- Monotone transformation invariance of `stpStepCBO`: composing `f` with any `StrictMono φ`
leaves the comparison-based `STP` step identically unchanged. -/
theorem stpStepCBO_comp_strictMono (f : E → ℝ) {φ : ℝ → ℝ} (hφ : StrictMono φ)
    (x s : E) (α : ℝ) (tieCoin : ℕ → Bool) :
    stpStepCBO (φ ∘ f) x s α tieCoin = stpStepCBO f x s α tieCoin := by
  rw [stpStepCBO_def, stpStepCBO_def, toCBOAlg_run_comp_strictMono (stpIter x s α) tieCoin f hφ]

/-- Monotone transformation invariance of the full comparison-based `STP` trajectory. -/
theorem stpTrajectoryCBO_comp_strictMono (f : E → ℝ) {φ : ℝ → ℝ} (hφ : StrictMono φ)
    (x₀ : E) (dir : ℕ → E) (α : ℕ → ℝ) (tieCoin : ℕ → ℕ → Bool) (k : ℕ) :
    stpTrajectoryCBO (φ ∘ f) x₀ dir α tieCoin k = stpTrajectoryCBO f x₀ dir α tieCoin k := by
  induction k with
  | zero => simp [stpTrajectoryCBO_zero]
  | succ k ih =>
    rw [stpTrajectoryCBO_succ, stpTrajectoryCBO_succ, ih, stpStepCBO_comp_strictMono f hφ]

end Core

/-! #### Smoothness and Descent Guarantees on `EuclideanSpace ℝ (Fin n)` -/

section SmoothDescent

/-- Descent lemma for `L`-smooth functions on `EuclideanSpace ℝ (Fin n)` via the fundamental
theorem of calculus along `t ↦ f (x + t • h)` on `[0, 1]`. -/
theorem f_sub_le_of_lipschitzGrad {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {L : ℝ}
    (hL : 0 ≤ L) (hf : ∀ z, DifferentiableAt ℝ f z)
    (hlip : ∀ y z, ‖∇ f y - ∇ f z‖ ≤ L * ‖y - z‖) (x h : EuclideanSpace ℝ (Fin n)) :
    f (x + h) ≤ f x + ⟪∇ f x, h⟫_ℝ + (L / 2) * ‖h‖ ^ 2 := by
  let φ : ℝ → ℝ := fun t ↦ f (x + t • h)
  have hderiv : ∀ t : ℝ, HasDerivAt φ ⟪∇ f (x + t • h), h⟫_ℝ t := fun t ↦ by
    have hline : HasDerivAt (fun s : ℝ ↦ x + s • h) h t := by
      simpa using ((hasDerivAt_id t).smul_const h).const_add x
    simpa [φ, Function.comp_def, InnerProductSpace.toDual_apply_apply] using
      (hf (x + t • h)).hasGradientAt.hasFDerivAt.comp_hasDerivAt t hline
  have hgrad_lip : LipschitzWith (Real.toNNReal L) (∇ f) :=
    LipschitzWith.of_dist_le_mul fun y z ↦ by
      simpa [dist_eq_norm, Real.coe_toNNReal L hL] using hlip y z
  have hderiv_cont : Continuous (fun t : ℝ ↦ ⟪∇ f (x + t • h), h⟫_ℝ) :=
    (hgrad_lip.continuous.comp (continuous_const.add (continuous_id.smul continuous_const))).inner
      continuous_const
  have hint : IntervalIntegrable (fun t : ℝ ↦ ⟪∇ f (x + t • h), h⟫_ℝ) volume 0 1 :=
    hderiv_cont.intervalIntegrable 0 1
  have hftc : (∫ t in (0 : ℝ)..1, ⟪∇ f (x + t • h), h⟫_ℝ) = f (x + h) - f x := by
    simpa [φ] using intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hderiv t) hint
  have hmaj_int : IntervalIntegrable (fun t : ℝ ↦ ⟪∇ f x, h⟫_ℝ + L * ‖h‖ ^ 2 * t) volume 0 1 :=
    (by fun_prop : Continuous fun t : ℝ ↦ ⟪∇ f x, h⟫_ℝ + L * ‖h‖ ^ 2 * t).intervalIntegrable 0 1
  have hpt : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ⟪∇ f (x + t • h), h⟫_ℝ ≤ ⟪∇ f x, h⟫_ℝ + L * ‖h‖ ^ 2 * t := fun t ht ↦ by
    have hcs := real_inner_le_norm (∇ f (x + t • h) - ∇ f x) h
    rw [inner_sub_left] at hcs
    have hgt := hlip (x + t • h) x
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1] at hgt
    have hmul := mul_le_mul_of_nonneg_right hgt (norm_nonneg h)
    have hrhs : L * (t * ‖h‖) * ‖h‖ = L * ‖h‖ ^ 2 * t := by ring
    linarith
  have hmono := intervalIntegral.integral_mono_on zero_le_one hint hmaj_int hpt
  rw [hftc, intervalIntegral.integral_add intervalIntegrable_const
    (intervalIntegral.intervalIntegrable_id.const_mul _),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id] at hmono
  have hquad : (1 - 0 : ℝ) • ⟪∇ f x, h⟫_ℝ + L * ‖h‖ ^ 2 * ((1 ^ 2 - 0 ^ 2) / 2) =
      ⟪∇ f x, h⟫_ℝ + (L / 2) * ‖h‖ ^ 2 := by simp only [smul_eq_mul]; ring
  linarith

/-- Stepwise descent bound for `stpStepCBO` on `L`-smooth objectives for arbitrary real step size
`α : ℝ` (tight in `|α|`). -/
theorem f_stpStepCBO_le_abs_of_lipschitzGrad {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {L : ℝ}
    (hL : 0 ≤ L) (hf : ∀ z, DifferentiableAt ℝ f z)
    (hlip : ∀ y z, ‖∇ f y - ∇ f z‖ ≤ L * ‖y - z‖)
    (x s : EuclideanSpace ℝ (Fin n)) (α : ℝ) (tieCoin : ℕ → Bool) :
    f (stpStepCBO f x s α tieCoin) ≤
      f x - |α| * |⟪∇ f x, s⟫_ℝ| + (L / 2) * α ^ 2 * ‖s‖ ^ 2 := by
  have hnorm : ‖α • s‖ ^ 2 = α ^ 2 * ‖s‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hneg_norm : ‖-(α • s)‖ ^ 2 = α ^ 2 * ‖s‖ ^ 2 := by rw [norm_neg, hnorm]
  rw [← abs_mul]
  rcases le_total 0 (α * ⟪∇ f x, s⟫_ℝ) with hprod | hprod
  · have hsub := f_sub_le_of_lipschitzGrad hL hf hlip x (-(α • s))
    rw [← sub_eq_add_neg, inner_neg_right, real_inner_smul_right, hneg_norm] at hsub
    have hstep := (f_stpStepCBO_le_sub f x s α tieCoin).trans hsub
    rw [abs_of_nonneg hprod]; linarith
  · have hadd := f_sub_le_of_lipschitzGrad hL hf hlip x (α • s)
    rw [real_inner_smul_right, hnorm] at hadd
    have hstep := (f_stpStepCBO_le_add f x s α tieCoin).trans hadd
    rw [abs_of_nonpos hprod]; linarith

/-- Stepwise descent guarantee for `stpStepCBO` on `L`-smooth objectives for `0 ≤ α`:
`f (stpStepCBO f x s α tieCoin) ≤ f x - α * |⟪∇ f x, s⟫_ℝ| + (L / 2) * α ^ 2 * ‖s‖ ^ 2`. -/
theorem f_stpStepCBO_le_of_lipschitzGrad {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {L : ℝ}
    (hL : 0 ≤ L) (hf : ∀ z, DifferentiableAt ℝ f z)
    (hlip : ∀ y z, ‖∇ f y - ∇ f z‖ ≤ L * ‖y - z‖)
    (x s : EuclideanSpace ℝ (Fin n)) {α : ℝ} (hα : 0 ≤ α) (tieCoin : ℕ → Bool) :
    f (stpStepCBO f x s α tieCoin) ≤
      f x - α * |⟪∇ f x, s⟫_ℝ| + (L / 2) * α ^ 2 * ‖s‖ ^ 2 := by
  calc f (stpStepCBO f x s α tieCoin)
      ≤ f x - |α| * |⟪∇ f x, s⟫_ℝ| + (L / 2) * α ^ 2 * ‖s‖ ^ 2 :=
        f_stpStepCBO_le_abs_of_lipschitzGrad hL hf hlip x s α tieCoin
    _ = f x - α * |⟪∇ f x, s⟫_ℝ| + (L / 2) * α ^ 2 * ‖s‖ ^ 2 := by rw [abs_of_nonneg hα]

/-- Strict descent guarantee for `stpStepCBO` on `L`-smooth objectives whenever `0 < L`, `s ≠ 0`,
`0 < α`, and `α < 2 * |⟪∇ f x, s⟫_ℝ| / (L * ‖s‖ ^ 2)` (which in particular entails
`⟪∇ f x, s⟫_ℝ ≠ 0`). -/
theorem f_stpStepCBO_lt_of_lipschitzGrad {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {L : ℝ}
    (hL : 0 < L) (hf : ∀ z, DifferentiableAt ℝ f z)
    (hlip : ∀ y z, ‖∇ f y - ∇ f z‖ ≤ L * ‖y - z‖)
    {x s : EuclideanSpace ℝ (Fin n)} (hs : s ≠ 0) {α : ℝ} (hα0 : 0 < α)
    (hα : α < 2 * |⟪∇ f x, s⟫_ℝ| / (L * ‖s‖ ^ 2)) (tieCoin : ℕ → Bool) :
    f (stpStepCBO f x s α tieCoin) < f x := by
  have hden_pos : 0 < L * ‖s‖ ^ 2 := mul_pos hL (sq_pos_of_pos (norm_pos_iff.mpr hs))
  have hmul : α * (L * ‖s‖ ^ 2) < 2 * |⟪∇ f x, s⟫_ℝ| := (lt_div_iff₀ hden_pos).mp hα
  have hlin : (L / 2) * α * ‖s‖ ^ 2 < |⟪∇ f x, s⟫_ℝ| := by linarith
  have hquad : (L / 2) * α ^ 2 * ‖s‖ ^ 2 < α * |⟪∇ f x, s⟫_ℝ| := by
    have h2 := mul_lt_mul_of_pos_left hlin hα0
    linarith [show α * ((L / 2) * α * ‖s‖ ^ 2) = (L / 2) * α ^ 2 * ‖s‖ ^ 2 by ring]
  have hle := f_stpStepCBO_le_of_lipschitzGrad hL.le hf hlip x s hα0.le tieCoin
  linarith

/-- Existence of a strictly descending positive step size for `stpStepCBO` whenever `0 < L`,
`s ≠ 0`, and `⟪∇ f x, s⟫_ℝ ≠ 0`, witnessed at `α = |⟪∇ f x, s⟫_ℝ| / (L * ‖s‖ ^ 2)`. -/
theorem exists_stepsize_f_stpStepCBO_lt_of_lipschitzGrad {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {L : ℝ} (hL : 0 < L) (hf : ∀ z, DifferentiableAt ℝ f z)
    (hlip : ∀ y z, ‖∇ f y - ∇ f z‖ ≤ L * ‖y - z‖)
    {x s : EuclideanSpace ℝ (Fin n)} (hs : s ≠ 0) (hinner : ⟪∇ f x, s⟫_ℝ ≠ 0)
    (tieCoin : ℕ → Bool) :
    ∃ α > 0, f (stpStepCBO f x s α tieCoin) < f x := by
  have hden_pos : 0 < L * ‖s‖ ^ 2 := mul_pos hL (sq_pos_of_pos (norm_pos_iff.mpr hs))
  have hg_pos : 0 < |⟪∇ f x, s⟫_ℝ| := abs_pos.mpr hinner
  refine ⟨|⟪∇ f x, s⟫_ℝ| / (L * ‖s‖ ^ 2), div_pos hg_pos hden_pos, ?_⟩
  refine f_stpStepCBO_lt_of_lipschitzGrad hL hf hlip hs (div_pos hg_pos hden_pos) ?_ tieCoin
  exact div_lt_div_of_pos_right (by linarith) hden_pos

private lemma nonSparseQuadratic_lipschitzGrad (n : ℕ) (y z : EuclideanSpace ℝ (Fin n)) :
    ‖∇ (nonSparseQuadratic n) y - ∇ (nonSparseQuadratic n) z‖ ≤ 2 * ‖y - z‖ := by
  rw [gradient_nonSparseQuadratic, gradient_nonSparseQuadratic, ← smul_sub, norm_smul,
    Real.norm_of_nonneg zero_le_two]

private lemma sparseQuadratic_lipschitzGrad (n k : ℕ) (hk : k ≤ n)
    (y z : EuclideanSpace ℝ (Fin n)) :
    ‖∇ (sparseQuadratic n k hk) y - ∇ (sparseQuadratic n k hk) z‖ ≤ 2 * ‖y - z‖ := by
  rw [gradient_sparseQuadratic, gradient_sparseQuadratic]
  have hdiff :
      (∑ i : Fin k, EuclideanSpace.single (Fin.castLE hk i) (2 * y (Fin.castLE hk i))) -
        (∑ i : Fin k, EuclideanSpace.single (Fin.castLE hk i) (2 * z (Fin.castLE hk i))) =
        ∑ i : Fin k, EuclideanSpace.single (Fin.castLE hk i)
          (2 * (y (Fin.castLE hk i) - z (Fin.castLE hk i))) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ext j; simp only [PiLp.sub_apply, PiLp.single_apply]; split_ifs <;> ring
  rw [hdiff]
  have hsq : ‖∑ i : Fin k, EuclideanSpace.single (Fin.castLE hk i)
      (2 * (y (Fin.castLE hk i) - z (Fin.castLE hk i)))‖ ^ 2 ≤ (2 * ‖y - z‖) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    conv_rhs => rw [mul_pow, EuclideanSpace.real_norm_sq_eq (y - z)]
    have hcoord : ∀ j : Fin n, ((∑ i : Fin k, EuclideanSpace.single (Fin.castLE hk i)
        (2 * (y (Fin.castLE hk i) - z (Fin.castLE hk i)))) j) ^ 2 ≤ (2 * (y j - z j)) ^ 2 := by
      intro j
      simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.single_apply]
      by_cases hj : j.val < k
      · let i₀ : Fin k := ⟨j.val, hj⟩
        have heq : Fin.castLE hk i₀ = j := Fin.ext rfl
        rw [Finset.sum_eq_single i₀]
        · simp [heq]
        · intro b _ hb
          exact ite_eq_right fun hbj ↦ hb (Fin.castLE_injective hk (hbj.symm.trans heq))
        · intro hmem; exact absurd (Finset.mem_univ i₀) hmem
      · have hzero : (∑ i : Fin k, if j = Fin.castLE hk i then
            2 * (y (Fin.castLE hk i) - z (Fin.castLE hk i)) else 0) = 0 := by
          refine Finset.sum_eq_zero fun i _ ↦
            ite_eq_right fun (hji : j = Fin.castLE hk i) ↦ hj (hji ▸ i.isLt)
        rw [hzero, sq, mul_zero]; exact sq_nonneg _
    calc ∑ j : Fin n, ((∑ i : Fin k, EuclideanSpace.single (Fin.castLE hk i)
          (2 * (y (Fin.castLE hk i) - z (Fin.castLE hk i)))) j) ^ 2
        ≤ ∑ j : Fin n, (2 * (y j - z j)) ^ 2 := Finset.sum_le_sum fun j _ ↦ hcoord j
      _ = 2 ^ 2 * ∑ j : Fin n, ((y - z) j) ^ 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [PiLp.sub_apply]; ring
  have hsqrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (mul_nonneg zero_le_two (norm_nonneg _))] at hsqrt

/-- Specialization of `f_stpStepCBO_le_of_lipschitzGrad` to `nonSparseQuadratic n` (with
`L = 2`): for `0 ≤ α`, `nonSparseQuadratic n (stpStepCBO (nonSparseQuadratic n) x s α tieCoin)` is
bounded above by `nonSparseQuadratic n x - 2 * α * |⟪x, s⟫_ℝ| + α ^ 2 * ‖s‖ ^ 2`. -/
theorem f_stpStepCBO_nonSparseQuadratic_le (n : ℕ) (x s : EuclideanSpace ℝ (Fin n)) {α : ℝ}
    (hα : 0 ≤ α) (tieCoin : ℕ → Bool) :
    nonSparseQuadratic n (stpStepCBO (nonSparseQuadratic n) x s α tieCoin) ≤
      nonSparseQuadratic n x - 2 * α * |⟪x, s⟫_ℝ| + α ^ 2 * ‖s‖ ^ 2 := by
  have hle := f_stpStepCBO_le_of_lipschitzGrad (L := 2) zero_le_two
    (fun z ↦ (hasGradientAt_nonSparseQuadratic n z).differentiableAt)
    (nonSparseQuadratic_lipschitzGrad n) x s hα tieCoin
  rw [gradient_nonSparseQuadratic, real_inner_smul_left, abs_mul, abs_of_nonneg zero_le_two] at hle
  linarith

/-- Concrete strict-descent witness on `paperNonSparseQuadratic` (`n = 200`): starting at the
all-ones vector `x₀` along the canonical basis direction `e₀`, `stpStepCBO` achieves strict
descent for every `tieCoin : ℕ → Bool` at `α = 1 / 2`. -/
theorem stpStepCBO_paperNonSparseQuadratic_witness (tieCoin : ℕ → Bool) :
    let x₀ : EuclideanSpace ℝ (Fin 200) := (WithLp.equiv 2 (Fin 200 → ℝ)).symm (fun _ ↦ 1)
    let e₀ : EuclideanSpace ℝ (Fin 200) := EuclideanSpace.single 0 (1 : ℝ)
    e₀ ≠ 0 ∧ ⟪∇ paperNonSparseQuadratic x₀, e₀⟫_ℝ = 2 ∧
      paperNonSparseQuadratic (stpStepCBO paperNonSparseQuadratic x₀ e₀ (1 / 2) tieCoin) <
        paperNonSparseQuadratic x₀ := by
  intro x₀ e₀
  have he₀ : e₀ ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 200) ↦ v 0) h; simp [e₀] at h0
  have hnorm : ‖e₀‖ = 1 := by simp [e₀]
  have hinner : ⟪∇ paperNonSparseQuadratic x₀, e₀⟫_ℝ = 2 := by
    rw [paperNonSparseQuadratic_def, gradient_nonSparseQuadratic, real_inner_smul_left]
    simp [e₀, x₀, EuclideanSpace.inner_single_right]
  refine ⟨he₀, hinner, ?_⟩
  rw [paperNonSparseQuadratic_def]
  refine f_stpStepCBO_lt_of_lipschitzGrad (L := 2) two_pos
    (fun z ↦ (hasGradientAt_nonSparseQuadratic 200 z).differentiableAt)
    (nonSparseQuadratic_lipschitzGrad 200) he₀ (by norm_num) ?_ tieCoin
  rw [← paperNonSparseQuadratic_def, hinner, hnorm]; norm_num

/-- Concrete strict-descent witness on `paperSparseQuadratic` (`n = 200`, `k = 20`): starting at
the all-ones vector `x₀` along the canonical basis direction `e₀`, `stpStepCBO` achieves strict
descent for every `tieCoin : ℕ → Bool` at `α = 1 / 2`. -/
theorem stpStepCBO_paperSparseQuadratic_witness (tieCoin : ℕ → Bool) :
    let x₀ : EuclideanSpace ℝ (Fin 200) := (WithLp.equiv 2 (Fin 200 → ℝ)).symm (fun _ ↦ 1)
    let e₀ : EuclideanSpace ℝ (Fin 200) := EuclideanSpace.single 0 (1 : ℝ)
    e₀ ≠ 0 ∧ ⟪∇ paperSparseQuadratic x₀, e₀⟫_ℝ = 2 ∧
      paperSparseQuadratic (stpStepCBO paperSparseQuadratic x₀ e₀ (1 / 2) tieCoin) <
        paperSparseQuadratic x₀ := by
  intro x₀ e₀
  have he₀ : e₀ ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 200) ↦ v 0) h; simp [e₀] at h0
  have hnorm : ‖e₀‖ = 1 := by simp [e₀]
  have hinner : ⟪∇ paperSparseQuadratic x₀, e₀⟫_ℝ = 2 := by
    rw [paperSparseQuadratic_def, gradient_sparseQuadratic, sum_inner]
    rw [Finset.sum_eq_single (0 : Fin 20)]
    · have hx0 : x₀ 0 = 1 := rfl
      rw [real_inner_comm, EuclideanSpace.inner_single_right]; simp [e₀, hx0]
    · intro i _ hi
      have hne : (Fin.castLE (by decide : 20 ≤ 200) i) ≠ (0 : Fin 200) :=
        fun h ↦ hi (Fin.ext (by simpa using congrArg Fin.val h))
      rw [real_inner_comm, EuclideanSpace.inner_single_right]; simp [e₀, hne]
    · intro hmem; exact absurd (Finset.mem_univ (0 : Fin 20)) hmem
  refine ⟨he₀, hinner, ?_⟩
  rw [paperSparseQuadratic_def]
  refine f_stpStepCBO_lt_of_lipschitzGrad (L := 2) two_pos
    (fun z ↦ (hasGradientAt_sparseQuadratic 200 20 (by decide) z).differentiableAt)
    (sparseQuadratic_lipschitzGrad 200 20 (by decide)) he₀ (by norm_num) ?_ tieCoin
  rw [← paperSparseQuadratic_def, hinner, hnorm]; norm_num

end SmoothDescent

end STP

/-! ### Part B: Gradientless Descent with Binary Search (`GLD`) -/

section GLD

/-- Binary-search trial radius `r_k = 2⁻¹ ^ k * R` at scale index `k : ℕ`. -/
noncomputable def gldRadius (R : ℝ) (k : ℕ) : ℝ := (2 : ℝ)⁻¹ ^ k * R

/-- Definitional unfolding of `Papers.arxiv_2210_05824.gldRadius`. -/
theorem gldRadius_def (R : ℝ) (k : ℕ) : gldRadius R k = (2 : ℝ)⁻¹ ^ k * R := by
  unfold gldRadius; rfl

/-- At scale `0`, `gldRadius R 0 = R`. -/
@[simp, grind =]
theorem gldRadius_zero (R : ℝ) : gldRadius R 0 = R := by rw [gldRadius_def, pow_zero, one_mul]

/-- Successor identity `gldRadius R (k + 1) = (2 : ℝ)⁻¹ * gldRadius R k`. -/
@[simp, grind =]
theorem gldRadius_succ (R : ℝ) (k : ℕ) : gldRadius R (k + 1) = (2 : ℝ)⁻¹ * gldRadius R k := by
  rw [gldRadius_def, gldRadius_def, pow_succ', mul_assoc]

/-- Logarithmic binary-search scale count `⌈log₂(R / r)⌉` for search radii `R` and `r`. -/
noncomputable def gldNumScales (R r : ℝ) : ℕ := Nat.ceil (Real.logb 2 (R / r))

/-- Definitional unfolding of `Papers.arxiv_2210_05824.gldNumScales`. -/
theorem gldNumScales_def (R r : ℝ) : gldNumScales R r = Nat.ceil (Real.logb 2 (R / r)) := by
  unfold gldNumScales; rfl

/-- Positivity of `gldRadius R k` when `0 < R`. -/
theorem gldRadius_pos {R : ℝ} (hR : 0 < R) (k : ℕ) : 0 < gldRadius R k := by
  rw [gldRadius_def]; positivity

/-- Nonnegativity of `gldRadius R k` when `0 ≤ R`. -/
theorem gldRadius_nonneg {R : ℝ} (hR : 0 ≤ R) (k : ℕ) : 0 ≤ gldRadius R k := by
  rw [gldRadius_def]; positivity

/-- For `0 ≤ R`, `gldRadius R` is antitone in the scale index `k : ℕ`. -/
theorem gldRadius_antitone {R : ℝ} (hR : 0 ≤ R) : Antitone (gldRadius R) := by
  intro i j hij
  rw [gldRadius_def, gldRadius_def]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (by norm_num) (by norm_num) hij) hR

/-- For `0 ≤ R` and any `k : ℕ`, `gldRadius R k ≤ R`. -/
theorem gldRadius_le {R : ℝ} (hR : 0 ≤ R) (k : ℕ) : gldRadius R k ≤ R :=
  (gldRadius_antitone hR (Nat.zero_le k)).trans_eq (gldRadius_zero R)

/-- At scale `K = gldNumScales R r` (for `0 < R` and `0 < r`), `gldRadius R K ≤ r`. -/
theorem gldRadius_gldNumScales_le {R r : ℝ} (hR : 0 < R) (hr : 0 < r) :
    gldRadius R (gldNumScales R r) ≤ r := by
  rw [gldRadius_def, gldNumScales_def]
  have hlog : Real.logb 2 (R / r) ≤ (Nat.ceil (Real.logb 2 (R / r)) : ℝ) := Nat.le_ceil _
  have hrpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hlog
  rw [Real.rpow_logb two_pos (by norm_num) (div_pos hR hr), Real.rpow_natCast] at hrpow
  have hmul : R ≤ r * (2 : ℝ) ^ Nat.ceil (Real.logb 2 (R / r)) := by
    rw [mul_comm]; exact (div_le_iff₀ hr).mp hrpow
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ Nat.ceil (Real.logb 2 (R / r)) := by positivity
  rw [inv_pow]
  calc ((2 : ℝ) ^ Nat.ceil (Real.logb 2 (R / r)))⁻¹ * R
      ≤ ((2 : ℝ) ^ Nat.ceil (Real.logb 2 (R / r)))⁻¹ *
          (r * (2 : ℝ) ^ Nat.ceil (Real.logb 2 (R / r))) :=
        mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hpow_pos.le)
    _ = r := by field_simp [hpow_pos.ne']

/-- Tight lower bound on the finest binary-search radius when `0 < r ≤ R`:
`r / 2 < gldRadius R (gldNumScales R r)`. -/
theorem lt_gldRadius_gldNumScales {R r : ℝ} (hr : 0 < r) (hrR : r ≤ R) :
    r / 2 < gldRadius R (gldNumScales R r) := by
  rw [gldRadius_def, gldNumScales_def]
  have hceil_lt : (Nat.ceil (Real.logb 2 (R / r)) : ℝ) < Real.logb 2 (R / r) + 1 :=
    Nat.ceil_lt_add_one (Real.logb_nonneg one_lt_two ((one_le_div hr).mpr hrR))
  have hrpow := Real.rpow_lt_rpow_of_exponent_lt one_lt_two hceil_lt
  rw [Real.rpow_natCast, Real.rpow_add two_pos, Real.rpow_one,
    Real.rpow_logb two_pos (by norm_num) (div_pos (hr.trans_le hrR) hr)] at hrpow
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ Nat.ceil (Real.logb 2 (R / r)) := by positivity
  have hdiv : (2 : ℝ) ^ Nat.ceil (Real.logb 2 (R / r)) * (r / 2) < R := by
    have hmul := mul_lt_mul_of_pos_right hrpow (half_pos hr)
    have hrhs : R / r * 2 * (r / 2) = R := by field_simp [hr.ne']
    linarith
  have hinv := mul_lt_mul_of_pos_left hdiv (inv_pos.mpr hpow_pos)
  rw [inv_pow]
  calc r / 2 = ((2 : ℝ) ^ Nat.ceil (Real.logb 2 (R / r)))⁻¹ *
        ((2 : ℝ) ^ Nat.ceil (Real.logb 2 (R / r)) * (r / 2)) := by field_simp [hpow_pos.ne']
    _ < ((2 : ℝ) ^ Nat.ceil (Real.logb 2 (R / r)))⁻¹ * R := hinv

section Core

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Candidate tuple of size `K + 2` for one iteration of `GLD`: index `0` is the current point
`x`, and index `k.succ` (`k : Fin (K + 1)`) is the trial point `x + gldRadius R k.val • u k`. -/
noncomputable def gldCandidates (x : E) (R : ℝ) (K : ℕ) (u : Fin (K + 1) → E) : Fin (K + 2) → E :=
  Fin.cases x (fun k ↦ x + gldRadius R k.val • u k)

/-- Definitional unfolding of `Papers.arxiv_2210_05824.gldCandidates`. -/
theorem gldCandidates_def (x : E) (R : ℝ) (K : ℕ) (u : Fin (K + 1) → E) :
    gldCandidates x R K u = Fin.cases x (fun k ↦ x + gldRadius R k.val • u k) := by
  unfold gldCandidates; rfl

/-- Zeroth candidate of `gldCandidates x R K u` is the current point `x`. -/
@[simp, grind =]
theorem gldCandidates_zero (x : E) (R : ℝ) (K : ℕ) (u : Fin (K + 1) → E) :
    gldCandidates x R K u 0 = x := by simp [gldCandidates_def]

/-- Trial candidate `k.succ` of `gldCandidates x R K u` is `x + gldRadius R k.val • u k`. -/
@[simp, grind =]
theorem gldCandidates_succ (x : E) (R : ℝ) (K : ℕ) (u : Fin (K + 1) → E) (k : Fin (K + 1)) :
    gldCandidates x R K u k.succ = x + gldRadius R k.val • u k := by simp [gldCandidates_def]

/-- Single `GLD` iteration packaged as a `ComparisonOnlyIter` taking the argmin over
`gldCandidates x R K u`. -/
noncomputable def gldIter (x : E) (R : ℝ) (K : ℕ) (u : Fin (K + 1) → E) :
    ComparisonOnlyIter E E :=
  .argmin (K + 2) (gldCandidates x R K u) (gldCandidates x R K u)

/-- Definitional unfolding of `Papers.arxiv_2210_05824.gldIter`. -/
theorem gldIter_def (x : E) (R : ℝ) (K : ℕ) (u : Fin (K + 1) → E) :
    gldIter x R K u = .argmin (K + 2) (gldCandidates x R K u) (gldCandidates x R K u) := by
  unfold gldIter; rfl

/-- One zeroth-order step of `GLD` (minimizing exact objective values over `gldCandidates`) on
objective `f : E → ℝ`. -/
noncomputable def gldStepZOO (f : E → ℝ) (x : E) (R : ℝ) (K : ℕ) (u : Fin (K + 1) → E) : E :=
  (gldIter x R K u).toZOOAlg.run f

/-- Definitional unfolding of `Papers.arxiv_2210_05824.gldStepZOO`. -/
theorem gldStepZOO_def (f : E → ℝ) (x : E) (R : ℝ) (K : ℕ) (u : Fin (K + 1) → E) :
    gldStepZOO f x R K u = (gldIter x R K u).toZOOAlg.run f := by unfold gldStepZOO; rfl

/-- One comparison-based step of `GLD` driven by `comparisonOracle f` with tie-breaking choice
`tieCoin : ℕ → Bool`. -/
noncomputable def gldStepCBO (f : E → ℝ) (x : E) (R : ℝ) (K : ℕ) (u : Fin (K + 1) → E)
    (tieCoin : ℕ → Bool := fun _ ↦ true) : E :=
  ((gldIter x R K u).toCBOAlg tieCoin).run (fun p ↦ comparisonOracle f p.1 p.2)

/-- Definitional unfolding of `Papers.arxiv_2210_05824.gldStepCBO`. -/
theorem gldStepCBO_def (f : E → ℝ) (x : E) (R : ℝ) (K : ℕ) (u : Fin (K + 1) → E)
    (tieCoin : ℕ → Bool) :
    gldStepCBO f x R K u tieCoin =
      ((gldIter x R K u).toCBOAlg tieCoin).run (fun p ↦ comparisonOracle f p.1 p.2) := by
  unfold gldStepCBO; rfl

/-- `T`-step zeroth-order `GLD` rollout as a `QueryComplexity.OracleAlg` decision tree via
`comparisonOnlyZOORollout`. -/
noncomputable def gldRolloutZOO (T : ℕ) (x₀ : E) (R : ℝ) (K : ℕ)
    (u : ℕ → Fin (K + 1) → E) : OracleAlg E (fun _ ↦ ℝ) E :=
  comparisonOnlyZOORollout T (fun t x ↦ gldIter x R K (u t.val)) x₀

/-- Definitional unfolding of `Papers.arxiv_2210_05824.gldRolloutZOO`. -/
theorem gldRolloutZOO_def (T : ℕ) (x₀ : E) (R : ℝ) (K : ℕ) (u : ℕ → Fin (K + 1) → E) :
    gldRolloutZOO T x₀ R K u =
      comparisonOnlyZOORollout T (fun t x ↦ gldIter x R K (u t.val)) x₀ := by
  unfold gldRolloutZOO; rfl

/-- `T`-step comparison-based `GLD` rollout as a `QueryComplexity.OracleAlg` decision tree via
`comparisonOnlyRollout`. -/
noncomputable def gldRolloutCBO (T : ℕ) (x₀ : E) (R : ℝ) (K : ℕ) (u : ℕ → Fin (K + 1) → E)
    (tieCoin : ℕ → ℕ → Bool := fun _ _ ↦ true) : OracleAlg (E × E) (fun _ ↦ ℤ) E :=
  comparisonOnlyRollout T (fun t x ↦ gldIter x R K (u t.val)) x₀ (fun t ↦ tieCoin t.val)

/-- Definitional unfolding of `Papers.arxiv_2210_05824.gldRolloutCBO`. -/
theorem gldRolloutCBO_def (T : ℕ) (x₀ : E) (R : ℝ) (K : ℕ) (u : ℕ → Fin (K + 1) → E)
    (tieCoin : ℕ → ℕ → Bool) :
    gldRolloutCBO T x₀ R K u tieCoin =
      comparisonOnlyRollout T (fun t x ↦ gldIter x R K (u t.val)) x₀ (fun t ↦ tieCoin t.val) := by
  unfold gldRolloutCBO; rfl

/-- Recursive `ℕ`-indexed trajectory of zeroth-order `GLD` starting from `x₀`. -/
noncomputable def gldTrajectoryZOO (f : E → ℝ) (x₀ : E) (R : ℝ) (K : ℕ)
    (u : ℕ → Fin (K + 1) → E) : ℕ → E
  | 0 => x₀
  | t + 1 => gldStepZOO f (gldTrajectoryZOO f x₀ R K u t) R K (u t)

/-- Initial iterate of `gldTrajectoryZOO` equals `x₀`. -/
@[simp, grind =]
theorem gldTrajectoryZOO_zero (f : E → ℝ) (x₀ : E) (R : ℝ) (K : ℕ)
    (u : ℕ → Fin (K + 1) → E) : gldTrajectoryZOO f x₀ R K u 0 = x₀ := by
  unfold gldTrajectoryZOO; rfl

/-- Successor iterate of `gldTrajectoryZOO` applies `gldStepZOO`. -/
@[simp, grind =]
theorem gldTrajectoryZOO_succ (f : E → ℝ) (x₀ : E) (R : ℝ) (K : ℕ)
    (u : ℕ → Fin (K + 1) → E) (t : ℕ) :
    gldTrajectoryZOO f x₀ R K u (t + 1) =
      gldStepZOO f (gldTrajectoryZOO f x₀ R K u t) R K (u t) := by
  conv_lhs => unfold gldTrajectoryZOO

/-- Recursive `ℕ`-indexed trajectory of comparison-based `GLD` starting from `x₀`. -/
noncomputable def gldTrajectoryCBO (f : E → ℝ) (x₀ : E) (R : ℝ) (K : ℕ)
    (u : ℕ → Fin (K + 1) → E) (tieCoin : ℕ → ℕ → Bool := fun _ _ ↦ true) : ℕ → E
  | 0 => x₀
  | t + 1 => gldStepCBO f (gldTrajectoryCBO f x₀ R K u tieCoin t) R K (u t) (tieCoin t)

/-- Initial iterate of `gldTrajectoryCBO` equals `x₀`. -/
@[simp, grind =]
theorem gldTrajectoryCBO_zero (f : E → ℝ) (x₀ : E) (R : ℝ) (K : ℕ)
    (u : ℕ → Fin (K + 1) → E) (tieCoin : ℕ → ℕ → Bool) :
    gldTrajectoryCBO f x₀ R K u tieCoin 0 = x₀ := by
  unfold gldTrajectoryCBO; rfl

/-- Successor iterate of `gldTrajectoryCBO` applies `gldStepCBO`. -/
@[simp, grind =]
theorem gldTrajectoryCBO_succ (f : E → ℝ) (x₀ : E) (R : ℝ) (K : ℕ)
    (u : ℕ → Fin (K + 1) → E) (tieCoin : ℕ → ℕ → Bool) (t : ℕ) :
    gldTrajectoryCBO f x₀ R K u tieCoin (t + 1) =
      gldStepCBO f (gldTrajectoryCBO f x₀ R K u tieCoin t) R K (u t) (tieCoin t) := by
  conv_lhs => unfold gldTrajectoryCBO

/-- Equivalence between `gldTrajectoryZOO` at step `T` and executing `gldRolloutZOO T` against
`f`. -/
theorem gldTrajectoryZOO_eq_rollout (f : E → ℝ) (x₀ : E) (R : ℝ) (K : ℕ)
    (u : ℕ → Fin (K + 1) → E) (T : ℕ) :
    gldTrajectoryZOO f x₀ R K u T = (gldRolloutZOO T x₀ R K u).run f := by
  induction T with
  | zero =>
    rw [gldTrajectoryZOO_zero, gldRolloutZOO_def, comparisonOnlyZOORollout_def,
      OracleAlg.foldFin_zero, OracleAlg.run_pure]
  | succ t ih =>
    rw [gldTrajectoryZOO_succ, ih, gldRolloutZOO_def, gldRolloutZOO_def]
    exact (comparisonOnlyZOORollout_succ_run t (fun s x ↦ gldIter x R K (u s)) x₀ f).symm

/-- Equivalence between `gldTrajectoryCBO` at step `T` and executing `gldRolloutCBO T` against
`comparisonOracle f`. -/
theorem gldTrajectoryCBO_eq_rollout (f : E → ℝ) (x₀ : E) (R : ℝ) (K : ℕ)
    (u : ℕ → Fin (K + 1) → E) (tieCoin : ℕ → ℕ → Bool) (T : ℕ) :
    gldTrajectoryCBO f x₀ R K u tieCoin T =
      (gldRolloutCBO T x₀ R K u tieCoin).run (fun p ↦ comparisonOracle f p.1 p.2) := by
  induction T with
  | zero =>
    rw [gldTrajectoryCBO_zero, gldRolloutCBO_def, comparisonOnlyRollout_def,
      OracleAlg.foldFin_zero, OracleAlg.run_pure]
  | succ t ih =>
    rw [gldTrajectoryCBO_succ, ih, gldRolloutCBO_def, gldRolloutCBO_def]
    exact (comparisonOnlyRollout_succ_run t (fun s x ↦ gldIter x R K (u s)) x₀ tieCoin
      (fun p ↦ comparisonOracle f p.1 p.2)).symm

/-- One zeroth-order `GLD` step issues exactly `K + 2` function evaluations against `f`. -/
theorem gldStepZOO_queries (f : E → ℝ) (x : E) (R : ℝ) (K : ℕ) (u : Fin (K + 1) → E) :
    (gldIter x R K u).toZOOAlg.queries f = K + 2 := by
  rw [gldIter_def, toZOOAlg_queries, ComparisonOnlyIter.zooM_argmin]

/-- One comparison-based `GLD` step issues exactly `K + 1` oracle queries against every oracle
`O : E × E → ℤ`. -/
theorem gldStepCBO_queries (x : E) (R : ℝ) (K : ℕ) (u : Fin (K + 1) → E)
    (tieCoin : ℕ → Bool) (O : E × E → ℤ) :
    ((gldIter x R K u).toCBOAlg tieCoin).queries O = K + 1 := by
  rw [gldIter_def, toCBOAlg_argmin_queries]; omega

/-- `T` steps of zeroth-order `GLD` issue exactly `T * (K + 2)` function evaluations against
`f`. -/
theorem gldTrajectoryZOO_queries (T : ℕ) (x₀ : E) (R : ℝ) (K : ℕ)
    (u : ℕ → Fin (K + 1) → E) (f : E → ℝ) :
    (gldRolloutZOO T x₀ R K u).queries f = T * (K + 2) := by
  rw [gldRolloutZOO_def, comparisonOnlyZOORollout_def, OracleAlg.queries_foldFin_eq_sum]
  simp only [gldStepZOO_queries, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- `T` steps of comparison-based `GLD` issue exactly `T * (K + 1)` oracle queries against every
oracle `O : E × E → ℤ`. -/
theorem gldTrajectoryCBO_queries (T : ℕ) (x₀ : E) (R : ℝ) (K : ℕ)
    (u : ℕ → Fin (K + 1) → E) (tieCoin : ℕ → ℕ → Bool) (O : E × E → ℤ) :
    (gldRolloutCBO T x₀ R K u tieCoin).queries O = T * (K + 1) := by
  rw [gldRolloutCBO_def, comparisonOnlyRollout_def, OracleAlg.queries_foldFin_eq_sum]
  simp only [gldStepCBO_queries, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- Objective value of `gldStepCBO` equals the infimum of `f` over `gldCandidates x R K u`. -/
theorem f_gldStepCBO_eq_inf' (f : E → ℝ) (x : E) (R : ℝ) (K : ℕ) (u : Fin (K + 1) → E)
    (tieCoin : ℕ → Bool) :
    f (gldStepCBO f x R K u tieCoin) =
      Finset.univ.inf' Finset.univ_nonempty (f ∘ gldCandidates x R K u) := by
  rw [gldStepCBO_def, gldIter_def, ComparisonOnlyIter.toCBOAlg_argmin, OracleAlg.run_map]
  exact f_compMinAlg_run_eq_inf' (gldCandidates x R K u) (fun k ↦ tieCoin k.val) f

/-- Objective value of `gldStepZOO` equals the infimum of `f` over `gldCandidates x R K u`. -/
theorem f_gldStepZOO_eq_inf' (f : E → ℝ) (x : E) (R : ℝ) (K : ℕ) (u : Fin (K + 1) → E) :
    f (gldStepZOO f x R K u) =
      Finset.univ.inf' Finset.univ_nonempty (f ∘ gldCandidates x R K u) := by
  rw [gldStepZOO_def, gldIter_def, ComparisonOnlyIter.toZOOAlg_argmin, OracleAlg.run_map,
    zooEvalAlg_run]
  exact apply_canonicalArgmin (f ∘ gldCandidates x R K u)

/-- Regardless of tie-breaking, `gldStepCBO` attains the exact same objective value as
`gldStepZOO`. -/
theorem f_gldStepCBO_eq_f_gldStepZOO (f : E → ℝ) (x : E) (R : ℝ) (K : ℕ)
    (u : Fin (K + 1) → E) (tieCoin : ℕ → Bool) :
    f (gldStepCBO f x R K u tieCoin) = f (gldStepZOO f x R K u) :=
  (f_gldStepCBO_eq_inf' f x R K u tieCoin).trans (f_gldStepZOO_eq_inf' f x R K u).symm

/-- When `f` is injective on `gldCandidates x R K u`, `gldStepCBO` returns the exact same point
in `E` as `gldStepZOO`. -/
theorem gldStepCBO_eq_gldStepZOO_of_injective (f : E → ℝ) (x : E) (R : ℝ) (K : ℕ)
    (u : Fin (K + 1) → E) (tieCoin : ℕ → Bool)
    (hinj : Function.Injective (f ∘ gldCandidates x R K u)) :
    gldStepCBO f x R K u tieCoin = gldStepZOO f x R K u := by
  rw [gldStepCBO_def, gldStepZOO_def]
  refine comparisonOnlyIter_cbo_run_eq_of_injective (gldIter x R K u) f tieCoin ?_
  rwa [gldIter_def, ComparisonOnlyIter.candidates_argmin]

/-- Non-increase at the current iterate: `f (gldStepCBO f x R K u tieCoin) ≤ f x`. -/
theorem f_gldStepCBO_le (f : E → ℝ) (x : E) (R : ℝ) (K : ℕ) (u : Fin (K + 1) → E)
    (tieCoin : ℕ → Bool) : f (gldStepCBO f x R K u tieCoin) ≤ f x := by
  rw [f_gldStepCBO_eq_inf' f x R K u tieCoin]
  exact (Finset.inf'_le (f ∘ gldCandidates x R K u) (Finset.mem_univ (0 : Fin (K + 2)))).trans_eq
    (by simp)

/-- Trial-point optimality: `f (gldStepCBO f x R K u tieCoin) ≤ f (x + gldRadius R k.val • u k)`
for every scale `k : Fin (K + 1)`. -/
theorem f_gldStepCBO_le_trial (f : E → ℝ) (x : E) (R : ℝ) (K : ℕ) (u : Fin (K + 1) → E)
    (k : Fin (K + 1)) (tieCoin : ℕ → Bool) :
    f (gldStepCBO f x R K u tieCoin) ≤ f (x + gldRadius R k.val • u k) := by
  rw [f_gldStepCBO_eq_inf' f x R K u tieCoin]
  exact (Finset.inf'_le (f ∘ gldCandidates x R K u) (Finset.mem_univ k.succ)).trans_eq (by simp)

/-- Objective values along any comparison-based `GLD` trajectory are nonincreasing over `ℕ`. -/
theorem antitone_gldTrajectoryCBO (f : E → ℝ) (x₀ : E) (R : ℝ) (K : ℕ)
    (u : ℕ → Fin (K + 1) → E) (tieCoin : ℕ → ℕ → Bool) :
    Antitone (fun t ↦ f (gldTrajectoryCBO f x₀ R K u tieCoin t)) :=
  antitone_nat_of_succ_le fun t ↦ f_gldStepCBO_le f _ R K (u t) (tieCoin t)

/-- Objective values along any zeroth-order `GLD` trajectory are nonincreasing over `ℕ`. -/
theorem antitone_gldTrajectoryZOO (f : E → ℝ) (x₀ : E) (R : ℝ) (K : ℕ)
    (u : ℕ → Fin (K + 1) → E) :
    Antitone (fun t ↦ f (gldTrajectoryZOO f x₀ R K u t)) :=
  antitone_nat_of_succ_le fun t ↦ by
    rw [gldTrajectoryZOO_succ, ← f_gldStepCBO_eq_f_gldStepZOO f _ R K (u t) (fun _ ↦ true)]
    exact f_gldStepCBO_le f _ R K (u t) (fun _ ↦ true)

/-- Monotone transformation invariance of `gldStepCBO`: composing `f` with any `StrictMono φ`
leaves the comparison-based `GLD` step identically unchanged. -/
theorem gldStepCBO_comp_strictMono (f : E → ℝ) {φ : ℝ → ℝ} (hφ : StrictMono φ)
    (x : E) (R : ℝ) (K : ℕ) (u : Fin (K + 1) → E) (tieCoin : ℕ → Bool) :
    gldStepCBO (φ ∘ f) x R K u tieCoin = gldStepCBO f x R K u tieCoin := by
  rw [gldStepCBO_def, gldStepCBO_def, toCBOAlg_run_comp_strictMono (gldIter x R K u) tieCoin f hφ]

/-- Monotone transformation invariance of the full comparison-based `GLD` trajectory. -/
theorem gldTrajectoryCBO_comp_strictMono (f : E → ℝ) {φ : ℝ → ℝ} (hφ : StrictMono φ)
    (x₀ : E) (R : ℝ) (K : ℕ) (u : ℕ → Fin (K + 1) → E) (tieCoin : ℕ → ℕ → Bool) (t : ℕ) :
    gldTrajectoryCBO (φ ∘ f) x₀ R K u tieCoin t = gldTrajectoryCBO f x₀ R K u tieCoin t := by
  induction t with
  | zero => simp [gldTrajectoryCBO_zero]
  | succ t ih =>
    rw [gldTrajectoryCBO_succ, gldTrajectoryCBO_succ, ih, gldStepCBO_comp_strictMono f hφ]

end Core

/-- Concrete non-vacuity witness for `GLD` on `paperNonSparseQuadratic` (`n = 200`, `R = 1`,
`r = 1 / 4`, `K = 2`): verifies `gldNumScales 1 (1 / 4) = 2`, exact query count `3` per step, and
that searching along `-e₀` from `x₀ = (1/2, ..., 1/2)` selects the intermediate binary-search scale
`k = 1` (`r₁ = 1/2`), strictly beating `x₀` as well as scales `k = 0` and `k = 2`. -/
theorem gldStepCBO_paperNonSparseQuadratic_witness (tieCoin : ℕ → Bool)
    (O : EuclideanSpace ℝ (Fin 200) × EuclideanSpace ℝ (Fin 200) → ℤ) :
    let x₀ : EuclideanSpace ℝ (Fin 200) := (WithLp.equiv 2 (Fin 200 → ℝ)).symm (fun _ ↦ 1 / 2)
    let u : Fin 3 → EuclideanSpace ℝ (Fin 200) := fun _ ↦ -EuclideanSpace.single 0 (1 : ℝ)
    gldNumScales 1 (1 / 4) = 2 ∧ ((gldIter x₀ 1 2 u).toCBOAlg tieCoin).queries O = 3 ∧
      paperNonSparseQuadratic x₀ = 50 ∧
      paperNonSparseQuadratic (gldStepCBO paperNonSparseQuadratic x₀ 1 2 u tieCoin) = 199 / 4 ∧
      paperNonSparseQuadratic (gldStepCBO paperNonSparseQuadratic x₀ 1 2 u tieCoin) <
        paperNonSparseQuadratic x₀ := by
  intro x₀ u
  have hscales : gldNumScales 1 (1 / 4) = 2 := by
    rw [gldNumScales_def]
    have hlog : Real.logb 2 ((1 : ℝ) / (1 / 4)) = (2 : ℕ) := by
      rw [show (1 : ℝ) / (1 / 4) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow]; simp
    rw [hlog, Nat.ceil_natCast]
  have hx₀_eval : paperNonSparseQuadratic x₀ = 50 := by
    rw [paperNonSparseQuadratic_def, nonSparseQuadratic_def]
    have hterm : ∀ i : Fin 200, (x₀ i) ^ 2 = 1 / 4 := fun i ↦ by
      have hi : x₀ i = 1 / 2 := rfl; rw [hi]; norm_num
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num
  have htrial : ∀ (k : Fin 3),
      paperNonSparseQuadratic (x₀ + gldRadius 1 k.val • u k) =
        199 / 4 + (1 / 2 - (2 : ℝ)⁻¹ ^ k.val) ^ 2 := fun k ↦ by
    rw [paperNonSparseQuadratic_def, nonSparseQuadratic_def, gldRadius_def, mul_one,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin 200))]
    have h0 : ((x₀ + (2 : ℝ)⁻¹ ^ k.val • u k) 0) ^ 2 = (1 / 2 - (2 : ℝ)⁻¹ ^ k.val) ^ 2 := by
      have hx0 : x₀ 0 = 1 / 2 := rfl; simp [u, hx0]; ring
    have hrest : ∑ i ∈ Finset.univ.erase (0 : Fin 200),
        ((x₀ + (2 : ℝ)⁻¹ ^ k.val • u k) i) ^ 2 = 199 / 4 := by
      have hterm : ∀ i ∈ Finset.univ.erase (0 : Fin 200),
          ((x₀ + (2 : ℝ)⁻¹ ^ k.val • u k) i) ^ 2 = (1 / 4 : ℝ) := fun i hi ↦ by
        have hne : i ≠ 0 := (Finset.mem_erase.mp hi).1
        have hxi : x₀ i = 1 / 2 := rfl; simp [u, hxi, hne]; norm_num
      rw [Finset.sum_congr rfl hterm, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ (0 : Fin 200)), Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]; norm_num
    rw [h0, hrest, add_comm]
  have heval_step :
      paperNonSparseQuadratic (gldStepCBO paperNonSparseQuadratic x₀ 1 2 u tieCoin) = 199 / 4 := by
    rw [f_gldStepCBO_eq_inf' paperNonSparseQuadratic x₀ 1 2 u tieCoin]
    refine le_antisymm ?_ ?_
    · have hk1 := Finset.inf'_le (paperNonSparseQuadratic ∘ gldCandidates x₀ 1 2 u)
        (Finset.mem_univ ((1 : Fin 3).succ))
      simp only [Function.comp_apply, gldCandidates_succ] at hk1
      rw [htrial 1] at hk1; norm_num at hk1; exact hk1
    · refine Finset.le_inf' Finset.univ_nonempty _ fun j _ ↦ ?_
      refine Fin.cases ?_ (fun k ↦ ?_) j
      · simp only [Function.comp_apply, gldCandidates_zero, hx₀_eval]; norm_num
      · simp only [Function.comp_apply, gldCandidates_succ, htrial k]
        linarith [sq_nonneg (1 / 2 - (2 : ℝ)⁻¹ ^ k.val)]
  exact ⟨hscales, gldStepCBO_queries x₀ 1 2 u tieCoin O, hx₀_eval, heval_step, by linarith⟩

end GLD

end Papers.arxiv_2210_05824
